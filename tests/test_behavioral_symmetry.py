"""Verified symmetry-breaking plan, native closure and Alloy 6.2.0 SAT/UNSAT & config reduction."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
EXE = ROOT / '.lake/build/bin/clafer-compiler'
sys.path.insert(0, str(ROOT / 'scripts/oracles'))
sys.path.insert(0, str(ROOT / 'scripts'))
import oracle
import project_modules


ENUM_JAVA = r"""
import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.ast.Command;
import edu.mit.csail.sdg.parser.CompModule;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.A4Solution;
import edu.mit.csail.sdg.translator.TranslateAlloyToKodkod;
import kodkod.engine.satlab.SATFactory;

public class AlloyConfigCounter {
    public static void main(String[] args) throws Exception {
        String path = args[0];
        int cap = Integer.parseInt(args[1]);
        CompModule world = CompUtil.parseEverything_fromFile(A4Reporter.NOP, null, path);
        Command cmd = world.getAllCommands().get(0);
        A4Options opt = new A4Options();
        opt.solver = SATFactory.DEFAULT;
        opt.symmetry = 20;
        A4Solution sol = TranslateAlloyToKodkod.execute_command(A4Reporter.NOP, world.getAllReachableSigs(), cmd, opt);
        if (!sol.satisfiable()) {
            System.out.println("UNSAT 0 0");
            return;
        }
        if (cap <= 1) {
            System.out.println("SAT 1 1");
            return;
        }
        int configs = 0;
        A4Solution cfg = sol;
        while (cfg.satisfiable() && configs < cap) {
            configs++;
            cfg = cfg.fork(-1);
        }
        A4Solution tr = TranslateAlloyToKodkod.execute_command(A4Reporter.NOP, world.getAllReachableSigs(), cmd, opt);
        int traces = 0;
        int tcap = cap * 4;
        while (tr.satisfiable() && traces < tcap) {
            traces++;
            tr = tr.next();
        }
        System.out.println("SAT " + configs + " " + traces);
    }
}
"""


def compile_als(work, name, source, bounds, extra=()):
    cfr = work / f'{name}.cfr'
    bfile = work / f'{name}.json'
    als = work / f'{name}.als'
    cfr.write_text(source)
    bfile.write_text(json.dumps(bounds))
    res = subprocess.run(
        [str(EXE), 'compile-behavioral-source', str(cfr), '--bounds', str(bfile),
         '--output', str(als), '--diagnostics', 'json', *extra],
        cwd=work, env={'PATH': '/nonexistent', 'LANG': 'C'},
        capture_output=True, text=True, timeout=30)
    if res.returncode != 0:
        raise AssertionError(f'compile failed for {name}: {res.stderr}')
    return als


def run_alloy_counter(java_bin, classpath, env, als, cap=64):
    res = subprocess.run(
        [str(java_bin), '-Xmx512m', '-XX:ActiveProcessorCount=1',
         '-cp', classpath, 'AlloyConfigCounter', str(als), str(cap)],
        env=env, capture_output=True, text=True, timeout=60)
    if res.returncode != 0:
        raise AssertionError(f'AlloyConfigCounter failed on {als}: {res.stdout}\n{res.stderr}')
    parts = res.stdout.strip().split()
    return parts[0], int(parts[1]), int(parts[2])


# [utest->req~compiler-full-behavioral-correctness~1]
class BehavioralSymmetryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        config = os.environ.get('CLAFER_ORACLE_TOOLS')
        if not config:
            raise AssertionError('CLAFER_ORACLE_TOOLS required')
        cls.api = oracle.adapters()
        _, _, cls.runtime = oracle.load_tools(config, cls.api)
        parent = oracle.external(os.environ.get('CLAFER_ORACLE_EVIDENCE', tempfile.gettempdir()))
        parent.mkdir(parents=True, exist_ok=True)
        cls.output = Path(tempfile.mkdtemp(prefix='behavioral-symmetry-', dir=parent))
        cls.env = cls.api['alloy_runtime'].java_env()
        cls.java = cls.runtime['java']
        cls.javac = cls.java.parent / 'javac'
        cls.jar = cls.runtime['jar']
        classes = cls.output / 'classes'
        classes.mkdir()
        src = classes / 'AlloyConfigCounter.java'
        src.write_text(ENUM_JAVA)
        subprocess.run([str(cls.javac), '-cp', str(cls.jar), '-d', str(classes), str(src)],
                       env=cls.env, check=True, capture_output=True, timeout=60)
        cls.classpath = f'{classes}{os.pathsep}{cls.jar}'
        print(f'Behavioral symmetry evidence: {cls.output}', flush=True)

    def test_native_symmetry_plan_and_render(self):
        # Resolve only the runtime import closure; reject any proof/upstream import.
        modules = []
        forbidden = ('Clafer.', 'Mathlib.', 'ClaferCompiler.SemanticsBridge',
                     'ClaferCompiler.Correctness')

        def include(module):
            if module in modules:
                return
            self.assertFalse(module.startswith(forbidden), module)
            path = ROOT / (module.replace('.', '/') + '.lean')
            for dep in project_modules.imports(path.read_text()):
                self.assertFalse(dep.startswith(forbidden), dep)
                if (ROOT / (dep.replace('.', '/') + '.lean')).exists():
                    include(dep)
            modules.append(module)

        include('tests.BehavioralSymmetryNative')
        subprocess.run(['lake', 'build', *[f'+{m}:c.o' for m in modules]],
                       cwd=ROOT, check=True, capture_output=True, timeout=120)
        native_dir = self.output / 'native'
        native_dir.mkdir()
        harness = native_dir / 'Harness.lean'
        harness.write_text(
            'import tests.BehavioralSymmetryNative\n'
            'def main : IO Unit := ClaferCompiler.Tests.BehavioralSymmetryNative.run\n')
        c_file = native_dir / 'Harness.c'
        exe = native_dir / 'symmetry-native'
        subprocess.run(['lake', 'env', 'lean', f'--root={native_dir}', '-c', str(c_file), str(harness)],
                       cwd=ROOT, check=True, capture_output=True, timeout=60)
        subprocess.run(
            ['lake', 'env', 'leanc', str(c_file),
             *[str(ROOT / '.lake/build/ir' / (m.replace('.', '/') + '.c.o.export')) for m in modules],
             '-o', str(exe)],
            cwd=ROOT, check=True, capture_output=True, timeout=60)
        result = subprocess.run([str(exe)], cwd=ROOT, check=True, capture_output=True, text=True, timeout=30)
        self.assertEqual(result.stderr, '')
        self.assertIn('behavioral symmetry-breaking plan, slots, releases and render checks passed',
                      result.stdout)

    def test_alloy_multilane_sat_unsat_and_config_reduction(self):
        work = self.output / 'multilane'
        work.mkdir()
        # Shared `abstract final Lane` with both Mechanism 1 (`final f ?`) and
        # Mechanism 2 (`b ?`, strict parent tie-break across L0 and L1), mirroring #192.
        base_model = (
            'abstract final Lane\n'
            '  final f ?\n'
            '  b ?\n'
            'final L0 : Lane\n'
            'final L1 : Lane\n'
            '[initially (some L0.b && some L1.b && some L0.f)]\n'
            '[initially (X (no L0.b && some L1.b))]\n'
            '[initially (X (X (some L0.b && some L1.b)))]\n'
            'assert [G (some L0 && some L1)]\n'
            'assert [G (some L0.b)]\n'
        )
        bounds = dict(
            version='clafer-behavioral-bounds/2',
            profile='behavioral-0.5.8/v2',
            objects=8, bitwidth=4, minSteps=3, maxSteps=3,
            declarations=[
                dict(id=0, size=1, exact=True),
                dict(id=1, size=2, exact=False),
                dict(id=2, size=2, exact=False),
                dict(id=3, size=3, exact=False),
                dict(id=4, size=1, exact=False),
                dict(id=5, size=1, exact=False),
            ],
            integers=dict(lower=0, upper=0),
        )
        base_als = compile_als(work, 'lane-base', base_model, bounds)
        sym_als = compile_als(work, 'lane-sym', base_model, bounds, extra=['--symmetry-breaking'])
        base_status, base_configs, base_traces = run_alloy_counter(
            self.java, self.classpath, self.env, base_als, cap=64)
        sym_status, sym_configs, sym_traces = run_alloy_counter(
            self.java, self.classpath, self.env, sym_als, cap=64)
        self.assertEqual(base_status, 'SAT')
        self.assertEqual(sym_status, 'SAT')
        # Symmetry breaking eliminates isomorphic static configs:
        # L0.f fixed in slot 0, L1.f optional (0 or 1) => 2 choices for f;
        # L0.b / L1.b have 3 canonical allocation patterns under total b <= 3 => 2 * 3 = 6 configs.
        self.assertLess(sym_configs, base_configs,
                        f'expected symmetry breaking to reduce configs: sym={sym_configs}, base={base_configs}')
        self.assertEqual(sym_configs, 6)
        self.assertLessEqual(sym_traces, base_traces)

        # Every distinct non-isomorphic behavior is preserved (both reuse and fresh spawn SAT).
        # On `replace-b` (where L0 spawns a fresh sibling b at step 2), Mechanism 2 also
        # strictly reduces temporal first-appearance trace permutations.
        replace_counts = {}
        for tag, constraint, expected, cap in [
            ('reuse-b', '[initially (all x : L0.b | X (X (x in L0.b)))]\n', 'SAT', 1),
            ('replace-b', '[initially (all x : L0.b | X (X (no (x ** L0.b))))]\n', 'SAT', 16),
            ('unsat-two-b', '[initially (some x : L0.b | some y : L0.b | x != y)]\n', 'UNSAT', 1),
        ]:
            with self.subTest(behavior=tag):
                src = base_model + constraint
                b_als = compile_als(work, f'{tag}-base', src, bounds)
                s_als = compile_als(work, f'{tag}-sym', src, bounds, extra=['--symmetry-breaking'])
                b_st, b_cfg, b_tr = run_alloy_counter(self.java, self.classpath, self.env, b_als, cap=cap)
                s_st, s_cfg, s_tr = run_alloy_counter(self.java, self.classpath, self.env, s_als, cap=cap)
                self.assertEqual(b_st, expected)
                self.assertEqual(s_st, expected)
                if tag == 'replace-b':
                    self.assertLess(s_cfg, b_cfg,
                                    f'expected config reduction on replace-b: sym={s_cfg}, base={b_cfg}')
                    self.assertLess(s_tr, b_tr,
                                    f'expected temporal ordering reduction on replace-b: sym={s_tr}, base={b_tr}')
                    replace_counts = dict(base_configs=b_cfg, sym_configs=s_cfg,
                                          base_traces=b_tr, sym_traces=s_tr)

        # Assertions on compact 2-lane model (objects=5 keeps negated coverPool grounding fast):
        # valid assertion has no counterexample (UNSAT); invalid assertion has counterexample (SAT).
        assert_model = (
            'abstract final Lane\n'
            '  b ?\n'
            'final L0 : Lane\n'
            'final L1 : Lane\n'
            '[initially (some L0.b && some L1.b)]\n'
            '[initially (X (no L0.b && some L1.b))]\n'
            'assert [G (some L0 && some L1)]\n'
            'assert [G (some L0.b)]\n'
        )
        assert_bounds = dict(
            version='clafer-behavioral-bounds/2',
            profile='behavioral-0.5.8/v2',
            objects=5, bitwidth=4, minSteps=2, maxSteps=2,
            declarations=[
                dict(id=0, size=1, exact=True),
                dict(id=1, size=2, exact=False),
                dict(id=2, size=2, exact=False),
                dict(id=3, size=1, exact=False),
                dict(id=4, size=1, exact=False),
            ],
            integers=dict(lower=0, upper=0),
        )
        for idx, expected in [(0, 'UNSAT'), (1, 'SAT')]:
            with self.subTest(assertion=idx):
                b_als = compile_als(work, f'assert{idx}-base', assert_model, assert_bounds,
                                    extra=['--assertion', str(idx)])
                s_als = compile_als(work, f'assert{idx}-sym', assert_model, assert_bounds,
                                    extra=['--assertion', str(idx), '--symmetry-breaking'])
                b_st, _, _ = run_alloy_counter(self.java, self.classpath, self.env, b_als, cap=1)
                s_st, _, _ = run_alloy_counter(self.java, self.classpath, self.env, s_als, cap=1)
                self.assertEqual(b_st, expected)
                self.assertEqual(s_st, expected)

        oracle.write(self.output / 'multilane-summary.json', dict(
            base_configs=base_configs, sym_configs=sym_configs,
            base_traces=base_traces, sym_traces=sym_traces,
            replace_b=replace_counts))

    def test_alloy_single_parent_and_nonstrict_tiebreak_reduction(self):
        work = self.output / 'nonstrict'
        work.mkdir()
        # Non-strict parent tie-break (c 0..2 under 2 final lanes) eliminates temporal
        # first-appearance permutations and ghost-atom traces.
        model = (
            'abstract final Lane\n'
            '  c 0..2\n'
            'final L0 : Lane\n'
            'final L1 : Lane\n'
            '[initially (one L0.c && one L1.c)]\n'
            '[initially (X (one L0.c && one L1.c))]\n'
        )
        bounds = dict(
            version='clafer-behavioral-bounds/2',
            profile='behavioral-0.5.8/v2',
            objects=6, bitwidth=4, minSteps=2, maxSteps=2,
            declarations=[
                dict(id=0, size=1, exact=True),
                dict(id=1, size=2, exact=False),
                dict(id=2, size=3, exact=False),
                dict(id=3, size=1, exact=False),
                dict(id=4, size=1, exact=False),
            ],
            integers=dict(lower=0, upper=0),
        )
        b_als = compile_als(work, 'ns-base', model, bounds)
        s_als = compile_als(work, 'ns-sym', model, bounds, extra=['--symmetry-breaking'])
        b_st, b_cfg, b_tr = run_alloy_counter(self.java, self.classpath, self.env, b_als, cap=32)
        s_st, s_cfg, s_tr = run_alloy_counter(self.java, self.classpath, self.env, s_als, cap=32)
        self.assertEqual((b_st, s_st), ('SAT', 'SAT'))
        self.assertLessEqual(s_cfg, b_cfg)
        self.assertLess(s_tr, b_tr,
                        f'expected non-strict tie-break trace reduction: sym={s_tr}, base={b_tr}')
        oracle.write(self.output / 'nonstrict-summary.json', dict(
            base_configs=b_cfg, sym_configs=s_cfg, base_traces=b_tr, sym_traces=s_tr))
