"""Verified symmetry-breaking plan, native closure and Alloy 6.2.0 SAT/UNSAT & config reduction."""
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
EXE = ROOT / '.lake/build/bin/clafer-compiler'
sys.path.insert(0, str(ROOT / 'scripts/oracles'))
sys.path.insert(0, str(ROOT / 'scripts/comparison'))
sys.path.insert(0, str(ROOT / 'scripts'))
import oracle
import project_modules
import temporal
from behavioral_observation import Observation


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
        opt.solver = SATFactory.get("sat4j");
        if (!opt.solver.isPresent() || opt.solver.unbounded()) {
            throw new IllegalStateException("SAT4J unavailable");
        }
        opt.symmetry = 20;
        opt.noOverflow = true;
        opt.skolemDepth = 0;
        opt.inferPartialInstance = false;
        opt.decompose_mode = 0;
        opt.decompose_threads = 1;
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


def compile_json(work, name, source, bounds, extra=()):
    cfr = work / f'{name}.cfr'
    bfile = work / f'{name}.json'
    out = work / f'{name}.compilation.json'
    cfr.write_text(source)
    bfile.write_text(json.dumps(bounds))
    res = subprocess.run(
        [str(EXE), 'compile-behavioral-source', str(cfr), '--bounds', str(bfile),
         '--output', str(out), '--format', 'json', '--diagnostics', 'json', *extra],
        cwd=work, env={'PATH': '/nonexistent', 'LANG': 'C'},
        capture_output=True, text=True, timeout=30)
    if res.returncode != 0:
        raise AssertionError(f'compile json failed for {name}: {res.stderr}')
    return cfr, bfile, json.loads(out.read_text())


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
        subprocess.run([str(cls.javac), '--release', '17', '-cp', str(cls.jar), '-d', str(classes), str(src)],
                       env=cls.env, check=True, capture_output=True, timeout=60)
        cls.classpath = f'{classes}{os.pathsep}{cls.jar}'
        cls.bridge_runtime = temporal.compile_bridge(cls.runtime, cls.output / 'bridge-classes', cls.api)
        cls._native_exe = None
        print(f'Behavioral symmetry evidence: {cls.output}', flush=True)

    def _build_native_probe(self):
        if type(self)._native_exe is not None:
            return type(self)._native_exe
        # Verify the runtime import closure rejects any proof or upstream-semantics import.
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
        # Reuse Lake's exact production object closure from clafer-compiler.rsp and
        # build only the extra object files not already present in that closure.
        rsp = ROOT / '.lake/build/bin/clafer-compiler.rsp'
        rsp_objects = [Path(p) for p in shlex.split(rsp.read_text())
                       if p.endswith('.c.o.export') and Path(p).name != 'Main.c.o.export']
        self.assertTrue(rsp_objects)
        rsp_modules = {
            p.as_posix().split('.lake/build/ir/', 1)[1][:-len('.c.o.export')].replace('/', '.')
            for p in rsp_objects if '.lake/build/ir/' in p.as_posix()
        }
        extra_modules = [m for m in modules if m not in rsp_modules]
        self.assertIn('tests.BehavioralSymmetryNative', extra_modules)
        subprocess.run(['lake', 'build', *[f'+{m}:c.o' for m in extra_modules]],
                       cwd=ROOT, check=True, capture_output=True, timeout=60)
        native_dir = self.output / 'native'
        native_dir.mkdir(exist_ok=True)
        harness = native_dir / 'Harness.lean'
        harness.write_text(
            'import tests.BehavioralSymmetryNative\n'
            'def main (args : List String) : IO Unit := '
            'ClaferCompiler.Tests.BehavioralSymmetryNative.runArgs args\n')
        c_file = native_dir / 'Harness.c'
        exe = native_dir / 'symmetry-native'
        subprocess.run(['lake', 'env', 'lean', f'--root={native_dir}', '-c', str(c_file), str(harness)],
                       cwd=ROOT, check=True, capture_output=True, timeout=60)
        extra_objects = [ROOT / '.lake/build/ir' / (m.replace('.', '/') + '.c.o.export')
                         for m in extra_modules]
        subprocess.run(
            ['lake', 'env', 'leanc', str(c_file), *map(str, rsp_objects), *map(str, extra_objects),
             '-o', str(exe)],
            cwd=ROOT, check=True, capture_output=True, timeout=60)
        type(self)._native_exe = exe
        return exe

    def test_native_symmetry_plan_and_render(self):
        exe = self._build_native_probe()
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
        # 1. Single-parent `.none` tie-breaking reduction (Mechanism 2 with no parent tie-break).
        # Use purely relational singleton guards (`some` + `all`) to keep grounding compact.
        sp_model = (
            'P\n'
            '  x 0..2\n'
            '[initially (some P.x && (all a : P.x | all b : P.x | a = b))]\n'
            '[initially (X (some P.x && (all a : P.x | all b : P.x | a = b)))]\n'
        )
        sp_bounds = dict(
            version='clafer-behavioral-bounds/2',
            profile='behavioral-0.5.8/v2',
            objects=5, bitwidth=4, minSteps=2, maxSteps=2,
            declarations=[
                dict(id=0, size=1, exact=True),
                dict(id=1, size=1, exact=False),
                dict(id=2, size=3, exact=False),
            ],
            integers=dict(lower=0, upper=0),
        )
        sp_base_als = compile_als(work, 'sp-base', sp_model, sp_bounds)
        sp_sym_als = compile_als(work, 'sp-sym', sp_model, sp_bounds, extra=['--symmetry-breaking'])
        sp_sym_text = sp_sym_als.read_text()
        self.assertIn('lone sig', sp_sym_text)
        self.assertIn('releases', sp_sym_text)
        sp_b_st, sp_b_cfg, _ = run_alloy_counter(self.java, self.classpath, self.env, sp_base_als, cap=32)
        sp_s_st, sp_s_cfg, _ = run_alloy_counter(self.java, self.classpath, self.env, sp_sym_als, cap=32)
        self.assertEqual((sp_b_st, sp_s_st), ('SAT', 'SAT'))
        # Ever-live pruning eliminates the 3-atom ghost config: only |x|=1 and |x|=2 remain.
        self.assertEqual(sp_s_cfg, 2)
        self.assertLess(sp_s_cfg, sp_b_cfg,
                        f'expected single-parent .none config reduction: sym={sp_s_cfg}, base={sp_b_cfg}')
        # Reuse stays SAT, while replacement forces |x| >= 2 and exposes temporal first-appearance
        # permutation reduction under `.none` (sym collapses to 1 config and canonical slot order).
        reuse_src = sp_model + '[initially (all a : P.x | X (a in P.x))]\n'
        self.assertEqual(run_alloy_counter(self.java, self.classpath, self.env,
                                           compile_als(work, 'sp-reuse-base', reuse_src, sp_bounds), cap=1)[0], 'SAT')
        self.assertEqual(run_alloy_counter(self.java, self.classpath, self.env,
                                           compile_als(work, 'sp-reuse-sym', reuse_src, sp_bounds,
                                                       extra=['--symmetry-breaking']), cap=1)[0], 'SAT')
        rep_src = sp_model + '[initially (all a : P.x | X (no (a ** P.x)))]\n'
        rep_b_als = compile_als(work, 'sp-replace-base', rep_src, sp_bounds)
        rep_s_als = compile_als(work, 'sp-replace-sym', rep_src, sp_bounds, extra=['--symmetry-breaking'])
        rep_b_st, rep_b_cfg, rep_b_tr = run_alloy_counter(self.java, self.classpath, self.env, rep_b_als, cap=32)
        rep_s_st, rep_s_cfg, rep_s_tr = run_alloy_counter(self.java, self.classpath, self.env, rep_s_als, cap=32)
        self.assertEqual((rep_b_st, rep_s_st), ('SAT', 'SAT'))
        self.assertEqual(rep_s_cfg, 1)
        self.assertLess(rep_s_cfg, rep_b_cfg,
                        f'expected single-parent .none replace config reduction: sym={rep_s_cfg}, base={rep_b_cfg}')
        self.assertLess(rep_s_tr, rep_b_tr,
                        f'expected single-parent .none temporal trace reduction: sym={rep_s_tr}, base={rep_b_tr}')

        # 2. Non-strict parent tie-break (c 0..2 under 2 final lanes) eliminates ghost/permutation
        # static configs, reduces temporal first-appearance permutations, and still permits
        # simultaneous multi-child birth under the same parent (`L0 <= L0`).
        one_l0c = '(some L0.c && (all a : L0.c | all b : L0.c | a = b))'
        one_l1c = '(some L1.c && (all a : L1.c | all b : L1.c | a = b))'
        model = (
            'abstract final Lane\n'
            '  c 0..2\n'
            'final L0 : Lane\n'
            'final L1 : Lane\n'
            f'[initially ({one_l0c} && {one_l1c})]\n'
            f'[initially (X ({one_l0c} && {one_l1c}))]\n'
        )
        bounds = dict(
            version='clafer-behavioral-bounds/2',
            profile='behavioral-0.5.8/v2',
            objects=7, bitwidth=4, minSteps=2, maxSteps=2,
            declarations=[
                dict(id=0, size=1, exact=True),
                dict(id=1, size=2, exact=False),
                dict(id=2, size=4, exact=False),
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
        self.assertEqual(s_cfg, 4)
        self.assertLess(s_cfg, b_cfg,
                        f'expected non-strict tie-break config reduction: sym={s_cfg}, base={b_cfg}')
        ns_rep_src = (model +
                      '[initially (all a : L0.c | X (no (a ** L0.c)))]\n'
                      '[initially (all a : L1.c | X (a in L1.c))]\n')
        ns_rep_b = compile_als(work, 'ns-replace-base', ns_rep_src, bounds)
        ns_rep_s = compile_als(work, 'ns-replace-sym', ns_rep_src, bounds, extra=['--symmetry-breaking'])
        nr_b_st, nr_b_cfg, nr_b_tr = run_alloy_counter(self.java, self.classpath, self.env, ns_rep_b, cap=32)
        nr_s_st, nr_s_cfg, nr_s_tr = run_alloy_counter(self.java, self.classpath, self.env, ns_rep_s, cap=32)
        self.assertEqual((nr_b_st, nr_s_st), ('SAT', 'SAT'))
        self.assertEqual(nr_s_cfg, 1)
        self.assertLess(nr_s_cfg, nr_b_cfg,
                        f'expected non-strict tie-break replace config reduction: sym={nr_s_cfg}, base={nr_b_cfg}')
        self.assertLess(nr_s_tr, nr_b_tr,
                        f'expected non-strict tie-break temporal trace reduction: sym={nr_s_tr}, base={nr_b_tr}')
        # Simultaneous 2-child birth under L0 exercises non-strict `<=` (L0 <= L0 <= L1).
        simul_src = (
            'abstract final Lane\n'
            '  c 0..2\n'
            'final L0 : Lane\n'
            'final L1 : Lane\n'
            f'[initially ((some a : L0.c | some b : L0.c | a != b) && {one_l1c})]\n'
        )
        self.assertEqual(run_alloy_counter(self.java, self.classpath, self.env,
                                           compile_als(work, 'ns-simul-base', simul_src, bounds), cap=1)[0], 'SAT')
        self.assertEqual(run_alloy_counter(self.java, self.classpath, self.env,
                                           compile_als(work, 'ns-simul-sym', simul_src, bounds,
                                                       extra=['--symmetry-breaking']), cap=1)[0], 'SAT')
        oracle.write(self.output / 'nonstrict-summary.json', dict(
            single_parent=dict(base_configs=sp_b_cfg, sym_configs=sp_s_cfg,
                               replace_base_configs=rep_b_cfg, replace_sym_configs=rep_s_cfg,
                               replace_base_traces=rep_b_tr, replace_sym_traces=rep_s_tr),
            nonstrict=dict(base_configs=b_cfg, sym_configs=s_cfg,
                           base_traces=b_tr, sym_traces=s_tr,
                           replace_base_configs=nr_b_cfg, replace_sym_configs=nr_s_cfg,
                           replace_base_traces=nr_b_tr, replace_sym_traces=nr_s_tr)))

    def test_alloy_mech1_multislice_and_total_scope_fallback(self):
        work = self.output / 'mech1-slices'
        work.mkdir()
        header = (
            'abstract final Lane\n'
            '  final f 0..2\n'
            'final L0 : Lane\n'
            'final L1 : Lane\n'
        )
        one_l0 = '(some L0.f && (all x : L0.f | all y : L0.f | x = y))'
        one_l1 = '(some L1.f && (all x : L1.f | all y : L1.f | x = y))'
        two_l0 = '(some x : L0.f | some y : L0.f | x != y)'
        two_l1 = '(some x : L1.f | some y : L1.f | x != y)'
        # Mechanism 1 with sliceSize = 2 >= 2 (within-slice prefixPackingFacts) and
        # total = 4 < dScope = 5: only 4 lone sigs emitted and no `releases`.
        bounds_lt = dict(
            version='clafer-behavioral-bounds/2',
            profile='behavioral-0.5.8/v2',
            objects=9, bitwidth=4, minSteps=1, maxSteps=1,
            declarations=[
                dict(id=0, size=1, exact=True),
                dict(id=1, size=2, exact=False),
                dict(id=2, size=5, exact=False),
                dict(id=3, size=1, exact=False),
                dict(id=4, size=1, exact=False),
            ],
            integers=dict(lower=0, upper=0),
        )
        one_each = header + f'[initially ({one_l0} && {one_l1})]\n'
        lt_base = compile_als(work, 'lt-base', one_each, bounds_lt)
        lt_sym = compile_als(work, 'lt-sym', one_each, bounds_lt, extra=['--symmetry-breaking'])
        lt_sym_text = lt_sym.read_text()
        self.assertEqual(lt_sym_text.count('lone sig'), 4)
        self.assertNotIn('releases', lt_sym_text)
        b_st, b_cfg, _ = run_alloy_counter(self.java, self.classpath, self.env, lt_base, cap=32)
        s_st, s_cfg, _ = run_alloy_counter(self.java, self.classpath, self.env, lt_sym, cap=32)
        self.assertEqual((b_st, s_st), ('SAT', 'SAT'))
        self.assertEqual(s_cfg, 1)
        self.assertLess(s_cfg, b_cfg)
        for tag, constraint in [
            ('lt-two-and-one', f'[initially ({two_l0} && {one_l1})]\n'),
            ('lt-two-and-two', f'[initially ({two_l0} && {two_l1})]\n'),
        ]:
            with self.subTest(mech1_slice=tag):
                b_als = compile_als(work, f'{tag}-base', header + constraint, bounds_lt)
                s_als = compile_als(work, f'{tag}-sym', header + constraint, bounds_lt,
                                    extra=['--symmetry-breaking'])
                self.assertEqual(run_alloy_counter(self.java, self.classpath, self.env, b_als, cap=1)[0], 'SAT')
                st, cfg, _ = run_alloy_counter(self.java, self.classpath, self.env, s_als, cap=8)
                self.assertEqual((st, cfg), ('SAT', 1))

        # Mechanism 1 guard `total <= dScope` fails when total = 4 > dScope = 3,
        # falling back to Mechanism 2 (3 lone sigs + `releases`) so both (2,1) and (1,2)
        # splits remain SAT while (2,2) stays UNSAT.
        bounds_gt = dict(
            version='clafer-behavioral-bounds/2',
            profile='behavioral-0.5.8/v2',
            objects=7, bitwidth=4, minSteps=1, maxSteps=1,
            declarations=[
                dict(id=0, size=1, exact=True),
                dict(id=1, size=2, exact=False),
                dict(id=2, size=3, exact=False),
                dict(id=3, size=1, exact=False),
                dict(id=4, size=1, exact=False),
            ],
            integers=dict(lower=0, upper=0),
        )
        gt_base = compile_als(work, 'gt-base', one_each, bounds_gt)
        gt_sym = compile_als(work, 'gt-sym', one_each, bounds_gt, extra=['--symmetry-breaking'])
        gt_sym_text = gt_sym.read_text()
        self.assertEqual(gt_sym_text.count('lone sig'), 3)
        self.assertIn('releases', gt_sym_text)
        b_st, b_cfg, _ = run_alloy_counter(self.java, self.classpath, self.env, gt_base, cap=32)
        s_st, s_cfg, _ = run_alloy_counter(self.java, self.classpath, self.env, gt_sym, cap=32)
        self.assertEqual((b_st, s_st), ('SAT', 'SAT'))
        self.assertLess(s_cfg, b_cfg)
        for tag, constraint, expected in [
            ('gt-2-1', f'[initially ({two_l0} && {one_l1})]\n', 'SAT'),
            ('gt-1-2', f'[initially ({one_l0} && {two_l1})]\n', 'SAT'),
            ('gt-2-2', f'[initially ({two_l0} && {two_l1})]\n', 'UNSAT'),
        ]:
            with self.subTest(fallback_split=tag):
                b_als = compile_als(work, f'{tag}-base', header + constraint, bounds_gt)
                s_als = compile_als(work, f'{tag}-sym', header + constraint, bounds_gt,
                                    extra=['--symmetry-breaking'])
                self.assertEqual(run_alloy_counter(self.java, self.classpath, self.env, b_als, cap=1)[0], expected)
                self.assertEqual(run_alloy_counter(self.java, self.classpath, self.env, s_als, cap=1)[0], expected)

    def test_alloy_exact_ghost_preservation(self):
        work = self.output / 'exact-ghosts'
        work.mkdir()
        # 1. Direct exact=true on child A with G (no A): ghost atoms must remain SAT.
        direct_src = 'final P\n  A 0..2\n[G (no A)]\n'
        direct_bounds = dict(
            version='clafer-behavioral-bounds/2',
            profile='behavioral-0.5.8/v2',
            objects=4, bitwidth=4, minSteps=2, maxSteps=2,
            declarations=[
                dict(id=0, size=1, exact=True),
                dict(id=1, size=1, exact=False),
                dict(id=2, size=2, exact=True),
            ],
            integers=dict(lower=0, upper=0),
        )
        # 2. Descendant exact=true in containmentSubtree (A.exact=false, B.exact=true)
        # under G (no A): a ghost A atom is required as static parent for the 2 exact B ghosts.
        sub_bounds = dict(
            version='clafer-behavioral-bounds/2',
            profile='behavioral-0.5.8/v2',
            objects=6, bitwidth=4, minSteps=2, maxSteps=2,
            declarations=[
                dict(id=0, size=1, exact=True),
                dict(id=1, size=1, exact=False),
                dict(id=2, size=2, exact=False),
                dict(id=3, size=2, exact=True),
            ],
            integers=dict(lower=0, upper=0),
        )
        cases = [
            ('direct-exact', direct_src, direct_bounds, False),
            ('subtree-mutable-exact', 'final P\n  A 0..2\n    B 0..2\n[G (no A)]\n', sub_bounds, False),
            ('subtree-static-exact', 'final P\n  final A 0..2\n    B 0..2\n[G (no A)]\n', sub_bounds, True),
        ]
        for tag, src, b, check_releases in cases:
            with self.subTest(exact_case=tag):
                b_als = compile_als(work, f'{tag}-base', src, b)
                s_als = compile_als(work, f'{tag}-sym', src, b, extra=['--symmetry-breaking'])
                s_text = s_als.read_text()
                self.assertIn('lone sig', s_text)
                if check_releases:
                    # Descendant exact=true must disable Mechanism 1 (which emits slot in live)
                    # and fall back to Mechanism 2 without ghost pruning.
                    self.assertIn('releases', s_text)
                b_st, _, _ = run_alloy_counter(self.java, self.classpath, self.env, b_als, cap=1)
                s_st, _, _ = run_alloy_counter(self.java, self.classpath, self.env, s_als, cap=1)
                self.assertEqual((b_st, s_st), ('SAT', 'SAT'))

    def test_alloy_temporal_bridge_witness_decode_roundtrip(self):
        work = self.output / 'bridge-roundtrip'
        work.mkdir()
        # Both Mechanism 1 (`final f -> Lane ?`, static ref field) and Mechanism 2
        # (`b -> int ?`, mutable scalar values + strict parent tie-break) are active.
        source = (
            'abstract final Lane\n'
            '  final f -> Lane ?\n'
            '  b -> int ?\n'
            'final L0 : Lane\n'
            'final L1 : Lane\n'
            '[initially (some L0.b && some L1.b && some L0.f && L0.f.dref = L1)]\n'
            '[initially (L0.b.dref = 1 && L1.b.dref = 0)]\n'
            '[initially (X (no L0.b && some L1.b && L1.b.dref = 1))]\n'
            '[initially (X (X (some L0.b && some L1.b && L0.b.dref = 0)))]\n'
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
            integers=dict(lower=0, upper=1),
        )
        cfr, bfile, compiled = compile_json(work, 'witness', source, bounds, extra=['--symmetry-breaking'])
        self.assertIn('lone sig', compiled['alloy'])
        self.assertIn('releases', compiled['alloy'])
        solve_dir = work / 'solve'
        solve_dir.mkdir()
        (solve_dir / 'model.als').write_text(compiled['alloy'])
        request = dict(
            command_index=0,
            overall=1,
            bitwidth=compiled['bitwidth'],
            min_steps=compiled['minSteps'],
            max_steps=compiled['maxSteps'],
            identities=compiled['scopes'],
        )
        answer = temporal.solve(self.bridge_runtime, self.api, solve_dir, request,
                                timeout=60, heap_mb=512, integer_fields=['this/cc0/cc3'])
        self.assertEqual(answer['status'], 'ok', answer)
        self.assertEqual(answer['outcome'], 'sat', answer)
        raw_trace = answer['trace']
        # Extra lone-sig slot signatures must be present in the raw Alloy trace.
        self.assertEqual(len(raw_trace['signatures']), len(compiled['declarations']) + 1 + 5)
        raw_trace_path = work / 'raw-trace.json'
        oracle.write(raw_trace_path, raw_trace)
        exe = self._build_native_probe()
        dec = subprocess.run(
            [str(exe), 'decode', str(cfr), str(bfile), str(raw_trace_path), compiled['profile']],
            cwd=ROOT, check=True, capture_output=True, text=True, timeout=30)
        self.assertEqual(dec.stderr, '')
        decoded = json.loads(dec.stdout)
        self.assertEqual((decoded['version'], decoded['profile']),
                         ('clafer-behavioral-trace/2', compiled['profile']))
        self.assertEqual(decoded['length'], 3)
        oracle.write(work / 'decoded-trace.json', decoded)
        observed = Observation(compiled, decoded).check()
        self.assertEqual(observed, dict(status='satisfied', structural=True),
                         f'independent Observation failed on symmetry-broken witness: {observed}')
