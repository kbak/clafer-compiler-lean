"""Actual Z3 temporal traces (bounded, k-induction, l2s), mutations and replay."""
import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'scripts/comparison'))
import z3_traces


def bounds(decls, *, objects=6, bitwidth=6, min_steps=1, max_steps=6, interval=(-4, 8)):
    return z3_traces.demo_bounds(decls, objects=objects, bitwidth=bitwidth,
                                 min_steps=min_steps, max_steps=max_steps, interval=interval)


# [utest->req~compiler-z3-traces~1]
class Z3TracesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        choco_tools = os.environ.get('CLAFER_CHOCO_TOOLS')
        oracle_tools = os.environ.get('CLAFER_ORACLE_TOOLS')
        if not choco_tools or not oracle_tools:
            raise RuntimeError('CLAFER_CHOCO_TOOLS and CLAFER_ORACLE_TOOLS required')
        parent = z3_traces.oracle.external(os.environ.get('CLAFER_ORACLE_EVIDENCE', tempfile.gettempdir()))
        parent.mkdir(parents=True, exist_ok=True)
        cls.output = Path(tempfile.mkdtemp(prefix='z3-traces-', dir=parent))
        print('Z3 trace evidence: '+str(cls.output), flush=True)
        cls.runtime = z3_traces.Runtime(choco_tools, oracle_tools, cls.output/'runtime')
        cls.demo = z3_traces.demonstration(cls.runtime, cls.output/'demo')
        cls.gen_dir = cls.output/'demo/generate'
        cls.ki_dir = cls.output/'demo/kinduction'
        cls.l2s_dir = cls.output/'demo/l2s'
        cls.gen_compiled = json.loads((cls.gen_dir/'lean-model/inspection.json').read_text())
        cls.gen_bounds = json.loads((cls.gen_dir/'bounds.json').read_text())
        cls.gen_raw = (cls.gen_dir/'raw.xml').read_bytes()

    def test_demo_and_exact_replay(self):
        gen, ki, l2s = self.demo['generate'], self.demo['kinduction'], self.demo['l2s']
        self.assertEqual(gen['status'], 'completed', gen)
        self.assertGreaterEqual(gen['satisfies'], 1)
        self.assertEqual(gen['violates'], 0)
        self.assertEqual(gen['generated'], gen['decoded'])
        self.assertEqual(gen['generated'], gen['checked'])
        for trace in gen['traces']:
            self.assertEqual((trace['status'], trace['alloy'], trace['complete']), ('satisfied', 'sat', True))

        self.assertEqual(ki['status'], 'completed', ki)
        self.assertEqual([a['status'] for a in ki['assertions']], ['PROVED', 'COUNTEREXAMPLE'])
        self.assertIsNone(ki['assertions'][0]['witness'])
        w = ki['assertions'][1]['witness']
        self.assertEqual((w['agrees_with_z3'], w['model'], w['assertion'], w['alloy'], w['complete']),
                         (True, 'satisfied', 'false', 'sat', True))

        self.assertEqual(l2s['status'], 'completed', l2s)
        self.assertEqual(len(l2s['assertions']), 1)
        self.assertEqual(l2s['assertions'][0]['status'], 'COUNTEREXAMPLE')
        self.assertIn('l2s', l2s['assertions'][0]['detail'])
        lw = l2s['assertions'][0]['witness']
        self.assertEqual((lw['agrees_with_z3'], lw['model'], lw['assertion'], lw['alloy'], lw['complete']),
                         (True, 'satisfied', 'false', 'sat', True))

        replayed = z3_traces.replay(self.runtime, self.ki_dir, self.output/'ki-replay')
        self.assertEqual(replayed['status'], 'completed', replayed)
        self.assertEqual([a['status'] for a in replayed['assertions']], ['PROVED', 'COUNTEREXAMPLE'])
        self.assertTrue((self.output/'ki-replay/retained-exact-0/result.json').is_file())

        tampered = self.output/'tampered-gen'
        shutil.copytree(self.gen_dir, tampered)
        (tampered/'raw.xml').write_bytes(self.gen_raw + b'\n')
        with self.assertRaisesRegex(ValueError, 'Replay bundle identity changed'):
            z3_traces.replay(self.runtime, tampered, self.output/'tampered-replay-1')
        (tampered/'raw.xml').write_bytes(self.gen_raw)
        (tampered/'extra.txt').write_text('extra')
        with self.assertRaisesRegex(ValueError, 'Replay bundle identity changed'):
            z3_traces.replay(self.runtime, tampered, self.output/'tampered-replay-2')

    def test_bounded_generation_identities_modifiers_and_enums(self):
        # 1. Reappearance of a single identity across states under scope 1.
        reappear_src = 'A ?\n[initially some A]\n[G (some A <=> X no A)]\n'
        reappear = z3_traces.run_case(
            self.runtime, reappear_src, bounds([1, 1], objects=2, max_steps=4, interval=(0, 1)),
            self.output/'reappear', mode='generate', trace_length=4, limit=1)
        self.assertEqual(reappear['status'], 'completed', reappear)
        self.assertGreaterEqual(reappear['satisfies'], 1)
        self.assertEqual(reappear['violates'], 0)
        cand = json.loads((self.output/'reappear/trace-0/candidate.json').read_text())
        self.assertEqual(len(cand['identities']), 2)  # root + single A identity
        self.assertEqual([len(f['live']) for f in cand['frames'][:4]], [2, 1, 2, 1])

        # 2. Bag vs set references: bag shares one ECU; set requires two distinct ECUs.
        bag_src = 'ECU 1..1\nserver ->> ECU 2..2\n[G (some server)]\n'
        bag = z3_traces.run_case(
            self.runtime, bag_src, bounds([1, 1, 2], objects=4, max_steps=3, interval=(0, 1)),
            self.output/'bag-gen', mode='generate', trace_length=2, limit=1)
        self.assertEqual(bag['status'], 'completed', bag)
        self.assertGreaterEqual(bag['satisfies'], 1)
        self.assertEqual(bag['violates'], 0)
        bag_cand = json.loads((self.output/'bag-gen/trace-0/candidate.json').read_text())
        self.assertEqual(len(bag_cand['frames'][0]['references']), 2)
        self.assertEqual(len({r[2] for r in bag_cand['frames'][0]['references']}), 1)

        set_src = 'ECU 2..2\nserver -> ECU 2..2\n[G (some server)]\n'
        set_res = z3_traces.run_case(
            self.runtime, set_src, bounds([1, 2, 2], objects=5, max_steps=3, interval=(0, 1)),
            self.output/'set-gen', mode='generate', trace_length=2, limit=1)
        self.assertEqual(set_res['status'], 'completed', set_res)
        self.assertGreaterEqual(set_res['satisfies'], 1)
        self.assertEqual(set_res['violates'], 0)
        set_cand = json.loads((self.output/'set-gen/trace-0/candidate.json').read_text())
        self.assertEqual(len({r[2] for r in set_cand['frames'][0]['references']}), 2)

        # 3. Inherited and refined object references populate both ancestor and child reference rows.
        ref_src = 'abstract Target\nSub : Target\nabstract Base -> Target\nChild : Base -> Sub ?\n[F (some Child)]\n'
        ref_res = z3_traces.run_case(
            self.runtime, ref_src, bounds([1, 1, 1, 1, 1], objects=4, max_steps=3, interval=(0, 1)),
            self.output/'refined-ref', mode='generate', trace_length=2, limit=1)
        self.assertEqual(ref_res['status'], 'completed', ref_res)
        self.assertGreaterEqual(ref_res['satisfies'], 1)
        self.assertEqual(ref_res['violates'], 0)
        ref_cand = json.loads((self.output/'refined-ref/trace-0/candidate.json').read_text())
        ref_owners = {row[0] for f in ref_cand['frames'] for row in f['references']}
        self.assertEqual(ref_owners, {3, 4})  # Base (3) and Child (4)

        # 4. Enum family and final enum literals.
        enum_src = 'enum Colour = Red | Blue\nc -> Colour ?\n[initially some c]\n[F (some c && c = Blue)]\n'
        enum_res = z3_traces.run_case(
            self.runtime, enum_src, bounds([1, 2, 1, 1, 1], objects=4, max_steps=3, interval=(0, 1)),
            self.output/'enum-gen', mode='generate', trace_length=3, limit=1)
        self.assertEqual(enum_res['status'], 'completed', enum_res)
        self.assertGreaterEqual(enum_res['satisfies'], 1)
        self.assertEqual(enum_res['violates'], 0)

    def test_bounded_assertion_check_holds_counterexample_and_undefined(self):
        src = (
            'x -> integer := 0\n'
            '[G (x = 0 => X (x = 1))]\n'
            '[G (x = 1 => X (x = 2))]\n'
            '[G (x >= 2 => X (x = 2))]\n'
            'assert [G (x >= 0)]\n'
            'assert [G (x < 2)]\n'
            'assert [F (1 / x = 1)]\n'
        )
        b = bounds([1, 1], objects=2, bitwidth=4, max_steps=4, interval=(0, 3))
        res = z3_traces.run_case(self.runtime, src, b, self.output/'bounded-check',
                                 mode='check', trace_length=4, min_int=0, max_int=3)
        self.assertEqual(res['status'], 'completed', res)
        self.assertEqual([a['status'] for a in res['assertions']],
                         ['HOLDS', 'COUNTEREXAMPLE', 'UNDEFINED'])
        self.assertIsNone(res['assertions'][0]['witness'])
        for idx, expected_assert, expected_alloy in (
            (1, 'false', 'sat'),
            (2, 'undefined', 'outside_alloy_bounds'),
        ):
            w = res['assertions'][idx]['witness']
            self.assertEqual((w['agrees_with_z3'], w['model'], w['assertion'], w['alloy'], w['complete']),
                             (True, 'satisfied', expected_assert, expected_alloy, True), res['assertions'][idx])
        self.assertEqual(res['assertions'][2]['witness']['alloy_detail'], 'behavioral.possible-zero-divisor')

    def test_kinduction_unconfirmed_outside_alloy_bounds_vacuous_and_l2s_proved(self):
        # 1. Strictly increasing non-lasso integer counter (>32-bit + non-lasso): PROVED + UNCONFIRMED_COUNTEREXAMPLE.
        non_lasso = (
            'x -> integer\n'
            '[initially x = 4294967296]\n'
            '[G (let old = x.dref in X (x = old + 1))]\n'
            'assert [G (x >= 4294967296)]\n'
            'assert [x < 4294967299]\n'
        )
        r1 = z3_traces.run_case(self.runtime, non_lasso, bounds([1, 1], objects=2, bitwidth=4, max_steps=6, interval=(0, 3)),
                                self.output/'ki-non-lasso', mode='kinduction', trace_length=4, max_k=6, max_suffix=4)
        self.assertEqual(r1['status'], 'completed', r1)
        self.assertEqual([a['status'] for a in r1['assertions']], ['PROVED', 'UNCONFIRMED_COUNTEREXAMPLE'])
        self.assertIsNone(r1['assertions'][0]['witness'])
        self.assertIsNone(r1['assertions'][1]['witness'])

        # 2. Certified unbounded-int counterexample exceeding Alloy 4-bit bounds: Observation still verifies!
        big_src = (
            'x -> integer\n'
            '[initially x = 0]\n'
            '[G (let old = x.dref in X (x = old + 100 || x = old))]\n'
            'assert [G (x < 200)]\n'
        )
        big_bounds = bounds([1, 1], objects=2, bitwidth=4, max_steps=6, interval=(0, 7))
        r2 = z3_traces.run_case(self.runtime, big_src, big_bounds, self.output/'ki-outside-alloy',
                                mode='kinduction', trace_length=4, max_k=6, max_suffix=6)
        self.assertEqual(r2['status'], 'completed', r2)
        self.assertEqual(r2['assertions'][0]['status'], 'COUNTEREXAMPLE')
        w2 = r2['assertions'][0]['witness']
        self.assertEqual((w2['agrees_with_z3'], w2['model'], w2['assertion'], w2['alloy'], w2['complete']),
                         (True, 'satisfied', 'false', 'outside_alloy_bounds', True), w2)
        int_bounds = json.loads((self.output/'ki-outside-alloy/assertion-0/witness/int-bounds.json').read_text())
        self.assertGreaterEqual(int_bounds['max'], 200)

        # 3. Finite-state generalized Buchi l2s liveness PROVED.
        live_src = 'A ?\n[initially no A]\n[G (no A => X some A)]\nassert [F some A]\n'
        r3 = z3_traces.run_case(self.runtime, live_src, bounds([1, 1], objects=2, bitwidth=4, max_steps=5, interval=(0, 1)),
                                self.output/'ki-l2s-proved', mode='kinduction', trace_length=4, max_k=5, max_suffix=5)
        self.assertEqual(r3['status'], 'completed', r3)
        self.assertEqual(r3['assertions'][0]['status'], 'PROVED')
        self.assertIn('l2s', r3['assertions'][0]['detail'])
        self.assertIsNone(r3['assertions'][0]['witness'])

        # 4. T1 everAlive scope exhaustion: VACUOUS at scope 1, certified COUNTEREXAMPLE at scope 2.
        replace_src = (
            'A ?\n'
            '[initially some A]\n'
            '[initially (all old : A | X (some A && no (A ** old)))]\n'
            'assert [1 = 0]\n'
        )
        r4_vac = z3_traces.run_case(self.runtime, replace_src, bounds([1, 1], objects=2, bitwidth=4, max_steps=4, interval=(0, 1)),
                                    self.output/'ki-vacuous', mode='kinduction', trace_length=3, max_k=4, max_suffix=4)
        self.assertEqual(r4_vac['status'], 'completed', r4_vac)
        self.assertEqual(r4_vac['assertions'][0]['status'], 'VACUOUS')
        self.assertIn('NoInitPath', r4_vac['assertions'][0]['detail'])
        self.assertIsNone(r4_vac['assertions'][0]['witness'])

        r4_cex = z3_traces.run_case(self.runtime, replace_src, bounds([1, 2], objects=3, bitwidth=4, max_steps=4, interval=(0, 1)),
                                    self.output/'ki-replace-cex', mode='kinduction', trace_length=3, max_k=4, max_suffix=4)
        self.assertEqual(r4_cex['status'], 'completed', r4_cex)
        self.assertEqual(r4_cex['assertions'][0]['status'], 'COUNTEREXAMPLE')
        w4 = r4_cex['assertions'][0]['witness']
        self.assertEqual((w4['agrees_with_z3'], w4['alloy'], w4['complete']), (True, 'sat', True), w4)

    def test_negative_mutations_and_damaged_z3_export(self):
        # Negative controls on a generated trace from demo/generate (finalref server -> ECU ?).
        gen_src = (self.gen_dir/'input.cfr').read_text()
        cand = json.loads((self.gen_dir/'trace-0/candidate.json').read_text())
        ecu_ids = [r['id'] for r in cand['identities'] if r['type'] == 1]
        server_id = next(r['id'] for r in cand['identities'] if r['type'] == 2)
        self.assertEqual(len(ecu_ids), 2)

        # Mutation 1: swap server's target across two live states -> violates finalref.
        swap = copy.deepcopy(cand)
        other_ecu = next(e for e in ecu_ids if [2, server_id, e] not in swap['frames'][0]['references'])
        swap['frames'][1] = dict(live=[0, *ecu_ids, server_id],
                                 references=[[2, server_id, other_ecu]],
                                 values=copy.deepcopy(swap['frames'][0]['values']))
        # Mutation 2: force every frame to keep server live -> violates [F (no server)].
        no_die = copy.deepcopy(cand)
        no_die['frames'] = [copy.deepcopy(cand['frames'][0]) for _ in cand['frames']]

        mut_res = z3_traces.run_case(
            self.runtime, gen_src, self.gen_bounds, self.output/'gen-mutations',
            mode='generate', trace_length=3, limit=1,
            supplied=dict(swap_finalref=swap, missing_event=no_die))
        self.assertEqual(mut_res['status'], 'completed', mut_res)
        for label in ('swap_finalref', 'missing_event'):
            s = mut_res['supplied'][label]
            self.assertEqual((s['status'], s['alloy'], s['complete']), ('violated', 'bounded_unsat', True), s)

        # Mutation 3: supply a valid model trace against an assertion that holds (assertion 0: G (x >= 0))
        # -> rejected as a counterexample by both Observation (model=satisfied, assertion=holds) and Alloy.
        ki_src = (self.ki_dir/'input.cfr').read_text()
        ki_bounds = json.loads((self.ki_dir/'bounds.json').read_text())
        ki_cand = json.loads((self.ki_dir/'assertion-1/witness/candidate.json').read_text())
        ki_mut = z3_traces.run_case(
            self.runtime, ki_src, ki_bounds, self.output/'ki-mutation',
            mode='kinduction', assertion=0, trace_length=4, max_k=6, max_suffix=6,
            supplied=dict(holding_trace=ki_cand))
        self.assertEqual(ki_mut['status'], 'completed', ki_mut)
        hm = ki_mut['supplied']['holding_trace']
        self.assertEqual((hm['status'], hm['model'], hm['assertion'], hm['alloy'], hm['complete']),
                         ('violated', 'satisfied', 'holds', 'bounded_unsat', True), hm)

        # Damaged Z3 export (a generated trace missing server's reference target) is retained and flagged.
        tree = ET.fromstring(self.gen_raw)
        first_trace = tree.find('trace')
        for obj in first_trace.findall('.//object'):
            ref = obj.find('ref')
            if ref is not None:
                obj.remove(ref)
        # Keep only the first trace and update search count to 1.
        for extra in tree.findall('trace')[1:]:
            tree.remove(extra)
        tree.find('search').set('generated', '1')
        damaged_xml = ET.tostring(tree)
        def fake_solve(runtime, output, mode, timeout):
            (output/'raw.xml').write_bytes(damaged_xml)
        with patch.object(z3_traces, 'solve', fake_solve):
            dmg = z3_traces.run_case(self.runtime, gen_src, self.gen_bounds, self.output/'damaged-z3',
                                     mode='generate', trace_length=3, limit=1)
        self.assertEqual(dmg['status'], 'completed', dmg)
        self.assertEqual((dmg['generated'], dmg['decoded'], dmg['checked'], dmg['violates']), (1, 1, 1, 1))
        self.assertEqual((dmg['traces'][0]['status'], dmg['traces'][0]['alloy'], dmg['traces'][0]['complete']),
                         ('violated', 'bounded_unsat', True))

    def test_strict_envelope_decoder_and_operational_failures(self):
        def bad(change):
            tree = ET.fromstring(self.gen_raw)
            change(tree)
            return ET.tostring(tree)

        envelope_mutations = [
            lambda t: t.set('schema', 'wrong/1'),
            lambda t: t.set('mode', 'check'),
            lambda t: t.find('declarations')[0].set('ident', 'unknown'),
            lambda t: t.find('declarations').remove(t.find('declarations')[0]),
            lambda t: t.find('declarations')[0].set('cardHigh', '9'),
            lambda t: t.find('declarations')[0].set('scope', '9'),
            lambda t: t.find('declarations')[1].set('modifiers', ''),
            lambda t: t.find('search').set('generated', '99'),
            lambda t: t.find('search').set('termination', 'unknown'),
            lambda t: t.find('trace').set('index', '5'),
        ]
        for idx, change in enumerate(envelope_mutations):
            with self.subTest(envelope_mutation=idx):
                with self.assertRaises(ValueError):
                    z3_traces.envelope(bad(change), self.gen_compiled, self.gen_bounds, 'generate')
        with self.assertRaises(ET.ParseError):
            z3_traces.envelope(self.gen_raw[:-20], self.gen_compiled, self.gen_bounds, 'generate')
        with self.assertRaises(ValueError):
            z3_traces.envelope(b'<!DOCTYPE x>' + self.gen_raw, self.gen_compiled, self.gen_bounds, 'generate')

        def mutate_trace(change):
            traces, _, _, uid_to_lean = z3_traces.envelope(bad(change), self.gen_compiled, self.gen_bounds, 'generate')
            z3_traces.decode(traces[0], self.gen_compiled, self.gen_bounds, uid_to_lean)

        decoder_mutations = [
            lambda t: t.find('trace').set('loop', t.find('trace').attrib['length']),
            lambda t: t.find('trace')[0].append(copy.deepcopy(t.find('trace')[0][0])),
            lambda t: t.find('trace')[0][0].set('uid', 'unknown_uid'),
            lambda t: t.find('trace')[0][0].set('parentId', 'missing_parent'),
            lambda t: t.find('trace')[0][-1][0].set('target', 'missing_target'),
            lambda t: t.find('trace')[0][0].set('id', 'root'),
        ]
        for idx, change in enumerate(decoder_mutations):
            with self.subTest(decoder_mutation=idx):
                with self.assertRaises(ValueError):
                    mutate_trace(change)

        # Object changing direct type across states must be rejected by decoder.
        tree = ET.fromstring(self.gen_raw)
        t0 = tree.find('trace')
        ecu_uid = t0[0][0].attrib['uid']
        srv_uid = t0[0][-1].attrib['uid']
        t0[1][0].set('uid', srv_uid)
        t0[1][0].set('id', t0[0][0].attrib['id'])
        traces, _, _, uid_to_lean = z3_traces.envelope(ET.tostring(tree), self.gen_compiled, self.gen_bounds, 'generate')
        with self.assertRaisesRegex(ValueError, 'changed direct type or parent'):
            z3_traces.decode(traces[0], self.gen_compiled, self.gen_bounds, uid_to_lean)

        # Operational failures: error (exit 1), unsupported (exit 3), timeout.
        gen_src = (self.gen_dir/'input.cfr').read_text()
        for name, exc, expected_status in [
            ('proc-error', subprocess.CalledProcessError(1, ['java']), 'error'),
            ('proc-unsupported', subprocess.CalledProcessError(3, ['java']), 'unsupported'),
            ('proc-timeout', subprocess.TimeoutExpired(['java'], 1), 'timeout'),
        ]:
            with self.subTest(operational=name):
                with patch.object(z3_traces, 'solve', side_effect=exc):
                    res = z3_traces.run_case(self.runtime, gen_src, self.gen_bounds, self.output/name,
                                             mode='generate', trace_length=3, limit=1)
                self.assertEqual(res['status'], expected_status, res)
                self.assertTrue((self.output/name/'manifest.json').is_file())


class ObservationCommandTests(unittest.TestCase):
    def fixture(self, command):
        truth = dict(owner=0, body=['truth'])
        falsity = dict(owner=0, body=['not', ['truth']])
        undefined = dict(owner=0, body=['atom', ['primitive', ['integerEqual',
            ['binary', 'divide', ['literal', 1], ['literal', 0]], ['literal', 0]]]])
        compiled = dict(
            root=0,
            declarations=[
                dict(id=0, primitive=False, abstract=False, parent=None, super=None,
                     localBounds=dict(lower=1, upper=1), groupBounds=dict(lower=0, upper=None),
                     reference=dict(kind='basic', target=None), referenceOwner=None, modifiers=[]),
                dict(id=1, primitive=True, abstract=False, parent=None, super=None,
                     localBounds=dict(lower=0, upper=None), groupBounds=dict(lower=0, upper=None),
                     reference=dict(kind='basic', target=None), referenceOwner=None, modifiers=[]),
            ],
            resolved=dict(constraints=[], assertions=[truth, falsity, undefined], scenario=[]),
            command=command,
        )
        candidate = dict(
            root=0, length=1, loop=0,
            identities=[dict(id=0, parent=None, type=0)],
            frames=[dict(live=[0], references=[], values=[[0, 0]])],
        )
        return compiled, candidate

    def test_inspect_observation_check_all_and_unknown_command(self):
        # Empty batch and all-holding batch report violated / holds.
        for indices in ([], [0]):
            compiled, candidate = self.fixture(dict(kind='checkAll', assertions=indices))
            self.assertEqual(
                z3_traces.inspect_observation(compiled, candidate),
                dict(status='violated', structural=True, model='satisfied', assertion='holds'))
            self.assertEqual(
                z3_traces.Observation(compiled, candidate).check(),
                dict(status='violated', structural=True))
        # First falsified assertion in batch reports satisfied / false.
        compiled, candidate = self.fixture(dict(kind='checkAll', assertions=[0, 1]))
        self.assertEqual(
            z3_traces.inspect_observation(compiled, candidate),
            dict(status='satisfied', structural=True, model='satisfied', assertion='false'))
        self.assertEqual(
            z3_traces.Observation(compiled, candidate).check(),
            dict(status='satisfied', structural=True))
        # Undefined assertion in batch reports satisfied / undefined.
        compiled, candidate = self.fixture(dict(kind='checkAll', assertions=[0, 2]))
        res = z3_traces.inspect_observation(compiled, candidate)
        self.assertEqual((res['status'], res['structural'], res['model'], res['assertion']),
                         ('satisfied', True, 'satisfied', 'undefined'))
        self.assertEqual(
            z3_traces.Observation(compiled, candidate).check(),
            dict(status='satisfied', structural=True))
        # Explicit 'run' works and unknown command kind raises ValueError in both observers.
        compiled, candidate = self.fixture(dict(kind='run'))
        self.assertEqual(
            z3_traces.inspect_observation(compiled, candidate),
            dict(status='satisfied', structural=True, model='satisfied', assertion=None))
        self.assertEqual(
            z3_traces.Observation(compiled, candidate).check(),
            dict(status='satisfied', structural=True))
        compiled, candidate = self.fixture(dict(kind='bogus'))
        with self.assertRaisesRegex(ValueError, 'unknown command kind'):
            z3_traces.inspect_observation(compiled, candidate)
        with self.assertRaisesRegex(ValueError, 'unknown command kind'):
            z3_traces.Observation(compiled, candidate).check()


if __name__ == '__main__':
    unittest.main()
