"""Full-source exact observations, replay, decoder and sensitivity gates."""
from concurrent.futures import ThreadPoolExecutor
import copy
import json
import os
from pathlib import Path
import re
import sys
import subprocess
import tempfile
import unittest

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts/comparison'))
import behavioral_source as bs
from behavioral_observation import Undefined
from behavioral_source_cases import absence_cases, case, features, patterns
from behavioral_initializer_cases import clock_cases, initializers
from behavioral_past_cases import past_cases
from behavioral_abstract_multiplicity_cases import aggregate_cases
import behavioral_haskell as bh


def case_workers():
    """Bound independent source cases with the existing regression worker setting."""
    cpus = len(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else (os.cpu_count() or 1)
    requested = int(os.environ.get('CLAFER_TEST_JOBS', '2'))
    if requested < 1 or requested > 4:
        raise ValueError('CLAFER_TEST_JOBS must be between 1 and 4')
    return max(1, min(requested, cpus))


# [utest->req~compiler-behavioral-qualification~1]
# [utest->req~compiler-behavioral-integration~1]
class BehavioralSourceComparisonTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.workers=case_workers()
        parent=bs.oracle.external(os.environ.get('CLAFER_ORACLE_EVIDENCE',tempfile.gettempdir()))
        parent.mkdir(parents=True,exist_ok=True)
        cls.output=Path(tempfile.mkdtemp(prefix='behavioral-source-',dir=parent))
        tools=os.environ.get('CLAFER_ORACLE_TOOLS')
        if not tools: raise AssertionError('CLAFER_ORACLE_TOOLS required')
        cls.runtime=bs.Runtime(tools,cls.output/'runtime')
        print(f'Full source evidence: {cls.output}',flush=True)

    # [utest->req~compiler-abstract-multiplicity~1]
    def test_aggregate_abstract_multiplicity(self):
        def compare(row):
            name, expected, candidate = row
            # The eight-head emitted formula exceeds the default parser heap.
            # Retain the larger heap in replay settings; scopes/deadline stay fixed.
            return name, expected, self.runtime.compare(candidate, self.output / ('aggregate-' + name),
                heap_mb=1536 if name == 'sibling-total-8' else 512)
        with ThreadPoolExecutor(max_workers=self.workers) as pool:
            results = list(pool.map(compare, aggregate_cases()))
        for name, expected, result in results:
            with self.subTest(name=name):
                self.assertEqual(result, dict(status='complete', source=expected,
                    target='sat' if expected == 'satisfied' else 'bounded_unsat', directions=[]))
        bs.oracle.write(self.output / 'aggregate-results.json', results)
        name, expected, candidate = next(row for row in aggregate_cases() if row[0] == 'sibling-total-8')
        result = self.runtime.compare(candidate, self.output / 'aggregate-mutation', mutation='drop-core-constraints')
        self.assertEqual(result['source'], 'violated')
        self.assertEqual(result['directions'], ['target-only'])
        replay = bs.replay(self.runtime, self.output / 'aggregate-mutation', self.output / 'aggregate-mutation-replay')
        self.assertEqual(replay, result)

    # [utest->req~compiler-past-operators~1]
    def test_past_exact_source_and_target(self):
        for name, expected, candidate in past_cases():
            with self.subTest(name=name):
                result = self.runtime.compare(candidate, self.output / ('past-' + name))
                self.assertEqual(result, dict(status='complete', source=expected,
                    target='sat' if expected == 'satisfied' else 'bounded_unsat', directions=[]))
        name, expected, candidate = next(past_cases())
        result = self.runtime.compare(candidate, self.output / 'past-mutation', mutation='drop-constraints')
        self.assertEqual(expected, 'violated')
        self.assertEqual(result['directions'], ['target-only'])

    # [utest->req~compiler-behavioral-elaboration~1]
    # [utest->req~compiler-full-behavioral-correctness~1]
    def test_hard_initializers(self):
        def compare(row):
            name, expected, c = row
            return name, expected, self.runtime.compare(c, self.output / ('initializer-' + name))
        with ThreadPoolExecutor(max_workers=self.workers) as pool:
            results = list(pool.map(compare, initializers()))
        for name, expected, result in results:
            with self.subTest(name=name):
                self.assertEqual(result, dict(status='complete', source=expected,
                    target='sat' if expected == 'satisfied' else 'bounded_unsat', directions=[]))
        bs.oracle.write(self.output / 'initializer-results.json', results)

    # [utest->req~compiler-initializer-clocks~1]
    def test_explicit_initializer_clocks(self):
        def compare(row):
            name, expected, candidate = row
            result = self.runtime.compare(candidate, self.output / ('clock-' + name))
            return name, expected, result

        cases = list(clock_cases())
        with ThreadPoolExecutor(max_workers=self.workers) as pool:
            for name, expected, result in pool.map(compare, cases):
                with self.subTest(name=name):
                    self.assertEqual(result, dict(status='complete', source=expected,
                        target='sat' if expected == 'satisfied' else 'bounded_unsat', directions=[]))

        candidate = next(c for name, _, c in cases if name == 'inherited-each')
        altered = self.runtime.compare(candidate, self.output / 'inferred-clock-mutation',
                                      mutation='infer-instance-clock')
        self.assertEqual(altered, dict(status='complete', source='violated',
                                      target='sat', directions=['target-only']))

    # [utest->req~compiler-behavioral-qualification~1]
    def test_initializer_absence_reference_matrix(self):
        tools = bh.pr113.load_tools(os.environ['CLAFER_058_TOOLS'])
        # Expected reference results are deliberately separate from source truth.
        # A changed reference result requires triage, never automatic adoption.
        target_only = {
            'initializer-undefined-guard-=-True', 'initializer-undefined-guard-:=-True',
            'initializer-finalref-later-undefined-=',
            'initializer-let-capture-absence-True',
            'absence-captured-empty-extraction-ghost-0', 'absence-captured-empty-extraction-ghost-1',
        }
        source_only = {'initializer-finalref-rhs-:=-True',
                       'initializer-let-capture-absence-False'}
        fixtures = [('initializer-' + n, e, c) for n, e, c in initializers()]
        fixtures += [('absence-' + n, e, c) for n, e, c in absence_cases()]
        self.assertEqual(len(fixtures), len({n for n, _, _ in fixtures}))

        def compare(row):
            name, expected, c = row
            directory = self.output / ('reference-' + name)
            if name == 'initializer-inherited-original-clock-omitted':
                # The parented abstract's effective multiplicity differs. Keep
                # both analyzed declarations; no relaxed pairing or SAT verdict.
                with self.assertRaisesRegex(ValueError, '^effective cardinality pairing$'):
                    bh.compare(self.runtime, tools, c, directory)
                p = bs.temporal.read(directory / 'compilation.json')
                source = bs.Observation(p, c['candidate']).check()['status']
                answer = dict(status='unpaired', source=source, reason='effective cardinality pairing')
                bs.oracle.write(directory / 'result.json', answer)
                bs.oracle.write(directory / 'runtime.json', dict(compiler=self.runtime.identity,
                                                                haskell=tools['tools']))
                bh.pr113.index(directory)
                return name, expected, answer
            return name, expected, bh.compare(self.runtime, tools, c, directory)

        with ThreadPoolExecutor(max_workers=self.workers) as pool:
            results = list(pool.map(compare, fixtures))
        bs.oracle.write(self.output / 'initializer-absence-reference-results.json', results)
        for name, expected, answer in results:
            with self.subTest(name=name):
                self.assertEqual(answer['source'], expected, answer)
                if answer.get('status') == 'unpaired':
                    self.assertEqual(name, 'initializer-inherited-original-clock-omitted')
                    continue
                direction = (['target-only'] if name in target_only else
                             ['source-only'] if name in source_only else [])
                self.assertEqual(answer['directions'], direction, answer)
                sat = name in target_only or (expected == 'satisfied' and name not in source_only)
                self.assertEqual(answer['target'], 'sat' if sat else 'bounded_unsat', answer)
        for name in ('initializer-box-original-anchor-0', 'initializer-box-original-anchor-1'):
            answer = next(a for n, _, a in results if n == name)
            self.assertEqual(bh.replay(self.runtime, tools, self.output / ('reference-' + name),
                                      self.output / ('reference-replay-' + name)), answer)

    # [utest->req~compiler-trace-representation~1]
    # [utest->req~compiler-behavioral-qualification~1]
    def test_hidden_scalar_reference_rows(self):
        tools = bh.pr113.load_tools(os.environ['CLAFER_058_TOOLS'])
        fixtures = {n: c for n, _, c in absence_cases()}
        c = fixtures['disappearance-ghost-3']
        control = self.output / 'hidden-reference-empty'
        self.assertEqual(bh.compare(self.runtime, tools, c, control)['target'], 'sat')
        hidden = self.output / 'hidden-reference-scalar'
        answer = bh.compare(self.runtime, tools, c, hidden, hidden_scalar_rows=[[], [[1, 1, 3]]])
        self.assertEqual((answer['source'], answer['reference_domain'], answer['target'], answer['directions']),
                         ('satisfied', 'violated', 'bounded_unsat', []))
        self.assertEqual(bh.replay(self.runtime, tools, hidden, self.output / 'hidden-reference-replay'), answer)
        plain = bs.temporal.read(control / 'expected-trace.json')
        raw = bs.temporal.read(hidden / 'expected-trace.json')
        scalar = [f for f in raw['fields'] if f.endswith('_ref')]
        relation = __import__('relation')
        self.assertIsNone(relation.isomorphism(bh.graph(plain, scalar), bh.graph(raw, scalar)))
        # The visible live projection is identical; deleting the raw rows would
        # hide the counterexample. Ordinary global renaming remains harmless.
        visible = copy.deepcopy(raw)
        for field in scalar:
            visible['frames'][1]['fields'][field] = []
        self.assertEqual(visible, plain)
        renamed = json.loads(json.dumps(raw).replace('object_', 'renamed_'))
        self.assertIsNotNone(relation.isomorphism(bh.graph(raw, scalar), bh.graph(renamed, scalar)))
        changed = copy.deepcopy(raw)
        changed['frames'][1]['fields'][scalar[0]][0][1] = '4'
        self.assertIsNone(relation.isomorphism(bh.graph(raw, scalar), bh.graph(changed, scalar)))
        # Reference equality and contradictory values are probed with the same
        # absent head, without projecting the distinguishing tuple away.
        for name, values in (('value-ghost-3', [3]), ('contradictory-values-ghost-3', [3, 4]),
                             ('coerced-empty-zero-ghost-3', [3])):
            result = bh.compare(self.runtime, tools, fixtures[name], self.output / ('hidden-' + name),
                                hidden_scalar_rows=[[], [[1, 1, z] for z in values]])
            bs.oracle.write(self.output / ('hidden-' + name + '.json'), result)
            self.assertEqual(result['target'], 'bounded_unsat', result)

    # [utest->req~compiler-behavioral-qualification~1]
    def test_static_initializer_reference_backends(self):
        import choco_build
        tools = bh.pr113.load_tools(os.environ['CLAFER_058_TOOLS'])
        choco = choco_build.load(os.environ['CLAFER_CHOCO_TOOLS'])
        choco_home = Path(os.environ['CLAFER_CHOCO_TOOLS']).parent
        results = []
        for op in ('=', ':='):
            for value in (0, 1):
                source = f'x -> int {op} 0\n[x = {value}]\nassert [x = 1]\n'
                c = case(source, 2, [(1, 1, 0)], [[1]], values=[{1: value}])
                directory = self.output / f'static-reference-{op}-{value}'
                expected = 'sat' if value == 0 else 'bounded_unsat'
                compiled = self.runtime.compare(c, directory)
                self.assertEqual(compiled, dict(status='complete', source='satisfied' if value == 0 else 'violated',
                                               target=expected, directions=[]))
                g = bh.pr113.capture(tools, {'input.cfr': source.encode()}, 'input.cfr',
                                     directory / 'capture', backend='als')
                self.assertEqual(g['status'], 'captured', g)
                reference = bh.pr113.query(tools, g, bh.protocol.request(g, 0, steps=1),
                                           directory / 'reference-alloy')
                self.assertEqual((reference['status'], reference['outcome']), ('ok', expected))
                # The false assertion does not become a model constraint; a
                # contradictory initializer still forbids a model. No optimizer.
                explicit = directory / 'explicit.cfr'
                explicit.write_text(g['explicit'])
                (directory / 'explicit.cfr-scope').write_text(g['explicit_scopes'])
                command = [Path(choco['java_home']) / 'bin/java', '-Xmx512m', '-XX:ActiveProcessorCount=1',
                           '-jar', choco_home / 'chocosolver.jar', '--file', explicit, '--scope', '2',
                           '--minint', '0', '--maxint', '1', '-n', '1']
                bs.tc.run(command, directory, 'choco', timeout=30)
                observed = (directory / 'choco-stdout.log').read_text()
                counts = re.findall(r'^Generated ([0-9]+) instance\(s\) within the scope$', observed, re.M)
                self.assertEqual(counts, ['1' if value == 0 else '0'], observed)
                bs.oracle.write(directory / 'choco-tools.json', choco)
                results.append(dict(operator=op, value=value, source=compiled['source'],
                                    compiler=compiled['target'], haskell=reference['outcome'],
                                    choco=expected))
                # Include the added captures and raw Choco output in replay integrity.
                bh.pr113.index(directory)
        bs.oracle.write(self.output / 'static-initializer-reference-results.json', results)

    # [utest->req~compiler-behavioral-elaboration~1]
    # [utest->req~compiler-behavioral-qualification~1]
    def test_abstract_initializer_scalar_admission(self):
        tools = bh.pr113.load_tools(os.environ['CLAFER_058_TOOLS'])
        for temporal in (False, True):
            for rhs, admitted in (('0 ++ 0', True), ('0 ++ 1', False)):
                source = 'abstract A -> int := ' + rhs + '\n'
                if temporal:
                    source += '[always one root]\n'
                c = case(source, 2, [], [[]])
                directory = self.output / f'scalar-admission-{temporal}-{admitted}'
                directory.mkdir()
                if admitted:
                    product = self.runtime.compile(directory, c)
                    self.assertEqual(bs.Observation(product, c['candidate']).check()['status'], 'satisfied')
                else:
                    with self.assertRaises(subprocess.CalledProcessError) as failure:
                        self.runtime.compile(directory, c)
                    self.assertEqual(failure.exception.returncode, 3)
                    self.assertEqual(bs.temporal.read(directory / 'compile-stderr.log')['code'],
                                     'behavioral.initializer-scalar')
                # Haskell accepts the unused multi-target abstract. This is an
                # admission difference, not source UNSAT or compiler agreement.
                g = bh.pr113.capture(tools, {'input.cfr': source.encode()}, 'input.cfr', directory / 'capture')
                self.assertEqual(g['status'], 'captured', g)
                reference = bh.pr113.query(tools, g, bh.protocol.request(g, 0, steps=1), directory / 'haskell')
                self.assertEqual((reference['status'], reference['outcome']), ('ok', 'sat'))
                bs.oracle.write(directory / 'case.json', c)
                bs.oracle.write(directory / 'result.json', dict(source_admission='admitted' if admitted else 'unsupported',
                    diagnostic=None if admitted else 'behavioral.initializer-scalar', reference='sat'))
                bs.oracle.write(directory / 'runtime.json', dict(compiler=self.runtime.identity, haskell=tools['tools']))
                bh.pr113.index(directory)

    # [utest->req~compiler-behavioral-partial-lowering~1]
    # [utest->req~compiler-full-behavioral-correctness~1]
    # [utest->req~compiler-trace-representation~1]
    def test_absent_reference_observations(self):
        fixtures=list(absence_cases())
        self.assertEqual(len({name for name,_,_ in fixtures}),len(fixtures))
        def compare(row):
            name,expected,c=row
            result=self.runtime.compare(c,self.output/('absence-'+name))
            return name,expected,result
        with ThreadPoolExecutor(max_workers=self.workers) as pool:
            results=list(pool.map(compare,fixtures))
        for name,expected,result in results:
            with self.subTest(name=name):
                self.assertEqual(result,dict(status='complete',source=expected,
                    target='sat' if expected=='satisfied' else 'bounded_unsat',directions=[]))
        bs.oracle.write(self.output/'absence-results.json',results)
        # Exact comparison includes every stored scalar, even when unobservable.
        # Replaying a passing cancellation witness retains both frames and loop.
        name='absence-parent-cancel-True-inherited-True'
        answer=next(r for n,_,r in results if 'absence-'+n==name)
        self.assertEqual(bs.replay(self.runtime,self.output/name,self.output/'absence-replay'),answer)

    # [utest->req~compiler-behavioral-partial-lowering~1]
    def test_absent_divisor_admission(self):
        # Cancellation and a supplied disappearing trace do not relax the
        # existing conservative range admission of a possibly zero divisor.
        for negative in (False,True):
            body='!(1 / this = 1)' if negative else '1 / this = 1'
            c=case('P ?\n  c -> int ?\n    [X ('+body+')]\n',3,
                [(1,1,0),(2,2,1)],[[1,2],[]],values=[{2:1},{}],interval=(0,4))
            output=self.output/('absence-divisor-'+str(negative));output.mkdir()
            with self.assertRaises(subprocess.CalledProcessError):
                self.runtime.compile(output,c)
            self.assertIn('behavioral.possible-zero-divisor',
                (output/'compile-stderr.log').read_text())

    # [utest->req~compiler-behavioral-encoding~1]
    # [utest->req~compiler-full-behavioral-correctness~1]
    def test_generated_absence_obligations(self):
        # These are unconstrained solver witnesses, not fixed candidate queries.
        # Root persistence and initial presence make the negative model genuinely
        # contradictory throughout the selected bounds, rather than just ruling
        # out one supplied disappearing trace.
        for value_obligation in (False,True):
            source='c -> int ?\n  [X (no this)]\n'
            if value_obligation: source+='  [X (this = 3)]\n'
            source+='[initially some c]\n'
            c=case(source,2,[(1,1,0)],[[1],[]],interval=(0,4))
            output=self.output/('absence-generated-'+str(value_obligation));output.mkdir()
            p=self.runtime.compile(output,c)
            (output/'model.als').write_text(p['alloy'])
            request=dict(command_index=0,overall=1,bitwidth=p['bitwidth'],
                min_steps=p['minSteps'],max_steps=p['maxSteps'],identities=p['scopes'])
            answer=bs.temporal.solve(self.runtime.runtime,self.runtime.api,output,request,
                timeout=120,integer_fields=[bs.SCALAR])
            bs.oracle.write(output/'result.json',answer)
            self.assertEqual(answer['status'],'ok',answer)
            self.assertEqual(answer['outcome'],'bounded_unsat' if value_obligation else 'sat',answer)
            if not value_obligation:
                decoded=self.runtime.decode(output,answer['trace'],'generated-witness')
                self.assertEqual(bs.Observation(p,decoded).check()['status'],'satisfied')
                head=next(i['id'] for i in decoded['identities'] if i['type']==1)
                self.assertIn(head,decoded['frames'][0]['live'])
                self.assertNotIn(head,decoded['frames'][1]['live'])
                self.assertTrue(all(not f['references'] for f in decoded['frames']))
                self.assertTrue(all(len(f['values'])==len(decoded['identities']) for f in decoded['frames']))

    def test_full_feature_observations(self):
        fixtures=list(features())+list(patterns())
        self.assertEqual(len({name for name,_,_,_ in fixtures}),len(fixtures))
        def compare(row):
            name,rows,expected,c=row
            result=self.runtime.compare(c,self.output/name)
            return name,rows,expected,result
        with ThreadPoolExecutor(max_workers=self.workers) as pool:
            results=list(pool.map(compare,fixtures))
        for name,rows,expected,result in results:
            with self.subTest(name=name):
                self.assertEqual(result['status'],'complete',result)
                self.assertEqual(result['directions'],[],result)
                self.assertEqual(result['source'],expected,result)
        bs.oracle.write(self.output/'coverage.json',[dict(name=name,rows=rows,expected=expected,result=result)
                                                    for name,rows,expected,result in results])

    def test_revision_qualified_haskell_observations(self):
        path=os.environ.get('CLAFER_058_TOOLS')
        self.assertTrue(path,'CLAFER_058_TOOLS required')
        tools=bh.pr113.load_tools(path)
        selected=[]
        for name,rows,expected,c in features():
            if name.startswith(('inherited-bag','inherited-set','group-','modifier-False-',
                                'equation-','property-check','controller-','identity-budget-')) or (
                    name.startswith('root-') and c['query']['kind'] != 'scenario'):
                selected.append((name,c))
            if name.startswith('modifier-True-'):
                # Reference inherited from an abstract; both modifiers authored
                # on the concrete occurrence, matching accepted PR113 witnesses.
                c=copy.deepcopy(c)
                first=c['source'].splitlines()[0]
                mods=first[len('abstract '):].split(' R ')[0]
                c['source']='abstract R ->> int\n'+mods+' r : R *\n'
                selected.append((name,c))
        def compare(row):
            name,c=row
            return name,bh.compare(self.runtime,tools,c,self.output/('haskell-'+name))
        with ThreadPoolExecutor(max_workers=self.workers) as pool:
            results=list(pool.map(compare,selected))
        for name,answer in results:
            with self.subTest(name=name):
                # Accepted Structural.Keys requires inherited set uniqueness.
                # The release enforces the same concrete-fiber key.
                self.assertEqual(answer['directions'],[],answer)
                if name=='inherited-set':
                    self.assertEqual((answer['source'],answer['target']),('violated','bounded_unsat'))
                if name=='equation-True':
                    self.assertEqual(bh.replay(self.runtime,tools,self.output/('haskell-'+name),
                        self.output/'haskell-replay'),answer)

    # [utest->req~compiler-behavioral-frontend~1]
    # [utest->req~compiler-temporal-oracles~1]
    def test_058_let_capture_and_reference_exclusions(self):
        tools=bh.pr113.load_tools(os.environ['CLAFER_058_TOOLS'])
        fixtures=bs.oracle.UPSTREAM/'tests/fixtures/temporal-let'
        for name in ('baseline','target','same-state','head','changing-set','rebirth',
                     'shadow','rename','rename-control'):
            source=(fixtures/(name+'.cfr')).read_text()
            if name in ('rename','rename-control'):
                c=case(source,3,[(1,1,0),(2,2,0)],[[1,2]]*4,
                       values=[{0:1,1:1,2:2}]*4,interval=(1,2))
            else:
                live=([[1],[],[1],[1]] if name=='rebirth' else
                      [[1],[],[],[]] if name=='changing-set' else [[1]]*4)
                values=[{0:1,1:1},{0:1,1:2},{0:1,1:2},{0:1,1:2}]
                if name=='shadow': values=[{0:1,1:1}]*4
                c=case(source,2,[(1,1,0)],live,values=values,interval=(1,2))
            with self.subTest(name=name):
                answer=self.runtime.compare(c,self.output/('let-'+name))
                self.assertEqual(answer,dict(status='complete',source='satisfied',target='sat',directions=[]))
                reference=bh.compare(self.runtime,tools,c,self.output/('haskell-let-'+name))
                excluded=name in ('target','changing-set','rebirth')
                self.assertEqual(reference['source'],'satisfied',reference)
                self.assertEqual(reference['target'],'bounded_unsat' if excluded else 'sat',reference)
                self.assertEqual(reference['directions'],['source-only'] if excluded else [],reference)
        source=(ROOT/'tests/fixtures/behavioral-source/nested-capture.cfr').read_text()
        c=case(source,2,[(1,1,0)],[[1],[]],interval=(0,0),width=4)
        answer=self.runtime.compare(c,self.output/'let-unused-partial')
        self.assertEqual(answer,dict(status='complete',source='undefined',target='bounded_unsat',directions=[]))
        reference=bh.compare(self.runtime,tools,c,self.output/'haskell-let-unused-partial')
        self.assertEqual((reference['source'],reference['target'],reference['directions']),
                         ('undefined','sat',['target-only']))
        # The accepted unused-division witness is rejected by conservative
        # source range admission. Resolved native tests separately exercise the
        # strict undefined let domain, without erasing the unused RHS.
        source=(fixtures/'unused.cfr').read_bytes()
        g=bh.pr113.capture(tools,{'unused.cfr':source},'unused.cfr',self.output/'haskell-let-unused')
        self.assertEqual(g['status'],'captured',g)
        self.assertNotIn(' / ',g['explicit'])
        reference=bh.pr113.query(tools,g,bh.protocol.request(g,0,steps=2),self.output/'haskell-let-unused-query')
        self.assertEqual((reference['status'],reference['outcome']),('ok','sat'))
        c=case((fixtures/'unused.cfr').read_text(),2,[(1,1,0)],[[1]],values=[{1:1}])
        output=self.output/'let-unused-divisor';output.mkdir()
        with self.assertRaises(subprocess.CalledProcessError): self.runtime.compile(output,c)
        self.assertIn('behavioral.possible-zero-divisor',(output/'compile-stderr.log').read_text())

    # [utest->req~compiler-behavioral-partial-lowering~1]
    def test_nested_capture_definedness_and_signs(self):
        source=(ROOT/'tests/fixtures/behavioral-source/nested-capture.cfr').read_text()
        negative=source.replace('[initially (let old', '[initially !(let old')
        assertion=source.replace('[initially (let old', 'assert [initially (let old')
        defined=source.replace('X no v', 'X some v')
        for name,text,live,query,expected in (
            ('negative',negative,[[1],[]],None,'undefined'),
            ('assertion',assertion,[[1],[]],dict(kind='check',assertion=0),'satisfied'),
            ('defined',defined,[[1],[1]],None,'satisfied')):
            with self.subTest(name=name):
                c=case(text,2,[(1,1,0)],live,interval=(0,0),width=4,query=query)
                answer=self.runtime.compare(c,self.output/('nested-capture-'+name))
                self.assertEqual(answer,dict(status='complete',source=expected,
                    target='sat' if expected=='satisfied' else 'bounded_unsat',directions=[]))

    def test_replay_and_mutation_directions(self):
        for name,source,live,mutation,direction in (
            ('sound','A ?\n[no A]\n',[[1]],'drop-constraints','target-only'),
            ('complete','A ?\n[some A]\n',[[1]],'reject-all','source-only')):
            c=case(source,2,[(1,1,0)],live)
            output=self.output/name
            result=self.runtime.compare(c,output,mutation=mutation)
            self.assertEqual(result['status'],'complete',result)
            self.assertEqual(result['directions'],[direction],result)
            self.assertEqual(bs.replay(self.runtime,output,self.output/(name+'-replay')),result)
        copied=self.output/'tampered'
        import shutil
        shutil.copytree(self.output/'sound',copied)
        (copied/'candidate.json').write_text('{}')
        with self.assertRaisesRegex(ValueError,'changed replay inventory'):
            bs.replay(self.runtime,copied,self.output/'tampered-replay')

    # [utest->req~compiler-behavioral-elaboration~1]
    # [utest->req~compiler-diagnostics~1]
    def test_empty_navigation_and_self_expression_outcomes(self):
        tools = bh.pr113.load_tools(os.environ['CLAFER_058_TOOLS'])
        rows = [
            ('unknown', 'no noclafer.missing', True),
            ('nested', 'no (noclafer).(missing.parent.dref)', True),
            ('empty-false', 'some noclafer.missing', False),
            ('equal', 'A = (A)', True),
            ('not-equal', 'A != A', False),
            ('difference', 'no (A -- A)', True),
            ('intersection', 'some (A ** A)', True),
            ('safe-division', '(1 / 1) = (1 / 1)', True),
            ('temporal', 'X no noclafer.missing', True),
        ]
        def compare(row):
            name, expression, satisfied = row
            c = case('A ?\n[' + expression + ']\n', 2, [(1, 1, 0)], [[1]])
            result = self.runtime.compare(c, self.output / ('empty-self-' + name))
            reference = bh.compare(self.runtime, tools, c, self.output / ('haskell-empty-self-' + name))
            return name, satisfied, result, reference
        with ThreadPoolExecutor(max_workers=self.workers) as pool:
            results = list(pool.map(compare, rows))
        for name, satisfied, result, reference in results:
            with self.subTest(name=name):
                self.assertEqual(result, dict(status='complete',
                    source='satisfied' if satisfied else 'violated',
                    target='sat' if satisfied else 'bounded_unsat', directions=[]))
                self.assertEqual(reference['directions'], [], reference)
        c = case('P ?\n  field ?\nQ ?\n  field ?\n[no noclafer.field]\n', 5, [], [[]])
        result = self.runtime.compare(c, self.output / 'empty-ambiguous')
        self.assertEqual((result['source'], result['target'], result['directions']), ('satisfied', 'sat', []))

    def test_exact_populations_preserve_loose_bounds_and_empty_signatures(self):
        for present in (False,True):
            c=case('A ?\n[some A]\n',2,[(1,1,0)] if present else [],[[1]] if present else [[]])
            c['bounds']['objects']=3
            c['bounds']['declarations'][1].update(size=2,exact=False)
            output=self.output/('loose-bounds-'+str(present))
            result=self.runtime.compare(c,output)
            self.assertEqual(result,dict(status='complete',source='satisfied' if present else 'violated',
                target='sat' if present else 'bounded_unsat',directions=[]))
            product=bs.temporal.read(output/'compilation.json')
            request=bs.temporal.read(output/'compiler/request.json')
            trace=bs.temporal.read(output/'candidate.json')
            self.assertEqual(product['scopes']['this/cc0']['count'],3)
            for name,rows in trace['frames'][0]['signatures'].items():
                self.assertEqual(request['identities'][name],dict(count=len(rows),exact=True))

    def test_strict_scalar_decoder_and_global_identity(self):
        c=case('A ?\nr ->> int *\n',3,[(1,1,0),(2,2,0)],[[1,2],[],[1,2]],values=[{2:-1},{},{2:1}],interval=(-1,1),loop=1)
        work=self.output/'decode';work.mkdir();p=self.runtime.compile(work,c);trace=bs.target(c['candidate'],p)
        decoded=self.runtime.decode(work,trace,'valid')
        self.assertIsNotNone(bs.isomorphism(c['candidate'],decoded))
        changed=copy.deepcopy(decoded);changed['frames'][2]['values'][2][1]=0
        self.assertIsNone(bs.isomorphism(decoded,changed))
        changes={
            'missing':lambda t:t['frames'][0]['fields'][bs.SCALAR].pop(),
            'duplicate':lambda t:t['frames'][0]['fields'][bs.SCALAR].append(t['frames'][0]['fields'][bs.SCALAR][0]),
            'integer-number':lambda t:t['frames'][0]['fields'][bs.SCALAR][0].__setitem__(1,0),
            'integer-leading-zero':lambda t:t['frames'][0]['fields'][bs.SCALAR][0].__setitem__(1,'00'),
            'integer-foreign-head':lambda t:t['frames'][0]['fields'][bs.SCALAR][0].__setitem__(0,'0'),
            'integer-metadata':lambda t:t['fields'][bs.SCALAR].__setitem__('mutable',False),
            'loop':lambda t:t.__setitem__('loop',len(t['frames'])),
            'moved-parent':lambda t:t['frames'][2]['fields']['this/cc0/cc1'][0].__setitem__(1,'object_2'),
        }
        for name,change in changes.items():
            mutated=copy.deepcopy(trace);change(mutated)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError,'native trace decode failed'):
                self.runtime.decode(work,mutated,name)

    # [utest->req~compiler-behavioral-partial-lowering~1]
    # [utest->req~compiler-full-behavioral-correctness~1]
    def test_filtered_comprehension_aggregates(self):
        vm_ids = [(1, 6, 0), (2, 2, 1), (3, 6, 0), (4, 2, 3),
                  (5, 7, 0), (6, 4, 5), (7, 5, 5),
                  (8, 7, 0), (9, 4, 8), (10, 5, 8)]
        vm_live = [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]]
        vm_refs = [[[5, 7, 1], [5, 10, 1]]]
        vm_supers = {6: 1, 7: 3}
        vm_sum_source = (
            'abstract Server\n'
            '  ram -> int\n'
            '  [sum v : VM where v.host = this | v.ram <= ram]\n'
            'abstract VM\n'
            '  ram -> int\n'
            '  host -> Server\n'
            's : Server 2..2\n'
            'v : VM 2..2\n'
        )
        vm_prod_source = vm_sum_source.replace(
            '[sum v : VM where v.host = this | v.ram <= ram]',
            '[product v : VM where v.host = this | v.ram = ram]'
        )
        rows = [
            # 1. Encapsulated VM-packing (s1 has v1=2 + v2=3 = 5; s2 has empty set = 0 <= 0)
            ('vm-packing-sat', 'satisfied',
             case(vm_sum_source, 8, vm_ids, vm_live, refs=vm_refs,
                  values=[{2: 5, 4: 0, 6: 2, 9: 3}], interval=(0, 5), width=5, supers=vm_supers)),
            ('vm-packing-unsat', 'violated',
             case(vm_sum_source, 8, vm_ids, vm_live, refs=vm_refs,
                  values=[{2: 4, 4: 0, 6: 2, 9: 3}], interval=(0, 5), width=5, supers=vm_supers)),
            # 2. Filtered product: s1 has v1=2 * v2=3 = 6; s2 empty filtered set -> 1
            ('filtered-product-sat', 'satisfied',
             case(vm_prod_source, 8, vm_ids, vm_live, refs=vm_refs,
                  values=[{2: 6, 4: 1, 6: 2, 9: 3}], interval=(0, 6), width=7, supers=vm_supers)),
            ('filtered-product-empty-wrong', 'violated',
             case(vm_prod_source, 8, vm_ids, vm_live, refs=vm_refs,
                  values=[{2: 6, 4: 0, 6: 2, 9: 3}], interval=(0, 6), width=7, supers=vm_supers)),
            # 3. Non-strict body definedness: x2 is dead at t=1 (sum v undefined), filtered out by `some v.dref`
            ('filtered-skip-undefined-body-sum', 'satisfied',
             case('x -> int *\n[initially (let xs = x in X (sum v : xs where some v.dref | sum v = 2))]\n',
                  2, [(1, 1, 0), (2, 1, 0)], [[1, 2], [1]], values=[{1: 2, 2: 3}, {1: 2, 2: 0}],
                  interval=(0, 3), width=4)),
            ('filtered-skip-undefined-body-product', 'satisfied',
             case('x -> int *\n[initially (let xs = x in X (product v : xs where some v.dref | sum v = 2))]\n',
                  2, [(1, 1, 0), (2, 1, 0)], [[1, 2], [1]], values=[{1: 2, 2: 3}, {1: 2, 2: 0}],
                  interval=(0, 3), width=5)),
            ('filtered-selected-undefined-body', 'undefined',
             case('x -> int *\n[initially (let xs = x in X (sum v : xs where no v.dref | sum v = 0))]\n',
                  2, [(1, 1, 0), (2, 1, 0)], [[1, 2], [1]], values=[{1: 2, 2: 3}, {1: 2, 2: 0}],
                  interval=(0, 3), width=4)),
            # 4. Empty filtered set with undefined body on filtered-out elements -> sum = 0, product = 1
            ('filtered-empty-selection-sum', 'satisfied',
             case('x -> int *\n[initially (let xs = x in X (sum v : xs where some v.dref && no v.dref | sum v = 0))]\n',
                  2, [(1, 1, 0), (2, 1, 0)], [[1, 2], [1]], values=[{1: 2, 2: 3}, {1: 2, 2: 0}],
                  interval=(0, 3), width=4)),
            ('filtered-empty-selection-product', 'satisfied',
             case('x -> int *\n[initially (let xs = x in X (product v : xs where some v.dref && no v.dref | sum v = 1))]\n',
                  2, [(1, 1, 0), (2, 1, 0)], [[1, 2], [1]], values=[{1: 2, 2: 3}, {1: 2, 2: 0}],
                  interval=(0, 3), width=5)),
            # 5. D3-strict filter definedness: undefined filter invalidates aggregate even with total body `1`
            ('filtered-undefined-filter', 'undefined',
             case('x -> int *\n[initially (let xs = x in X (sum v : xs where sum v = 2 | 1 = 1))]\n',
                  2, [(1, 1, 0), (2, 1, 0)], [[1, 2], [1]], values=[{1: 2, 2: 3}, {1: 2, 2: 0}],
                  interval=(0, 3), width=4)),
            ('filtered-undefined-filter-assertion', 'satisfied',
             case('x -> int *\nassert [initially (let xs = x in X (sum v : xs where sum v = 2 | 1 = 1))]\n',
                  2, [(1, 1, 0), (2, 1, 0)], [[1, 2], [1]], values=[{1: 2, 2: 3}, {1: 2, 2: 0}],
                  interval=(0, 3), width=4, query=dict(kind='check', assertion=0))),
            # 6. Declaration initializer with filtered aggregate (equalClosed fast path)
            ('filtered-initializer-sat', 'satisfied',
             case('A *\n  x -> int\ntotal -> int = sum v : A where v.x > 0 | v.x\n',
                  4, [(1, 1, 0), (2, 2, 1), (3, 1, 0), (4, 2, 3), (5, 3, 0)], [[1, 2, 3, 4, 5]],
                  values=[{2: 2, 4: -1, 5: 2}], interval=(-3, 3), width=5)),
            ('filtered-initializer-unsat', 'violated',
             case('A *\n  x -> int\ntotal -> int = sum v : A where v.x > 0 | v.x\n',
                  4, [(1, 1, 0), (2, 2, 1), (3, 1, 0), (4, 2, 3), (5, 3, 0)], [[1, 2, 3, 4, 5]],
                  values=[{2: 2, 4: -1, 5: 1}], interval=(-3, 3), width=5)),
            # 7. Two-sided filtered aggregate comparison (decoupled existential witness)
            ('filtered-two-sided-sat', 'satisfied',
             case('A *\n  x -> int\n[sum v : A where v.x > 0 | v.x <= sum w : A where w.x < 0 | -w.x]\n',
                  3, [(1, 1, 0), (2, 2, 1), (3, 1, 0), (4, 2, 3)], [[1, 2, 3, 4]],
                  values=[{2: 2, 4: -3}], interval=(-3, 3), width=5)),
            ('filtered-two-sided-unsat', 'violated',
             case('A *\n  x -> int\n[sum v : A where v.x > 0 | v.x <= sum w : A where w.x < 0 | -w.x]\n',
                  3, [(1, 1, 0), (2, 2, 1), (3, 1, 0), (4, 2, 3)], [[1, 2, 3, 4]],
                  values=[{2: 3, 4: -2}], interval=(-3, 3), width=5)),
            ('filtered-two-sided-direct-empty-sat', 'satisfied',
             case('A *\n  x -> int\n[sum v : A where v.x > 0 | v.x <= sum w : A where w.x < 0 | w.x]\n',
                  3, [(1, 1, 0), (2, 2, 1), (3, 1, 0), (4, 2, 3)], [[1, 2, 3, 4]],
                  values=[{2: 0, 4: 0}], interval=(-3, 3), width=5)),
            ('filtered-two-sided-direct-unsat', 'violated',
             case('A *\n  x -> int\n[sum v : A where v.x > 0 | v.x <= sum w : A where w.x < 0 | w.x]\n',
                  3, [(1, 1, 0), (2, 2, 1), (3, 1, 0), (4, 2, 3)], [[1, 2, 3, 4]],
                  values=[{2: 1, 4: -1}], interval=(-3, 3), width=5)),
            # 8. Negative product operands (even -> +6, odd -> -2, empty -> 1)
            ('filtered-product-neg-even-sat', 'satisfied',
             case('x -> int *\n[product v : x where v < 0 | v = 6]\n',
                  2, [(1, 1, 0), (2, 1, 0)], [[1, 2]],
                  values=[{1: -2, 2: -3}], interval=(-3, 3), width=5)),
            ('filtered-product-neg-even-unsat', 'violated',
             case('x -> int *\n[product v : x where v < 0 | v = -6]\n',
                  2, [(1, 1, 0), (2, 1, 0)], [[1, 2]],
                  values=[{1: -2, 2: -3}], interval=(-3, 3), width=5)),
            ('filtered-product-neg-odd-sat', 'satisfied',
             case('x -> int *\n[product v : x where v < 0 | v = -2]\n',
                  2, [(1, 1, 0), (2, 1, 0)], [[1, 2]],
                  values=[{1: -2, 2: 3}], interval=(-3, 3), width=5)),
            ('filtered-product-neg-odd-unsat', 'violated',
             case('x -> int *\n[product v : x where v < 0 | v = 2]\n',
                  2, [(1, 1, 0), (2, 1, 0)], [[1, 2]],
                  values=[{1: -2, 2: 3}], interval=(-3, 3), width=5)),
            ('filtered-product-neg-empty-sat', 'satisfied',
             case('x -> int *\n[product v : x where v < 0 | v = 1]\n',
                  2, [(1, 1, 0), (2, 1, 0)], [[1, 2]],
                  values=[{1: 2, 2: 3}], interval=(-3, 3), width=5)),
            # 9. Binder shadowing: outer `v` in domain `v.b`, inner `v` in filter and body
            ('filtered-shadowing-sat', 'satisfied',
             case('A *\n  b -> int *\n[all v : A | sum v : v.b where v > 0 | v <= 4]\n',
                  3, [(1, 1, 0), (2, 2, 1), (3, 2, 1)], [[1, 2, 3]],
                  values=[{2: 1, 3: 3}], interval=(-2, 3), width=5)),
            ('filtered-shadowing-skip-sat', 'satisfied',
             case('A *\n  b -> int *\n[all v : A | sum v : v.b where v > 0 | v <= 4]\n',
                  3, [(1, 1, 0), (2, 2, 1), (3, 2, 1)], [[1, 2, 3]],
                  values=[{2: 3, 3: -2}], interval=(-2, 3), width=5)),
            ('filtered-shadowing-unsat', 'violated',
             case('A *\n  b -> int *\n[all v : A | sum v : v.b where v > 0 | v <= 4]\n',
                  3, [(1, 1, 0), (2, 2, 1), (3, 2, 1)], [[1, 2, 3]],
                  values=[{2: 2, 3: 3}], interval=(-2, 3), width=5)),
            # 10. Contextual `where` as both declaration name and comprehension binder
            ('filtered-contextual-where-sat', 'satisfied',
             case('where -> int *\n[sum where : where where where > 0 | where = 3]\n',
                  2, [(1, 1, 0), (2, 1, 0)], [[1, 2]],
                  values=[{1: 3, 2: -1}], interval=(-2, 3), width=5)),
            ('filtered-contextual-where-unsat', 'violated',
             case('where -> int *\n[sum where : where where where > 0 | where = 3]\n',
                  2, [(1, 1, 0), (2, 1, 0)], [[1, 2]],
                  values=[{1: 2, 2: -1}], interval=(-2, 3), width=5)),
            # 11. Temporal operators (`eventually`, `next`, `always`) inside `where`
            ('filtered-temporal-eventually-sat', 'satisfied',
             case('A *\n  flag ?\n  x -> int\n[initially (sum v : A where F some v.flag | v.x = 2)]\n',
                  4, [(1, 1, 0), (2, 2, 1), (3, 3, 1), (4, 1, 0), (5, 3, 4)],
                  [[1, 3, 4, 5], [1, 2, 3, 4, 5]],
                  values=[{3: 2, 5: 3}, {3: 2, 5: 3}], interval=(0, 3), width=5)),
            ('filtered-temporal-eventually-unsat', 'violated',
             case('A *\n  flag ?\n  x -> int\n[initially (sum v : A where F some v.flag | v.x = 0)]\n',
                  4, [(1, 1, 0), (2, 2, 1), (3, 3, 1), (4, 1, 0), (5, 3, 4)],
                  [[1, 3, 4, 5], [1, 2, 3, 4, 5]],
                  values=[{3: 2, 5: 3}, {3: 2, 5: 3}], interval=(0, 3), width=5)),
            ('filtered-temporal-next-sat', 'satisfied',
             case('A *\n  flag ?\n  x -> int\n[initially (sum v : A where X some v.flag | v.x = 2)]\n',
                  4, [(1, 1, 0), (2, 2, 1), (3, 3, 1), (4, 1, 0), (5, 3, 4)],
                  [[1, 3, 4, 5], [1, 2, 3, 4, 5]],
                  values=[{3: 2, 5: 3}, {3: 2, 5: 3}], interval=(0, 3), width=5)),
            ('filtered-temporal-always-sat', 'satisfied',
             case('A *\n  flag ?\n  x -> int\n[initially (sum v : A where G some v.flag | v.x = 0)]\n',
                  4, [(1, 1, 0), (2, 2, 1), (3, 3, 1), (4, 1, 0), (5, 3, 4)],
                  [[1, 3, 4, 5], [1, 2, 3, 4, 5]],
                  values=[{3: 2, 5: 3}, {3: 2, 5: 3}], interval=(0, 3), width=5)),
            ('filtered-temporal-always-unsat', 'violated',
             case('A *\n  flag ?\n  x -> int\n[initially (sum v : A where G some v.flag | v.x = 2)]\n',
                  4, [(1, 1, 0), (2, 2, 1), (3, 3, 1), (4, 1, 0), (5, 3, 4)],
                  [[1, 3, 4, 5], [1, 2, 3, 4, 5]],
                  values=[{3: 2, 5: 3}, {3: 2, 5: 3}], interval=(0, 3), width=5)),
        ]
        def compare(row):
            name, expected, candidate = row
            return name, expected, self.runtime.compare(candidate, self.output / ('filtered-' + name))
        with ThreadPoolExecutor(max_workers=self.workers) as pool:
            results = list(pool.map(compare, rows))
        for name, expected, result in results:
            with self.subTest(name=name):
                self.assertEqual(result, dict(status='complete', source=expected,
                    target='sat' if expected == 'satisfied' else 'bounded_unsat', directions=[]))
        bs.oracle.write(self.output / 'filtered-aggregate-results.json', results)

    # [utest->req~compiler-behavioral-property-commands~1]
    # [utest->req~compiler-full-behavioral-correctness~1]
    def test_batch_assertion_checking(self):
        def unfixed_solve(name, source, decl_count, *, objects=5, width=4, interval=(0, 1), steps=1,
                          decl_sizes=None, profile='behavioral-0.5.8/v2', batch_override=None):
            directory = self.output / ('batch-' + name)
            directory.mkdir()
            sizes = decl_sizes if decl_sizes is not None else [1 if i == 0 else objects for i in range(decl_count)]
            b = dict(version='clafer-behavioral-bounds/2', profile=profile,
                     objects=objects, bitwidth=width, minSteps=steps, maxSteps=steps,
                     declarations=[dict(id=i, size=sizes[i], exact=False)
                                   for i in range(decl_count)],
                     integers=dict(lower=interval[0], upper=interval[1]))
            p = self.runtime.compile(directory, dict(source=source, bounds=b, query=dict(kind='checkAll')))
            alloy_text = p['alloy']
            if batch_override is not None:
                core_file = directory / 'core.json'
                bs.tc.run([self.runtime.compiler, 'compile-behavioral-source', directory / 'input.cfr',
                           '--bounds', directory / 'bounds.json', '--check-all',
                           '--format', 'core-json', '--output', core_file], directory, 'export-core')
                core = bs.temporal.read(core_file)
                core['command'] = dict(kind='checkAll', assertions=list(batch_override))
                bs.oracle.write(core_file, core)
                bs.tc.run([self.runtime.compiler, 'compile-behavioral-explicit', core_file,
                           '--bounds', directory / 'bounds.json', '--format', 'alloy',
                           '--output', directory / 'batch.als'], directory, 'compile-batch')
                alloy_text = (directory / 'batch.als').read_text()
                p = copy.deepcopy(p)
                p['command'] = dict(kind='checkAll', assertions=list(batch_override))
            solve_dir = directory / 'solver'
            solve_dir.mkdir()
            (solve_dir / 'model.als').write_text(alloy_text)
            request = dict(command_index=0, overall=1, bitwidth=p['bitwidth'],
                           min_steps=p['minSteps'], max_steps=p['maxSteps'],
                           identities={sig: dict(count=s['count'], exact=s['exact'])
                                       for sig, s in p['scopes'].items()})
            answer = bs.temporal.solve(self.runtime.runtime, self.runtime.api, solve_dir, request,
                                       timeout=120, heap_mb=512, integer_fields=[bs.SCALAR])
            bs.oracle.write(solve_dir / 'result.json', answer)
            self.assertEqual(answer['status'], 'ok', answer)
            self.assertTrue(answer['original_command']['check'])
            return directory, p, answer

        # 1. Multi-assertion (root + nested) where all assertions hold -> Alloy UNSAT.
        _, p_hold, ans_hold = unfixed_solve(
            'all-hold', 'P 2..2\n  A\n  assert [some A]\nassert [some P]\n', 3)
        self.assertEqual(p_hold['command'], {'kind': 'checkAll', 'assertions': [0, 1]})
        self.assertEqual(ans_hold['outcome'], 'bounded_unsat', ans_hold)

        # 2. Multi-assertion (root + nested) where assertion 0 holds and nested assertion 1 fails
        #    -> Alloy SAT, decoding to a valid source counterexample of assertion 1.
        dir_fail, p_fail, ans_fail = unfixed_solve(
            'nested-fails', 'P 2..2\n  A ?\n  assert [some A]\nassert [some P]\n', 3)
        self.assertEqual([a['owner'] for a in p_fail['resolved']['assertions']], [0, 1])
        self.assertEqual(ans_fail['outcome'], 'sat', ans_fail)
        decoded_fail = self.runtime.decode(dir_fail, ans_fail['trace'], 'witness')
        obs_fail = bs.Observation(p_fail, decoded_fail)
        self.assertEqual(obs_fail.check(), dict(status='satisfied', structural=True))
        self.assertEqual([obs_fail.attached(a) for a in p_fail['resolved']['assertions']],
                         [True, False])

        # 2b. Assertion 0 (root) fails while assertion 1 (nested) holds non-vacuously
        #     -> Alloy SAT, decoding to a valid source counterexample of assertion 0.
        dir_first_fail, p_first_fail, ans_first_fail = unfixed_solve(
            'first-fails-second-holds',
            'P\n  A\n  assert [some A]\nB ?\nassert [some B]\n', 4)
        self.assertEqual([a['owner'] for a in p_first_fail['resolved']['assertions']], [0, 1])
        self.assertEqual(ans_first_fail['outcome'], 'sat', ans_first_fail)
        decoded_first = self.runtime.decode(dir_first_fail, ans_first_fail['trace'], 'witness')
        obs_first = bs.Observation(p_first_fail, decoded_first)
        self.assertEqual(obs_first.check(), dict(status='satisfied', structural=True))
        self.assertEqual([obs_first.attached(a) for a in p_first_fail['resolved']['assertions']],
                         [False, True])

        # 2c. Strict subset isolation: assertions [0] (holds) -> bounded_unsat vs
        #     [0, 1] (adds failing assertion 1) -> sat, with Observation agreeing on both.
        subset_source = 'P 2..2\n  A ?\n  assert [some A]\nassert [some P]\n'
        _, p_sub0, ans_sub0 = unfixed_solve(
            'subset-0-holds', subset_source, 3,
            profile='behavioral-rich-core/1', batch_override=[0])
        self.assertEqual([a['owner'] for a in p_sub0['resolved']['assertions']], [0, 1])
        self.assertEqual(p_sub0['command'], {'kind': 'checkAll', 'assertions': [0]})
        self.assertEqual(ans_sub0['outcome'], 'bounded_unsat', ans_sub0)

        dir_sub01, p_sub01, ans_sub01 = unfixed_solve(
            'subset-01-fails', subset_source, 3,
            profile='behavioral-rich-core/1', batch_override=[0, 1])
        self.assertEqual(p_sub01['command'], {'kind': 'checkAll', 'assertions': [0, 1]})
        self.assertEqual(ans_sub01['outcome'], 'sat', ans_sub01)
        decoded_sub01 = self.runtime.decode(dir_sub01, ans_sub01['trace'], 'witness')
        obs_sub01 = bs.Observation(p_sub01, decoded_sub01)
        self.assertEqual(obs_sub01.check(), dict(status='satisfied', structural=True))
        self.assertEqual([obs_sub01.attached(a) for a in p_sub01['resolved']['assertions']],
                         [True, False])
        self.assertEqual(bs.Observation(p_sub0, decoded_sub01).check(),
                         dict(status='violated', structural=True))

        # 3. Strict definedness (D3) failure in a multi-assertion batch -> Alloy SAT,
        #    decoding to a valid source trace where the nested assertion is Undefined
        #    even though its disjunct (`some P`) is unconditionally true.
        dir_undef, p_undef, ans_undef = unfixed_solve(
            'strict-definedness-fails',
            'P\n  v -> int ?\n  assert [initially (all x : v | X (sum x = 0 || some P))]\nassert [some P]\n',
            3, objects=3, width=3, interval=(0, 0), steps=2, decl_sizes=[1, 1, 1])
        self.assertEqual(ans_undef['outcome'], 'sat', ans_undef)
        decoded_undef = self.runtime.decode(dir_undef, ans_undef['trace'], 'witness')
        obs_undef = bs.Observation(p_undef, decoded_undef)
        self.assertEqual(obs_undef.check(), dict(status='satisfied', structural=True))
        saw_true, saw_undef = False, False
        for a in p_undef['resolved']['assertions']:
            try:
                if obs_undef.attached(a):
                    saw_true = True
            except Undefined:
                saw_undef = True
        self.assertTrue(saw_true and saw_undef, (saw_true, saw_undef))

        # Mandatory control: with v always present, the exact same assertions hold (UNSAT).
        _, _, ans_def = unfixed_solve(
            'strict-definedness-holds',
            'P\n  v -> int\n  assert [initially (all x : v | X (sum x = 0 || some P))]\nassert [some P]\n',
            3, objects=3, width=3, interval=(0, 0), steps=2, decl_sizes=[1, 1, 1])
        self.assertEqual(ans_def['outcome'], 'bounded_unsat', ans_def)

        # 4. Empty batch [] vacuously holds (check true -> UNSAT), both from a
        #    zero-assertion model and from an explicit empty batch on a failing model,
        #    and Observation.check() confirms status == 'violated' (no counterexample).
        _, p_empty, ans_empty = unfixed_solve('empty-zero-assertions', 'P\n  A ?\n', 3, objects=3)
        self.assertEqual(p_empty['command'], {'kind': 'checkAll', 'assertions': []})
        self.assertEqual(ans_empty['outcome'], 'bounded_unsat', ans_empty)
        empty_case = case('P\n  A ?\n', 3, [(1, 1, 0)], [[1]], query=dict(kind='checkAll'))
        self.assertEqual(bs.Observation(p_empty, empty_case['candidate']).check(),
                         dict(status='violated', structural=True))
        empty_exact = self.runtime.compare(empty_case, self.output / 'batch-exact-empty')
        self.assertEqual(empty_exact,
                         dict(status='complete', source='violated', target='bounded_unsat', directions=[]))

        _, p_empty_core, ans_empty_core = unfixed_solve(
            'empty-explicit-batch', 'P\n  A ?\n  assert [some A]\n', 3, objects=3,
            profile='behavioral-rich-core/1', batch_override=[])
        self.assertEqual(p_empty_core['command'], {'kind': 'checkAll', 'assertions': []})
        self.assertEqual(ans_empty_core['outcome'], 'bounded_unsat', ans_empty_core)
        empty_core_cand = case('P\n  A ?\n  assert [some A]\n', 3, [(1, 1, 0)], [[1]])['candidate']
        obs_empty_core = bs.Observation(p_empty_core, empty_core_cand)
        self.assertFalse(obs_empty_core.attached(p_empty_core['resolved']['assertions'][0]))
        self.assertEqual(obs_empty_core.check(), dict(status='violated', structural=True))

        # 5. Exact candidate comparison & replay for checkAll (counterexample vs passing trace).
        source = 'P 2..2\n  A ?\n  assert [some A]\nassert [some P]\n'
        ce_case = case(source, 3, [(1, 1, 0), (2, 1, 0), (3, 2, 1)], [[1, 2, 3]],
                       query=dict(kind='checkAll'))
        ce_out = self.output / 'batch-exact-counterexample'
        ce_res = self.runtime.compare(ce_case, ce_out)
        self.assertEqual(ce_res, dict(status='complete', source='satisfied', target='sat', directions=[]))
        self.assertEqual(bs.replay(self.runtime, ce_out, self.output / 'batch-exact-counterexample-replay'), ce_res)
        ok_case = case(source, 3, [(1, 1, 0), (2, 1, 0), (3, 2, 1), (4, 2, 2)], [[1, 2, 3, 4]],
                       query=dict(kind='checkAll'))
        ok_res = self.runtime.compare(ok_case, self.output / 'batch-exact-holds')
        self.assertEqual(ok_res, dict(status='complete', source='violated', target='bounded_unsat', directions=[]))
