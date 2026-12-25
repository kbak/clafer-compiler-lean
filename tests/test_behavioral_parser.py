"""Behavioral grammar, original spans, static separation and pinned syntax probes."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import test_parser
from test_parser import oracle, ROOT


# [utest->req~compiler-behavioral-frontend~1]
class BehavioralParserTests(unittest.TestCase):
    command = classmethod(test_parser.ParserTests.command.__func__)
    parse_many = classmethod(test_parser.ParserTests.parse_many.__func__)
    tearDownClass = classmethod(test_parser.ParserTests.tearDownClass.__func__)

    @classmethod
    def setUpClass(cls):
        parent = oracle.external(os.environ.get('CLAFER_ORACLE_EVIDENCE', tempfile.gettempdir()))
        parent.mkdir(parents=True, exist_ok=True)
        cls.output = Path(tempfile.mkdtemp(prefix='behavioral-parser-', dir=parent))
        print(f'Behavioral parser evidence: {cls.output}', flush=True)
        cls.serial = 0
        cls.source = {str(p.relative_to(ROOT)): oracle.digest(p) for p in [
            *sorted((ROOT / 'ClaferCompiler/Frontend').rglob('*.lean')),
            ROOT / 'tests/BehavioralParserNative.lean', ROOT / 'tests/ParserNative.lean', Path(__file__)]}
        oracle.write(cls.output / 'source.json', cls.source)
        cls.modules = ['ClaferCompiler.IR.Structural', 'ClaferCompiler.Frontend.Surface',
                       'ClaferCompiler.Frontend.Defaults', 'ClaferCompiler.IR.BehavioralStructural',
                       'ClaferCompiler.Frontend.Lexer', 'ClaferCompiler.Frontend.Parser',
                       'ClaferCompiler.Frontend.Behavioral.Surface',
                       'ClaferCompiler.Frontend.Behavioral.Parser',
                       'tests.ParserNative', 'tests.BehavioralParserNative']
        cls.command(['lake', 'build', *(f'+{m}:c.o' for m in cls.modules)])
        harness = cls.output / 'Harness.lean'
        harness.write_text('import tests.BehavioralParserNative\n'
                           'def main (args : List String) : IO Unit := ClaferCompiler.Tests.BehavioralParser.run args\n')
        cls.command(['lake', 'env', 'lean', f'--root={cls.output}', '-c',
                     str(cls.output / 'Harness.c'), str(harness)])
        cls.binary = cls.output / 'parser'
        cls.command(['lake', 'env', 'leanc', str(cls.output / 'Harness.c'),
                     *('.lake/build/ir/' + m.replace('.', '/') + '.c.o.export' for m in cls.modules),
                     '-o', str(cls.binary)])

    def test_complete_patterns_anchors_and_signs(self):
        rows = ['never p', 'sometime p', 'lonce p', 'always p', 's must precede p', 's must follow p']
        expected_rows = ['never p', 'sometime p', 'lonce p', 'always p', 'precede s p', 'follow s p']
        scopes = ['', 'before r', 'after q', 'between q and r', 'after q until r']
        scope_shapes = ['suffix', 'before r', 'after q', 'between q r', 'after until q r']
        sources, wanted = [], []
        for row, shape in zip(rows, expected_rows):
            for scope, scope_shape in zip(scopes, scope_shapes):
                expr, tree = f'{row} {scope}', f'({shape} @{scope_shape})'
                for spelling, expected in [(expr, tree), (f'!({expr})', f'(! {tree})'),
                                            (f'initially ({expr})', f'(initially {tree})')]:
                    sources.append(f'[{spelling}]')
                    wanted.append(f'ok\n[{expected}]')
        self.assertEqual(self.parse_many(sources), wanted)

    def test_precedence_transitions_binders_and_aliases(self):
        cases = {
            'a --> b --> c': '(--> a  | (--> b  | c))',
            'a -[g]-> b -[h]->> c': '(--> a g | (-->> b h | c))',
            'a => b --> c && d': '(--> (=> a b)  | (&& c d))',
            'a U b W c && d': '(&& (U a (W b c)) d)',
            'F G X !a = b': '(F (G (X (! (= a b)))))',
            'eventually globally next a': '(eventually (globally (next a)))',
            'a until b weakuntil c': '(until a (weakuntil b c))',
            'initially a => b': '(initially (=> a b))',
            'finally a': '(finally a)',
            'all disj x; y : A | X (x = y)': '(all disj x;y A (X (= x y)))',
            'one x; y : A | x = y': '(one x;y A (= x y))',
            'lone x : A | !(F x)': '(lone x A (! (F x)))',
            'not x : A | X x': '(not x A (X x))',
            'let x = A in X x': '(let x A (X x))',
            'let x = A ++ B in X x': '(let x (++ A B) (X x))',
            'let x = 1 + 2 in x = 3': '(let x (+ 1 2) (= x 3))',
            'let x = (if p then A else B) in some x': '(let x (if p A B) (some x))',
            'let x = A in let x = x ++ B in X x': '(let x A (let x (++ x B) (X x)))',
            'if p then X a else F b': '(if p (X a) (F b))',
            'sum a ++ b * 2 + min c': '(+ (* (sum (++ a b)) 2) (min c))',
            'product a / 2 % 3': '(% (/ (product a) 2) 3)',
            'a <: b :> c, d & e.f': '(<: a (:> b (, c (. (& d e) f))))',
        }
        for source, actual in zip(cases, self.parse_many([f'[{s}]' for s in cases])):
            self.assertEqual(actual, f'ok\n[{cases[source]}]', source)
        # Independent grammar categories: all ordinary binary operators associate left.
        levels = [['<=>'], ['=>'], ['||'], ['xor'], ['&&'], ['U', 'until'], ['W', 'weakuntil'],
                  ['=', '!=', '<', '>', '<=', '>=', 'in', 'not in'], ['+', '-'], ['*', '/', '%'],
                  ['<:'], [':>'], ['++', ','], ['--'], ['**'], ['.', '&']]
        ops = [(op, level) for level, group in enumerate(levels) for op in group]
        sources, wanted = [], []
        for a, pa in ops:
            for b, pb in ops:
                sources.append(f'[a {a} b {b} c]')
                tree = f'({b} ({a} a b) c)' if pa >= pb else f'({a} a ({b} b c))'
                wanted.append(f'ok\n[{tree}]')
        self.assertEqual(self.parse_many(sources), wanted)

    def test_modifiers_enums_initializers_attachment_and_layout(self):
        sources = []
        for mods in ['finalref finaltarget', 'finaltarget finalref', 'finalref finalref finaltarget',
                     'initial final finaltarget finalref']:
            for tail in ['-> T', ': Base']:
                sources.append(f'abstract Base -> T\nT\n{mods} ref {tail}\n')
        for source, out in zip(sources, self.parse_many(sources)):
            self.assertTrue(out.startswith('ok\n'), (source, out))
            mods = source.splitlines()[2].split(' ref ')[0].replace(' ', ',')
            self.assertIn(f'decl ref false {mods} ', out)
        source = ('enum Mode = Idle | Busy\n'
                  'machine\n  initial idle -[coin]-> busy --> idle\n'
                  '    assert [X busy]\n  busy\n  coin ?\n  value -> int = 2\n'
                  '[initially (machine.idle --> machine.busy)]\n')
        out = self.parse_many([source])[0]
        self.assertTrue(out.startswith('ok\n'), out)
        self.assertIn('(enum Mode Idle|Busy)', out)
        self.assertIn('assert[(X busy)]', out)
        self.assertIn('->int = 2', out)
        variants = [source, source.replace('\n', '\r\n'), '// Café\n' + source,
                    source.replace('\n', ' // comment\n\n')]
        self.assertEqual(len(set(self.parse_many(variants))), 1)
        for depth in [1, 2, 8, 16]:
            indented = '\n'.join('  ' * i + f'final node{i}' for i in range(depth))
            braced = ''.join(f'final node{i} {{ ' for i in range(depth)) + '}' * depth
            a, b = self.parse_many([indented, braced])
            self.assertTrue(a.startswith('ok\n'), a)
            self.assertEqual(a, b)

    def test_malformed_and_excluded_forms(self):
        malformed = ['[a -->]', '[a -[g] b]', '[never a between q]', '[a must b]',
                     '[all disj x; : A | x]', '[let x = A]', '[if a then b]',
                     '[X]', '[one x : A |]', 'enum E =', 'A\n  enum E = B',
                     'A\n\tinitial B', 'A\n  B\n C', 'assert a', '[!X a]',
                     '[always p && initially q]', 'initial\n  A', 'A\n: Base', 'A\n?', 'abstract\nA']
        unsupported = ['[alloy| x |]', '//# OPTIONS\nA', 'A -> string',
                       '[1.2]', 'A -> B ++ C', '<< minimize A >>', '["str"]', '`A\\B']
        for expected, sources in [('malformed', malformed), ('unsupported', unsupported)]:
            for source, out in zip(sources, self.parse_many(sources)):
                self.assertTrue(out.startswith(expected + '|'), (source, out))
        out = self.parse_many(['Café\r\n  [a / ]\r\n'])[0]
        self.assertEqual(out, 'malformed|behavioral.expression|parser|14|15|2|8')

    def test_qualified_super_tokens_and_spans(self):
        source='abstract Café\n  abstract Head\nx : Café.Head\n'
        variants=[source,source.replace('\n','\r\n'),'// heading\n'+source,
                  source.replace('Café.Head','Café /* path */ . Head')]
        for out in self.parse_many(variants):
            self.assertTrue(out.startswith('ok\n'),out)
            self.assertIn('Café.Head',out)
        for out in self.parse_many(['x : A.\n','x : A..B\n','x : A.\nB\n']):
            self.assertTrue(out.startswith('malformed|'),out)

    # [utest->req~compiler-behavioral-frontend~1]
    def test_filtered_aggregates(self):
        cases = {
            'sum v : VM where v.host = this | v.ram <= ram':
                '(<= (sum v VM where (= (. v host) this) | (. v ram)) ram)',
            'product v : VM where v.host = this | v.ram >= 1':
                '(>= (product v VM where (= (. v host) this) | (. v ram)) 1)',
            'sum v : VM where v.host = this | v.ram + 1 <= ram':
                '(<= (sum v VM where (= (. v host) this) | (+ (. v ram) 1)) ram)',
            'ram >= sum v : VM where v.host = this | v.ram':
                '(>= ram (sum v VM where (= (. v host) this) | (. v ram)))',
            'all s : Server | sum v : VM where v.host = s | v.ram <= s.ram':
                '(all s Server (<= (sum v VM where (= (. v host) s) | (. v ram)) (. s ram)))',
            'let total = sum v : VM where v.host = this | v.ram in total <= ram':
                '(let total (sum v VM where (= (. v host) this) | (. v ram)) (<= total ram))',
            'sum v : A ++ B where v in A && some v | v.x':
                '(sum v (++ A B) where (&& (in v A) (some v)) | (. v x))',
            '(sum v : A where some v | v.x) + 1 <= 10':
                '(<= (+ (sum v A where (some v) | (. v x)) 1) 10)',
            'sum v : A where some v | sum w : B where w = v | w.x = 0':
                '(= (sum v A where (some v) | (sum w B where (= w v) | (. w x))) 0)',
            'sum v : A where some v | (if v.x > 0 then v.x else 0) = 0':
                '(= (sum v A where (some v) | (if (> (. v x) 0) (. v x) 0)) 0)',
        }
        for source, actual in zip(cases, self.parse_many([f'[{s}]' for s in cases])):
            self.assertEqual(actual, f'ok\n[{cases[source]}]', source)
        # Contextual keyword `where` does not break declaration names, binder names, or unary sum/product.
        self.assertTrue(self.parse_many(['where ?\n[sum where = 0]\n'])[0].startswith('ok\n'))
        self.assertTrue(self.parse_many(['where *\n[sum where : where where some where | 1 = 0]\n'])[0].startswith('ok\n'))
        self.assertEqual(self.parse_many(['[sum a ++ b]'])[0], 'ok\n[(sum (++ a b))]')
        self.assertEqual(self.parse_many(['[product a]'])[0], 'ok\n[(product a)]')
        # Unparenthesized `if` in E16 comprehension body reports parser.precedence.
        self.assertTrue(self.parse_many(['[sum v : A where some v | if v.x > 0 then v.x else 0]'])[0]
                        .startswith('malformed|parser.precedence|'))
        for bad in ['[sum v : A | v.x]', '[sum v : A where some v]',
                    '[1 + sum v : A where some v | v.x]', '[sum all : A where some v | 1]']:
            self.assertTrue(self.parse_many([bad])[0].startswith('malformed|'), bad)

    def test_live_pinned_syntax_comparison(self):
        import pr113
        tools_file = os.environ.get('CLAFER_058_TOOLS')
        if not tools_file:
            raise RuntimeError('CLAFER_058_TOOLS is required; syntax comparison cannot skip')
        # Reuse receipt checks; later compiler errors still establish parsing only.
        loaded = pr113.load_tools(tools_file)
        exporter = loaded['exporter']
        oracle.write(self.output / 'reference-tools.json', loaded['tools'])
        positives = ['initial final A', 'finalref finaltarget r -> T\nT',
                     'finaltarget finalref r : Base\nabstract Base -> T\nT',
                     'finalref finalref r -> T\nT',
                     '[a --> b --> c]', '[a -[g]-> b -[h]->> c]',
                     '[all disj x; y : A | X (x = y)]', '[one x; y : A | x = y]',
                     '[if a then X b else F c]',
                     'A --> B\n  assert [X B]\nB', 'enum E = A | B',
                     '[s must follow p between q and r]', '[s must precede p after q]',
                     '[never p after q until r]', '[initially (sometime p)]',
                     '[sum a ++ b * 2 + min c]', '[a <: b :> c, d & e.f]',
                     'A\n[let x = A in X some x]',
                     'A\nB\n[let x = A ++ B in let x = x -- B in some x]',
                     'A\n[let x = 1 + 2 in x = 3]', 'A\n2..3 B\n  c\n  d']
        negatives = ['[a -->]', '[a -[g] b]', '[never a between q]', '[!X a]', '[if a then b]', 'A\n: B', 'A\n?', 'abstract\nB']
        observations = []
        for expected, sources in [(True, positives), (False, negatives)]:
            for source, ours in zip(sources, self.parse_many(sources)):
                path = self.output / f'reference-{len(observations)}.cfr'
                path.write_text(source)
                p = subprocess.run([str(exporter), str(path)], capture_output=True, text=True, timeout=30)
                path.with_suffix('.stdout').write_text(p.stdout)
                path.with_suffix('.stderr').write_text(p.stderr)
                self.assertEqual(p.returncode, 0, (source, p.stderr))
                ref = json.loads(p.stdout)
                parsed = ref['status'] != 'malformed' or 'ParseErr' not in ref.get('detail', '')
                observations.append({'source': source, 'ours': ours, 'reference_parsed': parsed,
                                     'status': ref['status'], 'expected': expected})
                self.assertEqual(parsed, expected, (source, ref))
                self.assertEqual(ours.startswith('ok\n'), expected, (source, ours))
        oracle.write(self.output / 'reference-comparison.json', observations)

    # [utest->req~compiler-behavioral-elaboration~1]
    def test_live_value_reference(self):
        # Preserve these historical value-resolution observations at their pin.
        import temporal
        loaded = temporal.load_tools(os.environ['CLAFER_TEMPORAL_TOOLS'])
        cases = [
            ('denominator', 'A ?\n[1 / (if some A then 1 else 0) = 1]',
             ['1.div[((some alive_c0_A) => 1 else 0)]'], None),
            ('restrictions', 'A *\n[(A <: A) = A]\n[(A :> A) = A]',
             ['alive_c0_A <: alive_c0_A', 'alive_c0_A :> alive_c0_A'], None),
            ('parent', 'abstract T\n  [some this.parent]\nP\n  a : T\nQ\n  b : T',
             ['@p_c0_a :> alive_c0_P', '@p_c0_b :> alive_c0_Q'], None),
            ('boolean', 'A ?\nB ?\n[if some A then B else some A]',
             ['(some alive_c0_A) => (some alive_c0_B) else (some alive_c0_A)'], None),
            # Preserve Haskell's semantic failures. These are accepted Alloy-like
            # collection compositions, not claims of successful Haskell agreement.
            ('collection', 'A\nB\n[some (if some A then A else B).parent]', [],
             "must not be 'TBoolean'"),
            ('empty', 'A\n[no noclafer.A]', [], "'noclafer' not found"),
        ]
        observations = []
        for name, source, snippets, failure in cases:
            path = self.output / f'value-reference-{name}.cfr'
            path.write_text(source)
            result = subprocess.run([str(loaded['exporter']), str(path)],
                                    capture_output=True, text=True, timeout=30)
            path.with_suffix('.stdout').write_text(result.stdout)
            path.with_suffix('.stderr').write_text(result.stderr)
            self.assertEqual(result.returncode, 0, result.stderr)
            reference = json.loads(result.stdout)
            self.assertTrue(self.parse_many([source])[0].startswith('ok\n'))
            if failure is None:
                self.assertEqual(reference['status'], 'captured', reference)
                for snippet in snippets:
                    self.assertIn(snippet, reference['alloy'])
            else:
                self.assertEqual(reference['status'], 'malformed', reference)
                self.assertIn('SemanticErr', reference['detail'])
                self.assertIn(failure, reference['detail'])
            observations.append({'source': source, 'reference_status': reference['status'],
                                 'expected_semantic_failure': failure})
        oracle.write(self.output / 'value-reference-comparison.json', observations)
