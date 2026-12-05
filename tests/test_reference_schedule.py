"""Check corpus coverage, isolation and failure propagation."""
from collections import Counter
from threading import Barrier, Lock
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts/oracles'))
from reference_schedule import EXCLUSIVE_CASES, run_corpus


# [utest->req~compiler-temporal-oracles~1]
class ReferenceScheduleTests(unittest.TestCase):
    def test_exclusive_cases_finish_before_parallel_cases(self):
        exclusive = sorted(EXCLUSIVE_CASES)
        names = ['ordinary-a', exclusive[0], 'ordinary-b', exclusive[1]]
        completed = []
        lock = Lock()
        barrier = Barrier(2, timeout=5)

        def run(case):
            name = case['id']
            if name in EXCLUSIVE_CASES:
                self.assertEqual(completed, exclusive[:exclusive.index(name)])
            else:
                self.assertTrue(EXCLUSIVE_CASES <= set(completed))
                barrier.wait()
            with lock:
                completed.append(name)
            return name, 'checked'

        result = run_corpus([{'id': name} for name in names], run, 2)
        self.assertEqual(Counter(completed), Counter(names))
        self.assertEqual(result, dict.fromkeys(names, 'checked'))

    def test_failures_remain_failures_in_both_phases(self):
        def fail(case):
            raise RuntimeError(case['id'])
        for name in ['ordinary', *sorted(EXCLUSIVE_CASES)]:
            with self.subTest(case=name), self.assertRaisesRegex(RuntimeError, name):
                run_corpus([{'id': name}], fail, 2)
