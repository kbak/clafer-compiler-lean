"""Keep expensive reference assertions outside concurrent corpus queries."""
from concurrent.futures import ThreadPoolExecutor


EXCLUSIVE_CASES = {'tmp_betweenand01', 'tmp_final_inherited_reference'}


# [utest->req~compiler-temporal-oracles~1]
def run_corpus(cases, run, workers):
    exclusive = [case for case in cases if case['id'] in EXCLUSIVE_CASES]
    remaining = [case for case in cases if case['id'] not in EXCLUSIVE_CASES]
    results = dict(map(run, exclusive))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        results.update(pool.map(run, remaining))
    return results
