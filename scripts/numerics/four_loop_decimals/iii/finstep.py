"""The 34 Lean files of the finite step of group III, from the beginning.

usage: finstep.py [PROCESSES]      default 4; writes QED_OUT/FinStep

  solve_pair.py          the solutions of the 19 pairs           (only those which are missing in
  rows.py                the solutions of the single labels       QED_WORK/sol, one after the other)
  finstep_data.py        the exact data in one file
  finstep_values.py      the reductions and the multipliers modulo 6 primes at 140 values of T
  finstep_exact.py       the exact rational functions of T
  finstep_lean.py        Red, Slopes, Lev, Pairs, Check0, ..., Check18, CheckV
  finstep_certs.py       CtRow, PairCert0, ..., PairCert7, PairCerts
Values in QED_WORK/finstep are used again. After a change of the solutions delete this folder.
"""
import concurrent.futures, subprocess, sys, time
import paths
from finstep_data import ROWS, TAGS


def run(script, *args):
    subprocess.run([sys.executable, str(paths.HERE / f'{script}.py'), *map(str, args)], check=True, stdout=subprocess.DEVNULL)


def missing():
    for tag in TAGS:
        if not (paths.SOL / f'{tag}.sol').exists():
            yield 'solve_pair', tag
    for tag in ROWS.values():
        for g in sorted((paths.SRC / f'Rows{tag.upper()}').glob('G*')):
            if len(list(g.glob('L[0-9m]*.lean'))) > len(list(paths.SOL.glob(f'{tag}_{g.name}/*.pkl'))):
                yield 'rows', tag, g.name


def main():
    n, begin = int(sys.argv[1]) if len(sys.argv) > 1 else 4, time.time()
    said = lambda x: print(x, f'{time.time() - begin:.0f} s', flush=True)
    for job in missing():
        run(*job)
        said(' '.join(job))
    steps = [[('data',)], [('values', 'plan')],
             [('values', p, i, i + 10) for p in range(6) for i in range(0, 140, 10)],
             [('exact', 'rows')] + [('exact', 'nu', *['V', *range(90, -1, -1)][i::12]) for i in range(12)],
             [('lean',)], [('certs',)]]
    with concurrent.futures.ThreadPoolExecutor(n) as pool:
        for jobs in steps:
            list(pool.map(lambda job: run('finstep_' + job[0], *job[1:]), jobs))
            said(' '.join(map(str, jobs[0])))


main()
