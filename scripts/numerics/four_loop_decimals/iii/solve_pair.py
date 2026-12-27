"""The exact solution of a pair (family, massive photon), from the repository alone.

usage: solve_pair.py TAG     TAG = family and photon, for example h0; writes sol/TAG.sol

  relations.py   integrations by parts, vanishing sectors, target            ibp/TAG.in
  symmetries.py  pairs of equal integrals                                    ibp/TAG.sym
  lap3.cpp       which relations are needed (elimination modulo a prime)     ibp/TAG.eq
  cert.py        exact elimination over Z[d, T], with a check of the result  sol/TAG.wire
  low.py         the solution modulo (d - 4)^9                               sol/TAG.sol
Needs a C++ compiler (CXX in the environment, default g++).
"""
import os, subprocess, sys
import paths

# integrals which stay as masters where this is possible; without an entry the order of cert.py decides
MASTERS = {'a1': '121110110', 'c1': '121111110,120111020,110111020', 'd2': '012111100,012101100'}
POINT = '2305843009213693951 1234567890123 987654321987\n'     # prime, d, T


def main(tag):
    run = lambda s, *a, **k: subprocess.run([sys.executable, str(paths.HERE / s), *map(str, a)], check=True, **k)
    base = paths.IBP / tag
    lap = paths.WORK / 'lap3'
    if not lap.exists():
        subprocess.run([os.environ.get('CXX', 'g++'), '-O2', '-std=c++17', '-o', str(lap), str(paths.HERE / 'lap3.cpp')], check=True)

    def find():
        with open(f'{base}.find', 'w') as out:
            subprocess.run([str(lap), f'{base}.in', 'find', '0', '0', f'{base}.eq'], input=POINT, text=True, stdout=out, check=True)
    run('relations.py', tag[0], tag[1])
    run('symmetries.py', tag)
    find()
    run('want.py', tag)              # the derivatives of the masters in T are wanted too
    find()
    env = {**os.environ, 'MASTERS': MASTERS.get(tag, '')}
    run('cert.py', base, paths.SOL / (tag + '.wire'), env=env)
    run('low.py', paths.SOL / (tag + '.wire'), 9, paths.SOL / (tag + '.sol'))


main(sys.argv[1])
