import subprocess, multiprocessing as mp, sys
from flint import fmpq
pts = [fmpq(37, 10) + fmpq(k, 13) for k in range(48)]
pts = [p for p in pts if p.q != 1]
def run(p):
    out = subprocess.run(['QED-he6/venv/bin/python', 'ct_at_d.py', '%d/%d' % (p.p, p.q)], capture_output=True, text=True).stdout
    return '%s %s' % (p, out.strip().splitlines()[-1])
if __name__ == '__main__':
    with mp.get_context('fork').Pool(8) as pool:
        res = pool.map(run, pts)
    open('ct_many.out', 'w').write('\n'.join(res) + '\n')
