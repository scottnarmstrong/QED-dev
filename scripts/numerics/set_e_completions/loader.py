"""d-dependent scaleless completions of set (e).  No dependencies.
completion(fam): {label (9 exponents of Kira D1..D9): [c0, c1, ...]} with coefficient sum c_i d^i.
Identity (pointwise, every integer d >= 4, tr 1 = 4):
  sum_j [Y_j - (d-1)^2 T1_j]/den_j = target(d) + completion(d);  at d = 4 this is 48 * sum_j seCovNumerator/seCovDenominator.
"""
import json, os
_D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'data')
def completion(fam):
    fam=fam if fam.startswith('f3') else 'f3'+fam
    return {tuple(n):c for n,c in json.load(open(f'{_D}/{fam}_completion.json'))['completion']}
def at(fam,d):
    o={n:sum(x*d**i for i,x in enumerate(c)) for n,c in completion(fam).items()}
    return {n:v for n,v in o.items() if v}
