"""Read the proved values hpl_*_at_one and build the entries of the HPLCert tables."""
import re,glob,itertools,sys
from fractions import Fraction
import sympy as sp
from pathlib import Path
D=str(Path(__file__).resolve().parents[3]/'QED'/'Polylog')+'/'
vals={}
for f in sorted(glob.glob(D+'HPL*.lean')):
    if 'HPLCert' in f: continue
    T=open(f).read()
    for m in re.finditer(r'theorem (hpl_(?:(?:zero|one|negOne)_)+at_one)\s*:\s*hpl \[(.*?)\] 1 =\s*(.*?) :=',T,re.S):
        vals[tuple(m[2].split(', '))]=(m[1],' '.join(m[3].split()),f.split('/')[-1][:-5])
P,L,Z3,Z5,A4,A5=sp.symbols('P L Z3 Z5 A4 A5'); pi=sp.Symbol('pi')
def parse(s):
    s=s.replace('Li 4 (1 / 2)','A4').replace('Li 5 (1 / 2)','A5').replace('Li 3 (1 / 2)','LI3')
    s=s.replace('log 2','L').replace('zeta3','Z3').replace('zeta5','Z5').replace('π','pi').replace('^','**')
    e=eval(re.sub(r'(?<![\w.])(\d+)(?![\w.])',r'sp.Integer(\1)',s),{'sp':sp,'L':L,'Z3':Z3,'Z5':Z5,'A4':A4,'A5':A5,'pi':pi,
       'LI3':sp.Rational(7,8)*Z3-pi**2*L/12+L**3/6})
    return sp.Poly(sp.expand(e),L,pi,Z3,Z5,A4,A5)
def data(s):
    r=[]
    for mon,c in parse(s).terms():
        l,p,a,b,c4,c5=mon
        assert p%2==0
        if c==0: continue
        r.append((2**l*3**(p//2)*5**a*7**b*11**c4*13**c5,int(c.p),int(c.q)))
    return sorted(r)
def build():
    """Return the proved values and the table entries as (weight, first letter, Lean text)."""
    ch={'zero':'0','one':'1','negOne':'m'}
    n0=('zero',)*5
    out=[]
    LET=['zero','one','negOne']
    def nm(w): return 'hplCertT_'+''.join(ch[a] for a in w)
    for n in range(5,0,-1):
        for w in itertools.product(LET,repeat=n):
            if w[0]=='one': continue
            if w==n0: d=[]; th='hplCert_zero5'
            else: d=data(vals[w][1]); th=vals[w][0]
            if w==('negOne','one','one'): th='(hpl_negOne_one_one_at_one.trans Li_three_one_half)'
            ds='['+', '.join(f'({k}, ⟨{a}, {b-1}⟩)' for k,a,b in d)+']'
            kids=' .empty .empty .empty' if n==5 else ' '+' '.join(nm(w+(a,)) for a in LET)
            if n==4: kids='\n   '+kids
            line=f'def {nm(w)} : HplCertTab [{", ".join(w)}] :=\n  .node {ds}\n    (by {"hpl_cert_val "+th if d else "simp ["+th+"]"}){kids}\n'
            if any(len(l)>100 for l in line.split('\n') if 'hpl_cert_val' in l): line=line.replace('_one_half))','_one_half))\n   ')
            for l in line.split('\n'):
                if len(l)>100:
                    k=l.rfind(', (',0,97)+1
                    line=line.replace(l,l[:k]+'\n    '+l[k+1:])
            out.append((n,w[0],line))
    return vals,out
