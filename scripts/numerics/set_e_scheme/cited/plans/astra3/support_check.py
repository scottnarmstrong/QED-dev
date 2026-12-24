"""Read only the f3b/f3e label data. Inspect potentially low-degree terms.
No imports of project code. Line numbers start at zero here.
"""
from pathlib import Path
import ast, re, json
from collections import defaultdict
root = Path(__file__).resolve().parents[2]
qed = root / 'wt/verify/QED/ThreeLoopE'
data = root / 'plans/dcompB/data'

def completed(f):
    # e is the mirror of b in the campaign's target. Convert e back to b slots.
    target = {}
    for chunk in (0, 1):
        src = (qed / ('SetECertF3bData%d.lean'%chunk)).read_text()
        for i, body in re.findall(r'def f3bTarget_(\d+)[^\n]+:=\s*(.*?)(?=\n\n)',src,re.S):
            plain = re.sub(r'\.negSucc\s+(\d+)', lambda m:str(-1-int(m[1])),body)
            target[int(i)] = ast.literal_eval(re.sub(r'\.ofNat\s+','',plain))
    assert set(target)==set(range(11))
    a = defaultdict(lambda: defaultdict(int))
    def add(k,v):
        for i,x in enumerate(v):
            a[tuple(k)][i] += x
    for t in target.values():
        for k,v in t:
            add(k,v)
    for k,v in json.loads((data/('f3%s_completion.json'%f)).read_text())['completion']:
        if f=='e':
            k = [k[i] for i in [2,0,1,6,5,3,4,8,7]]
        add(k,v)
    return {k:tuple(v[i] for i in range(1+max(v))) for k,v in a.items() if any(v.values())}

L = completed('b')
E = completed('e')
assert L==E
nu = tuple(map(max,zip(*L)))
print('completed f3b and mirrored f3e agree.',len(L),'labels. parent',nu)

# t=z^2. Photon/electron coordinates of 0 are t^-1,1,1.
# Those of 1 are t^(-2r),t^-r. Those of 2 are t^u,t^u.
# u=1 adds the *hard* UV block A; r=2 adds E.
import sympy as sp
z,d = sp.symbols('z d')
aa,bb,cc,ap,bp,cp,ab,ac,bc=sp.symbols('aa bb cc ap bp cp ab ac bc')
assert nu==(1,1,1,2,2,3,2,0,0)
for u in (0,1):
    for r in (1,2):
        # Orders in z. The scale of photon i's loop momentum is z^w_i.
        a,b,c=z,z**(2*r),z**(-u)
        D0,D1,D2=a*a*aa,b*b*bb,c*c*cc
        D3,D5=D0-2*a*ap,D1-2*b*bp
        D4=D3+D5+2*a*b*ab
        D6=D5+D2-2*c*cp+2*b*c*bc
        D7=D0+D2+2*a*c*ac
        D8=D1+D2+2*b*c*bc
        D=D0,D1,D2,D3,D4,D5,D6,D7,D8
        base=2*(1-r+u)
        w=(2,4*r,-2*u,1,1,2*r,-2*u,-2*u,-2*u)
        cand=[n for n in L if base+sum(y*(x-e) for y,x,e in zip(w,nu,n))<=0]
        def term(n):
            poly=sum(d**i*v for i,v in enumerate(L[n]))
            return z**base*poly*sp.prod(q**(x-e) for q,x,e in zip(D,nu,n))
        def low(expr):
            return sum(q for q in sp.Add.make_args(sp.expand(expr)) if q.as_powers_dict().get(z,0)<=0)
        result=low(sum(term(n) for n in cand))
        print('hard UV',u,'nested',r-1,'candidates',len(cand),'sum at nonpositive powers of z:',result)
        assert result==0
        if cand:
            assert low(term(cand[0]))!=0
            print('deleting one candidate breaks this zero')
