"""Rows with one denominator (rows.json); runs two/check2.py."""
import json,runpy
from math import gcd
N=runpy.run_path('@W@/id/dec/two/check2.py'); three=N['three']; assert N['ok']; one=N['o1']
out=[]; pj=lambda p:[[int(a),int(b),int(c)] for (a,b),c in sorted(p.to_dict().items())]
for w,v in zip((1,2,3),three):
    H=one
    for x in v.values(): H=H*(x.m//H.gcd(x.m))
    o=[]; g=0
    E={l:x.n*(H//x.m) for l,x in v.items()}
    for p in [H,*E.values()]:
        for c in p.to_dict().values(): g=gcd(g,int(c))
    H=H//g; E={l:p//g for l,p in E.items()}
    s0=sum(c for c in H.to_dict().values())
    if s0<0: H=-H; E={l:-p for l,p in E.items()}
    print(w,'Q =',H.factor(),'terms',[(l,len(p.to_dict())) for l,p in sorted(E.items())],'bits',max(abs(int(c)).bit_length() for p in E.values() for c in p.to_dict().values()))
    out.append([w,pj(H),[[k,list(e),pj(p)] for (k,e),p in sorted(E.items())]])
json.dump(out,open('@W@/id/dec/two1/rows.json','w'))
