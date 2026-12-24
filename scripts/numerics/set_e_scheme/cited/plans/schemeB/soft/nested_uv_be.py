"""Run inside a copy of the laptop's sharp/: f3b forests {D,B,..} against {D,E,B,..} (f3e: {D,A,..} against {D,E,A,..}) at random points: values and exponents. usage: nested_uv_be.py b|e d"""
import sys,os; sys.path.insert(0,'.'); x,d=sys.argv[1:3]; os.environ['DIMD']=d; sys.argv=['scan.py',x,'0','0/1']
import scan as Z
el=Z.e; L=Z.f.L; X='B' if x=='b' else 'A'; Y='A' if x=='b' else 'B'
print('f3'+x,'d',d,{k:(v.kind,tuple(sorted(v.set))) for k,v in el.items()})
def val(names,seed):
    t=tuple(el[c] for c in names); g={}
    for v,ser,ph,ul in Z.pieces(t,[0]*9,seed): g[(v,ph)]=(g.get((v,ph),0)+ser[0])%Z.P
    return {k:v for k,v in g.items() if v}
F=Z.names
def key(s): return next(z for z in F if sorted(z)==sorted(s))
for s in (X+'D',X+Y+'D','D',Y+'D'):
    r=[]
    for seed in (1,2,3):
        a,b=val(key(s),seed),val(key(s+'E'),seed); r.append((a==b,len(a),len(b)))
    print('  {%s} = {%s}:'%(','.join(s),','.join(s+'E')),r)
print('  raw order (cut 2 / cut 12; None = the leading coefficient vanishes):',{s:[(r[0] if (r:=Z.tseries(Z.f,tuple(el[c] for c in s),[0]*9,1,-z)) else None) for z in (0,10)] for s in ('D','D'+X,'D'+X+'E','D'+Y,'DE')})
