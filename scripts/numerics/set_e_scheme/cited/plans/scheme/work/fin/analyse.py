"""usage: analyse.py [sum]   without 'sum' only the error analysis is printed"""
import re,sys,math
U=64.; P=2.802738498
def rd(fn):
    out={}; tag=None; last=None
    try: L=open(fn).read().split('\n')
    except FileNotFoundError: return out
    for l in L:
        m=re.match(r'RM (\d+) RQ (\d+)',l)
        if m: tag=m.groups()
        m=re.match(r'(\w+)\.txt N=2\^(\d+) x (\d+)\s+value (\S+) \+- (\S+)\s+rms (\S+)\s+largest single weight (\S+)',l)
        if m:
            k=m[1] if tag is None else (tag,m[1]); 
            if k in out: k=k+'#2' if tag is None else k
            last=out[k]=dict(lg=int(m[2]),K=int(m[3]),v=float(m[4]),e=float(m[5]),rms=float(m[6]),mx=float(m[7])); last['mc']=last['rms']/math.sqrt(last['K']*2**last['lg'])
        m=re.search(r'largest samples: 1: (\S+) 4: (\S+) 16: (\S+) 32: (\S+)',l)
        if m: last['cut']=[float(x) for x in m.groups()]
    return out
A,M,T,C,PI=map(rd,('out_20.txt','out_M.txt','out_T.txt','out_C.txt','out_P.txt')); F='abcdefghij'
print('units 64 fin f.  A | M | T: value, shift error, MC error, largest sample/K'); chi=0;dof=0; pull=[]
for f in F:
    r=[X.get('T_'+f) for X in (A,M,T)]
    print(f,' | '.join('%9.4f %.4f %.4f %.4f rms %.0f'%(q['v'],q['e'],q['mc'],q['mx']/q['K'],q['rms']) if q else '-' for q in r),'  cuts-v:',[round(c-r[2]['v'],3) for c in r[2]['cut']] if r[2] else '')
    r=[q for q in r if q]; w=[1/q['e']**2 for q in r]; m=sum(q['v']*x for q,x in zip(r,w))/sum(w); c=sum((q['v']-m)**2*x for q,x in zip(r,w)); chi+=c; dof+=len(r)-1; pull.append((f,round(c,2)))
print('chi2',round(chi,2),'dof',dof,pull); lam=max(1,math.sqrt(chi/max(dof,1)))
w=0;cm=0
for f in F:
    r=[X.get('T_'+f) for X in (A,M,T)]; r=[q for q in r if q]; ww=[1/q['mc']**2 for q in r]; m=sum(q['v']*x for q,x in zip(r,ww))/sum(ww); cm+=sum((q['v']-m)**2*x for q,x in zip(r,ww))
print('chi2 with MC errors',round(cm,2)); lamc=max(1,math.sqrt(cm/max(dof,1)))
if 'T_b' in M and 'T_e' in M:
    for a,b in ('be','df'):
        for n,X in (('A',A),('M',M),('T',T)):
            if 'T_'+a in X and 'T_'+b in X: d=X['T_'+a]['v']-X['T_'+b]['v']; e=math.hypot(X['T_'+a]['e'],X['T_'+b]['e']); print('mirror',a,b,n,'%.4f +- %.4f'%(d,e))
print('pilots',{k:(q['v'],q['e'],q['mc']) for k,q in PI.items()})
if 'Tp_c' in PI and 'T_c' in M: d=M['T_c']['v']-PI['Tp_c']['v']; print('f3c sharp-pilot fin: %.6f +- %.6f  expected 0.515591'%(d/U,math.hypot(M['T_c']['e'],PI['Tp_c']['e'])/U))
if 'L_j' in PI and 'T_j' in M: d=M['T_j']['v']-PI['L_j']['v']; print('f3j sharp-pilot fin: %.6f +- %.6f  expected -2.764713'%(d/U,math.hypot(M['T_j']['e'],PI['L_j']['e'])/U))
M2=rd('out_M2.txt')
if len(sys.argv)>1:
    val={};er={};sm={}
    for f in F:
        q=M2.get('T_'+f) if f in 'cei' else M['T_'+f]
        val[f]=q['v']; er[f]=max(2*q['mc'],q['e']) if f in 'cei' else 1.46*q['mc']; sm[f]=q['e']
    print('RULE TABLE (fin f = value/64)')
    for f in F: print(f' f3{f}  {val[f]/U:.6f} +- {er[f]/U:.6f}   (shift error {sm[f]/U:.6f})   64 fin = {val[f]:.4f}')
    S=sum(val.values())/U; s=math.sqrt(sum(x*x for x in er.values()))/U; s0=math.sqrt(sum(x*x for x in sm.values()))/U
    print('SUM %.6f +- %.6f (shift errors %.6f)  prediction %.6f  difference %.6f = %.2f sigma (%.2f with shift errors)'%(S,s,s0,P,S-P,(S-P)/s,(S-P)/s0))
    for n,X in (('A',A),('M',M),('T',T)): S=sum(X['T_'+f]['v'] for f in F)/U; e=1.46*math.sqrt(sum(X['T_'+f]['mc']**2 for f in F))/U; print('for comparison, run',n,'alone: %.6f +- %.6f'%(S,e))
    for t in sorted({k[0] for k in C}):
        r=[(C[t,'T_'+f]['v']-A['T_'+f]['v'])/U for f in F if (t,'T_'+f) in C]; print('cutoff RM,RQ',t,'n',len(r),'change of sum %.6f'%sum(r),[round(x,5) for x in r])
