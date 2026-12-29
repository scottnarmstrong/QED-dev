"""join.py LIST.ix ENDS.json[,ENDS2.json] BOUNDS_DIR[,DIR2] OUT.json [KNOWN_LIST.ix KNOWN_DATA.json ...]: the input `data` of function_files.py from the results of ends_search.py and bounds_search.py.
Functions with the same label (host, powers, numerator) in a known set take over the certificates of that set. Prints what no theorem of the library covers: these functions are written with "missing"."""
import sys,json,os,re
from fractions import Fraction as Fr
from math import lcm
A=sys.argv[1:]; rd=lambda p:[l.split() for l in open(p) if l.strip() and l[0]!='#']; lab=lambda t:(t[2],t[6],t[4],t[7] if t[4]!='0' else ''); KN={}
for p,d in zip(A[4::2],A[5::2]):
    D={x['id']:x for x in json.load(open(d))['functions']}
    for t in rd(p): KN.setdefault(lab(t),D[int(t[0])])
E={x['id']:x for f in A[1].split(',') for x in json.load(open(f))}
def bound(i,kind):
    """the first folder with a bound that a theorem covers; the folders of rho_bounds.py have the light bounds of functions with a numerator"""
    last=None
    for B in A[2].split(','):
        f=B.rstrip('/')+'/%d'%i
        if not os.path.exists(f+'.json'): continue
        o=json.load(open(f+'.json'))
        if 'method' not in o:
            if not o['ok']: last=last or 'none'; continue
            x=open(f+'.txt').read()
            if kind=='Q': x=re.sub(r'\n      \((\.(?:mono|rep \[[-\d, ]*\] \[[-\d, ]*\])), (\.(?:mono|rep \[[-\d, ]*\] \[[-\d, ]*\]))\),',r'\n      ⟨\1, \2⟩,',x); assert '(.' not in x
            if kind=='Q':      # region by region (square_regions.py)
                g=json.load(open(f+'.regions.json')); assert g['B']==o['B'],i; return dict(method='square',text=x,parts={k:g[k] for k in ('on','bs','pw','table','numbers')},regions=[re.sub(r'\n      \((\.(?:mono|rep \[[-\d, ]*\] \[[-\d, ]*\])), (\.(?:mono|rep \[[-\d, ]*\] \[[-\d, ]*\]))\),',r'\n      ⟨\1, \2⟩,',y) for y in g['regions']]),None
            if o.get('exchanged',False)!=('exchanged' in E[i]['far']): sys.exit('function %d: the bound of rho_bounds.py and the family have v and w in different order (EXCHANGED=%d)'%(i,i))
            return dict(method='one',text=x),None
        if o['method'] in ('shell','edge','num','shift','num shift'): return dict(method=o['method'],text=open(f+'.txt').read(),**{k:v for k,v in (o['data'] or {}).items() if k in ('c','pair')}),None
        last=o['method']
    return None,last or 'not computed'
def group(c,g,D,f=1): return [[w*D//c[0],[[a,f*x] for a,x in zip(l,cs)]] for l,cs,_,w in c[2][g]]
def both(c,gs,D,f=1):
    """the circuits of the two copies of a form in one list"""
    d={}
    for g in gs:
        for w,l in group(c,g,D,f): d[str(l)]=(d.get(str(l),(0,))[0]+w,l)
    return [list(x) for x in d.values()]
def ends(e):
    miss=[]; s=e['shell_cert']; sh=ed=None; ex='exchanged' in e['far']      # exchanged: the further family has the numerator 2 w.v
    if e['kind']=='Q':      # (v.w)^2, by the paper form of the circuits: each form in two copies
        if e['shell']!='paper A' or e['far']!='paper': return None,None,None,['square: '+e['shell']+', '+e['far']]
        r=Fr(e['far_rate']); c=e['far_cert']; k=int(r>0); D=c[0]; return dict(D=s[0],up=s[0]//4,v=both(s,(0,2),s[0],2),w=both(s,(1,3),s[0])),None,dict(form='square',rate=int(16*r),D=D,R=group(c,0,D) if k else [],v=both(c,(k,k+2),D,2),w=both(c,(k+1,k+3),D)),[]
    if e['shell']=='A': sh=dict(D=s[0],up=s[0]//4,v=group(s,int(ex),s[0],2) if e['kind']=='C' else [],w=group(s,int(not ex),s[0]) if e['kind']=='C' else [])
    elif e['shell']=='B': ed=dict(D=s[0],lines=[[w,l[0]] for l,_,_,w in s[2][0]])
    else: miss.append('shell: '+e['shell'])
    c=e['far_cert']; r=Fr(e['far_rate'] or 0); x=dict(form=e['far'],rate=int(16*r)) if (16*r).denominator==1 else None; k=int(r>0)
    if e['far']=='plain': x.update(D=c[0],R=group(c,0,c[0]) if k else [])
    elif e['far']=='num': c=c[0]; x.update(D=c[0],R=group(c,0,c[0]) if k else [],v=group(c,k,c[0],2),w=group(c,k+1,c[0]))
    elif e['far'][:4]=='prod':
        c,d,i,q,cc,a,b=c; D=lcm(c[0],d[0]); k1=int(r+1-Fr(q)>0); v,w=(k+1,k) if ex else (k,k+1); a,b=(b,a) if ex else (a,b)
        x.update(form='prod',D=D,R=group(c,0,D) if k else [],v=group(c,v,D,2),w=group(c,w,D),R1=group(d,0,D) if k1 else [],line=i,r=int(Fr(q)*D),factor=2*cc,a=2*a,b=b,**(dict(exchanged=True) if ex else {}))
    elif e['far']=='grow': c,q,a,b=c; D=c[0]; x.update(D=D,g=int(Fr(q)*D),a=2*a,b=b,v=group(c,0,D,2),w=group(c,1,D),cc=group(c,2,D),cw=group(c,3,D),vc=group(c,4,D))
    elif e['far']=='const': x=dict(form='const',rate=0)
    else: miss.append('infinity: '+e['far'])
    return sh,ed,x,miss
R=[]; M=[]; known=0
for t in rd(A[0]):
    i=int(t[0])
    kn=KN.get(lab(t)); known+=kn is not None
    if kn and kn['bound']: R.append(dict(kn,id=i)); continue
    sh,ed,x,miss=(kn['shell'],kn['edge'],kn['far'],[]) if kn else ends(E[i])
    b,why=bound(i,t[4])
    if why: miss.append('bound: '+why)
    r=dict(id=i,shell=sh,edge=ed,far=x,bound=b)
    if miss: r['missing']=miss; M.append((i,E[i]['key'],miss))
    R.append(r)
json.dump(dict(functions=R),open(A[3],'w')); print('functions',len(R),'known from another set',known,'new',len(R)-known,'not covered',len(M))
for m in M: print(*m)
