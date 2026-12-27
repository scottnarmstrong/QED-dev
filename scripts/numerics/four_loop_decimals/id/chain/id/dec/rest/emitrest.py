"""Writes Num/Rel/StillMoves*, StillCerts*; arguments: data file, name, certificate numbers."""
import sys,json,os,itertools; sys.dont_write_bytecode=True
D='@W@/id/dec/'; OUTDIR=os.environ.get('REST_OUT','@W@/repo/QED/FourLoop/SetOneD/Num/Rel/')
DATA,NAME,IDX=sys.argv[1],sys.argv[2],[int(x) for x in sys.argv[3:]]
A=json.load(open(D+'pilot/all.json')); R=json.load(open(DATA)); KS=(0,2,4,7,11,17,27); assert {s['k'] for s in R['sectors']}<=set(KS)
A['sectors']=[s for s in A['sectors'] if s['k'] in KS]; S={s['k']:s for s in A['sectors']}
for s in R['sectors']: assert s['lines']==S[s['k']]['lines'] and s['aux']==S[s['k']]['aux']
A['routes']=R['routes']
src=open(D+'relations/emit.py').read()
def rep(a,b,n=1):
    global src
    assert src.count(a)>=1 and (n is None or src.count(a)==n),(a,src.count(a)); src=src.replace(a,b)
rep("ALL=json.load(open(ROOT+'pilot/all.json'))","ALL=REST_ALL"); rep("OUT='@W@/repo/QED/FourLoop/SetOneD/Num/Rel/'","OUT=REST_OUT")
rep("ZW={z['route']:z for z in json.load(open(ROOT+'pilot/zero_w.json'))}","ZW=REST_ZW"); rep("(0,1):l[1]}","(0,1):0*l[1]}")
rep("if l[1] or l[2]:","if l[2]:"); rep('prob.','stillProb.',None); rep('(Stp prob)','(Stp stillProb)',None); rep("files('Moves','Sectors'","files('Moves','StillSectors'")
body,main=src.split("if __name__=='__main__':\n")
G=dict(REST_ALL=A,REST_OUT=OUTDIR,REST_ZW={},__name__='emit'); exec(compile(body,'emit','exec'),G)
SEC,nl,var,conv,mat,checkform,solve=[G[x] for x in ('SEC','nl','var','conv','mat','checkform','solve')]
def fill(k,I,v):
    k2,mp=v; aux=SEC[k]['aux']; aux2=SEC[k2]['aux']; n=nl(k); n2=nl(k2); mp=[list(x) if x else None for x in mp]; ext=[h for h in range(n,9) if aux[h-n][1]==3]; src_=[None]*n2
    for h in I: src_[mp[h][1][0][0]]=h
    for M in solve([SEC[k2]['lines'][b][1] for b in range(n2)],[SEC[k]['lines'][src_[b]][1] for b in range(n2)],1):
        if any(x.denominator!=1 for r in M for x in r): continue
        M=[[int(x) for x in r] for r in M]; pl=lambda u:[sum(u[a]*M[a][j] for a in range(4)) for j in range(4)]
        import sympy as sp
        Mi=sp.Matrix(M).inv(); q=[list(x) if x else [1,[]] for x in mp]
        for h in ext:
            u=aux[h-n][0]; q[h]=[1,[[n2+aux2.index([a,3]),[[0,0,int(Mi[u,a])]]] for a in range(3) if Mi[u,a]]]; assert Mi[u,3]==0
        V2=[var(k2,b) for b in range(9)]; Ms=[mat((0,0,pl(x[2]),pl(x[3]))) for x in V2]
        try:
            for h in range(9):
                w=var(k,h)
                if h in I: continue
                checkform(mat(w),w[0],conv(k,h,k2,*q[h]),Ms,[x[0] for x in V2])
        except AssertionError: continue
        return [k2,q]
    raise Exception(('fill',k,I))
def zero(k,I):
    ln=SEC[k]['lines']; n=len(ln); rk=lambda vs:__import__('sympy').Matrix(vs).rank()
    for w in itertools.product((0,1,-1),repeat=3):
        if not any(w): continue
        dot=[sum(a*b for a,b in zip(l[1],w)) for l in ln]; c=[h for h in I if dot[h]]
        if len(c)>1 or (c and ln[c[0]][0]): continue
        for i in (c or [h for h in range(n) if dot[h] and h not in I]):
            J=[h for h in range(n) if not dot[h]]
            if rk([ln[j][1][:3] for j in [i]+J])==3: return dict(sector=k,lines=list(I),i=i,g=sorted([i]+J),w=list(w)+[0])
    raise Exception(('zero',k,I))
RT=G['RT']; RT.clear()
for m,(k,I,t,v) in enumerate(R['routes']):
    if v is None: RT[k,tuple(I),t]=(m,None); G['ZW'][m]=zero(k,I)
    else: RT[k,tuple(I),t]=(m,fill(k,I,v))
ORDER=G['ORDER']; use=[R['certs'][i] for i in IDX]; ns={n for c in use for n,_ in c['mult']}
rel=[[n,(['ibp',t[1],t[2],ORDER.index(tuple(t[3]))] if t[0]=='ibp' else t),h] for n,t,h in R['relations'] if n in ns]
rel=[[n,t,h] for n,t,h in rel]; tmp=os.environ.get('TMPDIR','.')+'/rest_%s.json'%NAME
json.dump(dict(relations=rel,certs=use),open(tmp,'w')); sys.argv=['emit.py','rel',tmp,NAME]; G['sys'].argv=sys.argv
exec(compile("if True:\n"+main,'emit-main','exec'),G)
json.dump([[c['name'],[(G['key'](k,e),sorted(p.items())) for k,e,p in G['CS'][j][1]]] for j,c in enumerate(use)],open(tmp.replace('.json','_E.json'),'w'),default=str)
import re,glob
for f in glob.glob(OUTDIR+NAME+'Certs*.lean'):
    s=open(f).read(); s=re.sub(r'\b%s([ETSC]\d)'%NAME,lambda m:NAME[0].lower()+NAME[1:]+m.group(1),s); open(f,'w').write(s)
for f in glob.glob(OUTDIR+NAME+'Certs*.lean')+glob.glob(OUTDIR+NAME+'Moves*.lean'):
    s=open(f).read(); s=re.sub(r'^((?:namespace|end) QED\.FourLoop\.QuenchedLoop\.Num\.Rel)$',r'\1.'+NAME,s,flags=re.M); open(f,'w').write(s)
