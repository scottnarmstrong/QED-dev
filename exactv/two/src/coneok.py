"""literal transcription of masks, grpOK, coneOK (SetEThmRChk.lean) on the exported files; reads only cones_<x>.json and the data JSON; shares no code with cone.py"""
import json,sys,os
AT=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')
def run(K,J):
    R=J['rays']; T=J['terms']; nT=len(T); nP=len(J['P'])
    pc=lambda r,e:r['oP'][e[0]]-r['oP'][e[1]]
    flat=lambda r,X:any(pc(r,e)<0 for e in X['ex'])
    def masks(l):
        if not l: return []
        if len(l)==1: return l[0]['ms']
        return [a&b for a,b in zip(l[0]['ms'],masks(l[1:]))]
    def grpOK(rs,g):
        for r in rs:
            X=T[g[0]]; f=flat(r,X)
            if not all(flat(r,T[i])==f and r['oP'][T[i]['u']]==r['oP'][X['u']] for i in g): return False
            if not f and sorted(i for c in r['cls'] if all(z in g for z in c) for i in c)!=sorted(g): return False
        return True
    def coneOK(c):
        if not all(i<len(R) for i in c['rs']): return False
        rs=[R[i] for i in c['rs']]; M=masks(rs); gr=K['grs'][c['gr']]
        return len(M)==nP and all(M) and all(all(pc(r,e)>=0 for r in rs) or all(pc(r,e)<=0 for r in rs) for X in T for e in X['ex']) and sorted(i for g in gr for i in g)==list(range(nT)) and all(grpOK(rs,g) for g in gr)
    return [i for i,c in enumerate(K['cones']) if not coneOK(c)],[i for i,c in enumerate(K['cones']) if not all(len(s)==K['n']==len(set(s)) and set(s)<=set(c['rs']) for s in c['sx'])]
if __name__=='__main__':
    for x in sys.argv[1:]:
        K=json.load(open(os.path.join(AT,'cones_%s.json'%x))); J=json.load(open(os.path.join(AT,K['data']))); a,b=run(K,J)
        print(K['family'],K['data'],'cones',len(K['cones']),'coneOK fails',len(a),'simplices',sum(len(c['sx']) for c in K['cones']),'bad simplex lists',len(b),'group lists',len(K['grs']),'bytes',os.path.getsize(os.path.join(AT,'cones_%s.json'%x)))
        # controls: merge two groups; split a group; both must be rejected on some cone
        big=0; tot=0; sp=0; st=0
        for c in K['cones'][:300]:
            g=K['grs'][c['gr']]
            if len(g)>1: tot+=1; K2=dict(K,grs=[[g[0]+g[1]]+g[2:]],cones=[dict(c,gr=0)]); big+=bool(run(K2,J)[0])
            m=max(g,key=len)
            if len(m)>1: st+=1; K2=dict(K,grs=[[m[:1],m[1:]]+[z for z in g if z is not m]],cones=[dict(c,gr=0)]); sp+=bool(run(K2,J)[0])
        print('   controls: two groups merged, rejected',big,'/',tot,'; largest group split, rejected',sp,'/',st)
