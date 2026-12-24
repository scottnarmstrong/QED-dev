"""old engine+old cut vs corrected, over all vectors where some prefactor order is < -1"""
import sys; x,cap,ch=sys.argv[1:4]; sys.argv=['scan.py',x,cap,'0/1']
import subprocess; exec(open('scan.py').read().replace("__name__=='__main__'","False")); import time
al=f.eng([0]*9,1)[3]; sel=[]
for w in tv:
    m=0
    for t in fo:
        P_=[k for k,s in parts(t) if ordspec(s,w)>=0]
        if not P_: continue
        so=soft(t,w,al)[0]; m=min(m,so)
        if 'os' in P_: g_,q_=AB_; oU=min(w[g_],w[q_]); m=min(m,so+w[g_]+2*w[q_]-2*oU+min(-oU,w[q_]-oU))
    if m<-1: sel.append((m,w))
sel.sort(); a,b=map(int,ch.split('/')); mine=sel[a::b]; h={}; t0=time.time(); n=0; bad=[]
for m,w in mine:
    if time.time()-t0>150: break
    q=mg(value(fo,w)[0]); n+=1; h[q]=h.get(q,0)+1
    if q<=0: bad.append((pr(w),m,q))
print(x,'cap',cap,'d',DIMD,'vectors with prefactor<=-2:',len(sel),'most negative',sel[0][0] if sel else None,'done',n,'of',len(mine),'hist',dict(sorted(h.items())),'NONPOS',bad,round(time.time()-t0),'s')
