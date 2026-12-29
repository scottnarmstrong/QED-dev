"""export.py : w/bare.tr -> traces/D%04d.d in the format of target/w/inputs, normalization 128 (d-1)(d-2) (= 8 x tr.cpp), and the sums w/bN.d for the sets"""
from fractions import Fraction as Fr
from collections import defaultdict
import json,csv
fam={};wt={}
for l in open('w/bare.ix'): q,w,_,_,f=l.split(); fam[int(q)]=int(f); wt[int(q)]=int(w)
SET=json.load(open('w/sets.json')); N=14; fo={}; S={s:{} for s in range(1,7)}; st=defaultdict(int); mxd=mxn=0; bad=0; fh={}
cur=defaultdict(list)
for l in open('w/bare.tr'):
    t=l.split(); q=int(t[0]); e=t[1:15]; c=[int(x) for x in t[16:]]; assert len(c)==int(t[15])
    r=[]
    for a,x in enumerate(c):
        if x:
            assert x%512==0; r.append((a,x//512))
    st[q]+=1; mxd=max(mxd,len(c)-1)
    if q not in fh: fh[q]=open('traces/D%04d.d'%q,'w')
    fh[q].write('%d %d %s %d %s\n'%(q,fam[q],' '.join(e),len(r),' '.join('%d 0 %d'%y for y in r)))
    k=(fam[q],*map(int,e)); v=S[int(SET['D%04d'%q])].setdefault(k,[0]*8)
    for a,x in r: v[a]+=wt[q]*x
for f in fh.values(): f.close()
tot=0
for s in S:
    n=0
    with open('w/b%d.d'%s,'w') as o:
        for k in sorted(S[s]):
            r=[(a,x) for a,x in enumerate(S[s][k]) if x]
            if r: n+=1; print(1,*k,len(r),' '.join('%d 0 %d'%y for y in r),file=o)
    print('set',s,'representatives',sum(int(SET['D%04d'%q])==s for q in st),'diagrams',sum(wt[q] for q in st if int(SET['D%04d'%q])==s),'labels of the sum',n)
print('files',len(st),'labels',sum(st.values()),'highest power of d',mxd)
