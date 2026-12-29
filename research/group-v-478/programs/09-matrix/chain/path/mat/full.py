"""full.py POLY LAB ROWS LIST OUT : the whole system in the form of replay and limit. LIST = functions (first column id). ROWS = ids of the rows of POLY. The labels 0..NB-1 of POLY are the functions with ids below 500000; they are defined by relations, which become rows here.
OUT: relations | functions in the order of LIST | derivatives 500000+line | relations between usual integrals (ids 900001 to 900099; or, with a sixth argument, the relations with the numbers in this file, written by replay with HID=file)"""
import sys
PO,LA,RO,LI,OUT=sys.argv[1:6]; HID=[int(x) for x in open(sys.argv[6]).read().split()] if len(sys.argv)>6 else None; F=[int(l.split()[0]) for l in open(LI)]; ids=[int(l) for l in open(RO)]; NB=min(int(l.split(None,1)[0]) for l in open(LA)); f=open(PO); nl,ne,nr=map(int,f.readline().split()); assert nr==len(ids)
low=sorted(i for i in F if i<500000); assert len(low)==NB,(len(low),NB); T={}; E=[]
for _ in range(ne):
    l=f.readline(); t=l.split(); p=1; q=[]; k=None
    for _ in range(int(t[0])):
        e=p+2+4*int(t[p+1]); x=int(t[p])
        if x<NB: assert k is None and t[p+1:e]==['1','0','0','-1','1']; k=x
        else: q.append(' '.join(t[p:e]))
        p=e
    if k is None: E.append(l)
    else: assert low[k] not in T; T[low[k]]='%d %s\n'%(len(q),' '.join(q))
R={i:f.readline() for i in ids}; assert not set(R)&set(T); T.update(R); H=[i for i in ids if 900000<i<900100]; n=len(F); HL=[E[e] for e in HID] if HID is not None else [T[i] for i in H]; o=open(OUT,'w'); o.write('%d %d %d\n'%(nl,len(E),2*n+len(HL))); o.writelines(E); o.writelines(T[i] for i in F); o.writelines(T[500000+i] for i in range(n)); o.writelines(HL); o.close(); print('relations',len(E),'functions',n,'relations between usual integrals',len(HL))
