"""need.py: the relations below the cut that are needed: start = labels below the cut in the row coefficients (w/ttr.ix) and in the hidden relations; closure over the raw relations; pivots of the full run (w/pivfull.txt) -> w/piv9.txt. From need.py, with the settings; works in the current folder.
Without hidden relations in the settings the list is made from the rows alone; after they are found (step 7) this step must run again."""
import json,os
C=json.load(open(os.environ['PATHSET'])); K=C['cut_lines']; lin={}
for l in open('w/n7.lab'): a=l.split(' ',4); lin[int(a[0])]=int(a[1])
A=dict(tuple(map(int,l.split())) for l in open('w/pivfull.txt')); f=open('w/n7.poly'); nl,ne,nr=map(int,f.readline().split()); R=[]
for i in range(ne):
    t=f.readline().split(); p=1; ls=[]
    for _ in range(int(t[0])): ls.append(int(t[p])); p+=2+4*int(t[p+1])
    R.append(ls)
H=C.get('hidden_relations',[])+[x for x in [C.get('relation_of_the_extra_label')] if x]; S={int(c) for l in open('w/ttr.ix') for c in l.split()[5:]}; hid={m for e in H for m in R[e]}; assert all(lin[m]<K for m in hid),'a hidden relation has a label above the cut'
N={m for m in S|hid if m in A and lin[m]<K}; st=list(N)
while st:
    for x in R[A[st.pop()]]:
        assert lin[x]<K,('label above the cut in a relation below',x)
        if x in A and x not in N: N.add(x); st.append(x)
open('w/piv9.txt','w').write(''.join('%d %d\n'%(m,A[m]) for m in sorted(N))); print('hidden relations',len(H),'; labels with a relation',len(A),'; needed below the cut',len(N))
