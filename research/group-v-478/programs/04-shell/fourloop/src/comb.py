"""comb.py OUT SETS [only] : targets as combinations of the rows of w/A.d (1..6: bare sets, factor 1/16; 10+k: product k). SETS e.g. 123456 or 4.
Order: complete; bare only; with several sets: each set complete; then the complete target without one product each. OUT.names lists them."""
import sys
sets=[int(c) for c in sys.argv[2]]; P=[l.rstrip('\n').split('\t') for l in open('w/prod.tsv')][1:]; pr={s:[int(x[0])+10 for x in P if int(x[1])==s] for s in range(1,7)}
full=lambda S,no=None:[(s,1,16) for s in S]+[(k,1,1) for s in S for k in pr[s] if k!=no]
T=[('complete',full(sets)),('bare only',[(s,1,16) for s in sets])]
if len(sets)>1: T+=[('set %d complete'%s,full([s])) for s in sets]
T+=[('without product %d (set %d)'%(k-10,s),full(sets,k)) for s in sets for k in pr[s]]
with open(sys.argv[1],'w') as o, open(sys.argv[1]+'.names','w') as n:
    for i,(a,t) in enumerate(T): print(len(t),' '.join('%d %d %d'%x for x in t),file=o); print(i+1,a,file=n)
print('targets',len(T))
