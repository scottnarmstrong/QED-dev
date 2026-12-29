"""cat.py OUT T1.d [T2.d ..] -- CAND.d ..: target numbers 1.. and the candidates"""
import sys
a=sys.argv[2:]; k=a.index('--'); o=open(sys.argv[1],'w')
for i,f in enumerate(a[:k]):
    for l in open(f): o.write('%d %s'%(i+1,l.split(None,1)[1]))
for f in a[k+1:]:
    for l in open(f): o.write(l)
