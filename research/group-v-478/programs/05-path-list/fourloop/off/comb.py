"""comb.py FR: w/c2.d = labels without numerator with one more dot (z2) and a share FR of the labels u.v with one more dot (c1), without those in c0"""
import random,sys; random.seed(1); key=lambda t:(t[2],t[3],t[4],t[6],t[7]); S={key(l.split()) for l in open('w/c0.d.ix')}; keep={}; n=0
with open('w/c2.d.ix','w') as o:
    for fn,pr in (('w/z2.d',1.),('w/c1.d',float(sys.argv[1]))):
        ids=keep[fn]=set()
        for l in open(fn+'.ix'):
            t=l.split()
            if key(t) in S or (fn=='w/c1.d' and t[4]=='0') or random.random()>pr: continue
            ids.add(t[0]); o.write(l); n+=1
with open('w/c2.d','w') as o:
    for fn in keep:
        for l in open(fn):
            if l.split(None,1)[0] in keep[fn]: o.write(l)
print('labels c2',n)
