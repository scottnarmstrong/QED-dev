"""bad.py: labels (4 to 8 lines) that are free of p or do not decay at minus infinity (k<=0, power counting of ../../pilot3/farend/grow283.py), without the functions of set 3 -> w/bad.ids"""
key=lambda t:(t[2],t[3],t[4],t[6],t[7]); S3={key(l.split()) for l in open('w/s3_B1.ix')}; ix={l.split()[0]:l.split() for l in open('w/cand78.ix')}; o=[]
for l in open('w/grow78.txt'):
    t=l.split()
    if len(t)>5 and t[0] in ix and key(ix[t[0]]) not in S3:
        k=int(t[t.index('k')+1])
        if k<=0 or 'FREE' in t: o.append(t[0])
open('w/bad.ids','w').write('\n'.join(o)); print('labels',len(ix),'bad',len(o))
