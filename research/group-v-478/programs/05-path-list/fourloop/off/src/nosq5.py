"""nosq4.py: off the shell modulo h: labels with 11 lines in w/all.res by kind and dots; squares needed per host; writes w/Btri4.ix = w/Btri2.ix with its five squares outside the target replaced"""
import re,collections
src=open('src/nosq2.py').read().split("ns=[int")[0]; exec(src)
print('11-line labels with coordinates',dict(collections.Counter((ix[i][4],ix[i][5]) for i in pos if i in ix and ix[i][1]=='11')))
srt=lambda o:sorted(o,key=lambda i:(ix[i][-1]!='1',int(ix[i][1]),i))
ns=[int(t[0]) for t in B if t[4]!='Q']; T=[int(t[0]) for t in B if t[4]=='Q' and t[0][:2]=='70']; oth=srt(i for i,t in ix.items() if t[4]!='Q' and i in pos)
base=len(rank(ns+oth)); print('without squares',base)
H=collections.defaultdict(list)
for i in T: H[ix[i][2]].append(i)
k=rank(ns+T+oth); S=set(ns+T); new=[i for i in k if i not in S]; print('basis',len(k),'new',new)
D={int(t[0]):t for t in B}; o=[t for t in B if int(t[0]) in set(k)]+[ix[i] for i in new]; open('w/Btri4.ix','w').write('\n'.join(' '.join(t) for t in o)+'\n'); open('w/new5b.ix','w').write('\n'.join(' '.join(ix[i]) for i in new)+'\n')
