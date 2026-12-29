import pickle,collections,statistics as st
O=((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/off/w/'); ids=[int(x) for x in open(O+'P.rows')]; path=[l.split() for l in open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/basis/path884.ix'))]; closed={int(l) for l in open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/basis/path884.closed'))}
def kind(i):
    x=ids[i]
    if 500000<=x<500884: p=path[x-500000]; return 'derivative%s'%('' if int(p[0]) in closed else ' (not closed)'),p
    if x>900000 and x<900010: return 'relation',x
    p=[q for q in path if int(q[0])==x]; return ('function%s'%('' if x in closed else ' (not closed)'),p[0]) if p else ('other',x)
A=pickle.load(open('an.pkl','rb')); print(collections.Counter(kind(i)[0] for i in range(1220))); print('keys',A.keys())
for n in ('V','E','T'):
    D=A[n]; print(n,collections.Counter(kind(i)[0] for i,v in D.items() if len(v)>64))
for i in (859,1188,880,865,1161,849,881,1210): print(i,kind(i),len(A['V'][i]),len(A['E'][i]))
