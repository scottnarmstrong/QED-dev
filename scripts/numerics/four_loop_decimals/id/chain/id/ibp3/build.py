"""Completes the reduction of the differential equations (de3a)."""
import store
from fast import *
M=Model(3)
r,h=gettrace(M)
sol=make(M)
for k in [1,6,43,15]:
    for D in range(4):sol.gen(k,D,3-D)
    info(k,sol.count,fmt(sol.close(r)))
info('tracing')
out=sol.reduce(r,h)
info('trace',len(sol.full),len(sol.keep),fmt(out[0]),out[1].factor())
seen=set();A={};todo=set(out[0])
while todo:
    i=min(todo,key=sol.key);todo.remove(i)
    seen.add(i)
    if sol.key(i)[1]>2:info('extra',desc(i));continue
    b=sol.reduce(*M.de(i))
    A[i]=dump(b)
    todo.update(set(b[0])-seen)
    info(desc(i),len(sol.full),fmt(b[0]),b[1].factor())
store.dump((dump(out),A),open('de3a.json','w'))
