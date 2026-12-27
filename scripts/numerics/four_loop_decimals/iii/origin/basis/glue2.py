import pickle,canon as C, itertools
exec(open('glue1.py').read().split("image={}")[0])
m=(2,0,0,0,2,1,1,0,0); f,d,_=can('i0',m); r=ref[f]; sec=bysec[f][r][0]
l=[l for l in dotted(sec,2) if can(r,l)[1]==d][0]; print(r,sec,l)
pickle.dump((m,r,l),open('extra.pkl','wb'))
W=open(r+'.in.want').read(); s=' '.join(map(str,l))+'\n'
if s not in W: open(r+'.in.want','a').write(s)
open('i0.in.want','w').write('2 0 0 0 2 1 1 0 0\n')
