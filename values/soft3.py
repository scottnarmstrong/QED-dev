from soft import poly; from ev import load
for f,lev,soft,hard in (('b',[0,0,0,1],[0,1,2],[3]),('e',[0,1,0,0],[0,2,3],[1])):
    D=load(f'S_{f}.txt')
    for g in D[4]:
        if g[1]==lev and g[3][:2]==[0,0] and g[3][2]==0 and g[0]==-1:
            for k,v in poly(g[4],soft,hard).items():
                if k[1]==(0,)*3 and not k[2] and sum(k[0])==4: print(f,'D soft label powers',k[0],'hard',v)
