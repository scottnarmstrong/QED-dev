import sys; sys.argv=['x']
src=open('soft2.py').read(); exec(src[:src.index('A2=load')])
random.seed(7)
for f,sph,soft in (('b',1,2),('e',0,0)):
    D=load(f'S_{f}.txt'); G=D[4]
    gi=[i for i,g in enumerate(G) if g[0]==-1 and g[3]==[0,0,0] and len(set(g[1]))==3][0]
    ev_=lambda y:raw(D,gi,y[:3],y[3:])
    lev0=[sph,3+soft]
    for _ in range(2):
        x=[random.uniform(.3,2) for _ in range(7)]; y=[random.uniform(.3,2) for _ in range(7)]
        mix=lambda a,b:[a[i] if i in lev0 else b[i] for i in range(7)]
        print(f,'factorization ratio',ev_(x)*ev_(y)/(ev_(mix(x,y))*ev_(mix(y,x))))
