from forest import *
f=Fam('D'); U,Fp=f.uf(tuple(f.L)); n=8
ph={tuple(int(i==j) for i in range(8)):1 for j in range(3)}
Fl=padd(Fp,pmul(U,ph)); sm={tuple(int(i==j) for i in range(8)):1 for j in range(8)}
for nm_,ps in (('U,F',[U,Fp]),('U,F,Flam',[U,Fp,Fl]),('U,Flam',[U,Fl]),('U,F,photon sum',[U,Fp,ph]),('U,F,sum alpha',[U,Fp,sm])):
    r=enumrays(ps,8,4); print(nm_,len(r),max(map(max,r)),flush=True)
