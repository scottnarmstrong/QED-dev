from mom import *
FD=FX('g'); C=collect(FD['fI'])
D=C.to_dict(); names=['z00','z01','z02','z11','z12','z22','w0','w1','w2','d']
def dg(loops):
    r=[]
    for e in D:
        t=0
        for nm,k in zip(names,e):
            if nm[0]=='z': t+=int(k)*sum(int(c) in loops for c in nm[1:])
            elif nm[0]=='w': t+=int(k)*(int(nm[1]) in loops)
        r.append(t)
    return min(r),max(r)
print('insertion numerator: monomials',len(D),'(min,max) degree in k1',dg((1,)),'k0',dg((0,)),'k0,k1',dg((0,1)),'k2',dg((2,)))
