"""hidexact.py: w/hid.d (coefficients at one point modulo 2^61-1) -> w/hidx.d: the same six relations with exact coefficients as polynomials in d and M (format of qred: number of terms, then power of d, power of M, rational number); ids 900001..900006"""
P=2**61-1; d=137814509545314243; k={}; o=open('w/hidx.d','w')
def rat(x,B=2**29):
    r0,r1,t0,t1=P,x%P,0,1
    while r1>B: q=r0//r1; r0,r1,t0,t1=r1,r0-q*r1,t1,t0-q*t1
    return (r1,t1) if t1>0 else (-r1,-t1)
for l in open('w/hid.d'):
    t=l.split(); k.setdefault(t[0],len(k)+1); assert t[-4:-1]==['1','0','0'],t; x=int(t[-1]); r=rat(x)
    if r[1]==1 and abs(r[0])<50: co=[(0,0,r[0])]
    elif r[1]==71: s=[(a,b) for b in range(-9,10) for a in range(-9,10) if 71*a+83*b==r[0]]; assert len(s)==1; co=[(0,0,s[0][0]),(0,1,s[0][1])]
    else: s=[(a,b) for b in range(-9,10) for a in range(-9,10) if (a+b*d-x)%P==0]; assert len(s)==1; co=[(0,0,s[0][0]),(1,0,s[0][1])]
    co=[c for c in co if c[2]]; print(900000+k[t[0]],*t[1:-4],len(co),*('%d %d %d'%c for c in co),file=o)
