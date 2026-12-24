from uv import *
# structure check: T_A G as a function of (alpha_g, alpha_e) lies in U^-3 span{1,x}
if 1:
  pass
for x,k in (('h','A'),('h','B'),('b','A'),('g','A'),('j','A')):
    f=Fam(x); e=els(f)[k]; g_,q_=sorted(e.set); al=f.eng([0]*9,1)[3]; r=[]
    for m in (1,2,3,5):
        mu=[1]*9; mu[q_]=m; v,_,_=raw(f,(e,),[0]*9,1,2,mu); a,b=al[g_],m*al[q_]
        r.append((b*inv(a+b)%P, v[0], v[1][0]*pow(a+b,3,P)%P*inv(1)%P, m))
    # remove mu from measure? engine excludes alpha^nu coefficients
    (x1,_,y1,_),(x2,_,y2,_)=r[:2]; s=(y2-y1)*inv(x2-x1)%P
    print(x,k,[(y1+s*(z-x1)-y)%P==0 for z,_,y,_ in r],[q[1] for q in r])
