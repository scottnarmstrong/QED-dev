"""Values of the 54 functions at u = 1/3, computed twice at two precisions, without error bounds. Writes start_u13.json."""
import sys, json;PROG_=open('transport54.py').read().split("u0=arb(1)/3;P,G0")[0];OLD="sys.argv=['x','500','150']";assert OLD in PROG_;exec(PROG_.replace(OLD,"sys.argv=['x','600','170']"));u0=arb(1)/3
A,_=st(u0,170);A=[x.str(170,radius=False) for x in A];exec(PROG_.replace(OLD,"sys.argv=['x','760','215']"));B,_=st(arb(1)/3,215)
B_=[x.str(170,radius=False) for x in B];d=[abs(arb(a)-arb(b)) for a,b in zip(A,B_)];m=max(float(x) for x in d)
order=[40,47]+[i for i in range(54) if i not in (40,47)]
json.dump(dict(u='1/3',s='4/3',status='computed without error bounds; two runs with different precision and number of terms agree to %.1e'%m,order=order,values=[B_[o] for o in order]),open('start_u13.json','w'),indent=0);print('largest difference of the two runs %.2e'%m,'largest value',max(float(abs(x)) for x in B))
