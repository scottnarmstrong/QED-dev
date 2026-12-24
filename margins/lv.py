# T-level orders of every forest term at w=0, no truncation of the auxiliary grading except X=20 (M=80)
import forest; from uv import *
forest.MM=80; forest.XX=40
for x in sys.argv[1]:
    f=Fam(x); e=els(f); out=[]
    for c in uvforests(f,e)+[(z,) for k,z in e.items() if z.kind=='IR']:
        W=[0]*9
        for i,q in enumerate(reversed(c)):
            for j in range(9): W[j]+=q.u[j]*80**(i+1)
        a=f.eng(W,3)[0]; out.append((nm(c),a[3]))
    print(f.F['name'],out,flush=True)
