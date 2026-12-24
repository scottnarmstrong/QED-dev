"""python3 tconv.py NAME : convert T_NAME.txt (gen.py, vertex blocks only) to the S_NAME.txt format read by integ4"""
import sys
f=sys.argv[1]; L=[l.split() for l in open(f'T_{f}.txt').read().split('\n') if l]; n,NE,ng=map(int,L[0]); ns=2*n-1
o=[f'{n} {NE} {ng} {ns}']+[' '.join(r) for r in L[1:1+NE+ns]]; i=1+NE+ns
for _ in range(ng):
    h=L[i]; o.append(' '.join(h+['0','1','1']))          # level 0 on-shell exponent, levels 1,2 photon exponents
    for t in L[i+1:i+1+int(h[1])]:
        if t[-4]=='-1': t[-4]='-9'                        # "no Z" marker
        o.append(' '.join(t))
    i+=1+int(h[1])
open(f'S_{f}.txt','w').write('\n'.join(o)+'\n')
