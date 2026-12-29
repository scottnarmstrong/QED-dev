"""order.py OUT IX.. : order of preference: few lines, few powers in all (length of the row in z), scalar before u.v, few extra dots"""
import sys
R=[]
for f in sys.argv[2:]:
    for l in open(f):
        x=l.split(); R.append((int(x[1]),sum(max(0,int(y)) for y in x[6].split(',')),'0CQB'.index(x[4]),int(x[5]),int(x[0])))
open(sys.argv[1],'w').writelines('%d\n'%r[-1] for r in sorted(R))
