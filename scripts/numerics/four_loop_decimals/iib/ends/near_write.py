"""Writes the Lean modules TwinEndNear*.lean with end_write.py and rewraps their long lines.  usage: near_write.py BLOCKS"""
import sys,os
t=open('end_write.py').read()
W=os.environ['OUT_ROOT']+'/'
sys.argv=['end_write','data2_1.pkl','TwinEndNear','QED.ChainPilot.Twin.Space.EndNear',sys.argv[1] if len(sys.argv)>1 else '3','QED/FourLoop/SetTwoB','The end point `u = 1`'];exec(t)
# several short items (zero polynomials) on one line
import glob
for f in glob.glob(W+DIR+'/TwinEndNear*.lean'):
    o=[]
    for l in open(f).read().split('\n'):
        s=l.strip()
        if o and len(s)<60 and s and s[0].isdigit() and o[-1].startswith('  ') and o[-1].endswith(',') and len(o[-1])+1+len(s)<=100 and (s.startswith('0 0') or o[-1].endswith('0 0,')) :o[-1]+=' '+s
        else:o.append(l)
    open(f,'w').write('\n'.join(o));print(os.path.basename(f),len(o),end='; ')
for f in glob.glob(W+DIR+'/TwinEndNear*.lean'):
    o=[]
    for l in open(f).read().split('\n'):
        while len(l)>100 and ' ' in l[4:100]:
            k=l.rindex(' ',4,101);o.append(l[:k]);l='    '+l[k+1:]
        o.append(l)
    open(f,'w').write('\n'.join(o));print(os.path.basename(f),len(o),max(len(l) for l in o if len(l.split())>2),end='; ')
