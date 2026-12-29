"""order.py CERTIFICATE CUT.blk OUT : the cut in the order of the certificate: for each line R or V the number of its file (u32). CUT.blk has the rows by sectors, sorted by the names F_S.e"""
import array,sys,collections
def rows():
    s=None
    for l in open(sys.argv[1]):
        c=l[0]
        if c=='S': w=l.split(); s=w[1]+'_'+w[2]
        elif c=='M': w=l.split(); s=w[2]+'_'+w[3]
        elif c=='V' or (c=='R' and not l.startswith('REM')): yield s
b=array.array('I'); b.frombytes(open(sys.argv[2],'rb').read()); n=collections.Counter(rows()); off={}; t=0
for x in sorted(y+'.e' for y in n): off[x[:-2]]=t; t+=n[x[:-2]]
assert t==len(b),(t,len(b)); o=array.array('I')
for s in rows(): o.append(b[off[s]]); off[s]+=1
open(sys.argv[3],'wb').write(o.tobytes()); print('rows',len(o),'files',len(set(o)))
