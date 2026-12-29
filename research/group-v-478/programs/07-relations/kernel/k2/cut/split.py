"""split.py CERTIFICATE EXACT FILE.bin OUTDIR : the rows of each file of the cut with their exact multipliers, OUTDIR/<number>.rows: lines `S f s` (relations in this sector) or `M f s` (moves with this header), then
`R ij powers | denominator order numerators` or `V powers | ...`, as in the sector files that gen12.py reads. FILE.bin: one u32 for each line R or V of the certificate. The letter at the beginning of a line of exact.txt is not used (in newer lists M also stands at relations); exacttest.py tests that the lines belong to the rows"""
import sys,array,os
C,X,B,O=sys.argv[1:5]; os.makedirs(O,exist_ok=True); b=array.array('I'); b.frombytes(open(B,'rb').read()); n=max(b)+1
out=[open(O+f'/{i}.rows','w',buffering=1<<16) for i in range(n)]; last=[None]*n; h=None; i=0; ex=open(X)
for l in open(C):
    c=l[0]
    if c=='S': w=l.split(); h=f'S {w[1]} {w[2]}\n'
    elif c=='M': w=l.split(); h=f'M {w[2]} {w[3]}\n'
    elif c=='V' or (c=='R' and not l.startswith('REM')):
        w=l.split(); x=ex.readline().split(); assert x[0] in 'RM' and len(w)==(16 if c=='V' else 17),(x[:3],w)
        q=h.split(); assert int(x[1])==4096*int(q[1])+int(q[2]),(x[:3],h)
        k=b[i]; i+=1; f=out[k]
        if last[k]!=h: f.write(h); last[k]=h
        f.write(' '.join(w[:-1])+' | '+' '.join(x[2:])+'\n')
assert i==len(b) and not ex.readline(); [f.close() for f in out]; print('rows',i,'files',n)
