#!/usr/bin/env python3
"""Writes sectors.tsv: one row per sector class with a surviving integral at generic p^2 or on shell, in a form others can compare.
Name of a class: its smallest member host:mask. Bits 0-6 of the mask: electron slots 0..6 of the host word in AtlasData.lean, bits 7-10: photons 0..3."""
import os
H=os.path.dirname(os.path.abspath(__file__)); G='987654321987654321'
def load(f):
    r={}
    for l in open(H+'/out/'+f):
        a=l.rstrip('\n').split('\t'); r[int(a[0])]=(int(a[3].split(',')[2]),int(a[4].split(',')[2]),a[7])
    return r
o=load('A_-1_235.tsv'); g=load(f'A_{G}_235.tsv')
fam=[[list(map(int,l.split())) for l in open(H+f'/fam/h{h:02d}.txt')][1:] for h in range(17)]
def mom(q,m): return ('e' if m else 'g')+'('+'+'.join((['p'] if q[4] else [])+[f'k{j}' for j in range(4) if q[j]])+')'
tot=[0]*6
with open(H+'/sectors.tsv','w') as w:
    w.write('#name\tlines\tonshell_sym\tonshell_nosym\tgeneric_sym\tgeneric_nosym\tmomenta of the first member\tall members host:mask\n')
    for l in open(H+'/out/v_-1.cls'):
        a=l.rstrip('\n').split('\t'); c=int(a[0]); mem=[tuple(map(int,x.split(':'))) for x in a[4].split(',')]; mem.sort()
        if not (o[c][0] or g[c][0]): continue
        h,m=mem[0]; ms=' '.join(mom(fam[h][i][:5],fam[h][i][5]) for i in range(11) if m>>i&1)
        w.write(f'{h}:{m}\t{a[1]}\t{o[c][1]}\t{o[c][0]}\t{g[c][1]}\t{g[c][0]}\t{ms}\t'+','.join(f'{x}:{y}' for x,y in mem)+'\n')
        for i,v in enumerate((o[c][1]>0,o[c][1],o[c][0],g[c][1]>0,g[c][1],g[c][0])): tot[i]+=v
print('on shell: sectors %d, sym %d, nosym %d; generic: sectors %d, sym %d, nosym %d'%tuple(tot))
