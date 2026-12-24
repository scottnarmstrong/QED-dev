"""merge chunks: family, tag, vectors done/total, min margin, max entry, d-4 interval, nonpositive"""
import re,glob,collections
from fractions import Fraction as Fr
G=collections.defaultdict(list)
for f in sorted(glob.glob('log/*.log')):
    n=f[4:-4]
    if n.startswith('c_') or n.startswith('t1c'): continue
    G[re.sub(r'_\d+$','',n) if n.startswith(('s_','t1_')) else n].append(f)
for k,fs in G.items():
    done=tot=0; mn=99; up=lo=None; bad=[]; H=collections.Counter(); hdr=''; comp=True; vec='?'
    for f in fs:
        s=open(f).read(); L=[l for l in s.splitlines() if 'min margin' in l]; comp&='COMPLETE' in s
        m=re.search(r'max entry (\d+).*?vectors (\d+)',s); 
        if m: hdr=f'bound/max entry {m[1]}'; vec=m[2]
        if not L: comp=False; continue
        l=L[-1]; a,b=map(int,re.search(r'(?:DONE|partial) (\d+) of (\d+)',l).groups()); done+=a; tot+=b; mn=min(mn,int(re.search(r'min margin (-?\d+)',l)[1]))
        for z in re.findall(r'(-?\d+): (\d+)',re.search(r'hist (\{.*?\})',l)[1]): H[int(z[0])]+=int(z[1])
        q=int(re.search(r'nonpositive (\d+)',l)[1]); bad.append(re.search(r'nonpositive \d+ (\[.*?\]) \|',l)[1] if q else '')
        u=re.search(r'upper (-?[\d/]+)',l); d=re.search(r'lower (-?[\d/]+)',l)
        if u: up=min(up or Fr(99),Fr(u[1]))
        if d: lo=max(lo or Fr(-99),Fr(d[1]))
    print(k,'|',done,'/',vec,'complete' if comp and str(done)==vec else 'INCOMPLETE','| min',mn,'| margin1:',H[1],'| >cut:',H[99],'|',hdr,'| d-4 in',f'({lo},{up})','| NONPOS',[b for b in bad if b][:2] if any(bad) else 0)
