import json,glob,re
ex={}
for f in glob.glob('log/h_all_true_*.txt'):
    for l in open(f):
        m=re.match(r"all true (\(.*?\)) lowest piece order (-?\d+) classes (\d+) margins (\[.*?\]) kappa (\[.*?\])",l)
        if m: ms=eval(m[4].replace("'>2'","99")); ex[m[1]]=(int(m[2]),min(ms+[99]),eval(m[5]),ms)
sc={k:v for f in ('../../fans/log/m_h_987654321_0.json','../../fans/log/m_h_4_0.json') for k,v in [('d1' if '987' in f else 'd4',json.load(open(f)))]}
agree=dis=0; bad=[]
for k,(lo,m,ka,ms) in ex.items():
    s=sc['d1'][k]; s=99 if s>=99 else s; e=99 if m==99 else m
    if (min(e,3) if e>2 else e)==(min(s,3) if s>2 else s): agree+=1
    else: dis+=1; bad.append((k,e,s,sc['d4'][k]))
r=min((2*(m if m!=99 else 3))/abs(k) for lo,_,ka,ms in ex.values() for m,k in zip(ms,ka) if k)
print('rays',len(ex),'exact min margin',min(v[1] for v in ex.values()),'agree with scan at random d (orders<=2):',agree,'differ',dis,bad[:6],'| radius bound 2m/|kappa| min',r)
print('rays with a piece of order <=0:',sorted(k for k,v in ex.items() if v[0]<=0))
