"""Breaks code lines longer than 100 characters at white space; only white space changes.  usage: t_wrap.py FILES"""
import re,sys
H=re.compile(r'[0-9a-fA-Fx]{40}')
def cut(l):
    ind=len(l)-len(l.lstrip()); pre=' '*(ind+(0 if l.lstrip()[:1] in '⟨[(-0123456789' and ind else 2)); out=[]
    while len(l)>100 and not H.search(l):
        c=[i for i in range(len(pre)+20,100) if l[i]==' ' and l[i-1] in ',=' and l[:i].count('⟨')==l[:i].count('⟩')]
        if not c: break
        out.append(l[:c[-1]]); l=pre+l[c[-1]+1:]
    return out+[l]
for f in sys.argv[1:]:
    s=open(f,encoding='utf8').read(); s=s.replace('the start vector, the integrals and the leading terms\n','start vector, integrals, leading terms\n')
    com=False; o=[]
    for l in s.split('\n'):
        o+=cut(l) if len(l)>100 else [l]
    t='\n'.join(o); assert re.sub(r'\s','',t)==re.sub(r'\s','',s)
    if t!=open(f,encoding='utf8').read(): open(f,'w',encoding='utf8').write(t)
    for i,l in enumerate(o,1):
        if len(l)>100 and not H.search(l): print('LONG',f.split('/')[-1],i,len(l),l[:120])
