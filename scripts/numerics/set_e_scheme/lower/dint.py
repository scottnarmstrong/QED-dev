"""int g_d of densities.txt (only the text file is read) at real d: scale integral analytic, trapezoidal rule in log alpha, long double C++."""
import sys,subprocess,os
from dparse import *
from flint import fmpq_mpoly_ctx,Ordering,fmpq
B=fmpq_mpoly_ctx.get(['r00','r01','r11','y0','y1','K1','d'],Ordering.degrevlex); VN=['r00','r01','r11','y0','y1','K1']
def gen(key,fn):
    D=parse()[key]; c='#include <cmath>\n#include <cstdio>\n#include <cstdlib>\n#include <omp.h>\ntypedef long double L; L D; L G[12];\nstatic inline void dens(L a0,L a1,L a3,L a4,L a5,L*o){ L S=0,M=0; const L p=-D/2;\n'
    v5='a5' in D[0]['nu']; pre='a0*a1*'+'*'.join('*'.join([k]*n) for k,n in D[0]['nu'].items() if k not in('a0','a1'))
    cst=''; 
    for n,t in enumerate(D):
        Sn=sum(t['nu'].values()); ce=lambda s:re.sub(r'(a\d|\))\^(\d)',lambda m:'*'.join([m[1]]*int(m[2])) if m[1]!=')' else 1/0,s)
        M=eval(ex(t['M']),dict(zip(VN+['d'],B.gens()),fmpq=fmpq)); mo={}
        for e,x in M.to_dict().items():
            e=[int(z) for z in e]; mo.setdefault(tuple(e[:6]),{})[e[6]]=x
        c+='{'
        for k,s in t['vars'].items(): c+=f'const L {k}={ce(s)};'
        for k in t['vars']: 
            c+=f'const L {k}_0=1,{k}_1={k};'+''.join(f'const L {k}_{i}={k}_{i-1}*{k};' for i in range(2,9))
        c+='const L U='+'*'.join('('+ce(u)+')' for u in t['U'].split(';'))+f',E={ce(t["E"])}; const L w={t["sign"]}*({t["c"]}.0L)*powl(U,p);\n'
        dg={}
        for m,cc in mo.items():
            q=Sn-4-sum(m[:3])+m[5]; i=len(cst.split(';'))-1
            cst+='+'.join(f'({int(x.p)}.0L/{int(x.q)}.0L)*powl(D,{k})' for k,x in cc.items())+';\n'
            dg.setdefault(q,[]).append(f'C[{i}]*'+'*'.join(f'{VN[j]}_{m[j]}' for j in range(6) if m[j]) if any(m) else f'C[{i}]')
        for q,l in dg.items(): assert q>=0; c+=f'{{L s=w*({"+".join(l)})*G[{q}]*powl(E,-({q}+4-D)); S+=s; M+=fabsl(s);}}\n'
        c+='}\n'
    cl=[x for x in cst.split(';') if x.strip()]
    hdr=c.split('L G[12];')[0]+f'L G[12]; L C[{len(cl)}];'+c.split('L G[12];')[1]
    c=hdr+f'L pr={pre}; o[0]=S*pr;o[1]=M*pr;}}\nint main(int n,char**v){{D=atof(v[1]);double h=atof(v[2]),R=atof(v[3]);for(int q=0;q<12;q++)G[q]=tgammal(q+4-D);\n'+''.join(f'C[{i}]={x.strip()};\n' for i,x in enumerate(cl))
    c+='int K=(int)(R/h+.5),W=2*K+1; double T=0; long nb=0;\n#pragma omp parallel for collapse(2) reduction(+:T,nb) schedule(dynamic)\nfor(int i=0;i<W;i++)for(int j=0;j<W;j++)for(int k=0;k<W;k++)'+('for(int l=0;l<W;l++)' if v5 else '{int l=0;')+'{L o[2];dens(1,expl(h*(i-K)),expl(h*(j-K)),expl(h*(k-K)),'+('expl(h*(l-K))' if v5 else '0')+',o); if(!std::isfinite((double)o[0])||fabsl(o[0])<3e-17L*o[1]){nb++;continue;} T+=o[0];}'+('' if v5 else '}')+f'\nprintf("%.8f skipped %ld\\n",T*pow(h,{4 if v5 else 3}),nb);}}\n'
    open(fn+'.cpp','w').write(c.replace('#include <cmath>','#include <cmath>\n#include <math.h>')); subprocess.run(['g++','-O2','-fopenmp','-o',fn,fn+'.cpp'],check=True)
if __name__=='__main__':
    S='/tmp/claude-1000/s/882929286318/scratchpad/'; os.makedirs(S,exist_ok=True); env=dict(os.environ,OMP_NUM_THREADS=sys.argv[1])
    for a,b in(('j2','f2b'),('j2','f2a'),('y2','f2b'),('y2','f2a')): gen((a,b),S+a+b)
    for d in sys.argv[2].split(','):
        for f,n in(('j2',8),('y2',4)):
            for h,Rb in((.8,24),(1.,24),(1.,28)):
                x=[subprocess.run(['nice',S+f+g,d,str(h),str(Rb)],capture_output=True,text=True,env=env).stdout.split() for g in('f2a','f2b')]
                print(f'{f} d={d} h={h} R={Rb}: f2a {x[0][0]} f2b {x[1][0]}  -> {(float(x[0][0])+float(x[1][0]))/n:.6f}',flush=True)
