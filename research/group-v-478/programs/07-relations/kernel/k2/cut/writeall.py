"""writeall.py LISTDIR CUTDIR OUT NAMESPACE PREFIX DENOMINATOR HOSTS PROCESSES : all files of relations of a list, after final.sh (CUTDIR = cut/final_NAME). LISTDIR has certificate.txt and exact.txt. Environment WEL = "bits orders lowest". Steps: rows of each file (split.py), text (text.py), Lean file (leanfile.py), closing tables and join (closing.py), then every Lean file is read back and compared with the list (readback.py). Writes OUT/*.lean and CUTDIR/write.log"""
import sys,os,subprocess,array
from concurrent.futures import ThreadPoolExecutor
D,CU,OUT,NS,MP,DM,HM,NP=sys.argv[1:9]; NP=int(NP); H=((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/kernel/k2/cut/'); CU=os.path.abspath(CU); OUT=os.path.abspath(OUT); os.makedirs(OUT,exist_ok=True); log=open(CU+'/write.log','w')
def run(a,**k):
    r=subprocess.run(a,capture_output=True,text=True,env=dict(os.environ,**k),cwd=H+'../gen'); log.write(r.stdout+r.stderr); log.flush()
    if r.returncode: raise SystemExit('stopped: '+' '.join(a)[:300]+'\n'+(r.stdout+r.stderr)[-1500:])
    return r.stdout
C,X,B=D+'/certificate.txt',D+'/exact.txt',CU+'/file.bin'; W=CU+'/w'; os.makedirs(W,exist_ok=True)
b=array.array('I'); b.frombytes(open(B,'rb').read()); n=max(b)+1; wf=len(str(n-1)); nm=lambda i:f'Rows{i:0{wf}d}'
assert os.path.exists(CU+f'/close/{n-1}.lab') and not os.path.exists(CU+f'/close/{n}.lab'),'final.sh with the labels of the closing rows first'
print(run(['python3',H+'exacttest.py',C,X]).strip(),flush=True)
print(run(['python3',H+'split.py',C,X,B,W]).strip(),flush=True)
def one(i):
    run(['python3',H+'text.py',nm(i),W+f'/{i}.txt',W+f'/{i}.rows'],CUTS=CU+'/J.txt',CLOSE=CU+f'/close/{i}.lab')
    run(['python3',H+'leanfile.py',nm(i),W+f'/{i}.txt',OUT+f'/{nm(i)}.lean',NS,HM,DM,f'Relations, file {i} of 0 to {n-1}'])
    os.remove(W+f'/{i}.rows'); os.remove(W+f'/{i}.txt'); return os.path.getsize(OUT+f'/{nm(i)}.lean')
with ThreadPoolExecutor(NP) as p: z=list(p.map(one,range(n)))
print('files',n,'bytes',sum(z),'largest',max(z),flush=True)
print(run(['python3',H+'closing.py',CU,OUT,NS,MP,DM]).strip(),flush=True)
g=[[i for i in range(n) if i%NP==k] for k in range(NP)]
with ThreadPoolExecutor(NP) as p: r=list(p.map(lambda q:run(['python3',H+'readback.py',C,X,B]+[f'{i}={OUT}/{nm(i)}.lean' for i in q]),[q for q in g if q]))
k=sum(x.count('agrees with the list') for x in r); os.rmdir(W); print('files that agree with the list',k,'of',n); sys.exit(k!=n)
