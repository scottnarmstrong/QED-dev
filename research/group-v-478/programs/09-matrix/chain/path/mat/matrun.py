"""matrun.py CONF.json p:M .. (or @file) : the matrix at d = 4 for a list of primes and masses. replay makes the values (one process, one pattern), limit makes the matrix of each point; the values are removed at once.
Every matrix is DIR/p.M.out ("row column value"); DIR/SHA256 gets one line for each. What is there with its line in SHA256 is not made again: the run can be stopped and started at any time.
CONF: poly, lab, dir, nt, nd, nhid, values (of h), orders, PH, entries (expected number, 0 = any), budget_hours (all runs of this folder together, default 40), dens (1: keep the denominators found, for facth.py), known (file of the known denominators, then fewer values), threads_replay, mem_replay, limits (processes), threads_limit"""
import sys,json,os,subprocess,time,hashlib,glob
C=json.load(open(sys.argv[1])); D=C['dir']; os.makedirs(D,exist_ok=True); J=[x for a in sys.argv[2:] for x in (open(a[1:]).read().split() if a[0]=='@' else [a])]; OFF='../../../../../bin/off'; t0=time.time()
sha=lambda f:hashlib.sha256(open(f,'rb').read()).hexdigest(); SF=D+'/SHA256'; H=dict(reversed(l.split()) for l in open(SF)) if os.path.exists(SF) else {}
TD=[j for j in J if H.get(j.replace(':','.')+'.out') is None]; print('points',len(J),'to do',len(TD),flush=True)
if not TD: sys.exit(0)
for f in glob.glob(D+'/v.*.*'): os.remove(f)
for p in sorted({j.split(':')[0] for j in TD}):
    if not os.path.exists('limit.'+p): subprocess.run(['g++','-O3','-march=native','-std=c++17','-pthread','-DPR=%sULL'%p,'limit.cpp','-o','limit.'+p],check=True)
R=subprocess.Popen(['nice','-n','19',OFF,'./replay',C['poly'],C['lab'],D+'/v',str(C['threads_replay']),TD[0].split(':')[0],str(C['values'])]+TD,env=dict(os.environ,OFF_MEM=C['mem_replay'],QMAX=str(C['limits']+2)),stdout=open(D+'/replay.log','a'),stderr=subprocess.STDOUT)
run={}; left=list(TD); done=bad=0; tick=0; HF=D+'/HOURS'; before=sum(float(l.split()[0]) for l in open(HF)) if os.path.exists(HF) else 0; TK=os.sysconf('SC_CLK_TCK')
def cpu():
    "hours of the children that ended and of the running tree below replay"
    t=os.times(); u=t.children_user+t.children_system; ch={}
    for d in os.listdir('/proc'):
        if d.isdigit():
            try: x=open('/proc/%s/stat'%d).read().rsplit(')',1)[1].split()
            except OSError: continue
            ch.setdefault(int(x[1]),[]).append((int(d),(int(x[11])+int(x[12])+int(x[13])+int(x[14]))/TK))
    st=[os.getpid()]
    while st:
        for d,v in ch.get(st.pop(),[]): u+=v; st.append(d)
    return u/3600
while left or run:
    for j,q in list(run.items()):
        if q.poll() is None: continue
        del run[j]; n=j.replace(':','.'); L=open('%s/%s.log'%(D,n)).read(); ok=q.returncode==0 and 'not zero: 0' in L and 'further rows 0;' in L and (not C['entries'] or 'entries of the matrix %d,'%C['entries'] in L); g=int(L.split('smallest gap ')[1].split(',')[0]) if 'smallest gap' in L else -1; ok=ok and g>=6
        if ok: os.rename('%s/%s.t'%(D,n),'%s/%s.out'%(D,n)); open(SF,'a').write('%s  %s.out\n'%(sha('%s/%s.out'%(D,n)),n)); done+=1
        else: bad+=1
        os.remove('%s/v.%s'%(D,n)); print('%.0f s %s %s gap %d done %d bad %d'%(time.time()-t0,j,'ok' if ok else 'BAD',g,done,bad),flush=True)
    for j in list(left):
        if len(run)>=C['limits']: break
        n=j.replace(':','.'); v='%s/v.%s'%(D,n)
        if os.path.exists(v): left.remove(j); run[j]=subprocess.Popen(['nice','-n','19','./limit.'+j.split(':')[0],v,str(C['nt']),str(C['nd']),str(C['nhid']),str(C['values']),str(C['orders']),'%s/%s.t'%(D,n),str(C['threads_limit'])],env=dict(os.environ,PH=str(C['PH']),**(dict(DENS='%s/%s.dens'%(D,n)) if C.get('dens') else {}),**(dict(KNOWN=C['known'],MASS=j.split(':')[1]) if C.get('known') else {})),stdout=open('%s/%s.log'%(D,n),'w'),stderr=subprocess.STDOUT)
    if R.poll() is not None and left and not any(os.path.exists('%s/v.%s'%(D,j.replace(':','.'))) for j in left): print('replay ended',R.returncode,'without',len(left),'points'); bad+=len(left); break
    if time.time()>tick: # processor time of this run and of all runs before (DIR/HOURS): stop at the budget
        tick=time.time()+20; used=cpu(); open(D+'/HOURS.now','w').write('%.3f\n'%(before+used))
        if before+used>C.get('budget_hours',40): print('BUDGET reached: %.1f h; stopped'%(before+used),flush=True); [q.kill() for q in run.values()]; subprocess.run(['pkill','-P',str(R.pid)]); R.kill(); bad+=1; break
    time.sleep(.5)

if R.poll() is None and not left: R.wait()
t=os.times(); open(HF,'a').write('%.3f hours %d done %d bad\n'%(cpu(),done,bad)); print('end %.0f s done %d bad %d'%(time.time()-t0,done,bad)); sys.exit(bool(bad))
