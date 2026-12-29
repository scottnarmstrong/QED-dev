"""run.py SETFILE [FIRST [LAST]]: the numerical steps of a set, in the order of the list `steps` of the set file (with STEPS=search_steps the preparation and the search of the row): [output, memory, environment, program and arguments]. A step whose output exists is skipped. Times (processor, clock, largest memory of one process) go to log/TIMES.txt."""
import json,os,re,subprocess,sys,time
H=((os.getenv('QED_WORK') or os.getcwd()) + '/'); D=H+'plans/v/chain/'; S=os.path.abspath(sys.argv[1]); C=json.load(open(S)); os.chdir(C['numbers']['folder']); PY=H+'plans/ivbcd/e1/conv/py'; F=int(sys.argv[2]) if len(sys.argv)>2 else 0; L=int(sys.argv[3]) if len(sys.argv)>3 else 999
env=dict(os.environ,ROWSET=S,PYTHONDONTWRITEBYTECODE='1')
for k,(out,mem,ev,cmd) in enumerate(C['numbers'][os.environ.get('STEPS','steps')]):
    if not F<=k<=L or os.path.exists(out) or (out.endswith('.done') and os.path.exists(out)): continue
    while True:          # MINFREE in GB and MAXLOAD from the environment: a step waits for them
        fr=int(re.search(r'MemAvailable:\s+(\d+)',open('/proc/meminfo').read()).group(1))/1e6; lo=os.getloadavg()[0]
        if fr>=float(os.environ.get('MINFREE',0)) and lo<=float(os.environ.get('MAXLOAD',1e9)): break
        time.sleep(30)
    a=cmd.split(); lg='log/%02d_%s.log'%(k,re.sub(r'\W+','_',out.split('/')[-1])); e=dict(env,OFF_MEM=mem,**dict(x.split('=') for x in ev.split())); t=time.time()
    prog=[PY,D+('num/' if os.path.exists(D+'num/'+a[0]) else '')+a[0]]+a[1:] if a[0]!='mv' else a
    r=subprocess.run([H+'bin/off','/usr/bin/time','-f','TIME %U %S %M']+prog,env=e,stdout=open(lg,'w'),stderr=subprocess.STDOUT); q=re.findall(r'TIME (\S+) (\S+) (\d+)',open(lg).read())
    if out.endswith('.done') and r.returncode==0: open(out,'w').close()
    ok=r.returncode==0 and os.path.exists(out); s='%02d %-34s %s processor %.0f s, clock %.0f s, largest process %.1f GB'%(k,out,'ok' if ok else 'FAILED',sum(map(float,q[-1][:2])) if q else -1,time.time()-t,int(q[-1][2])/1e6 if q else -1); print(s,flush=True); open('log/TIMES.txt','a').write(s+'\n')
    if not ok: print(open(lg).read()[-1500:]); sys.exit(1)
