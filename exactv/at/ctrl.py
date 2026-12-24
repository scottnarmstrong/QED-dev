"""controls on an exported JSON; classes are recomputed by check.py itself (cls entries of removed terms are dropped)"""
import json,sys,subprocess,copy,random,os,math
fn=sys.argv[1]; J=json.load(open(fn)); TN=[t['name'] for t in J['terms']]; pre='f3'+J['family'][2]
def run(label,K):
    f='ctl_%s.json'%J['family']; json.dump(K,open(f,'w'),separators=(',',':')); o=subprocess.run([sys.executable,'check.py',f],capture_output=True,text=True).stdout.strip().split('\n')[-1]; print(label.ljust(38),o[:170],flush=True); os.remove(f); return o.startswith('ALL')
def drop(ii):
    K=dict(J); K['terms']=[t for i,t in enumerate(J['terms']) if i not in ii]; mp={i:j for j,i in enumerate(i for i in range(len(TN)) if i not in ii)}
    K['rays']=[dict(r,cls=[c for c in ([mp[i] for i in c if i in mp] for c in r['cls']) if c]) for r in J['rays']]; return K
def scale(ii,a=2):
    K=dict(J); K['terms']=[dict(t,num=[[[x*a for x in c],m] for c,m in t['num']]) if i in ii else t for i,t in enumerate(J['terms'])]; return K
run('unchanged',J)
for i,t in enumerate(TN): run('left out '+t,drop({i}))
for i,t in enumerate(TN): run('times 2: '+t,scale({i}))
ins={i for i,t in enumerate(TN) if ':' in t}
if ins: run('insertion (all os,fw) times 2',scale(ins)); run('insertion left out',drop(ins))
for g in json.loads(sys.argv[2]) if len(sys.argv)>2 else []: run('left out together '+str(g),drop({TN.index(x) for x in g}))
