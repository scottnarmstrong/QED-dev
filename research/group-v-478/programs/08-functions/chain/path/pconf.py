"""pconf.py: settings of one set for the first steps of the path. PATHSET = sets/*.json, PATH_OUT = output folder; the programs work in PATH_OUT/first, where w/ has links to the inputs named in the settings (from PATH_OUT/relations if relations.sh made them, else from the folder of the set).
Nothing is written through a link: out(name) refuses the name of an input and writes a new file."""
import json,os,sys
C=json.load(open(os.environ['PATHSET'])); D=os.environ['PATH_OUT'].rstrip('/')+'/first/'; os.makedirs(D+'w',exist_ok=True); os.chdir(D)
sys.path[:0]=[C['programs'],os.path.dirname(C['programs'].rstrip('/').rsplit('/',1)[0])+'/src']; sys.dont_write_bytecode=True
RD=os.path.dirname(os.path.dirname(D))+'/relations/'; FD=os.path.dirname(os.path.dirname(D))+'/factors/'   # factors.py (step 9)
for x in C['inputs']:          # tables made by relations.sh for this output folder come first, then those of the folder of the set
    y=FD+{'w/own.rec':'own.rec','w/factors3.pkl':'factors.pkl'}.get(x,'-'); src=RD+x if os.path.isfile(RD+x) and not os.path.islink(RD+x) else y if os.path.isfile(y) else C['folder']+x
    if os.path.islink(x) and os.readlink(x)!=src: os.unlink(x)
    if not os.path.lexists(x): os.symlink(src,x)
    assert os.path.islink(x) and os.path.isfile(x),('no input',x)
def out(n,mode='w'):
    assert n not in C['inputs'] and not os.path.islink(n),('this is an input',n); return open(n,mode)
data=lambda f:[[a.strip() for a in l.split('|')] for l in open(f) if l[0]!='#' and l.strip()]
