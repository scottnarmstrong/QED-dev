"""conf.py: the data of one set, from the file named in ROWSET (sets/*.json), and the output folder ROWS_OUT. All sizes, points and exponents are read from the raw files; the set file has only choices and paths."""
import json,os,pickle,sys
from fractions import Fraction as Fr
sys.set_int_max_str_digits(0); sys.path[:0]=[((os.getenv('QED_WORK') or os.getcwd()) + '/plans/ivm/rowleg'),((os.getenv('QED_WORK') or os.getcwd()) + '/plans/ivm/joint')]
import rowleg as rl; rl.OFF=1
C=json.load(open(os.environ['ROWSET'])); NS=C['namespace']; NAME=C['name']; V=C['trial']; T=os.environ['ROWS_OUT'].rstrip('/')+'/'; WORK=T+'work/'; os.makedirs(WORK,exist_ok=True)
read_system=lambda sub:json.load(open(V+'sys_%s.json'%sub))
NF=read_system('F')['N'] if 'N' in read_system('F') else len(read_system('F')['cols'])
def points(legs):
    """the points of a row, from the centres and radii of its legs"""
    p=[]; L=[pickle.load(open(V+'leg_%s.pkl'%l,'rb')) for l in legs]
    for l in L:
        b=l['blocks'][0]; far=l['kind']=='far'; a,c=(Fr(b['Q'],b['R']),None) if far else (Fr(b['C']-b['R'],b['Q']),Fr(b['C']+b['R'],b['Q']))
        if not far and l is L[0]: a=Fr(b['C'],b['Q'])                 # the first leg begins at its centre, a singular point
        if not far and l is L[-1]: c=Fr(b['C'],b['Q'])
        if p: assert p[-1]==a,('the legs do not fit together',p[-1],a)
        p+=([] if p else [a])+([c] if c is not None else [])
    return p
text=lambda q:str(q.numerator) if q.denominator==1 else '%d / %d'%(q.numerator,q.denominator)
ROWS={}
for k,d,n in (('below','RowBelow','the row for `0 < t < 1`'),('above','RowAbove','the row for `t > 1`')):
    r=C['rows'][k]; P=points(r['legs']); e=r['legs'].index(r['end']); os.makedirs(T+d,exist_ok=True)
    assert e==(0 if k=='below' else len(r['legs'])-1)
    ROWS[k]=dict({q:x for q,x in r.items() if q!='end'},end_name=r['end'],dir=d,sub=r['system'],name=n,end={e:'`t = 0`' if k=='below' else 'infinity'},pts=[text(x) for x in P],P=P,N=read_system(r['system'])['N'],
                 parted=any(x[0]!='1' or x[1] for x in r['leg_parts'].values()))
