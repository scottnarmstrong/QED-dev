"""lay.py: Lean files from templates (templates/*.lean). A template is a Lean text with places @@name@@. Lines `@@if NAME@@`, `@@else@@`, `@@fi@@` (alone on a line, not nested) choose a part. Every place must have a value, and every value must be used in one of the templates of the call.
Lines longer than 100 characters, which come from other names or numbers than those of the first set, are folded: a paragraph of a comment is wrapped again, a line of code goes on in the next line, indented by four."""
import os,re,textwrap
NOSTART=re.compile(r'(:=|by|at|=|≠|<|≤|>|≥|∈|→|↔|∧|∨|\*|/|\+|-|\^|%|\+\+|×|:|,|\+\w+)( |$)')   # these do not begin a new line: `decide +kernel` cannot be parted, and an operator stays at the end of a line
D=os.path.dirname(os.path.abspath(__file__))+'/templates/'; W=100
def choose(t,v,used):
    out=[]; on=True; inside=False
    for l in t.split('\n'):
        m=re.fullmatch(r'@@(if \w+|else|fi)@@',l)
        if not m: out+= [l] if on else []; continue
        if m[1]=='fi': assert inside; inside=False; on=True
        elif m[1]=='else': assert inside; on=not on
        else: assert not inside,'nested @@if@@'; inside=True; k=m[1][3:]; used.add(k); on=bool(v[k])
    assert not inside; return '\n'.join(out)
def fold(t):
    """long lines; comments paragraph by paragraph"""
    o=[]; com=False; par=[]
    def flush():
        if any(len(x)>W for x in par):
            ind=re.match(r' *(\* )?',par[0])[0]; nx=' '*len(ind)
            for x in textwrap.wrap(' '.join(y.strip() for y in par),W,initial_indent=re.match(' *',par[0])[0],subsequent_indent=nx,break_long_words=False,break_on_hyphens=False): o.append(x)
        else: o.extend(par)
        par.clear()
    for l in t.split('\n'):
        s=l.lstrip()
        if s.startswith('/-') and not s.startswith('/-\n'): com=True
        if com:
            if s=='' or s in('-/','/-!','/-') or s[0]=='#': flush(); o.append(l)
            else:
                if s.startswith('* '): flush()
                par.append(l)
            if l.rstrip().endswith('-/'): flush(); com=False
            continue
        cont=False
        while len(l)>W and ' ' in l.strip() and not l.startswith(('public import','import')):   # a line that is one long number stays
            ind=len(l)-len(l.lstrip()); i=l.rfind(' ',0,W+1)
            while i>ind and NOSTART.match(l[i+1:]): i=l.rfind(' ',0,i)
            assert i>ind,('no place to fold',l)
            o.append(l[:i]); l=' '*(ind+(0 if cont else 4))+l[i+1:]; cont=True
        o.append(l)
    flush(); return '\n'.join(o)
def fill(name,v,used):
    t=choose(open(D+name+'.lean',encoding='utf8').read(),v,used)
    def r(m): used.add(m[1]); return str(v[m[1]])
    t=re.sub(r'@@(\w+)@@',r,t); assert '@@' not in t,name; return fold(t)
def write(out,files,v):
    """files: {path of the Lean file: name of the template}"""
    used=set(); done={}
    for p,n in files.items(): done[p]=fill(n,v,used)
    assert set(v)<=used,('values that no template uses',sorted(set(v)-used))
    for p,t in done.items():
        os.makedirs(os.path.dirname(out+p),exist_ok=True); open(out+p,'w',encoding='utf8').write(t); print(p,t.count('\n'),'lines, longest',max(map(len,t.split('\n'))))
