"""Parser of plans/m3/densities.txt (nothing imported from plans/m3)."""
import re,ast
F='QED-he6/plans/m3/densities.txt'
def parse():
    out={};cur=None
    for l in open(F):
        l=l.rstrip('\n')
        if l.startswith('## '): cur=tuple(l[3:].split()); out[cur]=[]; continue
        m=re.match(r'^(\w+) sign (-?1) c (\S+) nu (\{.*\})',l)
        if m: t=dict(name=m[1],sign=int(m[2]),c=m[3],nu=ast.literal_eval(m[4])); out[cur].append(t); continue
        s=l.strip()
        for k in('U','E','M'):
            if s.startswith(k+': '): t[k]=s[len(k)+2:].strip()
        if s.startswith('vars: '): t['vars']=ast.literal_eval(s[6:])
    return out
def ex(s): return re.sub(r'(?<![\w.])(\d+)/(\d+)(?!\w)',r'fmpq(\1,\2)',s).replace('^','**')
def split(s):   # split at top level ' + ' for exponent pieces
    r=[];k=0;b=0
    for i,c in enumerate(s):
        k+=(c=='(')-(c==')')
        if k==0 and s[i:i+3]==' + ': r.append(s[b:i]); b=i+3
    return r+[s[b:]]
