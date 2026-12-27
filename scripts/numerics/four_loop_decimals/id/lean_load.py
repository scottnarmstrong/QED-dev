"""A parser of the list definitions of a Lean table file."""
import re

def load(path):
    s=open(path).read()
    s=re.sub(r'/-.*?-/','',s,flags=re.S); s=re.sub(r'--.*','',s); env={}
    for p in re.split(r'\n(?=(?:private |noncomputable |@\[[a-z ]*\] ?)*def |theorem |end |lemma |private theorem )',s):
        m=re.match(r'(?:private |noncomputable |@\[[a-z ]*\] ?)*def (\w+)\s*:(.*?):=(.*)',p,flags=re.S)
        if not m: continue
        b=m.group(3).replace('⟨','(').replace('⟩',')').replace('++','+'); b=' '.join(b.split())
        env[m.group(1)]=(b,)
    cache={}
    class E(dict):
        def __missing__(self,k):
            if k in cache: return cache[k]
            if k not in env: raise KeyError(k)
            cache[k]=eval(env[k][0],{'__builtins__':{}},self); return cache[k]
    return E()
