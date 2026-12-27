"""Breaks lines over 100 characters at the last safe blank; continuation lines get four more blanks."""

def wrap_file(p):
    out=[];n=0
    L=open(p).read().split('\n')
    for l in L:
        while len(l)>100:
            ind=len(l)-len(l.lstrip()); best=None; depth=0; cand=[]
            for i,c in enumerate(l):
                if c in '([{⟨|' and c!='|': depth+=1
                if c in ')]}⟩': depth-=1
                if c==' ' and ind<i<=100: cand.append((depth,-i))
            good=[c for c in cand if -c[1]>60] or cand
            i=-min(good)[1]
            out.append(l[:i].rstrip()); l=' '*(ind+4)+l[i:].lstrip(); n+=1
        out.append(l)
    open(p,'w').write('\n'.join(out))
