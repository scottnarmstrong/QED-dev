"""Writes QED/FourLoop/SetOneD/Num/WordOneData{A,B,C}.lean: the data of the words with one photon,
one file for each set of lines. The atoms are read from ElectronMassLink<word>.lean."""
import re,json,itertools
from paths import SRC,OUT
from word_one_labels import vectors
GR={'A':['00113','00131','00311','03011'],'B':['01013','01031','01301','03101'],'C':['01103','01130','01310','03110']}; L=2
sL=lambda x:'['+', '.join(map(str,x))+']'
sP=lambda p:'['+', '.join('(%d, %s)'%(c,sL(v)) for c,v in p)+']'
ix={(0,0):0,(0,1):1,(1,1):3}
nums=lambda t:[tuple(map(int,x)) for x in re.findall(r'\((-?\d+), (\d+)\)',t)]
def ftxt(name,val,ind='  '):
    out=[]; cur=ind+name+' :='
    for w in val.split(' '):
        if len(cur)+1+len(w)>98: out.append(cur); cur=ind+'  '+w
        else: cur+=' '+w
    return '\n'.join(out+[cur])
def atoms(w,vec):
    link=open(SRC+f'ElectronMassLink{w}.lean').read(); body=re.search(r'cov := .*',link,re.S).group(0)
    cov=nums(re.search(r'cov := \[(.*?)\]\]',body,re.S).group(1)); mean=nums(re.search(r'mean := \[(.*?)\]',body,re.S).group(1))
    y=int(re.search(r'y := (\d+)',body).group(1)); rate=int(re.search(r'rate := (\d+)',body).group(1)); at={}; assert len(cov)==25 and len(mean)==5
    def put(a,poly):
        poly=sorted((c,v) for v,c in poly.items() if c)
        if a in at: assert at[a]==poly,(w,a,at[a],poly)
        at[a]=poly
    for i in range(5):
        for j in range(5):
            s,a=cov[5*i+j]
            if i!=j and s:
                o={}
                for p,q in itertools.product(range(L),repeat=2): k=(ix[min(p,q),max(p,q)],); o[k]=o.get(k,0)+s*vec[i][p]*vec[j][q]
                put(a,o)
        s,a=mean[i]; o={(6+p,):s*vec[i][p] for p in range(L)}; o[()]=s*vec[i][L]; put(a,o)
    put(rate,{(11,):1}); return [at.get(a,[]) for a in range(max(at)+1)],y
def word(w):
    b=build(w,TR(w)); J=json.loads(json.dumps(b['J'])); at,y=atoms(w,[[-c for c in v] for v in vectors(w)]);          # the table has the external momentum in the other direction; the total power of the means is even
    ln=J['sector_s']['lines']; den=J['Hs'][0][1]; F=J['join']
    cnt=lambda m,D:[m.count(tuple(g)) for g in D]; cd=lambda c:[(int(x),[10]*a) for a,x in sorted(c.items())]
    Z=lambda z:'['+', '.join(f"({sL(r)}, {sL(cnt(m,J['sector_rest']['dots']))}, {sP(cd(c))})" for (r,m),c in sorted(z.items()))+']'
    det={t:x for t in itertools.combinations(range(len(ln)),2) for x in [(ln[t[0]][1][0]*ln[t[1]][1][1]-ln[t[0]][1][1]*ln[t[1]][1][0])**2] if x}
    sec=lambda s:'⟨2, [%s], [%s]⟩'%(', '.join('(%d, %s)'%(m,sL(v)) for m,v in s['lines']),', '.join('(%d, %d)'%tuple(d) for d in s['dots']))
    body='\n'.join([ftxt('loop',sec(J['sector_s'])),ftxt('rest',sec(J['sector_rest'])),ftxt('den',sL(den)),ftxt('line',sL(J['parameters'])),ftxt('join',sL(F)),
      ftxt('H','['+', '.join('(%s, %s)'%(sL(h[2]),sP([(x,[10]*a+[9]*e) for a,e,x in h[3]])) for h in J['Hs'])+']'),ftxt('H₀',Z(b['R0'])),ftxt('H₁',Z(b['R1'])),
      ftxt('det',sP([(x,list(t)) for t,x in sorted(det.items())])),ftxt('atom','['+', '.join(sP([(c,list(v)) for c,v in a]) for a in at)+']'),'  y := %d'%y])
    return f'/-- The data of the word `{w}`. -/\ndef data{w} : WordData where\n{body}\n'
from word_one_labels import build,TR
if True:
    for g,ws in GR.items():
        s='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordData

/-!
# Words with one photon as combinations of values: data

The labels and coefficients of the words %s and %s, which have the same lines.
The checks are in `WordOneCheck%s`.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.OneWord

%s
end QED.FourLoop.QuenchedLoop.Num.OneWord
end
'''%(', '.join(ws[:-1]),ws[-1],g,'\n'.join(map(word,ws)))
        open(OUT+f'Num/WordOneData{g}.lean','w').write(s)
