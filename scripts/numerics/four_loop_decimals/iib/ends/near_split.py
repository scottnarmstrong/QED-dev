"""Splits TwinEndNearData.lean into Data, System and SystemLow, and wraps two lines of TwinEndNearStart.lean."""
import os
W=os.environ['OUT_ROOT']+'/';DIR='QED/FourLoop/SetTwoB'
# the system in a file of its own
G=W+DIR+'/TwinEndNear'
t=open(G+'Data.lean').read();a=t.index('/-- Column 0 of the num');b_=t.index('/-- The matrix S, by rows.');body=t[a:b_].rstrip()+'\n';h=t[:a]
hs=h.replace(h[h.index('public import QED.FourLoop'):h.index('/-!')],'\n');i=hs.index('/-!');j=hs.index('-/',i);hs=hs[:i]+"/-!\n# The end point `u = 1`: the system\n\nThe numerators and the denominator of the system in the variable `y = 64 (1 - u)`. Integer data.\n"+hs[j:]
hs='\n'.join(l for k,l in enumerate(hs.split('\n')) if not(l=='' and hs.split('\n')[k-1]==''))
open(G+'System.lean','w').write(hs+body+t[t.rindex('\nend\n\nend '):] if '\nend\n\nend ' in t else hs+body+t[t.rindex('\nend\n'):])
h2=h.replace('public import QED.Quadrature.RegularEndUnpack\n','public import QED.FourLoop.SetTwoB.TwinEndNearSystem\n')
open(G+'Data.lean','w').write(h2+t[b_:]);print()
for k in ('System','Data'):print(k,open(G+k+'.lean').read().count('\n'))
# not more than 1500 lines: the first 27 columns in a file of their own
G=W+DIR+'/TwinEndNear';t=open(G+'System.lean').read()
a=t.index('/-- Column 0 of the num');b=t.index('/-- Column 27 of the num');e=t.rindex('\nend\n\nend ');h=t[:a]
open(G+'SystemLow.lean','w').write(h.replace('the system\n\nThe numerators and the denominator of the system','the system, columns 0 to 26\n\nThe numerators of the system')+t[a:b].rstrip()+'\n'+t[e:])
open(G+'System.lean','w').write(h.replace('public import QED.Quadrature.RegularEndUnpack','public import QED.FourLoop.SetTwoB.TwinEndNearSystemLow')+t[b:])
p=G+'Start.lean';o=[]
for l in open(p).read().split('\n'):
    if len(l)>100 and l.startswith('    ⟨'):
        k=l.index(', ') if not l.startswith('    ⟨0, ') else l.index(', ')
        o+= [l[:k+1],'      '+l[k+2:]]
    else:o.append(l)
open(p,'w').write('\n'.join(o))
