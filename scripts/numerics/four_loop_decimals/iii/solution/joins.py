"""Join/: the link tests between the stored conditions and the proved rows."""
from place import output
H='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''
D='QED.FourLoop.SetThree.Num.'
def f(n,imps,title,text,body):
    open(output('Join/'+n+'.lean'),'w').write(H+'\n'.join('public import '+i for i in imps)+f'\n\n/-!\n# {title}\n\n{text}\n-/\n\n@[expose] public section\n\nopen QED.FourLoop.SetThree.Num.EndRows\nopen QED.Quadrature.ComplexPanel\n\nnamespace QED.FourLoop.SetThree.Num.Final\nopen NumData\n\n'+body+'\nend QED.FourLoop.SetThree.Num.Final\nend\n')
K=':= by\n  decide +kernel\n\n'
inner=[('16','AtSixteen.row AtSixteen.cert.wt 51 (2 ^ 37) (2 ^ 40) end9 row16','The relation of the point `16`, at `T = 9`.'),
 ('1a','AtOne.rowA AtOne.cert.wt 50 (2 ^ 33) (2 ^ 40) end13 row1a','The first relation of the point `1`, at `T = 13 / 8`.'),
 ('1b','AtOne.rowB AtOne.cert.wt 50 (2 ^ 32) (2 ^ 40) end13 row1b','The second relation of the point `1`, at `T = 13 / 8`.')]
b=''.join(f'/-- {t} -/\ntheorem link{n} :\n    innerLink {a} = true {K}' for n,a,t in inner)
f('LinkInner',[D+'NumbersFinal',D+'Disc.Point9Data',D+'Disc.Point13Data'],'The relations of the points `16` and `1`',
 'The entries, the errors and the weights of the stored conditions are those of the proved rows.',b)
inf=[(0,0),(1,0),(1,1),(1,2)]+[(2,j) for j in range(5)]+[(3,j) for j in range(1,6)]
zero=[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)]
def end(nm,cert,N,s,pt,T,rows,last):
    b=f'/-- The weights of the conditions at `T = {T}`. -/\ntheorem linkWeight{nm} : weightLink {cert}.cert {N} (2 ^ 40) {pt}.u = true {K}'
    for c,j in rows: b+=f'theorem link{nm}{c}_{j} : rowLink {cert}.cert {N} {s} (2 ^ 40) {c} {j} row{nm}{c}_{j} = true {K}'
    if last: b+=f'theorem linkLast : rowLink {cert}.cert {N} {s} (2 ^ 40) 3 0 rowLast = true {K}'
    b+=f'theorem empty{nm} : ∀ c < 25, {pt}.V.getD c [] = [] {K}'
    b+=f'/-- The known vector is the approximate solution at `T = {T}`. -/\ntheorem ones{nm} : {pt}.V.getD 25 [] = {cert}.solOnes {K}'
    return b
f('LinkInf',[D+'NumbersFinal',D+'Disc.Point40Data'],'The conditions at `T = 40`','The entries, the errors and the weights of the stored conditions are those of the rows at infinity.',end('Inf','AtInfinity',51,15,'end40','40',inf,True))
f('LinkZero',[D+'NumbersFinal',D+'Disc.Point38Data'],'The conditions at `T = 3 / 8`','The entries, the errors and the weights of the stored conditions are those of the rows at `T = 0`.',end('Zero','AtZero',50,20,'end38','3 / 8',zero,False))
b=''.join(f'theorem linkUnit{k} : unitLink {k} row{k} = true {K}' for k in (1,3,6))+f'theorem linkFar : farLink rowFar = true {K}theorem empty4 : end4.V = [] := rfl\n\ntheorem weight4 : ∀ i < 51, 0 < end4.u.getD i 0 {K}'
for d in ('59','16','63','31','1'): b+=f'theorem right{d} : rightTest base{d} = true {K}'
b+=f'theorem at40 : base63.isAt 1 40 1 = true {K}theorem at38 : base1.isAt (-1) 3 8 = true {K}theorem length63 : disc63.length = 26 := rfl\n\ntheorem length1 : disc1.length = 26 := rfl\n'
f('LinkDisc',[D+'NumbersFinal',D+'Disc.Point4Data']+[D+f'Disc.D{d}.{x}' for d in ('59','16','63','31','1') for x in (['Path','Data'] if d in('63','1') else ['Path'])],'The discs and the conditions at `T = 23 / 4`','The discs are in the right half plane, the paths end at `T = 40` and `T = 3 / 8`, and the conditions\nat `T = 23 / 4` are three functions of the system and the row at infinity.',b)
