"""pathfiles.py: the files about the functions of the path that are general up to sizes and lists: PathEquations, PathFunctions, PathEnds, PathBounds, PathBoundTrees, PathSolution, PathTables, and RowWeights.
Reads the lists of the functions (set file: numbers.functions and path.rest), the coefficients of the final integrals (path.final), the table of the exponents (numbers.exponents) and the end at t = 0. Set file, entry "path": relations = number of the further relations between the functions, lowest_order = the lowest order in d - 4 of the relation tables, times -1; scale = the common factor of the coefficients of the final integrals.
The files use general names of the library (fnTab, fnT, hostCombination, ...); that these cover the functions of a new set is not a matter of this program."""
import sys,textwrap
from conf import *; import lay
from closerows import end,form,frac
P=C['path']; WORD='zero one two three four five six seven eight nine ten eleven twelve'.split()
count=lambda n,s:'%s %s%s'%(WORD[n] if n<len(WORD) else n,s,'' if n==1 else 's')
rd=lambda p:[[x.strip() for x in l.split('|')] for l in open(p,encoding='utf8') if l.strip() and l[0]!='#']
def lists():
    """the functions with an equation, the others, and the final integrals as (number, place on the path or 0, denominator, coefficients)"""
    a,b=rd(C['numbers']['functions']),rd(P['rest']); assert [int(l[0]) for l in a+b]==list(range(len(a)+len(b))),'the functions are not numbered from 0'; assert len(a)==NF,(len(a),NF)
    A,B=[int(l[1]) for l in a],[int(l[1]) for l in b]; assert sorted(A+B)==list(range(len(A+B))),'the numbers in the table of all functions are not complete'
    place={int(l[10]):(int(l[1]),int(l[0]) if int(l[0])<NF else 0) for l in a+b if l[10]!='-'}; key={int(l[10]):l[11] for l in a+b if l[10]!='-'}; f=[]
    for l in open(P['final'],encoding='utf8'):
        if l[:2]!='F ': continue
        n,h,k=[x.strip() for x in l[2:].split('|')]; n=int(n); h=h.split(); assert h[1]=='0' and len(h)<=7,('a final integral with a pole or with too many orders',n)
        if '/' not in key[n] and k!='-': assert key[n]==k,('the two files have different integrals at the number',n,key[n],k)
        f.append((n,)+place[n]+(int(h[0],16),[int(x,16) for x in h[2:]]))
    f.sort(); assert [x[0] for x in f]==list(range(1,len(f)+1))==sorted(place); return A,B,[x[1:] for x in f]
def words(items,w=98):
    o=[]; l='  '
    for k,x in enumerate(items):
        x+=',' if k<len(items)-1 else ']'
        if len(l)+len(x)+1>w: o.append(l.rstrip()); l='  '
        l+=x+' '
    return '\n'.join(o+[l.rstrip()])
def table(f,n=10):
    o=[]; parts=[f[a:a+n] for a in range(0,len(f),n)]
    for q,p in enumerate(parts):
        o.append('/-- Part %d of `finalTable`. -/\ndef finalTable%d : List (ℕ × ℕ × ℕ × List ℤ) := ['%(q+1,q+1))
        for t,(a,b,d,c) in enumerate(p):
            x='  (%d, %d, %d, [%s])%s'%(a,b,d,', '.join(map(str,c)),',' if t<len(p)-1 else ']')
            while len(x)>100: i=x.rfind(' ',0,100); o.append(x[:i]); x='    '+x[i+1:]
            o.append(x)
        o.append('')
    return '\n'.join(o).rstrip('\n'),len(parts)
def total(m,w=100):
    t='def finalTable : List (ℕ × ℕ × ℕ × List ℤ) :=\n'; l='  '
    for q in range(1,m+1):
        x='finalTable%d'%q+(' ++' if q<m else '')
        if len(l)+len(x)>w: t+=l.rstrip()+'\n'; l='      '
        l+=x+' '
    return t+l.rstrip()
def main():
    A,B,f=lists(); I=C['infinity']; r,e,v,names=end('below'); parts,m=table(f); ex=json.load(open(C['numbers']['exponents'])); c=sum(ex[str(i)][2] for i in A)
    known=[] if form() else I; K={}; n=len(A)+len(B)
    if known: k=known[0]; K=dict(constant=k['function'],constant_name=k['name'],value=text(frac(k['value'])),theorem=k['theorem'])
    L='/-- The numbers in `fnTab` of the %d functions with an equation along the path. -/\ndef pathFunctionList : List ℕ := [\n%s\n\n/-- The other %d functions. They have no equation along the path. -/\ndef otherFunctionList : List ℕ := [\n%s\n\n%s'%(NF,words(list(map(str,A))),len(B),words(list(map(str,B))),parts)
    lay.write(T,dict({x+'.lean':x for x in ('PathEquations','PathFunctions','PathEnds','PathBounds','PathBoundTrees','PathSolution','PathTables')},**{'RowWeights.lean':'RowWeights'}),
        dict(v,NS=NS,NAME=NAME,NF=NF,all=n,others=len(B),rows=n+P['relations'],allrows=n+P['relations']+NF,relations=count(P['relations'],'relation'),lowest=P['lowest_order'],scale=P['scale'],final=len(f),final_last=len(f)-1,lists=L,table=total(m),
            known=bool(known),constants='the %s'%count(c,'constant function')+(' their value' if c!=1 else ' its value'),pairs=', '.join('(block0_%d, %s)'%(j,x) for j,x in enumerate(names)),**K))
if __name__=='__main__': main()
