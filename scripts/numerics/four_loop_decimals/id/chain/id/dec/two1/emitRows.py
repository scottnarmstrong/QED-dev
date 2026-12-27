"""Prints Num/TwoRows.lean from rows.json and the two text templates."""
import json,sys
sys.argv=['x','none']; sys.path.insert(0,'.'); from emit2 import wrap,li,polS
R=json.load(open('rows.json')); UP={(0,(1,1,1,0,0,0,0,0,0)):4,(3,(1,1,1,1,0,0,0,0,0)):5,(3,(1,1,1,2,0,0,0,0,0)):6,(5,(1,1,1,1,0,0,0,0,0)):7,(18,(1,1,1,1,1,0,0,0,0)):8}
key=lambda k,e: sum((x+6)<<(4*j) for j,x in enumerate(e))+(k<<36); pd=lambda p:{(a,b):c for a,b,c in p}
print(open('rows_head.txt').read())
NM={1:'the words with one photon and one mass insertion',2:'two mass insertions',3:'one mass insertion'}
for w,Q,E in R:
    print(f'/-- The denominator of the row of {NM[w]}. -/\n'+wrap(f'def rowQ{w} : List (ℕ × ℕ × ℤ) := '+polS(pd(Q)))+'\n')
    for k,e,p in E: print(f'/-- The coefficient of `up{UP[k,tuple(e)]}` in the row of {NM[w]}. -/\n'+wrap(f'def rowP{w}_{UP[k,tuple(e)]} : List (ℕ × ℕ × ℤ) := '+polS(pd(p)))+'\n')
    print(f'/-- The row of {NM[w]}. -/\n'+wrap(f'def rowE{w} : List (ℕ × List (ℕ × ℕ × ℤ)) := '+li(f'({key(k,e)}, rowP{w}_{UP[k,tuple(e)]})' for k,e,p in E))+'\n')
print(open('rows_tail.txt').read().rstrip())
