#!/usr/bin/env python3
"""derive.py [A|B]: writes the data files DerivativeData.lean, ChangeData.lean and the files of the kernel tests in RowBelow, RowAbove of ROWS_OUT from work/AData.lean, AChg.lean, BData.lean, BChg.lean"""
import re,sys,textwrap
from conf import *; W=T; T=WORK
HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''
def words(n): return ['no','one','two','three','four','five','six','seven','eight','nine','ten','eleven','twelve'][n]
def fill(t): return '\n'.join('\n'.join(textwrap.wrap(p,100,break_long_words=False,break_on_hyphens=False)) if not p.startswith('*') else '\n'.join(textwrap.wrap(p,100,subsequent_indent='  ',break_long_words=False,break_on_hyphens=False)) for p in t.strip().split('\n'))
def keep(t): return re.sub(r'`[^`\n]*`',lambda m:m[0].replace(' ','\x01'),t)
def doc(t): return fill(keep(t)).replace('\x01',' ')
def flat(t): return '\n'.join(textwrap.wrap(' '.join(t.split()),99,break_long_words=False,break_on_hyphens=False))
def write(ns,name,imports,text,body,op='',long=False,meta=()):
    s=HEAD+'\n'.join('public import QED.FourLoop.GroupV.'+i for i in imports)+'\n'+''.join('meta import QED.FourLoop.GroupV.'+i+'\n' for i in meta)+'\n/-!\n'+doc(text)+'\n-/\n\n@[expose] public section\n\n'
    if long: s+='set_option linter.style.longLine false\n\n'
    s+='namespace QED.FourLoop.GroupV.'+NS+'.'+ns+'\n\n'+(op+'\n\n' if op else '')+body.strip()+'\n\nend QED.FourLoop.GroupV.'+NS+'.'+ns+'\n'
    open(W+ns+'/'+name+'.lean','w').write(s); print(ns,name,len(s))
for A,ns,N,rg,use in [(A,ROWS[k]['dir'],ROWS[k]['N'],rg,sum(1 for l in open(ROWS[k]['pairs']) if l.strip())) for A,k,rg in (('A','below','0 < t < 1'),('B','above','t > 1'))]:
    if len(sys.argv)>1 and A not in sys.argv[1:]: continue
    S=NS+'.'+ns+'.'; at='`t = 0`' if A=='A' else 'the infinite end'
    s=open(T+A+'Data.lean').read(); rows=re.search(r'theta_rows R columns %d use %d "([^"]*)"'%(N,use),s)[1]
    gs=re.findall(r'theta_steps g(\d+) columns %d width (\d+) degree (\d+) "([^"]*)" "([^"]*)"'%N,s)
    B,D=re.search(r'⟨R\.n, R\.Xs\.tree, R\.tag\.tree, \[[g0-9, ]*\], (\d+), (\d+)⟩',s).groups(); n=len(rows.split()); assert s.count('theta_')==1+len(gs) and [g[0] for g in gs]==[str(i) for i in range(len(gs))]
    L=[tuple(map(int,x.split(';')[0].split(','))) for x in rows.split()]; k0=sum(k==0 for i,k,*_ in L); km=max(k for i,k,*_ in L); num=sum(len(g[4].split()) for g in gs); assert k0+num==n
    text=f'''# The derivatives of the functions of the path, for `{rg}`: numbers

With `theta = t * d/dt`, the functions `theta^k G i` are combinations of the {N} functions `H j` of the row for `{rg}`:
`lead * theta^k G i = ∑ j, X j * H j`
with polynomials `lead` and `X j` in `t` over the integers. The expansion of the row at {at} needs {use} of these functions, and there are {n-use} more from which the others are computed: {k0} rows have `k = 0`, the others belong to orders up to {km}. A row of the order `k` is computed from a row of the order `k - 1` by a step (`QED.FourLoop.GroupV.Rows.DerivativeSteps`); the {num} steps are in {words(len(gs))} group{'s' if len(gs)>1 else ''}, which {'are' if len(gs)>1 else 'is'} tested together.

* `further`: the rows. The text contains one word `i,k,d,e;lead;j:X j;…` for each row (`QED.FourLoop.GroupV.Rows.DerivativeText`), polynomials with the lowest power first. The first {use} rows are `further.used`.
* {', '.join('`steps%s`'%g[0] for g in gs)}: the steps, one word `a,b;U;W;g;j:cof j;…` for each step from the row `a` to the row `b`, after the sizes of the numbers in each column.
* `derivativeRows`: all together, in the form of the test. `certificate` proves the equations.'''
    body=f'derivative_rows further functions {N} used {use} "{rows}"\n\n'+''.join(f'derivative_steps steps{a} functions {N} width {b} degree {c} "{flat(z)}" "{t}"\n\n' for a,b,c,z,t in gs)
    body+=f'''/-- The rows of the derivatives and their steps. -/
noncomputable def derivativeRows : Rows.DerivativeRows :=
  ⟨further.count, further.row, further.tag, [{', '.join('steps'+g[0] for g in gs)}], {B}, {D}⟩'''
    write(ns,'DerivativeData',['Rows.DerivativeRows'],text,body,'',True,['Rows.DerivativeText'])
    s=open(T+A+'Chg.lean').read(); den=re.search(r'chg_cols C of l\.cols "([^"]*)"',s)[1]
    bs=re.findall(r'chg_block b(\d+) rows %d columns %d width (\d+) degree (\d+) "([^"]*)" "([^"]*)" "([^"]*)"'%(N,NF),s); assert s.count('chg_')==1+len(bs) and [b[0] for b in bs]==[str(i) for i in range(len(bs))] and len(den.split())==NF
    assert re.search(r'⟨\[%s\], C⟩'%', '.join('b'+b[0] for b in bs),s); nr=[len(b[4].split()) for b in bs]; assert sum(nr)==N
    text=f'''# The change to the functions of the row for `{rg}`: numbers

The functions `H i = ∑ k, S i k * G k` of the row, with the matrix `S` of `functionMatrix`, solve the system of the row if `S' + S A = A' S`, where `A` belongs to the equations along the path and `A'` to the system of the row. For each row `i` this identity is tested with polynomials `w`, `P` and `a k` over the integers (`QED.FourLoop.GroupV.Rows.BlockTest`): `P` is `w` times the leading polynomial of the row `i`, and `a k` times the leading polynomial of the function `k` is `P * S i k`.

* `denominators`: the columns of `S`, each with a common denominator of its entries;
* {', '.join('`block%s`'%b[0] for b in bs)}: the polynomials, for {', '.join(map(str,nr))} rows. The three texts contain the sizes of the numbers for each function of the path; one word `i;w;P` for each row; one word `k;q:a k;…` for each function `k`, where `q` is the place of the row in the block (`QED.FourLoop.GroupV.Rows.ChangeText`), polynomials with the lowest power first.
* `changeData`: all together, in the form of the test. `isChange` proves the change of the functions.'''
    if len(bs)==1: text=text.replace('polynomials, for %d rows'%nr[0],'polynomials for the %d rows'%nr[0])
    body=f'common_denominators denominators of functionMatrix.columns "{flat(den)}"\n\n'+''.join(f'change_block block{a} rows {N} functions {NF} width {b} degree {c} "{flat(z)}" "{r}" "{f}"\n\n' for a,b,c,z,r,f in bs)
    body+=f'''/-- The data of the change of the functions. -/
noncomputable def changeData : Rows.ChangeData := ⟨[{', '.join('block'+b[0] for b in bs)}], denominators⟩'''
    write(ns,'ChangeData',['Rows.ChangeTest',S+'FunctionMatrix'],text,body,'',True,['Rows.ChangeText'])
    # the tests
    for a,_,_,_,t in gs:
        m=len(t.split()); body=''
        if a=='0': body=f'''/-- The system of the row has {N} functions, and the numbers in its columns increase. -/
theorem system_test : Rows.systemTest system.all {N} = true := by
  decide +kernel

/-- Each row of the order `k > 0` is the end of a step from a row of the order `k - 1`. -/
theorem numbers_test : derivativeRows.numbersTest {NF} = true := by
  decide +kernel

/-- The rows of the order `0`. -/
theorem bases_test : derivativeRows.basesTest functionMatrix.tree.get {N} = true := by
  decide +kernel

'''
        body+=f'''/-- The {m} steps of the group {a}. -/
theorem group{a}_test : (derivativeRows.group {a}).test system.all {N} = true := by
  decide +kernel'''
        text=f'''# The derivatives of the functions of the path, for `{rg}`: {'first tests' if a=='0' else 'steps of the group '+a}

{'The tests of the numbers, of the rows of the order `0` and of the first group of steps' if a=='0' else 'The test of a group of steps'} (`derivativeRows`). The value of a test is computed by reduction in the kernel.'''
        write(ns,'DerivativeTest'+a,[S+'DerivativeData',S+'System']+([S+'FunctionMatrix'] if a=='0' else []),text,body)
    for b,r in zip(bs,nr):
        a=b[0]; body=''
        if a=='0': body=f'''/-- The tests that belong to no block. -/
theorem change_test : changeData.globalTest system.all pathSystem.all functionMatrix
    functionMatrix.columns functionMatrix.tree.get functionMatrix.columns.tree.get {N} {NF} =
      true := by
  decide +kernel

'''
        body+=f'''/-- The {r} rows of the block {a}. -/
theorem block{a}_test :
    block{a}.test system.tree.get pathSystem.all denominators {N} {NF} = true := by
  decide +kernel'''
        text=f'''# The change to the functions of the row for `{rg}`: {'first tests' if a=='0' else 'rows of the block '+a}

{'The tests of the systems, of the matrix and of the first block of rows' if a=='0' else 'The test of a block of rows'} (`changeData`). The value of a test is computed by reduction in the kernel.'''
        write(ns,'ChangeTest'+a,[S+'ChangeData',S+'System',NS+'.PathSystem'],text,body)
