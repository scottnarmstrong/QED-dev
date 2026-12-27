"""Formatting of the Lean data files."""
import textwrap
def fmt(x):
    if isinstance(x,tuple): return '('+', '.join(map(fmt,x))+')'
    if isinstance(x,list): return '['+', '.join(map(fmt,x))+']'
    return str(x)
def fst(s): return '['+', '.join(f'({x[0]}, ⟨{x[1]}, {x[2]}⟩)' for x in s)+']'
def wrap(s): return '\n'.join(textwrap.wrap(s,96,initial_indent='  ',subsequent_indent='  ',break_long_words=False,break_on_hyphens=False))
HD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

%s

/-!
# %s
%s-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.%s
open QED.Quadrature.EndRow

'''
def split(d,x):
    """definition with a long literal cut into pieces"""
    return d+' :=\n'+wrap(x)+'\n\n'
def parts(name,ty,items,doc):
    """a long list as an append of parts of about 6000 characters"""
    ps=[]; cur=[]; sz=0
    for x in items:
        t=fmt(x)
        if cur and sz+len(t)>6000: ps.append(cur); cur=[]; sz=0
        cur.append(t); sz+=len(t)
    ps.append(cur)
    if len(ps)==1: return f'/-- {doc} -/\n'+split(f'def {name} : {ty}','['+', '.join(ps[0])+']')
    r=''.join(f'/-- {doc[:-1]}, part {i}. -/\n'+split(f'def {name}{i} : {ty}','['+', '.join(q)+']') for i,q in enumerate(ps))
    return r+f'/-- {doc} -/\n'+split(f'def {name} : {ty}',' ++ '.join(f'{name}{i}' for i in range(len(ps))))
