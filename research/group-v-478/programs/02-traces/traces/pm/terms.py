"""terms.py ROOT SETNUMBER FILE_NUMBER REP... : the theorems `term<number>` for these words of a set, one file, from text/meta/REP.json and the stored list of terms"""
import sys,json,re
root,S,no=sys.argv[1],int(sys.argv[2]),sys.argv[3]; reps=sys.argv[4:]; N=['','One','Two','Three','Four','Five','Six'][S]; P=((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/')
T={}
for a,b,c,d in re.findall(r'\((\d+), (-?\d+), \[\.vertex true \[([\d, ]+)\] (\d+) 0 0\]\)',open(P+'wt/fl-v3-joined/QED/FourLoop/GroupV/Set%sTerms.lean'%N).read()):
    w=tuple(map(int,c.split(',')))
    if len(w)==8: assert (w,int(d)) not in T; T[w,int(d)]=(int(a),int(b))
allT=len(T); o='';hosts=set()
for r in reps:
    m=json.load(open(P+'plans/v/traces/pm/text/meta/%s.json'%r)); assert m['set']=='Set'+N; w=tuple(ord(c)-65 for c in m['word']); k,c=T[w,m['place']+1]; hosts.add(k); q=r[1:]; R='run'+q; Y,X,e=m['Y'],m['X'],m['end']
    o+=f'''
/-- The electron line of the word `{m['word']}` with the external vertex in line {m['place']}. -/
def line{q} : List Point := [{', '.join(m['line'])}]
/-- The run of `{m['word']}` with the external vertex in line {m['place']} gives its term. -/
theorem term{q} (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos Host{k}.num line{q} ++ {R}.par_0.ls)) :
      HostLabels) * labelValue d {R}.r_{e} =
      ((64 / ({c} : ℤ) : ℚ) : ℝ) • termLabels (hostPhotons {k}) (hostDots {k}) d
        (bare {c} [{', '.join(map(str,w))}] {m['place']+1}) :=
  term_of_host_run (M := Host{k}.products) (v := line{q}) (P := {R}.par_0) (T := {R}.table)
    (ps := {R}.parts) (i := {Y}) (j := {X}) (e := {e}) (FY := {R}.FY) (FX := {R}.FX)
    (qs := {R}.labels) Host{k}.matches_num (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl {R}.gram_ok
    (by decide +kernel) (by decide +kernel) {R}.reg_zero {R}.tested (by decide +kernel)
    {R}.entry_{Y} {R}.entry_{X} {R}.entry_{e} {R}.clean_{Y} {R}.clean_{X}
    {R}.labels_tested {R}.labels_ok d
'''
imp='\n'.join('public import QED.FourLoop.GroupV.Set%s.Runs.Run%s'%(N,r[1:]) for r in reps)
open('%s/QED/FourLoop/GroupV/Set%s/Runs/Terms%s.lean'%(root,N,no),'w').write(f'''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostData
public import QED.FourLoop.GroupV.TraceLabels.HostRunTerm
{imp}

/-!
# Terms of set {N.lower()} from their runs, part {int(no)}

For each word: its line, and the theorem that the last register of its run is the term of the word
in the list of the set, up to the monomial of the photons and lines and a number. Written by a
program from the list of the terms.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.FourLoop.LineTrace (Point lineNos)
open QED.FourLoop.LineTrace.PackedSound (labelValue)
open QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.Set{N}.Runs
{o}
end QED.FourLoop.GroupV.Set{N}.Runs
''')
print('set',N,'terms with eight points',allT,'words',len(reps),'hosts',sorted(hosts))
