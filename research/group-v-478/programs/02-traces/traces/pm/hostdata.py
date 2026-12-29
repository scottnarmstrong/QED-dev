import json,re,itertools,collections
s=open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/ideas/check-count/pm/whole/join/AllHosts.lean')).read()
H=collections.defaultdict(list)
for k,i,b in re.findall(r'def g(\d+)_(\d+) : [^=]*:= (.*?)\ntheorem',s,re.S): H[int(k)].append(eval(b))
print('hosts',sorted(H),{k:len(v) for k,v in H.items()})
for k in sorted(H):
    M=H[k][0]; r={}
    for n in range(1,5):
        for S in itertools.combinations(range(1,5),n):
            c=collections.Counter()
            for i in (0,)+S:
                for j in (0,)+S:
                    for v,a in M[i][j]: c[v]+=a
            c={v:a for v,a in c.items() if a}
            if c.get(0)==1 and len(c)==2:
                v=[v for v in c if v][0]
                if c[v]==-2: r[S]=v-1
    print(k,sorted(r.items(),key=lambda x:x[1]))
    H[k]=(M,sorted(r.items(),key=lambda x:x[1])); assert [v for _,v in H[k][1]]==list(range(4,11))
sys_=__import__('sys'); sys_.path.insert(0,((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/traces/pm'))
pr=lambda l:'['+', '.join('(%d, %d)'%tuple(x) for x in l)+']'
o='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.RunTerm

/-!
# The scalar products and the lines of the 17 hosts

For each host `k` the namespace `Host<k>` has what a run on this host needs.

* `products`: the scalar products of the electron momentum and of the four photon momenta as sums of
  labels; the label `z` has the number `z + 1`, the constant the number `0`;
* `num`: the number of a line, from the momenta in it;
* `matches_num`: these products and numbers are those of the stored host;
* `injective`: different lines of the host have different photons.

Written by a program; the kernel compares each table with the stored host.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.FourLoop.LineTrace (gramOf gramOf_zero dataAt)
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.TraceLabels

/-- The conditions for a run on the host `k`, from finite tests of its tables. -/
theorem matches_of_tables (k : Fin 17) {t : List (List (List (ℕ × ℤ)))} {num : List (ℕ × ℤ) → ℕ}
    (hD : (scal k).D ≠ 0) (h : rowOk (gramOf t) (prob.sec k) (scal k) 14 = true)
    (ht : t.length ≤ 5) (ht' : ∀ r ∈ t, r.length ≤ 5)
    (hn : ∀ j : Fin 7, num ((0, 1) :: ((List.range 4).filter fun i =>
      ∃ h : i < 4, (⟨i, h⟩ : Photon) ∈ hostPhotons k j).map fun i => (i + 1, 1)) = 4 + j.val)
    (d : ℝ) :
    Matches (hostPhotons k) (hostDots k) (dataAt (scalar d) runUnits (gramOf t)) num d := by
  have := matches_of_test (q := 7) (M := 3) (mask := hostPhotons k) (S := prob.sec k)
    (T := scal k) (G := gramOf t) (num := num) hD h (gramOf_zero ht ht') hn d
  exact this
'''
for k in range(17):
    M,L=H[k]
    o+='\nnamespace Host%d\n/-- The scalar products on the host %d. -/\ndef products : List (List (List (ℕ × ℤ))) := [\n  %s]\n'%(k,k,',\n  '.join('['+',\n   '.join(pr(x) for x in r)+']' for r in M))
    o+='/-- The numbers of the lines of the host %d. -/\ndef num (v : List (ℕ × ℤ)) : ℕ := ([\n  %s].lookup v).getD 0\n'%(k,',\n  '.join('(%s, %d)'%(pr([(0,1)]+[(i,1) for i in S]),l) for S,l in L))
    o+='''/-- The products and the numbers are those of the stored host %d. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons %d) (hostDots %d) (dataAt (scalar d) runUnits (gramOf products)) num d :=
  matches_of_tables %d (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) d
/-- Different lines of the host %d have different photons. -/
theorem injective : Function.Injective (hostPhotons %d) := (hostPhotons_spec %d).1
end Host%d
'''%((k,)*8)
o+='\nend QED.FourLoop.GroupV.TraceLabels\n'
open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/wt/packed-runs/QED/FourLoop/GroupV/TraceLabels/HostData.lean'),'w').write(o)
