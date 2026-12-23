/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLCertCoef
public import QED.Polylog.HPLBasic

/-!
# Reflective HPL integrals: tables of values at `1`

A table for the words with prefix `u` is a lookup function together with a proof that every value it
returns is the value `H(u · w; 1)`. The tactic `hpl_cert_val h` checks an entry against the theorem
`h` of the library that proves it.

## Main definitions

* `QED.Polylog.HPL.HplCertTab`: a table with a proof of its entries.
* `QED.Polylog.HPL.HplCertTab.node`: the table of a prefix from an entry and three subtables.
-/

@[expose] public section

open Real

namespace QED.Polylog.HPL

open Letter

/-- A table of values at `1` of the words with prefix `u`. -/
structure HplCertTab (u : List Letter) where
  /-- The entry of `u · w`, if present. -/
  get : List Letter → Option HplCertK
  /-- Every entry is correct. -/
  sound : ∀ {w v}, get w = some v → hpl (u ++ w) 1 = v.val

namespace HplCertTab

/-- The table without entries. -/
def empty {u : List Letter} : HplCertTab u := ⟨fun _ => none, fun h => by simp at h⟩

/-- A table from the entry `c` of `u` and the tables of the three longer prefixes. -/
def node {u : List Letter} (c : HplCertK) (h : hpl u 1 = c.val) (tz : HplCertTab (u ++ [zero]))
    (to : HplCertTab (u ++ [one])) (tn : HplCertTab (u ++ [negOne])) : HplCertTab u where
  get w := match w with
    | [] => some c
    | zero :: w => tz.get w
    | one :: w => to.get w
    | negOne :: w => tn.get w
  sound {w v} hw := by
    match w, hw with
    | [], hw =>
      simp only [Option.some.injEq] at hw
      simpa [← hw] using h
    | zero :: w, hw => simpa using tz.sound hw
    | one :: w, hw => simpa using to.sound hw
    | negOne :: w, hw => simpa using tn.sound hw

end HplCertTab

/-- Evaluate the constants of a certificate. -/
macro "hpl_cert_simp" : tactic => `(tactic| (
  simp only [HplCertK.val_cons, HplCertK.val_nil, HplCertQ.val, hplCertMono_one, hplCertMono_2,
    hplCertMono_3, hplCertMono_4, hplCertMono_5, hplCertMono_6, hplCertMono_7, hplCertMono_8,
    hplCertMono_9, hplCertMono_10, hplCertMono_11, hplCertMono_12, hplCertMono_13, hplCertMono_15,
    hplCertMono_16, hplCertMono_18, hplCertMono_20, hplCertMono_22, hplCertMono_24, hplCertMono_32]
  push_cast))

/-- Check a table entry against the theorem that proves the value. -/
macro "hpl_cert_val " h:term : tactic => `(tactic| (rw [$h:term]; hpl_cert_simp; ring))

end QED.Polylog.HPL
