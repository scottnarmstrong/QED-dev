/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BUGtSLet
public import QED.ThreeLoopE.SetEI1BULtSLet
public import QED.ThreeLoopE.SetEI1H8GtE
public import QED.ThreeLoopE.SetEI1H8GtF
public import QED.ThreeLoopE.SetEI1H8LtE
public import QED.ThreeLoopE.SetEI1H8LtF

/-!
# The link of the `u` step for the letters of the tables

`linkGt_letL`, `linkLt_letL`: `H8.LinkGt` and `H8.LinkLt` for the letters `letL` of the first step,
from the numbers of the letters in the trees `N` and `Ng`. The relations between the prefactors are
proved (`prefOk`).
-/

@[expose] public section

open QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE.H8

/-- **The link, chart `gt`.** -/
theorem linkGt_letL
    (hN : ∀ s > 0, ∀ g > 0, Gt.N.Ok (fun n => i1BUSgt.letL n s g) (i1BUGt s g))
    (hNg : ∀ s > 0, ∀ g > 0, Gt.Ng.Ok (fun n => i1BUSgt.letL n s g)
      fun i => if i = 15 then -g else i1BGGt i) : LinkGt i1BUSgt.letL :=
  Gt.linkGt_of
    (fun s g => by simp only [Gt.e1, preGt1])
    (fun s g => by simp only [Gt.e3, preGt3])
    (fun s g => by simp only [Gt.e4, preGt4])
    (fun s g => by simp only [Gt.e5, preGt5])
    (fun s g => by simp only [Gt.e7, preGt7])
    (fun _ hs _ hg => i1BUSgt.letL_nonneg hs hg) i1BUSgt.letL_2 hN hNg
    fun _ hs _ hg => Gt.prefOk hs hg

/-- **The link, chart `lt`.** -/
theorem linkLt_letL
    (hN : ∀ s > 0, ∀ g > 0, Lt.N.Ok (fun n => i1BUSlt.letL n s g) (i1BULt s g))
    (hNg : ∀ s > 0, ∀ g > 0, Lt.Ng.Ok (fun n => i1BUSlt.letL n s g)
      fun i => if i = 15 then -g else i1BGLt i) : LinkLt i1BUSlt.letL :=
  Lt.linkLt_of
    (fun s g => by simp only [Lt.e1, preLt1])
    (fun s g => by simp only [Lt.e2, preLt2])
    (fun s g => by simp only [Lt.e3, preLt3]; ring)
    (fun s g => by simp only [Lt.e4, preLt4]; ring)
    (fun s g => by simp only [Lt.e5, preLt5])
    (fun _ hs _ hg => i1BUSlt.letL_nonneg hs hg) i1BUSlt.letL_3 hN hNg
    fun _ hs _ hg => Lt.prefOk hs hg

end QED.ThreeLoopE.H8

end
