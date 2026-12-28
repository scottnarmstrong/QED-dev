/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelSystem
public import QED.FourLoop.LoopB.ExtraRows

/-!
# Certificates over shared tables as linear forms at `d = 4`

A certificate of `SysCert` may use null combinations of relations, and it may end on functions whose
derivatives are not known. After the limit `d → 4` it is a linear form in its functions, as in
`Certified`; the null combinations do not occur in this form.

* `SysCert.Ok.slope`: the form of the derivative of one of the first `N` functions;
* `SysCert.Ok.relation`: the form of a relation between functions. Its own block is the empty
  combination, so its first multiplier can be the constant one.
-/

@[expose] public section

noncomputable section

open QED.Algebra.RowCert
open QED.DimReg.GaussCert (Chg)
open QED.FourLoop.LoopB.Families (convLab tabFree tabFree_all moves_free prob slopeSide OpFree)
open QED.FourLoop.LoopB.Passage (Certified Cert.Usable Form)
open QED.FourLoop.LoopB.Passage (coefL)
open QED.FourLoop.Passage (evp)

namespace QED.FourLoop.LoopB.NumberB

variable {K N : ℕ} [NeZero K] {label : Fin K → ℕ} {t : SysTab} {u : ℕ → Bool} {c : SysCert}
  {ns : List SysRows} {bad : Finset ℝ}

/-- The functions of the certificate with their coefficients at `d = 4`. -/
def SysCert.form (t : SysTab) (c : SysCert) : Form :=
  c.v.map fun b => (b.1, coefL t.P.free b.2 0)

theorem SysCert.form_eq (hc : c.Ok N label t u) :
    Passage.Cert.form ((c.pieces N label t).cert fun j => one (label j)) = c.form t := by
  have h1 := hc.nums
  simp only [SysCert.numsOk, Bool.and_eq_true] at h1
  refine List.ext_getElem (by simp [Passage.Cert.form, SysCert.form, SysCert.pieces, Pieces.cert])
    fun i hi hi' => ?_
  have h2 : i < c.v.length := by simpa [SysCert.form] using hi'
  have h3 : c.v[i].1 < K := Nat.blt_eq.mp (List.all_eq_true.1 h1.2.1 _ (List.getElem_mem h2))
  simp only [Passage.Cert.form, SysCert.form, List.getElem_map, List.getElem_finRange]
  exact Prod.ext (Nat.mod_eq_of_lt h3) rfl

theorem SysCert.usable (ht : t.Ok N label ns) {ms : List Chg} (chg : ∀ m ∈ ms, prob.ChgOk m)
    (mvs : t.mv.ok 14 8 true ms = true)
    (lead : ∀ x : ℝ, 0 < x → x ∉ bad → evp (coefL t.P.free c.r.g₀ 0) x ≠ 0) :
    Cert.Usable ((c.pieces N label t).cert fun j => one (label j)) bad where
  zero := rfl
  tab := tabFree_all (P := t.P.free) ht.boxes.2.1 (moves_free chg ht.boxes.2.1 mvs)
  lead := lead

/-- **The certificate of a derivative** as a form. -/
theorem SysCert.Ok.slope (hc : c.Ok N label t u) (hu : ∀ L, u L = true → convLab L = true)
    (ht : t.Ok N label ns) {ms : List Chg} (chg : ∀ m ∈ ms, prob.ChgOk m)
    (mvs : t.mv.ok 14 8 true ms = true) (hN : N ≤ K) (i : Fin N) (hb : c.b = K + i)
    (lead : ∀ x : ℝ, 0 < x → x ∉ bad → evp (coefL t.P.free c.r.g₀ 0) x ≠ 0) :
    Certified (fun j => one (label j)) hN bad ((K + i, coefL t.P.free c.r.g₀ 0) :: c.form t) := by
  rw [← SysCert.form_eq hc]
  refine .slope _ i ((hc.good hu ht chg mvs).ok ?_) (SysCert.usable ht chg mvs lead)
  have h3 : Nat.blt (K + i) K = false := by
    rw [Bool.eq_false_iff]
    exact fun h => absurd (Nat.blt_eq.mp h) (by omega)
  have h4 : Nat.blt (K + i) (K + N) = true := Nat.blt_eq.mpr (by omega)
  have h5 : (Fin.ofNat K i : Fin K) = i.castLE hN :=
    Fin.ext (Nat.mod_eq_of_lt (i.2.trans_le hN))
  change ((List.range 1).flatMap fun _ => written N label c.b).Perm _
  rw [List.range_one, List.flatMap_singleton, hb, written, h3, h4, Bool.cond_false, Bool.cond_true,
    Nat.add_sub_cancel_left, h5]

/-- **The certificate of a relation between functions** as a form. -/
theorem SysCert.Ok.relation (hc : c.Ok N label t u) (hu : ∀ L, u L = true → convLab L = true)
    (ht : t.Ok N label ns) {ms : List Chg} (chg : ∀ m ∈ ms, prob.ChgOk m)
    (mvs : t.mv.ok 14 8 true ms = true) (hN : N ≤ K) (hb : c.b = K + N)
    (lead : ∀ x : ℝ, 0 < x → x ∉ bad → evp (coefL t.P.free c.r.g₀ 0) x ≠ 0) :
    Certified (fun j => one (label j)) hN bad (c.form t) := by
  rw [← SysCert.form_eq hc]
  refine .relation _ ((hc.good hu ht chg mvs).ok ?_) (SysCert.usable ht chg mvs lead)
  have h3 : Nat.blt (K + N) K = false := by
    rw [Bool.eq_false_iff]
    exact fun h => absurd (Nat.blt_eq.mp h) (by omega)
  have h4 : Nat.blt (K + N) (K + N) = false := by
    rw [Bool.eq_false_iff]
    exact fun h => absurd (Nat.blt_eq.mp h) (by omega)
  change ((List.range 1).flatMap fun _ => written N label c.b).Perm _
  rw [List.range_one, List.flatMap_singleton, hb, written, h3, h4, Bool.cond_false, Bool.cond_false]

end QED.FourLoop.LoopB.NumberB

end
