/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelSystemEnds

/-!
# Equations derived from the certificates of a system

The certificates over shared tables may end on further functions. At `d = 4` they are linear forms
that tend to zero, and the further functions are eliminated by combinations of these forms.

* `SysTab.Ready`: what the tables have to satisfy;
* `SysCert.full`: the form of a certificate, together with its own block;
* `SysCert.Ok.vanishes`: **the form of a certificate tends to zero**;
* `AllVanish`, `vanishes_of_forms`: a form with a multiple that is a combination of such forms.
-/

@[expose] public section

noncomputable section

open QED.Algebra.RowCert hiding Tab
open QED.DimReg.GaussCert (Chg)
open QED.FourLoop.Passage (evp)
open QED.FourLoop.Passage.Packed
open QED.FourLoop.LoopB.Families (convLab prob)
open QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopB.NumberB

variable {K N : ℕ} [NeZero K] {label : Fin K → ℕ} {t : SysTab} {u : ℕ → Bool} {c : SysCert}
  {bad : Finset ℝ}

/-- **The shared tables have passed all tests**, the integrals of the functions converge, and so do
those of the labels that pass the test `u`. -/
structure SysTab.Ready (N : ℕ) (label : Fin K → ℕ) (t : SysTab) (u : ℕ → Bool) : Prop where
  le : N ≤ K
  conv : ∀ L, u L = true → convLab L = true
  labels : ∀ j, convLab (label j) = true
  tab : ∃ ns, t.Ok N label ns
  moves : ∃ ms : List Chg, (∀ m ∈ ms, prob.ChgOk m) ∧ t.mv.ok 14 8 true ms = true

/-- The form of a certificate: the functions of the combination and, with the column `K + i`, the
derivative of the function `i`, if it is the own block. -/
def SysCert.full (K N : ℕ) (t : SysTab) (c : SysCert) : Form :=
  bif Nat.beq c.b (K + N) then c.form t else (c.b, coefL t.P.free c.r.g₀ 0) :: c.form t

/-- The own block is a derivative or the empty combination, and its multiplier has no negative
coefficient. -/
def SysCert.headOk (K N : ℕ) (t : SysTab) (c : SysCert) : Bool :=
  Nat.ble K c.b && (Nat.ble c.b (K + N) && posOk (coefL t.P.free c.r.g₀ 0))

/-- **The form of a certificate tends to zero** for `d → 4`. -/
theorem SysCert.Ok.vanishes (hc : c.Ok N label t u) (h : t.Ready N label u)
    (hh : c.headOk K N t = true) :
    (c.full K N t).Vanishes bad (extVal (fun j => one (label j)) N) := by
  obtain ⟨ns, ht⟩ := h.tab
  obtain ⟨ms, chg, mvs⟩ := h.moves
  simp only [SysCert.headOk, Bool.and_eq_true] at hh
  obtain ⟨h1, h2, h3⟩ := hh
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have hl (j : Fin K) : ∀ v ∈ one (label j), convLab v.1 = true := by
    intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact h.labels j
  have lead : ∀ x : ℝ, 0 < x → x ∉ bad → evp (coefL t.P.free c.r.g₀ 0) x ≠ 0 :=
    fun x hx _ => evp_ne_of_pos h3 hx
  rw [SysCert.full]
  cases hb : Nat.beq c.b (K + N) with
  | true => exact (hc.relation h.conv ht chg mvs h.le (Nat.eq_of_beq_eq_true hb) lead).vanishes hl
  | false =>
    have h4 : c.b ≠ K + N := fun e => by simp [e] at hb
    have h5 : c.b = K + (⟨c.b - K, by omega⟩ : Fin N) := by change c.b = K + (c.b - K); omega
    have h6 := (hc.slope h.conv ht chg mvs h.le _ h5 lead).vanishes hl
    rwa [← h5] at h6

/-- All forms of the list tend to zero. -/
def AllVanish (bad : Finset ℝ) (V : ℝ → ℝ → ℕ → ℝ) : Cmb → Prop
  | [] => True
  | q :: c => q.2.Vanishes bad V ∧ AllVanish bad V c

theorem AllVanish.get {V : ℝ → ℝ → ℕ → ℝ} : ∀ {c : Cmb}, AllVanish bad V c →
    ∀ q ∈ c, Form.Vanishes bad V q.2
  | _ :: _, h, _, hq => (List.mem_cons.1 hq).elim (fun e => e ▸ h.1) (h.2.get _)

/-- The test that `g f` is the combination `c`. The polynomial `g` has no negative coefficient. -/
def derivedOk (B D M : ℕ) (l : List ℕ) (g : List ℤ) (f : Form) (c : Cmb) : Bool :=
  posOk g && cmbOkAt B D M l ((scaleL (-1) g, f) :: c)

/-- **A form with a multiple that is a combination** of forms that tend to zero. -/
theorem vanishes_of_forms {V : ℝ → ℝ → ℕ → ℝ} {B D M : ℕ} {l : List ℕ} {g : List ℤ} {f : Form}
    {c : Cmb} (h : derivedOk B D M l g f c = true) (hc : AllVanish bad V c) :
    f.Vanishes bad V := by
  rw [derivedOk, Bool.and_eq_true] at h
  refine .of_cmb_mul h.2 (fun x hx _ h0 => evp_ne_of_pos h.1 hx ?_) hc.get
  rw [evp_scaleL] at h0
  simpa using h0

end QED.FourLoop.LoopB.NumberB

end
