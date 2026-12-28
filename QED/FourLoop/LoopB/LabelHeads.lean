/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelDerived
public import QED.FourLoop.LoopB.PackedForms

/-!
# Certificates of a derivative with any multiplier

`SysCert.Ok.vanishes` needs a multiplier of the derivative without negative coefficients. Here every
multiplier which is not zero is possible, and its zeros are exceptional points.

* `SysCert.headBad`: the zeros of the multiplier, a finite set;
* `SysCert.headAny`: the test of the own block and of its multiplier;
* `SysCert.Ok.vanishes_off`: **the form of a certificate tends to zero** outside such a set.
-/

@[expose] public section

noncomputable section

open QED.Algebra.RowCert hiding Tab
open QED.FourLoop.Passage (evp)
open QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopB.NumberB

variable {K N : ℕ} [NeZero K] {label : Fin K → ℕ} {t : SysTab} {u : ℕ → Bool} {c : SysCert}
  {bad : Finset ℝ}

/-- The zeros of the multiplier of the own block. -/
def SysCert.headBad (t : SysTab) (c : SysCert) : Finset ℝ := by
  classical
  exact (listPoly (coefL t.P.free c.r.g₀ 0)).roots.toFinset

/-- The own block is a derivative or the empty combination, and its multiplier is not zero. -/
def SysCert.headAny (K N : ℕ) (t : SysTab) (c : SysCert) : Bool :=
  Nat.ble K c.b && (Nat.ble c.b (K + N) && !zeroL (coefL t.P.free c.r.g₀ 0))

theorem SysCert.head_ne (hb : c.headBad t ⊆ bad) (h : zeroL (coefL t.P.free c.r.g₀ 0) = false)
    {x : ℝ} (hx : x ∉ bad) : evp (coefL t.P.free c.r.g₀ 0) x ≠ 0 := by
  classical
  intro h0
  refine hx (hb ?_)
  rw [SysCert.headBad, Multiset.mem_toFinset, Polynomial.mem_roots (listPoly_ne h),
    Polynomial.IsRoot, eval_listPoly, h0]

/-- **The form of a certificate tends to zero** for `d → 4`, outside a set with the zeros of the
multiplier of the own block. -/
theorem SysCert.Ok.vanishes_off (hc : c.Ok N label t u) (h : t.Ready N label u)
    (hh : c.headAny K N t = true) (hb : c.headBad t ⊆ bad) :
    (c.full K N t).Vanishes bad (extVal (fun j => one (label j)) N) := by
  obtain ⟨ns, ht⟩ := h.tab
  obtain ⟨ms, chg, mvs⟩ := h.moves
  simp only [SysCert.headAny, Bool.and_eq_true] at hh
  obtain ⟨h1, h2, h3⟩ := hh
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have hl (j : Fin K) : ∀ v ∈ one (label j), Families.convLab v.1 = true := by
    intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact h.labels j
  have lead : ∀ x : ℝ, 0 < x → x ∉ bad → evp (coefL t.P.free c.r.g₀ 0) x ≠ 0 :=
    fun x _ hx => SysCert.head_ne hb (by simpa using h3) hx
  rw [SysCert.full]
  cases hb : Nat.beq c.b (K + N) with
  | true => exact (hc.relation h.conv ht chg mvs h.le (Nat.eq_of_beq_eq_true hb) lead).vanishes hl
  | false =>
    have h4 : c.b ≠ K + N := fun e => by simp [e] at hb
    have h5 : c.b = K + (⟨c.b - K, by omega⟩ : Fin N) := by change c.b = K + (c.b - K); omega
    have h6 := (hc.slope h.conv ht chg mvs h.le _ h5 lead).vanishes hl
    rwa [← h5] at h6

end QED.FourLoop.LoopB.NumberB

end
