/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.FastLabelFrac
public import QED.FourLoop.LoopB.BoundTable

/-!
# Bounds and decay of labels, also from certificates with a fraction as the power

`BoundBy` and `DecayBy` are lists of the certificates which prove a bound. Here the bound and the
decay themselves are the statements, so that they can come from any kind of certificate.

* `BoundFor κ B pw`: **the bound** `B x ^ (-pw)` of the label `κ` for `x ≥ 1`, near `d = 4`;
* `DecayFor κ θ`: **the bound** `C x ^ (-θ)` with some constant `C`;
* `BoundBy.boundFor`, `DecayBy.decayFor`: they follow from the certificates of `NumberJoin`;
* `BoundFor.of_plainT`, `BoundFor.of_oneT`: the bound from the tests of `BoundTable`;
* `plainDecT`, `oneDecT`: one test for a certificate with a fraction as the power, together with the
  label, the bound and the whole power of a table;
* `bounds_of_plainDecT`, `bounds_of_oneDecT`: **the bound and the decay** from one such test;
* `DecayFor.side`: **the decay of a combination** of labels at `d = 4` from that of its labels.
-/

@[expose] public section

noncomputable section

open Filter Topology
open QED.Algebra.RowCert (Side Poly)
open QED.FourLoop.LoopB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families (prob)
open QED.FourLoop.SetThree.Num (toFour)
open QED.DimReg.GaussCert (FastLab NumOne plainDecF oneDecF)

namespace QED.FourLoop.LoopB.NumberB

variable {κ B pw : ℕ}

/-- **The bound** `B * x ^ (-pw)` of the label `κ`, for each `x ≥ 1` near `d = 4`. -/
structure BoundFor (κ : ℕ) (B : ℝ) (pw : ℕ) : Prop where
  /-- The constant is not negative. -/
  nonneg : 0 ≤ B
  /-- The bound. How near `d` has to be to `4` can depend on `x`. -/
  le : ∀ {x : ℝ}, 1 ≤ x → ∀ᶠ d in toFour, |(prob.packVal 14 d x κ).re| ≤ B * x ^ (-(pw : ℤ))

/-- **The decay** `x ^ (-θ)` of the label `κ`, with some constant, for `x ≥ 1` near `d = 4`. -/
def DecayFor (κ : ℕ) (θ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → ∀ᶠ d in toFour, |(prob.packVal 14 d x κ).re| ≤ C * x ^ (-θ)

theorem BoundBy.boundFor {B : ℝ} (h : BoundBy κ B pw) : BoundFor κ B pw := ⟨h.nonneg, h.le⟩

theorem DecayBy.decayFor {θ : ℝ} (h : DecayBy κ θ) : DecayFor κ θ := h.le

/-- The bound from the test of a certificate without numerators. -/
theorem BoundFor.of_plainT (q Dd : ℕ) (e : FastLab Unit) (h : plainT q Dd e κ B pw = true) :
    BoundFor κ B pw := (BoundBy.of_plainT q Dd e h).boundFor

/-- The bound from the test of a certificate with one numerator. -/
theorem BoundFor.of_oneT (q Dd : ℕ) (e : FastLab NumOne) (h : oneT q Dd e κ B pw = true) :
    BoundFor κ B pw := (BoundBy.of_oneT q Dd e h).boundFor

/-! ### Certificates with a fraction as the power -/

/-- The bound for the power series, for a whole power that is not larger than the fraction. -/
theorem le_of_series_frac {κ q Dd p pd pw : ℕ} {A B x : ℝ} (hx : 1 ≤ x) (hq : 0 < q)
    (hq' : q ≤ Dd) (hA : 0 ≤ A) (hB : A ≤ B) (hd : 0 < pd) (hp : pw * pd ≤ p)
    (h : ∃ F : ℝ → ℝ, QED.DimReg.SerLe (2 * q / Dd) F (A * x ^ (-((p : ℝ) / pd))) ∧
      ∀ d : ℝ, |d - 4| ≤ 2 * q / Dd → QED.DimReg.TwoLoopSESector.Irr d → 0 < d →
        prob.packVal 14 d x κ = F (d - 4)) :
    ∀ᶠ d in toFour, |(prob.packVal 14 d x κ).re| ≤ B * x ^ (-(pw : ℤ)) := by
  refine (le_of_series_rpow hx hq hq' hB h).mono fun d hd' => hd'.trans ?_
  have h1 : (pw : ℝ) ≤ (p : ℝ) / pd := by
    rw [le_div_iff₀ (by exact_mod_cast hd)]
    exact_mod_cast hp
  rw [← Real.rpow_intCast]
  push_cast
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg h1))
    (hA.trans hB)

/-- The test of a label, a bound and a whole power against those of a certificate with the power
`e.pw / pd`, which may be larger. -/
def headDecT {A : Type} (q Dd pd : ℕ) (e : FastLab A) (κ B pw : ℕ) : Bool :=
  Nat.beq e.key κ && (Nat.ble e.B B && (Nat.ble (pw * pd) e.pw && (Nat.blt (e.key / 16 ^ 14) 8 &&
    (Nat.blt 0 q && (Nat.ble q Dd && Nat.blt 0 pd)))))

/-- The test of a certificate with the power `e.pw / pd` for a label without numerators. -/
def plainDecT (q Dd pd : ℕ) (e : FastLab Unit) (κ B pw : ℕ) : Bool :=
  headDecT q Dd pd e κ B pw && plainDecF prob 14 (e.key / 16 ^ 14) q Dd pd e

/-- The test of a certificate with the power `e.pw / pd` for a label with one numerator. -/
def oneDecT (q Dd pd : ℕ) (e : FastLab NumOne) (κ B pw : ℕ) : Bool :=
  headDecT q Dd pd e κ B pw && oneDecF prob 14 (e.key / 16 ^ 14) q Dd pd e

theorem headDecT_sound {A : Type} {q Dd pd : ℕ} {e : FastLab A}
    (h : headDecT q Dd pd e κ B pw = true) : e.key = κ ∧ (e.B : ℝ) ≤ B ∧ pw * pd ≤ e.pw ∧
      e.key / 16 ^ 14 < 8 ∧ 0 < q ∧ q ≤ Dd ∧ 0 < pd := by
  simp only [headDecT, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨Nat.eq_of_beq_eq_true h1, by exact_mod_cast Nat.le_of_ble_eq_true h2,
    Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h4, Nat.le_of_ble_eq_true h5,
    Nat.le_of_ble_eq_true h6, Nat.le_of_ble_eq_true h7⟩

/-- **The bound and the decay of a label without numerators** from one test. -/
theorem bounds_of_plainDecT (q Dd pd : ℕ) (e : FastLab Unit)
    (h : plainDecT q Dd pd e κ B pw = true) :
    BoundFor κ B pw ∧ DecayFor κ ((e.pw : ℝ) / pd) := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
  obtain ⟨rfl, hB, hp, hk, hq, hq', hd⟩ := headDecT_sound h1
  have hs {x : ℝ} (hx : 1 ≤ x) := (Families.shell ⟨_, hk⟩).serLe_packVal_plainDecF (by norm_num)
    (Families.card_eq ⟨_, hk⟩) hd (hq.trans_le hq') (by omega) h2 hx
  exact ⟨⟨Nat.cast_nonneg _, fun hx => le_of_series_frac hx hq hq' (Nat.cast_nonneg _) hB hd hp
    (hs hx)⟩, e.B, fun x hx => le_of_series_rpow hx hq hq' le_rfl (hs hx)⟩

/-- **The bound and the decay of a label with one numerator** from one test. -/
theorem bounds_of_oneDecT (q Dd pd : ℕ) (e : FastLab NumOne)
    (h : oneDecT q Dd pd e κ B pw = true) :
    BoundFor κ B pw ∧ DecayFor κ ((e.pw : ℝ) / pd) := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
  obtain ⟨rfl, hB, hp, hk, hq, hq', hd⟩ := headDecT_sound h1
  have hs {x : ℝ} (hx : 1 ≤ x) := (Families.shell ⟨_, hk⟩).serLe_packVal_oneDecF (by norm_num)
    (Families.card_eq ⟨_, hk⟩) hd (hq.trans_le hq') (by omega) h2 hx
  exact ⟨⟨Nat.cast_nonneg _, fun hx => le_of_series_frac hx hq hq' (Nat.cast_nonneg _) hB hd hp
    (hs hx)⟩, e.B, fun x hx => le_of_series_rpow hx hq hq' le_rfl (hs hx)⟩

/-! ### The decay at `d = 4` -/

/-- The decay of the value at `d = 4`. -/
theorem DecayFor.labVal {κ : ℕ} {θ : ℝ} (h : DecayFor κ θ) (hc : Conv κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |labVal x κ| ≤ C * x ^ (-θ) := by
  obtain ⟨C, hC⟩ := h
  have h1 (x : ℝ) (hx : 1 ≤ x) : |NumberB.labVal x κ| ≤ C * x ^ (-θ) :=
    le_of_tendsto (tendsto_labVal hc (by linarith)).abs (hC x hx)
  have h2 := (abs_nonneg _).trans (h1 1 le_rfl)
  rw [Real.one_rpow, mul_one] at h2
  exact ⟨C, h2, h1⟩

/-- **The decay of a combination** from that of its labels. A term `x ^ i` of a coefficient takes
away `i` from the exponent; terms with a factor `d - 4` do not count. -/
theorem DecayFor.side {S : Side} {θ : ℕ → ℝ} {τ : ℝ} (hc : ∀ u ∈ S, Conv u.1)
    (h : ∀ u ∈ S, DecayFor u.1 (θ u.1))
    (hτ : ∀ u ∈ S, ∀ t ∈ u.2, t.2.1 = 0 → τ + t.1 ≤ θ u.1) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |sideLim x S| ≤ C * x ^ (-τ) := by
  induction S with
  | nil => exact ⟨0, fun x _ => by simp [sideLim]⟩
  | cons u S ih =>
    obtain ⟨C, hC⟩ := ih (fun w hw => hc w (List.mem_cons_of_mem _ hw))
      (fun w hw => h w (List.mem_cons_of_mem _ hw)) fun w hw => hτ w (List.mem_cons_of_mem _ hw)
    obtain ⟨A, hA, h1⟩ := (h u List.mem_cons_self).labVal (hc u List.mem_cons_self)
    obtain ⟨B, hB, h2⟩ := exists_eval_le (p := u.2) (a := θ u.1 - τ) fun t ht h0 => by
      linarith [hτ u List.mem_cons_self t ht h0]
    refine ⟨B * A + C, fun x hx => ?_⟩
    have h0 : 0 < x := by linarith
    have h3 := hC x hx
    unfold sideLim at h3 ⊢
    rw [List.map_cons, List.sum_cons, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ h3)
    rw [abs_mul]
    calc _ ≤ B * x ^ (θ u.1 - τ) * (A * x ^ (-θ u.1)) := by
          gcongr
          exacts [h2 x hx, h1 x hx]
      _ = B * A * x ^ (-τ) := by
          rw [mul_mul_mul_comm, ← Real.rpow_add h0]
          congr 2
          ring

end QED.FourLoop.LoopB.NumberB

end

end
