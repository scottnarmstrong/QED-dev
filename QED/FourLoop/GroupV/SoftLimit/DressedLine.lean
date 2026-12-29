/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Strip

/-!
# Bounds of a dressed line

A dressed line on a set `B` of photons is the sum of all strings of subtracted self-energies whose
supports divide `B`, with a line before, between and behind them.

* `LineAlgebra.hasDressedLineBounds`: if the self-energies on all parts of `B` have their bounds and
  vanish on the mass shell, a dressed line on `B` is not worse than a line. It is continuous, it has
  the size and the differences of a line, and it is smaller by the scale of each photon of `B`.

A line has a pole in the height, and a subtracted self-energy vanishes at rest next to the
projector. So the product of a line and a subtracted self-energy has no pole
(`norm_line_mul_subtractedSelfEnergy_le`). The strings are then estimated by a recursion over the
first self-energy, in which each self-energy is paired with one of the lines next to it. All bounds
are kept as one number `p ≥ 1`; at the end `p` is a constant times a power of the aspect.
-/

@[expose] public section

open QED.DimReg.DilVal
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

section Norms

variable {A : Type} [NormedRing A]

/-- The norm of a product with a weight for each factor. -/
private theorem weighted_norm_mul_le {X Y : A} {a b x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : ‖X‖ * a ≤ x) (hy : ‖Y‖ * b ≤ y) :
    ‖X * Y‖ * (a * b) ≤ x * y := by
  calc
    _ ≤ (‖X‖ * ‖Y‖) * (a * b) :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (mul_nonneg ha hb)
    _ = (‖X‖ * a) * (‖Y‖ * b) := by ac_rfl
    _ ≤ _ := mul_le_mul hx hy (mul_nonneg (norm_nonneg _) hb)
      ((mul_nonneg (norm_nonneg _) ha).trans hx)

/-- The norm of a product with a weight for the left factor only. -/
private theorem weighted_norm_mul_le_left {X Y : A} {a x y : ℝ}
    (ha : 0 ≤ a) (hx : ‖X‖ * a ≤ x) (hy : ‖Y‖ ≤ y) : ‖X * Y‖ * a ≤ x * y := by
  simpa only [mul_one] using weighted_norm_mul_le ha zero_le_one hx
    (show ‖Y‖ * 1 ≤ y by simpa only [mul_one] using hy)

/-- The norm of a product with a weight for the right factor only. -/
private theorem weighted_norm_mul_le_right {X Y : A} {b x y : ℝ}
    (hb : 0 ≤ b) (hx : ‖X‖ ≤ x) (hy : ‖Y‖ * b ≤ y) : ‖X * Y‖ * b ≤ x * y := by
  simpa only [one_mul] using weighted_norm_mul_le zero_le_one hb
    (show ‖X‖ * 1 ≤ x by simpa only [mul_one] using hx) hy

/-- The norm of a product of three factors with weights for the outer ones. -/
private theorem weighted_norm_mul_mul_le {L V R : A} {a b x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : ‖L‖ * a ≤ x) (hV : ‖V‖ ≤ y)
    (hR : ‖R‖ * b ≤ z) : ‖L * V * R‖ * (a * b) ≤ x * y * z :=
  weighted_norm_mul_le ha hb (weighted_norm_mul_le_left ha hL hV) hR

end Norms

section Growth

/-- A bound for the number of choices of the support of one self-energy. -/
private def supportCount : ℝ := (Fintype.card (Finset Photon) : ℝ) + 1

/-- The bound for the number of supports is at least one. -/
private theorem one_le_supportCount : 1 ≤ supportCount := by
  unfold supportCount
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- The growth of the bounds in one step of the recursion, also for differences. -/
private def stepFactor (p : ℝ) : ℝ := 3 * supportCount * p ^ 3

/-- The bound of the strings after `n` steps of the recursion. -/
private def stringConstant (p : ℝ) (n : ℕ) : ℝ := stepFactor p ^ (n + 1)

/-- One step gives at least the third power of `p`. -/
private theorem cube_le_stepFactor {p : ℝ} (hp : 1 ≤ p) : p ^ 3 ≤ stepFactor p := by
  exact le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hp) _)
    (by linarith only [one_le_supportCount])

/-- The third power of `p` is enough for the difference of two lines. -/
private theorem cube_le_stringConstant {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    p ^ 3 ≤ stringConstant p n := by
  have hs : 1 ≤ stepFactor p :=
    (one_le_pow₀ hp).trans (cube_le_stepFactor hp)
  have hn : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  exact (cube_le_stepFactor hp).trans (by
    simpa only [stringConstant, pow_one] using pow_le_pow_right₀ hs hn)

/-- The bound of the strings is at least the bound of a line. -/
private theorem le_stringConstant {p : ℝ} (hp : 1 ≤ p) (n : ℕ) : p ≤ stringConstant p n := by
  have h : p ≤ p ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hp (by decide : 1 ≤ 3)
  exact h.trans (cube_le_stringConstant hp n)

/-- The bound of the strings is not negative. -/
private theorem stringConstant_nonneg {p : ℝ} (hp : 1 ≤ p) (n : ℕ) : 0 ≤ stringConstant p n :=
  (zero_le_one.trans hp).trans (le_stringConstant hp n)

/-- One more step of the recursion gives one more factor. -/
private theorem stringConstant_succ (p : ℝ) (n : ℕ) :
    stringConstant p (n + 1) = stepFactor p * stringConstant p n :=
  pow_succ' _ _

/-- If `p` is a constant times a power of the aspect, the bound of the strings has this form too. -/
private theorem stringConstant_mul_pow (c a : ℝ) (m n : ℕ) :
    stringConstant (c * a ^ m) n = stringConstant c n * a ^ (m * 3 * (n + 1)) := by
  have h : stepFactor (c * a ^ m) = stepFactor c * a ^ (m * 3) := by
    simp only [stepFactor, mul_pow, ← pow_mul, mul_assoc]
  simp only [stringConstant, h, mul_pow, ← pow_mul]

/-- The number `p` is below the bound of one term in the sum over the supports. -/
private theorem le_three_mul_cube {p : ℝ} (hp : 1 ≤ p) : p ≤ 3 * p ^ 3 := by
  have h : p ≤ p ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hp (by decide : 1 ≤ 3)
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  linarith only [h, hp₀]

variable {A : Type} [NormedRing A]

/-- The sum over the supports of the first self-energy costs one step of the recursion. A weight
that all terms have is kept. -/
private theorem weighted_norm_sum_le {s : Finset (Finset Photon)} {f : Finset Photon → A}
    {p a b d : ℝ} {n : ℕ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : d ≤ 3 * p ^ 3)
    (hf : ∀ U ∈ s, ‖f U‖ * a ≤ d * stringConstant p n * b) :
    ‖∑ U ∈ s, f U‖ * a ≤ stringConstant p (n + 1) * b := by
  have hc : (s.card : ℝ) ≤ supportCount := by
    have h : (s.card : ℝ) ≤ (Fintype.card (Finset Photon) : ℝ) := by
      exact_mod_cast Finset.card_le_univ s
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  have hp3 : 0 ≤ 3 * p ^ 3 := mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hp) _)
  have hcap := stringConstant_nonneg hp n
  calc
    _ ≤ (∑ U ∈ s, ‖f U‖) * a := mul_le_mul_of_nonneg_right (norm_sum_le _ _) ha
    _ = ∑ U ∈ s, ‖f U‖ * a := Finset.sum_mul ..
    _ ≤ ∑ _U ∈ s, 3 * p ^ 3 * stringConstant p n * b := by
      exact Finset.sum_le_sum fun U hU => (hf U hU).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hcap) hb)
    _ = (s.card : ℝ) * (3 * p ^ 3 * stringConstant p n * b) := by simp
    _ ≤ supportCount * (3 * p ^ 3 * stringConstant p n * b) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg hp3 hcap) hb)
    _ = _ := by rw [stringConstant_succ, stepFactor]; ring

end Growth

section Strings

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {T : LineAlgebra D A} {t u : Times} {B : Finset Photon} {K K' : Momentum D} {p : ℝ}

/-- At the momentum `K` the number `p` bounds a line times its height, a line next to `1 + q` for
the external momentum `q`, and a line next to a subtracted self-energy. -/
private structure HasPairBounds (T : LineAlgebra D A) (t u : Times) (B : Finset Photon)
    (K : Momentum D) (p : ℝ) : Prop where
  line : ‖T.line K‖ * height K ≤ p
  left : ‖(1 + T.external) * T.line K‖ ≤ p
  right : ‖T.line K * (1 + T.external)‖ ≤ p
  pair : ∀ U ⊆ B, U.Nonempty →
    ‖T.line K * subtractedSelfEnergy T t u U K‖ ≤ p ∧
        ‖subtractedSelfEnergy T t u U K * T.line K‖ ≤ p ∧
    ∀ i ∈ U, ‖T.line K * subtractedSelfEnergy T t u U K‖ * height K ≤ p * u i

/-- The bounds of the pairs hold with every larger number. -/
private theorem HasPairBounds.mono {q : ℝ} (h : HasPairBounds T t u B K p)
    (hpq : p ≤ q) (hu : ∀ i, 0 ≤ u i) : HasPairBounds T t u B K q := by
  refine ⟨h.line.trans hpq, h.left.trans hpq, h.right.trans hpq, ?_⟩
  intro U hU hne
  obtain ⟨hl, hr, hs⟩ := h.pair U hU hne
  exact ⟨hl.trans hpq, hr.trans hpq,
    fun i hi => (hs i hi).trans (mul_le_mul_of_nonneg_right hpq (hu i))⟩

/-- The bounds of a sum `G` of strings on `B`: the size of a line, a gain for each photon of `B`,
and no pole next to `1 + q`. On the left any factor is allowed that is bounded next to a line. -/
private structure HasStringBounds (T : LineAlgebra D A) (u : Times) (B : Finset Photon)
    (K : Momentum D) (p bound : ℝ) (G : A) : Prop where
  line : ‖G‖ * height K ≤ bound
  small : ∀ i ∈ B, ‖G‖ * height K ^ 2 ≤ bound * u i
  left : ∀ V : A, ‖V * T.line K‖ ≤ p → ‖V * G‖ ≤ bound
  right : ‖G * (1 + T.external)‖ ≤ bound

/-- A line alone has the bounds of the strings without photons. -/
private theorem hasStringBounds_line (hp : 1 ≤ p) (h : HasPairBounds T t u B K p) (n : ℕ) :
    HasStringBounds T u ∅ K p (stringConstant p n) (T.line K) := by
  have hcap := le_stringConstant hp n
  exact ⟨h.line.trans hcap, by simp, fun _ hV => hV.trans hcap, h.right.trans hcap⟩

/-- **The bounds of the strings** at one momentum. The first self-energy is paired with the first
line, or with the first line of the rest of the string. -/
private theorem hasStringBounds_dressedLineAux (hp : 1 ≤ p) (hK : 0 < height K) (hu : ∀ i, 0 ≤ u i)
    (h : HasPairBounds T t u B K p) :
    ∀ (n : ℕ) (C : Finset Photon), C ⊆ B →
      HasStringBounds T u C K p (stringConstant p n) (dressedLineAux T t u K n C) := by
  intro n
  induction n with
  | zero =>
      intro C _
      by_cases he : C = ∅
      · subst C
        simpa [dressedLineAux] using hasStringBounds_line hp h 0
      · rw [dressedLineAux, ite_eq_right he]
        have hcap := stringConstant_nonneg hp 0
        exact ⟨by simpa, fun i _ => by simpa using mul_nonneg hcap (hu i),
          fun _ _ => by simpa, by simpa⟩
  | succ n ih =>
      intro C hCB
      by_cases he : C = ∅
      · subst C
        simpa [dressedLineAux] using hasStringBounds_line hp h (n + 1)
      · rw [dressedLineAux, ite_eq_right he]
        let parts := C.powerset.filter Finset.Nonempty
        let N := fun U => subtractedSelfEnergy T t u U K
        let R := fun U => dressedLineAux T t u K n (C \ U)
        change HasStringBounds T u C K p (stringConstant p (n + 1))
          (∑ U ∈ parts, T.line K * N U * R U)
        have hparts {U : Finset Photon} (hU : U ∈ parts) : U ⊆ B ∧ U.Nonempty := by
          obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hU
          exact ⟨(Finset.mem_powerset.mp hs).trans hCB, hn⟩
        have hpair {U : Finset Photon} (hU : U ∈ parts) := h.pair U (hparts hU).1 (hparts hU).2
        have htail (U : Finset Photon) :
            HasStringBounds T u (C \ U) K p (stringConstant p n) (R U) :=
          ih (C \ U) (Finset.sdiff_subset.trans hCB)
        have hd := le_three_mul_cube hp
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa only [mul_one] using weighted_norm_sum_le hp hK.le zero_le_one hd
            (fun U hU => (weighted_norm_mul_le_right hK.le (hpair hU).1 (htail U).line).trans_eq
              (mul_one _).symm)
        · intro i hi
          apply weighted_norm_sum_le hp (sq_nonneg _) (hu i) hd
          intro U hU
          by_cases hiU : i ∈ U
          · rw [pow_two]
            exact (weighted_norm_mul_le hK.le hK.le ((hpair hU).2.2 i hiU)
              (htail U).line).trans_eq (by ac_rfl)
          · have hiR : i ∈ C \ U := Finset.mem_sdiff.mpr ⟨hi, hiU⟩
            exact (weighted_norm_mul_le_right (sq_nonneg _) (hpair hU).1
              ((htail U).small i hiR)).trans_eq (by ac_rfl)
        · intro V hV
          rw [Finset.mul_sum]
          suffices ‖∑ U ∈ parts, V * (T.line K * N U * R U)‖ * 1 ≤
              stringConstant p (n + 1) * 1 by simpa only [mul_one] using this
          apply weighted_norm_sum_le hp zero_le_one zero_le_one hd
          intro U hU
          rw [show V * (T.line K * N U * R U) = (V * T.line K) * (N U * R U) by
            simp only [mul_assoc], mul_one, mul_one]
          exact norm_mul_le_of_le hV ((htail U).left (N U) (hpair hU).2.1)
        · rw [Finset.sum_mul]
          suffices ‖∑ U ∈ parts, (T.line K * N U * R U) * (1 + T.external)‖ * 1 ≤
              stringConstant p (n + 1) * 1 by simpa only [mul_one] using this
          apply weighted_norm_sum_le hp zero_le_one zero_le_one hd
          intro U hU
          rw [mul_assoc (T.line K * N U), mul_one, mul_one]
          exact norm_mul_le_of_le (hpair hU).1 (htail U).right

omit [NormedAlgebra ℂ A] in
/-- The difference of a line, a self-energy and the rest of a string at two momenta. By the
resolvent identity the first line at the second momentum stands next to its own self-energy. -/
private theorem weighted_norm_term_sub_le {S S' N N' R R' Δ : A} {a b d bound : ℝ}
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hbound : 0 ≤ bound)
    (hres : S - S' = S * Δ * S') (hS : ‖S‖ * a ≤ p) (hΔ : ‖Δ‖ ≤ p * d)
    (hSN : ‖S * N‖ ≤ p) (hSN' : ‖S' * N'‖ ≤ p) (hN : ‖N - N'‖ ≤ p * d)
    (hR : ‖R - R'‖ * (a * b) ≤ bound * d) (hR' : ‖R'‖ * b ≤ bound) :
    ‖S * N * R - S' * N' * R'‖ * (a * b) ≤ 3 * p ^ 3 * bound * d := by
  have hfirst : ‖(S * N) * (R - R')‖ * (a * b) ≤ p * bound * d := by
    simpa only [mul_assoc] using weighted_norm_mul_le_right (mul_nonneg ha hb) hSN hR
  have hsecond : ‖S * (N - N') * R'‖ * (a * b) ≤ p ^ 2 * bound * d :=
    (weighted_norm_mul_mul_le ha hb hS hN hR').trans_eq (by ring)
  have hlast : ‖S * Δ * (S' * N' * R')‖ * (a * b) ≤ p ^ 3 * bound * d :=
    (weighted_norm_mul_mul_le ha hb hS hΔ (weighted_norm_mul_le_right hb hSN' hR')).trans_eq
      (by ring)
  have hsplit : S * N * R - S' * N' * R' =
      (S * N) * (R - R') + S * (N - N') * R' + S * Δ * (S' * N' * R') := by
    calc
      _ = (S * N) * (R - R') + S * (N - N') * R' + (S - S') * (N' * R') := by
        noncomm_ring
      _ = _ := by rw [hres]; simp only [mul_assoc]
  have hpow₁ : p ≤ p ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hp (by decide : 1 ≤ 3)
  have hpow₂ : p ^ 2 ≤ p ^ 3 := pow_le_pow_right₀ hp (by decide)
  rw [hsplit]
  calc
    _ ≤ (‖(S * N) * (R - R')‖ + ‖S * (N - N') * R'‖ + ‖S * Δ * (S' * N' * R')‖) *
        (a * b) := mul_le_mul_of_nonneg_right
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) (mul_nonneg ha hb)
    _ ≤ p * bound * d + p ^ 2 * bound * d + p ^ 3 * bound * d := by
      rw [add_mul, add_mul]
      exact add_le_add (add_le_add hfirst hsecond) hlast
    _ = (p + p ^ 2 + p ^ 3) * bound * d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hpow₁, hpow₂]) hbound) hd

/-- **The differences of the strings** keep one height at each of the two momenta. -/
private theorem weighted_norm_dressedLineAux_sub_le (hp : 1 ≤ p) (hK : 0 < height K)
    (hK' : 0 < height K') (hu : ∀ i, 0 ≤ u i) (h : HasPairBounds T t u B K p)
    (h' : HasPairBounds T t u B K' p)
    (hres : T.line K - T.line K' = T.line K * T.slash (K' - K) * T.line K')
    (hΔ : ‖T.slash (K' - K)‖ ≤ p * ‖K - K'‖)
    (hN : ∀ U ⊆ B, U.Nonempty → ‖subtractedSelfEnergy T t u U K - subtractedSelfEnergy T t u U K'‖ ≤
      p * ‖K - K'‖) :
    ∀ (n : ℕ) (C : Finset Photon), C ⊆ B →
    ‖dressedLineAux T t u K n C - dressedLineAux T t u K' n C‖ * (height K * height K') ≤
      stringConstant p n * ‖K - K'‖ := by
  have hbare (n : ℕ) :
      ‖T.line K - T.line K'‖ * (height K * height K') ≤ stringConstant p n * ‖K - K'‖ := by
    rw [hres]
    calc
      _ ≤ p * (p * ‖K - K'‖) * p := weighted_norm_mul_mul_le hK.le hK'.le h.line hΔ h'.line
      _ = p ^ 3 * ‖K - K'‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (cube_le_stringConstant hp n) (norm_nonneg _)
  intro n
  induction n with
  | zero =>
      intro C _
      by_cases he : C = ∅
      · simpa only [dressedLineAux, ite_eq_left he] using hbare 0
      · simpa only [dressedLineAux, ite_eq_right he, sub_zero, norm_zero, zero_mul] using
          mul_nonneg (stringConstant_nonneg hp 0) (norm_nonneg (K - K'))
  | succ n ih =>
      intro C hCB
      by_cases he : C = ∅
      · simpa only [dressedLineAux, ite_eq_left he] using hbare (n + 1)
      · simp only [dressedLineAux, ite_eq_right he, ← Finset.sum_sub_distrib]
        apply weighted_norm_sum_le hp (mul_nonneg hK.le hK'.le) (norm_nonneg _) le_rfl
        intro U hU
        obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hU
        have hUB := (Finset.mem_powerset.mp hs).trans hCB
        have hrB : C \ U ⊆ B := Finset.sdiff_subset.trans hCB
        exact weighted_norm_term_sub_le hp hK.le hK'.le (norm_nonneg _) (stringConstant_nonneg hp n)
          hres h.line hΔ (h.pair U hUB hn).1 (h'.pair U hUB hn).1 (hN U hUB hn)
          (ih (C \ U) hrB) (hasStringBounds_dressedLineAux hp hK' hu h' n (C \ U) hrB).line

/-- The strings are continuous in a strip in which the lines and the self-energies are continuous.
-/
private theorem continuousOn_dressedLineAux {r : ℝ} (hs : ContinuousOn T.line {K | IsInStrip r K})
    (hN : ∀ U ⊆ B, U.Nonempty → ContinuousOn (subtractedSelfEnergy T t u U) {K | IsInStrip r K}) :
    ∀ (n : ℕ) (C : Finset Photon), C ⊆ B →
      ContinuousOn (fun K => dressedLineAux T t u K n C) {K | IsInStrip r K} := by
  intro n
  induction n with
  | zero =>
      intro C _
      by_cases he : C = ∅
      · simpa only [dressedLineAux, ite_eq_left he] using hs
      · simpa only [dressedLineAux, ite_eq_right he] using
          (continuousOn_const : ContinuousOn (fun _ : Momentum D => (0 : A)) {K | IsInStrip r K})
  | succ n ih =>
      intro C hCB
      by_cases he : C = ∅
      · simpa only [dressedLineAux, ite_eq_left he] using hs
      · simp only [dressedLineAux, ite_eq_right he]
        apply continuousOn_finsetSum
        intro U hU
        obtain ⟨hsU, hn⟩ := Finset.mem_filter.mp hU
        have hUB := (Finset.mem_powerset.mp hsU).trans hCB
        exact (hs.mul (hN U hUB hn)).mul (ih (C \ U) (Finset.sdiff_subset.trans hCB))

end Strings

section Analytic

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {T : LineAlgebra D A} {t u : Times} {B U : Finset Photon} {K K' : Momentum D}

/-- A strip is contained in every higher strip. -/
private theorem isInStrip_mono {a b : ℝ} (hab : a ≤ b) (hK : IsInStrip a K) : IsInStrip b K :=
  ⟨hK.1, hK.2.1.trans hab, hK.2.2⟩

/-- The strip is higher for fewer photons. -/
private theorem stripHeight_anti (h : U ⊆ B) : stripHeight B ≤ stripHeight U := by
  have hc : (U.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card h
  unfold stripHeight
  linarith only [hc]

/-- All strips have a height of at most one. -/
private theorem stripHeight_le_one (B : Finset Photon) : stripHeight B ≤ 1 := by
  unfold stripHeight
  linarith only [Nat.cast_nonneg (α := ℝ) B.card]

/-- The aspect of the momentum zero is one. -/
private theorem aspect_zero : aspect (0 : Momentum D) = 1 := by simp [aspect]

/-- The aspect is at least one. -/
private theorem one_le_aspect (hK : 0 ≤ height K) : 1 ≤ aspect K :=
  le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hK)

/-- The aspect is at least one in the strip and at zero. -/
private theorem one_le_aspect_of_stripOrZero {b : ℝ} (hK : IsInStripOrZero b K) : 1 ≤ aspect K := by
  rcases hK with rfl | hK
  · rw [aspect_zero]
  · exact one_le_aspect hK.1.le

/-- The norm of a momentum is at most the aspect times the height. -/
private theorem norm_le_aspect_mul_height (hK : 0 < height K) : ‖K‖ ≤ aspect K * height K := by
  rw [aspect, add_mul, one_mul, div_mul_cancel₀ _ hK.ne']
  exact le_add_of_nonneg_left hK.le

/-- A larger constant and a larger power give a larger bound. -/
private theorem mul_pow_le_mul_pow {c C a : ℝ} {n m : ℕ} (hc : 0 ≤ c) (hcC : c ≤ C)
    (ha : 1 ≤ a) (hnm : n ≤ m) : c * a ^ n ≤ C * a ^ m :=
  mul_le_mul hcC (pow_le_pow_right₀ ha hnm) (pow_nonneg (zero_le_one.trans ha) _)
    (hc.trans hcC)

/-- Continuity, size and differences of a subtracted self-energy on `U`. -/
private structure HasSubtractedBounds (T : LineAlgebra D A) (t u : Times) (U : Finset Photon)
    (r c : ℝ) (m : ℕ) : Prop where
  continuous : ContinuousOn (subtractedSelfEnergy T t u U) {K | IsInStripOrZero r K}
  norm : ∀ K, IsInStripOrZero r K → ∀ i ∈ U, ‖subtractedSelfEnergy T t u U K‖ ≤
      c * aspect K ^ m * u i
  lips : ∀ K K', IsInStripOrZero r K → IsInStripOrZero r K' →
    ‖subtractedSelfEnergy T t u U K - subtractedSelfEnergy T t u U K'‖ ≤
        c * (aspect K * aspect K') ^ m * ‖K - K'‖

/-- The bounds of a self-energy hold also after the subtraction of the mass. The mass has the same
gain, and it cancels in the differences. -/
private theorem exists_hasSubtractedBounds (hF : HasSelfEnergyBounds T U)
    (htime : t ∈ orth Photon) :
    ∃ c : ℝ, ∃ m : ℕ, 0 < c ∧ ∀ u ∈ unitScales,
        HasSubtractedBounds T t u U (stripHeight U) c m := by
  obtain ⟨c, m, hc, hF⟩ := hF t htime
  let C := c + c * ‖(1 : A)‖
  have hcC : c ≤ C := le_add_of_nonneg_right (mul_nonneg hc.le (norm_nonneg _))
  refine ⟨C, m, hc.trans_le hcC, ?_⟩
  intro u hu
  obtain ⟨hmass, hcont, hproper⟩ := hF u hu
  refine ⟨hcont.add continuousOn_const, ?_, ?_⟩
  · intro K hK i hi
    have hue : 0 ≤ u i := (mem_orth.mp hu.2 i).le
    have hp : 1 ≤ aspect K ^ m := one_le_pow₀ (one_le_aspect_of_stripOrZero hK)
    have hcu : c * u i ≤ c * aspect K ^ m * u i :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hp) hue
    calc
      _ ≤ ‖properSelfEnergy T t u U K‖ + ‖sideMass D t u U • (1 : A)‖ := norm_add_le _ _
      _ ≤ c * aspect K ^ m * u i + (c * u i) * ‖(1 : A)‖ := by
        rw [norm_smul]
        exact add_le_add ((hproper K hK).1 i hi)
          (mul_le_mul_of_nonneg_right (hmass i hi) (norm_nonneg _))
      _ ≤ c * aspect K ^ m * u i + (c * aspect K ^ m * u i) * ‖(1 : A)‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hcu (norm_nonneg _))
      _ = _ := by dsimp [C]; ring
  · intro K K' hK hK'
    simp only [subtractedSelfEnergy, add_sub_add_right_eq_sub]
    exact ((hproper K hK).2 K' hK').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcC (pow_nonneg (mul_nonneg
        (zero_le_one.trans (one_le_aspect_of_stripOrZero hK))
        (zero_le_one.trans (one_le_aspect_of_stripOrZero hK'))) _)) (norm_nonneg _))

/-- One constant and one power are enough for the self-energies on all parts of `B`. -/
private theorem exists_uniform_hasSubtractedBounds
    (hF : ∀ U ⊆ B, U.Nonempty → HasSelfEnergyBounds T U) (htime : t ∈ orth Photon) :
    ∃ c : ℝ, ∃ m : ℕ, 0 < c ∧ ∀ u ∈ unitScales, ∀ U ⊆ B, U.Nonempty →
      HasSubtractedBounds T t u U (stripHeight B) c m := by
  let supports := B.powerset.filter Finset.Nonempty
  have hlocal (V : supports) : ∃ c : ℝ, ∃ m : ℕ, 0 < c ∧ ∀ u ∈ unitScales,
      HasSubtractedBounds T t u V (stripHeight V) c m := by
    obtain ⟨hs, hn⟩ := Finset.mem_filter.mp V.property
    exact exists_hasSubtractedBounds (hF V (Finset.mem_powerset.mp hs) hn) htime
  choose c m hc hlocal using hlocal
  let C : ℝ := 1 + ∑ V : supports, c V
  let M : ℕ := ∑ V : supports, m V
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun V _ => (hc V).le)
  refine ⟨C, M, hC, ?_⟩
  intro u hu U hUB hn
  let V : supports := ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUB, hn⟩⟩
  have hcc : c V ≤ C := (Finset.single_le_sum (f := c) (fun W _ => (hc W).le)
    (Finset.mem_univ V)).trans (le_add_of_nonneg_left zero_le_one)
  have hmm : m V ≤ M :=
    Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ V)
  have hstrip {K : Momentum D} (hK : IsInStripOrZero (stripHeight B) K) :
      IsInStripOrZero (stripHeight U) K :=
    hK.imp id (isInStrip_mono (stripHeight_anti hUB))
  have h := hlocal V u hu
  refine ⟨h.continuous.mono (fun _ hK => hstrip hK), ?_, ?_⟩
  · intro K hK i hi
    exact (h.norm K (hstrip hK) i hi).trans (mul_le_mul_of_nonneg_right
      (mul_pow_le_mul_pow (hc V).le hcc (one_le_aspect_of_stripOrZero hK) hmm)
      (mem_orth.mp hu.2 i).le)
  · intro K K' hK hK'
    have hp := one_le_aspect_of_stripOrZero hK
    have hp' := one_le_aspect_of_stripOrZero hK'
    have hp₀ : 1 ≤ aspect K * aspect K' :=
        hp.trans (le_mul_of_one_le_right (zero_le_one.trans hp) hp')
    exact (h.lips K K' (hstrip hK) (hstrip hK')).trans (mul_le_mul_of_nonneg_right
      (mul_pow_le_mul_pow (hc V).le hcc hp₀ hmm) (norm_nonneg _))

omit [NormedAlgebra ℂ A] in
/-- A line `S` times `N` is bounded, in both orders, if `S` times the value `n` at rest is bounded
and `N - n` has a factor of the height. -/
private theorem norm_mul_le_of_norm_sub_le {S N n : A} {b x y z : ℝ} (hy : 0 ≤ y)
    (hS : ‖S‖ * b ≤ x) (hN : ‖N - n‖ ≤ y * b) (hSn : ‖S * n‖ ≤ z) (hnS : ‖n * S‖ ≤ z) :
    ‖S * N‖ ≤ z + x * y ∧ ‖N * S‖ ≤ z + x * y := by
  have hp : ‖S‖ * ‖N - n‖ ≤ x * y := by
    calc
      _ ≤ ‖S‖ * (y * b) := mul_le_mul_of_nonneg_left hN (norm_nonneg _)
      _ = (‖S‖ * b) * y := by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hS hy
  have hl : S * N = S * n + S * (N - n) := by rw [mul_sub]; abel
  have hr : N * S = n * S + (N - n) * S := by rw [sub_mul]; abel
  constructor
  · rw [hl]
    exact (norm_add_le _ _).trans (add_le_add hSn ((norm_mul_le _ _).trans hp))
  · rw [hr]
    exact (norm_add_le _ _).trans (add_le_add hnS ((norm_mul_le _ _).trans
      ((mul_comm ‖N - n‖ ‖S‖).le.trans hp)))

/-- **A line times a subtracted self-energy has no pole**, in both orders, if the self-energy
vanishes at rest next to the projector. -/
private theorem norm_line_mul_subtractedSelfEnergy_le {r c C : ℝ} {m : ℕ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hK : IsInStrip r K) (hn : U.Nonempty) (hu : ∀ i, u i ≤ 1)
    (hsub : HasSubtractedBounds T t u U r C m)
    (hshell : T.shellProj * subtractedSelfEnergy T t u U 0 = 0 ∧
      subtractedSelfEnergy T t u U 0 * T.shellProj = 0)
    (hS : ‖T.line K‖ * height K ≤ c * aspect K)
    (hl : ∀ V : A, T.shellProj * V = 0 → ‖T.line K * V‖ ≤ c * aspect K ^ 2 * ‖V‖)
    (hr : ∀ V : A, V * T.shellProj = 0 → ‖V * T.line K‖ ≤ c * aspect K ^ 2 * ‖V‖) :
    ‖T.line K * subtractedSelfEnergy T t u U K‖ ≤ (2 * c * C) * aspect K ^ (m + 2) ∧
    ‖subtractedSelfEnergy T t u U K * T.line K‖ ≤ (2 * c * C) * aspect K ^ (m + 2) ∧
    ∀ i ∈ U, ‖T.line K * subtractedSelfEnergy T t u U K‖ * height K ≤
    (c * C) * aspect K ^ (m + 1) * u i := by
  have ha := one_le_aspect hK.1.le
  have ha₀ : 0 ≤ aspect K := zero_le_one.trans ha
  have hn₀ : ‖subtractedSelfEnergy T t u U 0‖ ≤ C := by
    obtain ⟨i, hi⟩ := hn
    have h := hsub.norm 0 (Or.inl rfl) i hi
    rw [aspect_zero, one_pow, mul_one] at h
    exact h.trans (mul_le_of_le_one_right hC (hu i))
  have hδ : ‖subtractedSelfEnergy T t u U K - subtractedSelfEnergy T t u U 0‖ ≤
      (C * aspect K ^ (m + 1)) * height K := by
    calc
      _ ≤ C * (aspect K * aspect (0 : Momentum D)) ^ m * ‖K - (0 : Momentum D)‖ :=
        hsub.lips K 0 (Or.inr hK) (Or.inl rfl)
      _ = C * aspect K ^ m * ‖K‖ := by rw [aspect_zero, mul_one, sub_zero]
      _ ≤ (C * aspect K ^ m) * (aspect K * height K) := mul_le_mul_of_nonneg_left
        (norm_le_aspect_mul_height hK.1) (mul_nonneg hC (pow_nonneg ha₀ _))
      _ = _ := by rw [pow_succ (aspect K) m]; ac_rfl
  have hc₂ : 0 ≤ c * aspect K ^ 2 := mul_nonneg hc (sq_nonneg _)
  have hleft := (hl _ hshell.1).trans (mul_le_mul_of_nonneg_left hn₀ hc₂)
  have hright := (hr _ hshell.2).trans (mul_le_mul_of_nonneg_left hn₀ hc₂)
  obtain ⟨hL, hR⟩ := norm_mul_le_of_norm_sub_le (mul_nonneg hC (pow_nonneg ha₀ _)) hS hδ hleft
      hright
  have hcommon : c * aspect K ^ 2 * C + (c * aspect K) * (C * aspect K ^ (m + 1)) ≤
      (2 * c * C) * aspect K ^ (m + 2) := by
    have hpow : aspect K ^ 2 ≤ aspect K ^ (m + 2) := pow_le_pow_right₀ ha (by omega)
    calc
      _ ≤ c * aspect K ^ (m + 2) * C + (c * aspect K) * (C * aspect K ^ (m + 1)) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc) hC) le_rfl
      _ = _ := by rw [pow_succ (aspect K) (m + 1)]; ring
  refine ⟨hL.trans hcommon, hR.trans hcommon, ?_⟩
  intro i hi
  exact (weighted_norm_mul_le_left hK.1.le hS (hsub.norm K (Or.inr hK) i hi)).trans_eq
    (by rw [pow_succ (aspect K) m]; ring)

/-- The product of the projector `1 - q` and `1 + q` is zero. -/
private theorem shellProj_mul_complement (hT : T.IsRegular) :
    T.shellProj * (1 + T.external) = 0 ∧ (1 + T.external) * T.shellProj = 0 := by
  constructor
  · calc
      _ = 1 - T.external * T.external := by unfold LineAlgebra.shellProj; noncomm_ring
      _ = 0 := by rw [hT.1, sub_self]
  · calc
      _ = 1 - T.external * T.external := by unfold LineAlgebra.shellProj; noncomm_ring
      _ = 0 := by rw [hT.1, sub_self]

/-- The sum of the norms of the gamma matrices. -/
private def slashConstant (T : LineAlgebra D A) : ℝ := ∑ μ, ‖T.gamma μ‖

omit [NeZero D] in
/-- The norm of a slashed vector is at most a constant times the norm of the vector. -/
private theorem norm_slash_le (T : LineAlgebra D A) (K : Momentum D) :
    ‖T.slash K‖ ≤ slashConstant T * ‖K‖ := by
  unfold LineAlgebra.slash slashConstant
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  rw [norm_smul, mul_comm ‖T.gamma μ‖]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm K μ) (norm_nonneg _)

/-- All bounds that the recursion needs, with one constant `C` and one power `m` of the aspect. -/
private structure HasUniformInputs (T : LineAlgebra D A) (t u : Times) (B : Finset Photon) (C : ℝ)
    (m : ℕ) : Prop where
  continuous : ∀ U ⊆ B, U.Nonempty →
      ContinuousOn (subtractedSelfEnergy T t u U) {K | IsInStrip (stripHeight B) K}
  point : ∀ K, IsInStrip (stripHeight B) K → HasPairBounds T t u B K (C * aspect K ^ m)
  variation : ∀ K K', IsInStrip (stripHeight B) K → IsInStrip (stripHeight B) K' →
    ‖T.slash (K' - K)‖ ≤ C * (aspect K * aspect K') ^ m * ‖K - K'‖ ∧
    ∀ U ⊆ B, U.Nonempty → ‖subtractedSelfEnergy T t u U K - subtractedSelfEnergy T t u U K'‖ ≤
      C * (aspect K * aspect K') ^ m * ‖K - K'‖

/-- One constant and one power are enough for the lines, the pairs and the self-energies. -/
private theorem exists_uniform_inputs (hT : T.IsRegular) (hshell : IsOnShell T)
    (hF : ∀ U ⊆ B, U.Nonempty → HasSelfEnergyBounds T U) (htime : t ∈ orth Photon) :
    ∃ M : ℝ, ∃ n : ℕ, 1 ≤ M ∧ ∀ u ∈ unitScales, HasUniformInputs T t u B M n := by
  obtain ⟨_, _, c, hc, hline⟩ := T.line_bounds hT
  obtain ⟨C, m, hC, hsub⟩ := exists_uniform_hasSubtractedBounds hF htime
  let e := 2 * c * C
  let q := c * ‖(1 + T.external : A)‖
  let s := slashConstant T
  let M := 1 + c + C + e + q + s
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hq : 0 ≤ q := mul_nonneg hc.le (norm_nonneg _)
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcd : 0 ≤ c * C := mul_nonneg hc.le hC.le
  have hcoeff : 1 ≤ M ∧ c ≤ M ∧ C ≤ M ∧ e ≤ M ∧ q ≤ M ∧ s ≤ M ∧ c * C ≤ M := by
    have hce : c * C ≤ e := by dsimp [e]; linarith only [hcd]
    dsimp only [M]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩
  obtain ⟨hM, hcM, hCM, heM, hqM, hsM, hcdM⟩ := hcoeff
  refine ⟨M, m + 2, hM, ?_⟩
  intro u hu
  have hu₀ : ∀ i, 0 ≤ u i := fun i => (mem_orth.mp hu.2 i).le
  have hu₁ : ∀ i, u i ≤ 1 := fun i => (hu.1 i).2
  have hsub := hsub u hu
  refine ⟨fun U hU hn => (hsub U hU hn).continuous.mono (fun _ hK => Or.inr hK), ?_, ?_⟩
  · intro K hK
    have hK₁ := isInStrip_mono (stripHeight_le_one B) hK
    have ha := one_le_aspect hK.1.le
    have hS := (hline K hK₁ 0).1
    have hleft (V : A) := (hline K hK₁ V).2.1
    have hright (V : A) := (hline K hK₁ V).2.2.1
    have hS' : c * aspect K ≤ M * aspect K ^ (m + 2) := by
      simpa only [pow_one] using mul_pow_le_mul_pow hc.le hcM ha (show 1 ≤ m + 2 by omega)
    have hQ : c * aspect K ^ 2 * ‖(1 + T.external : A)‖ ≤ M * aspect K ^ (m + 2) := by
      calc
        _ = q * aspect K ^ 2 := by dsimp [q]; ac_rfl
        _ ≤ _ := mul_pow_le_mul_pow hq hqM ha (by omega)
    refine ⟨hS.trans hS', (hright _ (shellProj_mul_complement hT).2).trans hQ,
      (hleft _ (shellProj_mul_complement hT).1).trans hQ, ?_⟩
    intro U hUB hne
    obtain ⟨hl, hr, hsmall⟩ := norm_line_mul_subtractedSelfEnergy_le hc.le hC.le hK hne hu₁
        (hsub U hUB hne)
      (hshell t htime u hu U) hS hleft hright
    have he' := mul_pow_le_mul_pow he heM ha (le_refl (m + 2))
    exact ⟨hl.trans he', hr.trans he', fun i hi => (hsmall i hi).trans
      (mul_le_mul_of_nonneg_right (mul_pow_le_mul_pow hcd hcdM ha (by omega)) (hu₀ i))⟩
  · intro K K' hK hK'
    have ha := one_le_aspect hK.1.le
    have ha' := one_le_aspect hK'.1.le
    have haa : 1 ≤ aspect K * aspect K' :=
        ha.trans (le_mul_of_one_le_right (zero_le_one.trans ha) ha')
    have hs' : s ≤ M * (aspect K * aspect K') ^ (m + 2) := by
      simpa only [pow_zero, mul_one] using mul_pow_le_mul_pow hs hsM haa (Nat.zero_le (m + 2))
    constructor
    · calc
        _ ≤ s * ‖K' - K‖ := norm_slash_le T _
        _ = s * ‖K - K'‖ := by rw [norm_sub_rev K' K]
        _ ≤ _ := mul_le_mul_of_nonneg_right hs' (norm_nonneg _)
    · intro U hU hn
      exact ((hsub U hU hn).lips K K' (Or.inr hK) (Or.inr hK')).trans
        (mul_le_mul_of_nonneg_right (mul_pow_le_mul_pow hC.le hCM haa (by omega)) (norm_nonneg _))

/-- **Strings**: with bounded self-energies a dressed line is not worse than a line. -/
theorem LineAlgebra.hasDressedLineBounds (T : LineAlgebra D A) (hT : T.IsRegular)
    (hshell : IsOnShell T) (B : Finset Photon)
    (hF : ∀ U ⊆ B, U.Nonempty → HasSelfEnergyBounds T U) : HasDressedLineBounds T B := by
  intro t htime
  have h₂ := T.line_bounds hT
  obtain ⟨C, m, hC, hdata⟩ := exists_uniform_inputs hT hshell hF htime
  have hc₀ : 0 ≤ C := zero_le_one.trans hC
  have hlarge {a : ℝ} (ha : 1 ≤ a) : 1 ≤ C * a ^ m :=
    hC.trans (le_mul_of_one_le_right hc₀ (one_le_pow₀ ha))
  have hc : 0 < stringConstant C B.card :=
      (zero_lt_one.trans_le hC).trans_le (le_stringConstant hC _)
  refine ⟨stringConstant C B.card, m * 3 * (B.card + 1), hc, ?_⟩
  intro u hu
  have hu₀ : ∀ i, 0 ≤ u i := fun i => (mem_orth.mp hu.2 i).le
  have h := hdata u hu
  have hstrip {K : Momentum D} (hK : IsInStrip (stripHeight B) K) : IsInStrip 1 K :=
    isInStrip_mono (stripHeight_le_one B) hK
  have hBB : B ⊆ B := fun _ hi => hi
  have hword (K : Momentum D) (hK : IsInStrip (stripHeight B) K) :=
    hasStringBounds_dressedLineAux (hlarge (one_le_aspect hK.1.le)) hK.1 hu₀ (h.point K hK) B.card B
        hBB
  simp only [IsLineBounded, IsLineLipschitz, dressedLine]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact continuousOn_dressedLineAux (h₂.1.mono fun _ hK => hstrip hK) h.continuous B.card B hBB
  · intro K hK _
    rw [← stringConstant_mul_pow C (aspect K) m B.card]
    exact (hword K hK).line
  · intro K K' hK hK'
    have ha := one_le_aspect hK.1.le
    have ha' := one_le_aspect hK'.1.le
    have haL := le_mul_of_one_le_right (zero_le_one.trans ha) ha'
    have haR := le_mul_of_one_le_left (zero_le_one.trans ha') ha
    have hp := hlarge (ha.trans haL)
    have hL := HasPairBounds.mono (h.point K hK)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans ha) haL m) hc₀) hu₀
    have hR := HasPairBounds.mono (h.point K' hK')
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans ha') haR m) hc₀) hu₀
    obtain ⟨hΔ, hN⟩ := h.variation K K' hK hK'
    rw [← stringConstant_mul_pow C (aspect K * aspect K') m B.card]
    exact weighted_norm_dressedLineAux_sub_le hp hK.1 hK'.1 hu₀ hL hR
      (h₂.2.1 K K' (hstrip hK) (hstrip hK')) hΔ hN B.card B hBB
  · intro K hK
    rw [← stringConstant_mul_pow C (aspect K) m B.card]
    have hW := hword K hK
    exact ⟨hW.small, hW.left _ (h.point K hK).left, hW.right⟩

end Analytic

end

end QED.FourLoop.GroupV.SoftLimit

end
