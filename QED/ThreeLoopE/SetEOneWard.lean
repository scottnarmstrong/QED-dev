/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEOneBlock
public import QED.ThreeLoopE.SetEJ2aSoft
import Mathlib.Tactic.FieldSimp

/-!
# Values of the one-loop blocks and the one-loop Ward identity

All statements are at a fixed photon parameter `b > 0`. With `s` the sum of the electron parameters,
`w = 1 / (b + s)` and `x = s w`, the massive one-loop letters are combinations of the seven
functions `eikFix`, `eik2Fix` (a soft photon, without and with a mass insertion), `m1Fix` (the
self-energy on the mass shell), `zFix` (its kinetic part), `fFix`, `fmFix`, `fmmFix` (the anomalous
moment, with zero, one and two mass insertions). This list comes from an offline computation; it is
not a theorem of this file.

* `val_eikP`, `val_eik2P`, `val_mP`, `val_zP`, `val_fP`, `val_fmP`, `val_fmmP`: the values of the
  one-line block `massBlock 1`.
* `v0Fix_eq`: the form factor `v0Fix` is `-8 zFix`; `ward_mass`: the vertex on the two-line block
  `massBlock 2` is minus the kinetic part of the self-energy. This is the Ward identity on the mass
  shell. `ward_sharp` is its ultraviolet version for `sharpBlock`, with the explicit value.
* `s1Fix_eq`: the mass derivative `s1Fix` of the self-energy in terms of the other functions.
* `val_comb`, `mass_reduce₁`, `mass_reduce₂`, `sharp_reduce₁`, `sharp_reduce₂`: a letter with a
  certificate converges, and it is the stated combination of the basis functions.
* `val_uvP`: the ultraviolet vertex with the powers `(2, 2)`.
* `vertexCert_check`, `sharpCert_check`, `s1Cert_check`: the same identities as certificates of
  the letter engine.
-/

@[expose] public section

open MeasureTheory Set Real Filter
open QED.DimReg.DilVal QED.ThreeLoopE.OneFix QED.ThreeLoopE.J2aFix QED.ThreeLoopE.Engine

namespace QED.ThreeLoopE.OneBlock

/-! ### Value functions -/

/-- The kinetic part of the one-loop self-energy on the mass shell: the residue. -/
noncomputable def zFix (d b : ℝ) : ℝ := ∫ s in Ioi 0, (1 - s / (b + s)) *
  (2 * s * (2 + (d - 2) * (s / (b + s))) - (d - 2)) * oneW d b s

/-- A soft photon with a mass insertion on the electron line. -/
noncomputable def eik2Fix (d b : ℝ) : ℝ := ∫ s in Ioi 0, s ^ 2 * oneW d b s

/-- The one-loop anomalous moment. -/
noncomputable def fFix (d b : ℝ) : ℝ := ∫ s in Ioi 0,
  s * (4 * (s / (b + s)) - 2 * (d - 2) * (s / (b + s)) ^ 2) * oneW d b s

/-- The one-loop anomalous moment with a mass insertion, up to a factor. -/
noncomputable def fmFix (d b : ℝ) : ℝ := ∫ s in Ioi 0, s ^ 2 * (s / (b + s)) ^ 2 * oneW d b s

/-- The one-loop anomalous moment with two mass insertions, up to a factor. -/
noncomputable def fmmFix (d b : ℝ) : ℝ := ∫ s in Ioi 0, s ^ 3 * (s / (b + s)) ^ 2 * oneW d b s

/-- Polynomials in `s`, `1/(b+s)`, `s/(b+s)` are tame. -/
local macro "tame" h:term : tactic => `(tactic| repeat' first
  | exact Tame.inv $h | exact Tame.div $h | exact Tame.id | exact Tame.const _
  | apply Tame.pow | apply Tame.mul | apply Tame.sub | apply Tame.add)

/-- The derivative of a polynomial in `s` and `s/(b+s)`. -/
local macro "deriv" h:term : tactic => `(tactic| repeat' first
  | exact $h | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _
  | apply HasDerivAt.fun_pow | apply HasDerivAt.fun_mul | apply HasDerivAt.fun_sub
  | apply HasDerivAt.fun_add)

variable {d b : ℝ}

/-! ### Integration by parts in one variable -/

theorem hasDerivAt_x {s : ℝ} (h : 0 < b + s) :
    HasDerivAt (fun s => s / (b + s)) ((b + s)⁻¹ * (1 - s / (b + s))) s := by
  refine ((hasDerivAt_id' s).fun_div ((hasDerivAt_id' s).const_add b) h.ne').congr_deriv ?_
  field_simp

/-- The integral of the total derivative of `G * oneW`. -/
theorem integral_primitive (hd : 0 < d) (hb : 0 < b) {G N : ℝ → ℝ} (hG : Tame G) (hN : Tame N)
    (h : ∀ s, 0 < s → ∃ c, HasDerivAt G c s ∧ N s = c - G s *
      (d / 2 * (b + s)⁻¹ + 2 * (s / (b + s)) - (s / (b + s)) ^ 2)) :
    ∫ s in Ioi 0, N s * oneW d b s = -G 0 * b ^ (-(d / 2)) := by
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (f := fun s => G s * oneW d b s) (f' := fun s => N s * oneW d b s)
    ((hG.1.mul (continuousOn_oneW d hb)) 0 self_mem_Ici) (fun s hs => ?_)
    (hN.integrableOn hd hb) (hG.tendsto hd hb)
  · rw [h1]; simp [oneW]
  · obtain ⟨c, h2, h3⟩ := h s hs
    refine (h2.fun_mul (hasDerivAt_oneW d (add_pos hb hs))).congr_deriv ?_
    rw [h3]; ring

theorem integral_comb (hd : 0 < d) (hb : 0 < b) {f g : ℝ → ℝ} (hf : Tame f) (hg : Tame g) (c : ℝ) :
    ∫ s in Ioi 0, (f s + c * g s) * oneW d b s =
      (∫ s in Ioi 0, f s * oneW d b s) + c * ∫ s in Ioi 0, g s * oneW d b s := by
  simp only [add_mul, mul_assoc]
  rw [integral_add (hf.integrableOn hd hb) ((hg.integrableOn hd hb).const_mul c),
    integral_const_mul]

theorem tame_z (hb : 0 < b) : Tame fun s => (1 - s / (b + s)) *
    (2 * s * (2 + (d - 2) * (s / (b + s))) - (d - 2)) := by tame hb

theorem tame_f (hb : 0 < b) : Tame fun s =>
    s * (4 * (s / (b + s)) - 2 * (d - 2) * (s / (b + s)) ^ 2) := by tame hb

/-- **The self-energy on the mass shell** without a boundary term. -/
theorem m1Fix_eq (hd : 0 < d) (hb : 0 < b) :
    m1Fix d b = 2 * ∫ s in Ioi 0, (2 + (d - 2) * (s / (b + s))) * oneW d b s := by
  have t1 := tame_s0Num d hb
  have t2 : Tame fun s => 2 + (d - 2) * (s / (b + s)) := by tame hb
  have h := integral_primitive hd hb (Tame.const (d - 2)) (t1.add ((Tame.const (-2)).mul t2))
    fun s hs => ⟨0, hasDerivAt_const _ _, by
      have := add_pos hb hs
      unfold s0Num; field_simp; ring⟩
  rw [integral_comb hd hb t1 t2] at h
  rw [m1Fix]; linarith

/-- **The Ward identity on the mass shell**: the form factor at zero momentum transfer is a multiple
of the kinetic part of the self-energy. -/
theorem v0Fix_eq (hd : 0 < d) (hb : 0 < b) : v0Fix d b = -8 * zFix d b := by
  have t1 : Tame fun s => s * v0Num d (b + s)⁻¹ (s / (b + s)) := by unfold v0Num; tame hb
  have tG : Tame fun s => 2 * (d - 2) * (2 + d * (s / (b + s)) + 4 * (s * (s / (b + s))) -
    4 * s - 2 * (s * (s / (b + s)) ^ 2)) := by tame hb
  have h := integral_primitive hd hb tG (t1.add ((Tame.const 8).mul (tame_z (d := d) hb)))
    fun s hs => ⟨_, by deriv (hasDerivAt_x (add_pos hb hs)), by
      obtain ⟨w, hw⟩ : ∃ w, w = (b + s)⁻¹ := ⟨_, rfl⟩
      simp only [div_eq_mul_inv s, ← hw, v0Num]
      ring⟩
  rw [integral_comb hd hb t1 (tame_z hb)] at h
  simp only [zero_div, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, sub_zero] at h
  rw [v0Fix, zFix]; linarith

/-- **The vertex form of the Ward identity**, on one line with the weight `s`. -/
theorem integral_vertex (hd : 0 < d) (hb : 0 < b) :
    ∫ s in Ioi 0, s * ((d - 2) ^ 2 / 2 * (b + s)⁻¹ - 4 + 4 * (s / (b + s)) +
      (d - 2) * (s / (b + s)) ^ 2) * oneW d b s = -zFix d b := by
  have t1 : Tame fun s => s * ((d - 2) ^ 2 / 2 * (b + s)⁻¹ - 4 + 4 * (s / (b + s)) +
    (d - 2) * (s / (b + s)) ^ 2) := by tame hb
  have tG : Tame fun s => -(d - 2) * s := by tame hb
  have h := integral_primitive hd hb tG (t1.add ((Tame.const 1).mul (tame_z (d := d) hb)))
    fun s hs => ⟨_, by deriv (hasDerivAt_x (add_pos hb hs)), by
      obtain ⟨w, hw⟩ : ∃ w, w = (b + s)⁻¹ := ⟨_, rfl⟩
      simp only [div_eq_mul_inv s, ← hw]
      ring⟩
  rw [integral_comb hd hb t1 (tame_z hb)] at h
  rw [zFix]; linarith

/-- **The mass derivative of the self-energy** is a combination of the other one-loop functions. -/
theorem s1Fix_eq (hd : 0 < d) (hb : 0 < b) :
    (d ^ 2 - 11 * d + 12) * s1Fix d b = 64 * (d - 1) * eikFix d b -
      (d - 1) * (d + 4) * m1Fix d b - 2 * (d ^ 2 - 3 * d + 4) * zFix d b +
        2 * (d - 4) * (d - 1) * fFix d b := by
  have t1 := tame_s1Num d hb
  have t2 : Tame fun s => 2 + (d - 2) * (s / (b + s)) := by tame hb
  have tG : Tame fun s => -(2 * d * (d ^ 2 - 7 * d + 4)) * s := by tame hb
  have a1 := (Tame.const 0).add ((Tame.const (d ^ 2 - 11 * d + 12)).mul t1)
  have a2 := a1.add ((Tame.const (-(64 * (d - 1)))).mul Tame.id)
  have a3 := a2.add ((Tame.const (2 * (d - 1) * (d + 4))).mul t2)
  have a4 := a3.add ((Tame.const (2 * (d ^ 2 - 3 * d + 4))).mul (tame_z (d := d) hb))
  have a5 := a4.add ((Tame.const (-(2 * (d - 4) * (d - 1)))).mul (tame_f (d := d) hb))
  have h := integral_primitive hd hb tG a5
    fun s hs => ⟨_, by deriv (hasDerivAt_x (add_pos hb hs)), by
      obtain ⟨w, hw⟩ : ∃ w, w = (b + s)⁻¹ := ⟨_, rfl⟩
      simp only [div_eq_mul_inv s, ← hw, s1Num]
      ring⟩
  rw [integral_comb hd hb a4 (tame_f hb), integral_comb hd hb a3 (tame_z hb),
    integral_comb hd hb a2 t2, integral_comb hd hb a1 Tame.id,
    integral_comb hd hb (Tame.const 0) t1] at h
  rw [m1Fix_eq hd hb, s1Fix, eikFix, zFix, fFix]
  simp only [zero_mul, integral_zero, mul_zero, neg_zero] at h
  linarith

/-! ### From the blocks to one variable -/

theorem integral_orth_one (g : ℝ → ℝ) : ∫ x in orth (Fin 1), g (x 0) = ∫ s in Ioi 0, g s := by
  have h : orth (Fin 1) = MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Ioi 0 := by
    ext x; simp [mem_orth]
  rw [h, ← (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _)]
  rfl

theorem integral_orth_pair (g : ℝ × ℝ → ℝ) :
    ∫ x in orth (Fin 2), g (x 0, x 1) = ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), g z := by
  have h : orth (Fin 2) = MeasurableEquiv.finTwoArrow ⁻¹' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    ext x; simp [mem_orth, Fin.forall_fin_two]
  rw [h, ← (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _)]
  rfl

/-- **A function of the sum of two parameters.** -/
theorem integral_orth_two {φ : ℝ → ℝ} (hc : ContinuousOn φ (Ioi 0))
    (hφ : IntegrableOn (fun s => s * φ s) (Ioi 0)) :
    ∫ x in orth (Fin 2), φ (x 0 + x 1) = ∫ s in Ioi 0, s * φ s := by
  set S : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 < z.2}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_snd)
  set f : ℝ × ℝ → ℝ := fun z => φ z.2
  have hT : MeasurePreserving (MeasurableEquiv.shearAddRight ℝ) (volume : Measure (ℝ × ℝ))
    volume := measurePreserving_prod_add volume volume
  have eT (z : ℝ × ℝ) : MeasurableEquiv.shearAddRight ℝ z = (z.1, z.1 + z.2) := rfl
  have hp : (Ioi 0 ×ˢ Ioi 0 : Set (ℝ × ℝ)) = MeasurableEquiv.shearAddRight ℝ ⁻¹' S := by
    ext z; simp [S, eT]
  have hm : AEStronglyMeasurable (S.indicator f) (volume.prod volume) := by
    refine (aestronglyMeasurable_indicator_iff hS).2 (ContinuousOn.aestronglyMeasurable ?_ hS)
    exact hc.comp continuousOn_snd fun z hz => hz.1.trans hz.2
  have h1 (s : ℝ) : (fun g => S.indicator f (g, s)) = (Ioo 0 s).indicator fun _ => φ s := by
    funext g; simp [S, f, indicator]
  have h2 (s c : ℝ) : ∫ g, (Ioo 0 s).indicator (fun _ => c) g =
      (Ioi 0).indicator (fun s => s) s * c := by
    rw [integral_indicator measurableSet_Ioo]
    by_cases hs : 0 < s
    · simp [hs, hs.le]
    · simp [hs]
  have hi : Integrable (S.indicator f) (volume.prod volume) := by
    refine (integrable_prod_iff' hm).2 ⟨.of_forall fun s => ?_, ?_⟩
    · rw [h1, integrable_indicator_iff measurableSet_Ioo]
      exact integrableOn_const (by simp)
    · have h3 (g s : ℝ) : ‖S.indicator f (g, s)‖ = (Ioo 0 s).indicator (fun _ => |φ s|) g := by
        rw [congrFun (h1 s) g, norm_indicator_eq_indicator_norm]; rfl
      simp only [h3, h2]
      refine ((integrable_indicator_iff measurableSet_Ioi).2 hφ).abs.congr
        (.of_forall fun s => ?_)
      by_cases hs : 0 < s
      · simp [hs, abs_mul, abs_of_pos hs]
      · simp [hs]
  rw [integral_orth_pair fun z => φ (z.1 + z.2), hp, ← integral_indicator measurableSet_Ioi,
    show (fun z : ℝ × ℝ => φ (z.1 + z.2)) = fun z => f (MeasurableEquiv.shearAddRight ℝ z) from rfl,
    hT.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _), ← integral_indicator hS,
    Measure.volume_eq_prod, integral_prod_symm _ hi]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [h1, h2]
  by_cases hs : 0 < s
  · simp [hs]
  · simp [hs]

/-! ### Values of the massive blocks

The variables of the numerators are `0 ↦ d / 2`, `1 ↦ b`, `2 ↦ w`, `3 ↦ s` (first line), `4 ↦ s'`
(second line). -/

/-- The numerator of `eikFix`. -/
def eikP : CPoly := [([0, 0, 0, 1], 1)]

/-- The numerator of `eik2Fix`. -/
def eik2P : CPoly := [([0, 0, 0, 2], 1)]

/-- The numerator of `m1Fix / 2`. -/
def mP : CPoly := [([], 2), ([0, 0, 1, 1], -2), ([1, 0, 1, 1], 2)]

/-- The numerator of `zFix`. -/
def zP : CPoly := [([], 2), ([0, 0, 0, 1], 4), ([0, 0, 1, 1], -2), ([0, 0, 1, 2], -8),
    ([0, 0, 2, 3], 4), ([1], -2), ([1, 0, 1, 1], 2), ([1, 0, 1, 2], 4), ([1, 0, 2, 3], -4)]

/-- The numerator of `fFix`. -/
def fP : CPoly := [([0, 0, 1, 2], 4), ([0, 0, 2, 3], 4), ([1, 0, 2, 3], -4)]

/-- The numerator of `fmFix`. -/
def fmP : CPoly := [([0, 0, 2, 4], 1)]

/-- The numerator of `fmmFix`. -/
def fmmP : CPoly := [([0, 0, 2, 5], 1)]

/-- The numerator of the vertex on two lines. -/
def vertexP : CPoly := [([], -4), ([0, 0, 1], 2), ([0, 0, 1, 0, 1], 4), ([0, 0, 1, 1], 4),
    ([0, 0, 2, 0, 2], -2), ([0, 0, 2, 1, 1], -4), ([0, 0, 2, 2], -2), ([1, 0, 1], -4),
    ([1, 0, 2, 0, 2], 2), ([1, 0, 2, 1, 1], 4), ([1, 0, 2, 2], 2), ([2, 0, 1], 2)]

/-- The value of a numerator on the block with one line. -/
theorem val_one (hd : 0 ≤ d) (hb : 0 < b) {P : CPoly} {N : ℝ → ℝ}
    (h : ∀ x : Fin 1 → ℝ, P.eval (fun j => massAt d b j x) = N (x 0)) :
    (massBlock 1 hd hb).val P = ∫ s in Ioi 0, N s * oneW d b s := by
  have e (x : Fin 1 → ℝ) : P.eval (fun j => massAt d b j x) * massW d b x =
      N (x 0) * oneW d b (x 0) := by
    simp [h, massW, vol, oneW]
  rw [← integral_orth_one fun s => N s * oneW d b s]
  exact integral_congr_ae (.of_forall e)

/-- The value of a numerator that is a function of the sum, on the block with two lines. -/
theorem val_two (hd : 0 < d) (hb : 0 < b) {P : CPoly} {N : ℝ → ℝ} (hN : Tame N)
    (h : ∀ x : Fin 2 → ℝ, P.eval (fun j => massAt d b j x) = N (x 0 + x 1)) :
    (massBlock 2 hd.le hb).val P = ∫ s in Ioi 0, s * N s * oneW d b s := by
  have h1 := integral_orth_two (φ := fun s => N s * oneW d b s)
    ((hN.1.mul (continuousOn_oneW d hb)).mono Ioi_subset_Ici_self)
    (by simpa only [mul_assoc] using (Tame.id.mul hN).integrableOn hd hb)
  have e (x : Fin 2 → ℝ) : P.eval (fun j => massAt d b j x) * massW d b x =
      N (x 0 + x 1) * oneW d b (x 0 + x 1) := by
    simp only [h, massW, vol, oneW, Fin.sum_univ_two]
  simp only [mul_assoc]
  rw [← h1]
  exact integral_congr_ae (.of_forall e)

/-- Evaluation of a numerator. -/
local macro "evalP" P:ident : tactic => `(tactic|
  (simp [$P:ident, Mono.eval, massAt, line, vol, div_eq_mul_inv,
    -inv_pow]
   try ring))

theorem val_eikP (hd : 0 ≤ d) (hb : 0 < b) : (massBlock 1 hd hb).val eikP = eikFix d b :=
  val_one hd hb (N := fun s => s) fun x => by evalP eikP

theorem val_eik2P (hd : 0 ≤ d) (hb : 0 < b) : (massBlock 1 hd hb).val eik2P = eik2Fix d b :=
  val_one hd hb (N := fun s => s ^ 2) fun x => by evalP eik2P

theorem val_mP (hd : 0 < d) (hb : 0 < b) : (massBlock 1 hd.le hb).val mP = m1Fix d b / 2 := by
  rw [m1Fix_eq hd hb, mul_div_cancel_left₀ _ two_ne_zero]
  exact val_one hd.le hb (N := fun s => 2 + (d - 2) * (s / (b + s))) fun x => by evalP mP

theorem val_zP (hd : 0 ≤ d) (hb : 0 < b) : (massBlock 1 hd hb).val zP = zFix d b :=
  val_one hd hb (N := fun s => (1 - s / (b + s)) *
    (2 * s * (2 + (d - 2) * (s / (b + s))) - (d - 2))) fun x => by evalP zP

theorem val_fP (hd : 0 ≤ d) (hb : 0 < b) : (massBlock 1 hd hb).val fP = fFix d b :=
  val_one hd hb (N := fun s => s * (4 * (s / (b + s)) - 2 * (d - 2) * (s / (b + s)) ^ 2))
    fun x => by evalP fP

theorem val_fmP (hd : 0 ≤ d) (hb : 0 < b) : (massBlock 1 hd hb).val fmP = fmFix d b :=
  val_one hd hb (N := fun s => s ^ 2 * (s / (b + s)) ^ 2) fun x => by evalP fmP

theorem val_fmmP (hd : 0 ≤ d) (hb : 0 < b) : (massBlock 1 hd hb).val fmmP = fmmFix d b :=
  val_one hd hb (N := fun s => s ^ 3 * (s / (b + s)) ^ 2) fun x => by evalP fmmP

/-- **The one-loop Ward identity on the mass shell** between the vertex block with two electron
lines and the self-energy block with one line, at a fixed photon parameter. -/
theorem ward_mass (hd : 0 < d) (hb : 0 < b) :
    (massBlock 2 hd.le hb).val vertexP = -(massBlock 1 hd.le hb).val zP := by
  rw [val_zP, ← integral_vertex hd hb]
  exact val_two hd hb (N := fun s => (d - 2) ^ 2 / 2 * (b + s)⁻¹ - 4 + 4 * (s / (b + s)) +
    (d - 2) * (s / (b + s)) ^ 2) (by tame hb) fun x => by evalP vertexP

/-! ### Values of the sharp blocks

The variable `3` is now `x = s / (b + s)`. -/

/-- The numerator of the ultraviolet vertex on two lines. -/
def vertexSP : CPoly := [([0, 0, 1], 2), ([1, 0, 1], -4), ([2, 0, 1], 2)]

/-- The numerator of the kinetic part of the ultraviolet self-energy. -/
def kinSP : CPoly := [([], -2), ([0, 0, 0, 1], 2), ([1], 2), ([1, 0, 0, 1], -2)]

/-- The numerator of the ultraviolet vertex with the powers `(2, 2)`. -/
def uvP : CPoly := [([0, 0, 1, 1, 1], 1)]

/-- The kinetic part of the ultraviolet self-energy, for `d > 2`. -/
theorem val_kinSP (hd : ((1 : ℕ) : ℝ) < d / 2) (hb : 0 < b) :
    (sharpBlock 1 one_pos hd hb).val kinSP = 2 * (d - 2) / d * b ^ (1 - d / 2) := by
  have h2 : 1 < d / 2 := by simpa using hd
  obtain ⟨i1, e1⟩ := integral_shift (s := d / 2 + 1) (by linarith) hb
  have e (x : Fin 1 → ℝ) (hx : x ∈ orth (Fin 1)) :
      kinSP.eval (fun j => sharpAt d b j x) * vol b x ^ (-(d / 2)) =
        (d - 2) * b * (b + x 0) ^ (-(d / 2 + 1)) := by
    have h0 : 0 < b + x 0 := add_pos hb (mem_orth.1 hx 0)
    rw [neg_add, rpow_add h0, rpow_neg_one]
    simp [kinSP, Mono.eval, sharpAt, line, vol]
    field_simp
    ring
  have h : (sharpBlock 1 one_pos hd hb).val kinSP =
      ∫ s in Ioi 0, (d - 2) * b * (b + s) ^ (-(d / 2 + 1)) :=
    (setIntegral_congr_fun measurableSet_orth e).trans
      (integral_orth_one fun s => (d - 2) * b * (b + s) ^ (-(d / 2 + 1)))
  rw [h, integral_const_mul, e1, show 1 - (d / 2 + 1) = 1 - d / 2 + -1 by ring, rpow_add hb,
    rpow_neg_one, add_sub_cancel_right]
  have : d ≠ 0 := by linarith
  field_simp

/-- **The one-loop Ward identity for the ultraviolet parts**, for `d > 4`: the vertex block with two
lines and the self-energy block with one line have the same value. -/
theorem ward_sharp (hd : ((2 : ℕ) : ℝ) < d / 2) (hb : 0 < b) :
    (sharpBlock 2 two_pos hd hb).val vertexSP =
      (sharpBlock (d := d) 1 one_pos (by push_cast at hd ⊢; linarith) hb).val kinSP := by
  have h2 : 2 < d / 2 := by simpa using hd
  have h4 : 2 < d := by linarith
  rw [val_kinSP (by push_cast at hd ⊢; linarith) hb]
  obtain ⟨i, e⟩ := integral_sharp h4 hb ((d - 2) ^ 2 / 2) 0
  have hc : ContinuousOn (fun s => (b + s)⁻¹ * ((d - 2) ^ 2 / 2 + 0 * (s / (b + s))) *
      (b + s) ^ (-(d / 2))) (Ioi 0) := by
    have h0 (s : ℝ) (hs : s ∈ Ioi 0) : b + s ≠ 0 := (add_pos hb hs).ne'
    exact ((ContinuousOn.inv₀ (by fun_prop) h0).mul (continuousOn_const.add
      (continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) h0)))).mul
        (ContinuousOn.rpow_const (by fun_prop) fun s hs => .inl (h0 s hs))
  have h1 := integral_orth_two hc (by simpa only [mul_assoc] using i)
  simp only [← mul_assoc] at h1 e
  rw [e] at h1
  have h3 (x : Fin 2 → ℝ) : vertexSP.eval (fun j => sharpAt d b j x) * vol b x ^ (-(d / 2)) =
      (b + (x 0 + x 1))⁻¹ * ((d - 2) ^ 2 / 2 + 0 * ((x 0 + x 1) / (b + (x 0 + x 1)))) *
        (b + (x 0 + x 1)) ^ (-(d / 2)) := by
    simp [vertexSP, Mono.eval, sharpAt, vol, Fin.sum_univ_two]
    left; ring
  refine (integral_congr_ae (.of_forall h3)).trans (h1.trans ?_)
  · have : d - 2 ≠ 0 := by linarith
    have : d ≠ 0 := by linarith
    field_simp
    ring

theorem integral_uv (hd : 2 < d) (hb : 0 < b) :
    IntegrableOn (fun s => s ^ 3 * ((b + s)⁻¹ ^ 3 * (b + s) ^ (-(d / 2)))) (Ioi 0) ∧
      ∫ s in Ioi 0, s ^ 3 * ((b + s)⁻¹ ^ 3 * (b + s) ^ (-(d / 2))) =
        96 / ((d - 2) * d * (d + 2) * (d + 4)) * b ^ (1 - d / 2) := by
  obtain ⟨i0, e0⟩ := integral_shift (s := d / 2) (by linarith) hb
  obtain ⟨i1, e1⟩ := integral_shift (s := d / 2 + 1) (by linarith) hb
  obtain ⟨i2, e2⟩ := integral_shift (s := d / 2 + 2) (by linarith) hb
  obtain ⟨i3, e3⟩ := integral_shift (s := d / 2 + 3) (by linarith) hb
  have p3 {y : ℝ} (hy : 0 < y) : y ^ (-3 : ℝ) = (y ^ 3)⁻¹ := by
    rw [rpow_neg hy.le]; norm_cast
  have h : EqOn (fun s => s ^ 3 * ((b + s)⁻¹ ^ 3 * (b + s) ^ (-(d / 2))))
      (fun s => (b + s) ^ (-(d / 2)) - 3 * b * (b + s) ^ (-(d / 2 + 1)) +
        (3 * b ^ 2 * (b + s) ^ (-(d / 2 + 2)) - b ^ 3 * (b + s) ^ (-(d / 2 + 3)))) (Ioi 0) :=
    fun s hs => by
      have h0 : 0 < b + s := add_pos hb hs
      simp only [neg_add, rpow_add h0, rpow_neg_one, rpow_neg h0.le 2, rpow_two, p3 h0]
      field_simp
      ring
  have j1 : IntegrableOn (fun s => (b + s) ^ (-(d / 2)) - 3 * b * (b + s) ^ (-(d / 2 + 1)))
    (Ioi 0) := i0.sub (i1.const_mul (3 * b))
  have j2 : IntegrableOn (fun s => 3 * b ^ 2 * (b + s) ^ (-(d / 2 + 2)) -
    b ^ 3 * (b + s) ^ (-(d / 2 + 3))) (Ioi 0) :=
    (i2.const_mul (3 * b ^ 2)).sub (i3.const_mul (b ^ 3))
  refine ⟨IntegrableOn.congr_fun (j1.add j2) h.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi h]
  refine (integral_add j1 j2).trans ?_
  rw [integral_sub i0 (i1.const_mul _), integral_sub (i2.const_mul _) (i3.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, e0, e1, e2, e3,
    show 1 - (d / 2 + 1) = 1 - d / 2 + -1 by ring, show 1 - (d / 2 + 2) = 1 - d / 2 + -2 by ring,
    show 1 - (d / 2 + 3) = 1 - d / 2 + -3 by ring, rpow_add hb, rpow_add hb, rpow_add hb,
    rpow_neg_one, rpow_neg hb.le 2, rpow_two, p3 hb, show d / 2 - 1 = (d - 2) / 2 by ring,
    show d / 2 + 1 - 1 = d / 2 by ring, show d / 2 + 2 - 1 = (d + 2) / 2 by ring,
    show d / 2 + 3 - 1 = (d + 4) / 2 by ring]
  have : d - 2 ≠ 0 := by linarith
  have : d + 2 ≠ 0 := by linarith
  have : d + 4 ≠ 0 := by linarith
  have : d ≠ 0 := by linarith
  field_simp
  ring

/-- **The ultraviolet vertex with the powers `(2, 2)`**, the letter of the blocks `A`, `B`. -/
theorem val_uvP (hd : ((2 : ℕ) : ℝ) < d / 2) (hb : 0 < b) :
    (sharpBlock 2 two_pos hd hb).val uvP =
      16 / ((d - 2) * d * (d + 2) * (d + 4)) * b ^ (1 - d / 2) := by
  have h2 : 2 < d / 2 := by simpa using hd
  obtain ⟨i, e⟩ := integral_uv (d := d) (by linarith) hb
  have hc : ContinuousOn (fun s => (b + s)⁻¹ ^ 3 * (b + s) ^ (-(d / 2))) (Ioi 0) := by
    have h0 (s : ℝ) (hs : s ∈ Ioi 0) : b + s ≠ 0 := (add_pos hb hs).ne'
    exact ((ContinuousOn.inv₀ (by fun_prop) h0).pow 3).mul
      (ContinuousOn.rpow_const (by fun_prop) fun s hs => .inl (h0 s hs))
  have h1 := (FixFubini.integral_split2 hc i).2
  rw [e, ← integral_orth_pair fun z => z.1 * z.2 * ((b + (z.1 + z.2))⁻¹ ^ 3 *
    (b + (z.1 + z.2)) ^ (-(d / 2)))] at h1
  have h3 (x : Fin 2 → ℝ) : uvP.eval (fun j => sharpAt d b j x) * vol b x ^ (-(d / 2)) =
      x 0 * x 1 * ((b + (x 0 + x 1))⁻¹ ^ 3 * (b + (x 0 + x 1)) ^ (-(d / 2))) := by
    simp [uvP, Mono.eval, sharpAt, line, vol, Fin.sum_univ_two,
      div_eq_mul_inv, -inv_pow]
    ring
  refine (integral_congr_ae (.of_forall h3)).trans (h1.trans ?_)
  ring

/-- The sharp letters whose value vanishes, for `d > 2`. -/
theorem integral_sharp_zero (hd : 2 < d) (hb : 0 < b) :
    ∫ s in Ioi 0, s * ((b + s)⁻¹ * (4 + -(d + 2) * (s / (b + s)))) * (b + s) ^ (-(d / 2)) = 0 := by
  rw [(integral_sharp hd hb 4 (-(d + 2))).2]
  have : d - 2 ≠ 0 := by linarith
  have : d + 2 ≠ 0 := by linarith
  have : d ≠ 0 := by linarith
  field_simp
  ring

/-! ### Reduction to the basis -/

/-- `d / 2` and `b` as the values of the constant atoms. -/
noncomputable def cst (d b : ℝ) : ℕ → ℝ
  | 0 => d / 2
  | 1 => b
  | _ => 0

/-- The certificate that the letter `data` is `1 / kDen` times the combination of the numerators
`basis` with the coefficients `coef`. -/
def combCert (basis coef : List CPoly) (data kDen : CPoly) (prim : List (ℕ × CPoly))
    (mult : List CPoly) : LetterCert where
  data := data
  kNum := [([], 1)]
  kDen := kDen
  value := CPoly.sum (List.zipWith CPoly.mul coef basis)
  prim := prim
  mult := mult

/-- The kernel check of a reduction. The coefficients contain only `d / 2` and `b`. -/
def combOk (T : Table) (basis coef : List CPoly) (data kDen : CPoly) (prim : List (ℕ × CPoly))
    (mult : List CPoly) : Bool :=
  coef.all (fun c => c.usesOnly T.consts) && (combCert basis coef data kDen prim mult).check T

/-- **Reduction to a basis**, for every block: a letter whose certificate passes is integrable, and
its value is the certified combination of the values of the basis. -/
theorem val_comb {T : Table} (S : Block T) {basis : List CPoly} {vals : List ℝ}
    (hB : List.Forall₂ (fun P v => S.val P = v) basis vals) {c : ℕ → ℝ} {x₀ : Fin T.n → ℝ}
    (hx : x₀ ∈ orth (Fin T.n)) (hc : ∀ i ∈ T.consts, S.pt x₀ i = c i) {coef : List CPoly}
    {data kDen : CPoly} {prim : List (ℕ × CPoly)} {mult : List CPoly}
    (h : combOk T basis coef data kDen prim mult = true) (hD : kDen.eval c ≠ 0) :
    IntegrableOn (fun x => data.eval (S.pt x) * S.w x) (orth (Fin T.n)) ∧
      S.val data = (List.zipWith (fun q v => q.eval c * v) coef vals).sum / kDen.eval c := by
  simp only [combOk, Bool.and_eq_true, List.all_eq_true] at h
  have hK : kDen.usesOnly T.consts = true := by
    have := h.2
    simp only [LetterCert.check, combCert, Bool.and_eq_true] at this
    exact this.1.1.2
  have e0 : kDen.eval (S.pt x₀) = kDen.eval c := CPoly.eval_of_usesOnly hK hc
  obtain ⟨h1, h2⟩ := LetterCert.sound T _ S h.2 x₀ hx (by simpa only [combCert, e0] using hD)
  refine ⟨h1, h2.trans ?_⟩
  have e1 : S.val (CPoly.sum (List.zipWith CPoly.mul coef basis)) =
      (List.zipWith (fun q v => q.eval c * v) coef vals).sum := by
    have hq (q : CPoly) (hq : q ∈ coef) (x : Fin T.n → ℝ) (hx' : x ∈ orth (Fin T.n)) :
        q.eval (S.pt x) = q.eval c :=
      CPoly.eval_of_usesOnly (h.1 q hq) fun i hi => (S.atom_const i hi x hx' x₀ hx).trans (hc i hi)
    have key : ∀ (coef basis : List CPoly) (vals : List ℝ),
        (∀ q ∈ coef, ∀ x ∈ orth (Fin T.n), q.eval (S.pt x) = q.eval c) →
        List.Forall₂ (fun P v => S.val P = v) basis vals →
        IntegrableOn (fun x => ((List.zipWith CPoly.mul coef basis).map fun P =>
          P.eval (S.pt x)).sum * S.w x) (orth (Fin T.n)) ∧
        ∫ x in orth (Fin T.n), ((List.zipWith CPoly.mul coef basis).map fun P =>
          P.eval (S.pt x)).sum * S.w x = (List.zipWith (fun q v => q.eval c * v) coef vals).sum :=
            by
      intro coef
      induction coef with
      | nil => intro _ _ _ _; simp
      | cons q coef ih =>
        intro basis vals hq hB
        cases hB with
        | nil => simp
        | cons hv hB =>
          rename_i P v basis vals
          obtain ⟨i1, i2⟩ := ih basis vals (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) hB
          have i3 := (S.integrable P).const_mul (q.eval c)
          have e : EqOn (fun x => ((List.zipWith CPoly.mul (q :: coef) (P :: basis)).map fun P =>
              P.eval (S.pt x)).sum * S.w x) (fun x => q.eval c * (P.eval (S.pt x) * S.w x) +
              ((List.zipWith CPoly.mul coef basis).map fun P => P.eval (S.pt x)).sum * S.w x)
              (orth (Fin T.n)) := fun x hx' => by
            simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, CPoly.eval_mul,
              hq q List.mem_cons_self x hx']
            ring
          refine ⟨IntegrableOn.congr_fun (i3.add i1) e.symm measurableSet_orth, ?_⟩
          rw [setIntegral_congr_fun measurableSet_orth e]
          refine (integral_add i3 i1).trans ?_
          rw [i2, integral_const_mul, List.zipWith_cons_cons, List.sum_cons, ← hv]
          rfl
    rw [Block.val, ← (key coef basis vals hq hB).2]
    simp only [CPoly.eval_sum]
  simp only [combCert, e0, e1]
  simp [Mono.eval, div_eq_inv_mul]

/-- The seven massive one-loop functions. -/
noncomputable def massVals (d b : ℝ) : List ℝ :=
  [eikFix d b, eik2Fix d b, m1Fix d b / 2, zFix d b, fFix d b, fmFix d b, fmmFix d b]

/-- Their numerators on the block with one line. -/
def massBasis₁ : List CPoly := [eikP, eik2P, mP, zP, fP, fmP, fmmP]

/-- Their numerators on the block with two lines. -/
def massBasis₂ : List CPoly :=
  [[([], 1)], [([0, 0, 0, 0, 1], 1), ([0, 0, 0, 1], 1)],
    [([0, 0, 1], -2), ([0, 0, 1, 0, 1], 4), ([0, 0, 1, 1], 4), ([0, 0, 2, 0, 2], -2),
      ([0, 0, 2, 1, 1], -4), ([0, 0, 2, 2], -2), ([1, 0, 1], 4)],
    CPoly.smul (-1) vertexP,
    [([0, 0, 1, 0, 1], 4), ([0, 0, 1, 1], 4), ([0, 0, 2, 0, 2], 4), ([0, 0, 2, 1, 1], 8),
      ([0, 0, 2, 2], 4), ([1, 0, 2, 0, 2], -4), ([1, 0, 2, 1, 1], -8), ([1, 0, 2, 2], -4)],
    [([0, 0, 2, 0, 3], 1), ([0, 0, 2, 1, 2], 3), ([0, 0, 2, 2, 1], 3), ([0, 0, 2, 3], 1)],
    [([0, 0, 2, 0, 4], 1), ([0, 0, 2, 1, 3], 4), ([0, 0, 2, 2, 2], 6), ([0, 0, 2, 3, 1], 4),
      ([0, 0, 2, 4], 1)]]

theorem massBasis₁_val (hd : 0 < d) (hb : 0 < b) :
    List.Forall₂ (fun P v => (massBlock 1 hd.le hb).val P = v) massBasis₁ (massVals d b) := by
  simp only [massBasis₁, massVals, List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
  exact ⟨val_eikP hd.le hb, val_eik2P hd.le hb, val_mP hd hb, val_zP hd.le hb, val_fP hd.le hb,
    val_fmP hd.le hb, val_fmmP hd.le hb⟩

/-- The mass function with the weight `s` of the block with two lines. -/
theorem integral_m_two (hd : 0 < d) (hb : 0 < b) :
    ∫ s in Ioi 0, s * ((2 * d - 2) * (b + s)⁻¹ + 4 * (s / (b + s)) - 2 * (s / (b + s)) ^ 2) *
      oneW d b s = m1Fix d b / 2 := by
  have t1 : Tame fun s => s * ((2 * d - 2) * (b + s)⁻¹ + 4 * (s / (b + s)) -
    2 * (s / (b + s)) ^ 2) := by tame hb
  have t2 : Tame fun s => 2 + (d - 2) * (s / (b + s)) := by tame hb
  have tG : Tame fun s => -2 * s := by tame hb
  have h := integral_primitive hd hb tG (t1.add ((Tame.const (-1)).mul t2))
    fun s hs => ⟨_, by deriv (hasDerivAt_x (add_pos hb hs)), by
      obtain ⟨w, hw⟩ : ∃ w, w = (b + s)⁻¹ := ⟨_, rfl⟩
      simp only [div_eq_mul_inv s, ← hw]
      ring⟩
  rw [integral_comb hd hb t1 t2] at h
  rw [m1Fix_eq hd hb]; linarith

theorem massBasis₂_val (hd : 0 < d) (hb : 0 < b) :
    List.Forall₂ (fun P v => (massBlock 2 hd.le hb).val P = v) massBasis₂ (massVals d b) := by
  simp only [massBasis₂, massVals, List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (val_two hd hb (N := fun _ => 1) (Tame.const 1) fun x => ?_).trans ?_
    · simp [Mono.eval]
    · simp [eikFix]
  · refine (val_two hd hb (N := fun s => s) Tame.id fun x => ?_).trans ?_
    · simp [Mono.eval, massAt, line]; ring
    · simp only [eik2Fix, sq]
  · rw [← integral_m_two hd hb]
    refine val_two hd hb (N := fun s => (2 * d - 2) * (b + s)⁻¹ + 4 * (s / (b + s)) -
      2 * (s / (b + s)) ^ 2) (by tame hb) fun x => ?_
    simp [Mono.eval, massAt, line, vol, div_eq_mul_inv, -inv_pow]; ring
  · have h := ward_mass hd hb
    rw [val_zP, eq_neg_iff_add_eq_zero, ← eq_neg_iff_add_eq_zero] at h
    rw [← neg_eq_iff_eq_neg.2 h, Block.val, Block.val, ← integral_neg]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [CPoly.eval_smul]
    push_cast
    ring
  · exact val_two hd hb (N := fun s => 4 * (s / (b + s)) - 2 * (d - 2) * (s / (b + s)) ^ 2)
      (by tame hb) fun x => by
        simp [Mono.eval, massAt, line, vol, div_eq_mul_inv, -inv_pow]; ring
  · refine (val_two hd hb (N := fun s => s * (s / (b + s)) ^ 2) (by tame hb) fun x => ?_).trans ?_
    · simp [Mono.eval, massAt, line, vol, div_eq_mul_inv, -inv_pow]; ring
    · simp only [fmFix, sq, mul_assoc]
  · refine (val_two hd hb (N := fun s => s ^ 2 * (s / (b + s)) ^ 2) (by tame hb)
      fun x => ?_).trans ?_
    · simp [Mono.eval, massAt, line, vol, div_eq_mul_inv, -inv_pow]; ring
    · simp only [fmmFix, pow_succ, pow_zero, one_mul, mul_assoc]

theorem one_mem_orth (n : ℕ) : (fun _ => 1 : Fin n → ℝ) ∈ orth (Fin n) :=
  mem_orth.2 fun _ => one_pos

/-- **Every massive one-loop letter with one electron line**: if the certificate passes, the letter
converges, and it is the stated combination of the seven functions `massVals`. -/
theorem mass_reduce₁ (hd : 0 < d) (hb : 0 < b) {coef : List CPoly} {data kDen : CPoly}
    {prim : List (ℕ × CPoly)} {mult : List CPoly}
    (h : combOk (massTab 1) massBasis₁ coef data kDen prim mult = true)
    (hD : kDen.eval (cst d b) ≠ 0) :
    IntegrableOn (fun x : Fin 1 → ℝ => (data.eval fun j => massAt d b j x) * massW d b x)
      (orth (Fin 1)) ∧ (massBlock 1 hd.le hb).val data =
        (List.zipWith (fun q v => q.eval (cst d b) * v) coef (massVals d b)).sum /
          kDen.eval (cst d b) :=
  val_comb (massBlock 1 hd.le hb) (massBasis₁_val hd hb) (one_mem_orth 1)
    (by simp [massTab, Block.pt, massBlock, massAt, cst]) h hD

/-- **Every massive one-loop letter with two electron lines.** -/
theorem mass_reduce₂ (hd : 0 < d) (hb : 0 < b) {coef : List CPoly} {data kDen : CPoly}
    {prim : List (ℕ × CPoly)} {mult : List CPoly}
    (h : combOk (massTab 2) massBasis₂ coef data kDen prim mult = true)
    (hD : kDen.eval (cst d b) ≠ 0) :
    IntegrableOn (fun x : Fin 2 → ℝ => (data.eval fun j => massAt d b j x) * massW d b x)
      (orth (Fin 2)) ∧ (massBlock 2 hd.le hb).val data =
        (List.zipWith (fun q v => q.eval (cst d b) * v) coef (massVals d b)).sum /
          kDen.eval (cst d b) :=
  val_comb (massBlock 2 hd.le hb) (massBasis₂_val hd hb) (one_mem_orth 2)
    (by simp [massTab, Block.pt, massBlock, massAt, cst]) h hD

/-- The value of every ultraviolet one-loop letter, up to a function of `d` and without its factor
`exp (-b)`. -/
noncomputable def shFix (d b : ℝ) : ℝ := b ^ (1 - d / 2)

/-- The numerator of `shFix` on the block with one line: `d / 2 - 1`. -/
def shP₁ : CPoly := [([], -1), ([1], 1)]

/-- The numerator of `shFix` on the block with two lines: `(d / 2) (d / 2 - 1) w`. -/
def shP₂ : CPoly := [([1, 0, 1], -1), ([2, 0, 1], 1)]

theorem val_shP₁ (hd : ((1 : ℕ) : ℝ) < d / 2) (hb : 0 < b) :
    (sharpBlock 1 one_pos hd hb).val shP₁ = shFix d b := by
  have h2 : 1 < d / 2 := by simpa using hd
  have e (x : Fin 1 → ℝ) : shP₁.eval (fun j => sharpAt d b j x) * vol b x ^ (-(d / 2)) =
      (d / 2 - 1) * (b + x 0) ^ (-(d / 2)) := by
    simp [shP₁, Mono.eval, sharpAt, vol]; left; ring
  refine ((integral_congr_ae (.of_forall e)).trans
    (integral_orth_one fun s => (d / 2 - 1) * (b + s) ^ (-(d / 2)))).trans ?_
  rw [integral_const_mul, (integral_shift h2 hb).2, shFix]
  have : d / 2 - 1 ≠ 0 := by linarith
  exact mul_div_cancel₀ _ this

theorem val_shP₂ (hd : ((2 : ℕ) : ℝ) < d / 2) (hb : 0 < b) :
    (sharpBlock 2 two_pos hd hb).val shP₂ = shFix d b := by
  have h2 : 2 < d / 2 := by simpa using hd
  have h := ward_sharp hd hb
  rw [val_kinSP] at h
  have e (x : Fin 2 → ℝ) : shP₂.eval (fun j => sharpAt d b j x) * vol b x ^ (-(d / 2)) =
      d / (2 * (d - 2)) * (vertexSP.eval (fun j => sharpAt d b j x) * vol b x ^ (-(d / 2))) := by
    have : d - 2 ≠ 0 := by linarith
    simp [shP₂, vertexSP, Mono.eval, sharpAt]
    field_simp
    ring
  refine (integral_congr_ae (.of_forall e)).trans ((integral_const_mul _ _).trans ?_)
  refine (congrArg _ h).trans ?_
  have : d - 2 ≠ 0 := by linarith
  have : d ≠ 0 := by linarith
  rw [shFix]
  field_simp

/-- **Every sharp one-loop letter with one electron line**, for `d > 2`. -/
theorem sharp_reduce₁ (hd : ((1 : ℕ) : ℝ) < d / 2) (hb : 0 < b) {c data kDen : CPoly}
    {prim : List (ℕ × CPoly)} {mult : List CPoly}
    (h : combOk (sharpTab 1) [shP₁] [c] data kDen prim mult = true)
    (hD : kDen.eval (cst d b) ≠ 0) :
    IntegrableOn (fun x : Fin 1 → ℝ => (data.eval fun j => sharpAt d b j x) *
      vol b x ^ (-(d / 2))) (orth (Fin 1)) ∧ (sharpBlock 1 one_pos hd hb).val data =
        c.eval (cst d b) * shFix d b / kDen.eval (cst d b) := by
  have := val_comb (sharpBlock 1 one_pos hd hb) (.cons (val_shP₁ hd hb) .nil) (one_mem_orth 1)
    (c := cst d b) (by simp [sharpTab, Block.pt, sharpBlock, sharpAt, cst]) h hD
  exact ⟨this.1, this.2.trans (by simp)⟩

/-- **Every sharp one-loop letter with two electron lines**, for `d > 4`. -/
theorem sharp_reduce₂ (hd : ((2 : ℕ) : ℝ) < d / 2) (hb : 0 < b) {c data kDen : CPoly}
    {prim : List (ℕ × CPoly)} {mult : List CPoly}
    (h : combOk (sharpTab 2) [shP₂] [c] data kDen prim mult = true)
    (hD : kDen.eval (cst d b) ≠ 0) :
    IntegrableOn (fun x : Fin 2 → ℝ => (data.eval fun j => sharpAt d b j x) *
      vol b x ^ (-(d / 2))) (orth (Fin 2)) ∧ (sharpBlock 2 two_pos hd hb).val data =
        c.eval (cst d b) * shFix d b / kDen.eval (cst d b) := by
  have := val_comb (sharpBlock 2 two_pos hd hb) (.cons (val_shP₂ hd hb) .nil) (one_mem_orth 2)
    (c := cst d b) (by simp [sharpTab, Block.pt, sharpBlock, sharpAt, cst]) h hD
  exact ⟨this.1, this.2.trans (by simp)⟩

/-! ### The identities as certificates -/

/-- The vertex form of the Ward identity on the mass shell, on the block with one line. -/
def vertexCert : LetterCert where
  data := [([0, 0, 0, 1], -4), ([0, 0, 1, 1], 2), ([0, 0, 1, 2], 4), ([0, 0, 2, 3], -2),
    ([1, 0, 1, 1], -4), ([1, 0, 2, 3], 2), ([2, 0, 1, 1], 2)]
  kNum := [([], -1)]
  kDen := [([], 1)]
  value := zP
  prim := [(0, [([], 2), ([1], -2)])]
  mult := []

/-- The mass derivative of the self-energy in the basis, with `kDen = d ^ 2 - 11 d + 12`. -/
theorem s1Cert_check : combOk (massTab 1) massBasis₁
    [[([], -64), ([1], 128)], [], [([], 8), ([1], -12), ([2], -8)],
      [([], -8), ([1], 12), ([2], -8)], [([], 8), ([1], -20), ([2], 8)]]
    [([0, 0, 0, 1], -8), ([0, 0, 1, 2], 8), ([1, 0, 2, 3], -4), ([2, 0, 1, 1], 4)]
    [([], 12), ([1], -22), ([2], 4)] [(0, [([1], -16), ([2], 56), ([3], -16)])] [] = true := by
  decide +kernel

/-- The ultraviolet Ward identity, on the block with one line. -/
def sharpCert : LetterCert where
  data := [([0, 0, 0, 1], 2), ([1, 0, 0, 1], -4), ([2, 0, 0, 1], 2)]
  kNum := [([], 1)]
  kDen := [([], 1)]
  value := kinSP
  prim := [(0, [([], 2), ([1], -2)])]
  mult := []

theorem vertexCert_check : vertexCert.check (massTab 1) = true := by decide +kernel

theorem sharpCert_check : sharpCert.check (sharpTab 1) = true := by decide +kernel

end QED.ThreeLoopE.OneBlock
