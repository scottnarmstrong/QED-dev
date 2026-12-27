/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.RowsTheorem
public import QED.FourLoop.SetOneD.EuclideanForm
public import QED.ThreeLoopE.SetECtDensInt
import all QED.ChainProof.SetECtMassValue
import all QED.ChainProof.SetECtTotalMain
import QED.ChainProof.SetECtTotalWard
import QED.ChainProof.SetESplitMain
import QED.ThreeLoopE.SetECtDensOne
import QED.ThreeLoopE.SetECtDensOneInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The mass shifts of the closed loop with photon parameters

The two mass shifts of `Rows.loopSum` are integrals of the densities `massOne` and `massTwo` of the
polarization against the photon weights:

* `shiftZero_photon`: the shift at level `0`;
* `shiftOne_photon`: the shift at level `1`. The product of the wave-function counterterm with the
  shift at level `0`, which the counterterm rows contain, cancels against the same product in the
  mass counterterm.
-/

@[expose] public section

open MeasureTheory Set QED.WickModel QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.Numerical.Level QED.FourLoop.Shares QED.FourLoop.Nested
open QED.ChainPilot.Marked.Coil.Panel (Solitary.portion)
open QED.ChainProof.SetECtProj QED.ThreeLoopE
open scoped Real

namespace QED.FourLoop.QuenchedLoop.Rows

noncomputable section

variable {X : Params} {D : Ct}

theorem weight_eq (X : Params) (t : ℝ) : ctReg (X.mγ / X.m) (X.Λ / X.m) t = photonWeight X t := by
  rw [ctReg, photonWeight, div_pow, div_pow, neg_mul, neg_mul]

/-- The electron counterterms at level `0` in terms of the on-shell values. -/
theorem level_values (hX : Physical X) (hD : lower X D) :
    X.e ^ 2 * D.d₂ electron 0 = onShellδ₂ (photonParams X X.mγ X.Λ) ∧
      X.e ^ 2 * D.dm electron 0 = onShellδm (photonParams X X.mγ X.Λ) :=
  (level_zero (P₀ := X) (M₁ := X.M₁) (M₂ := X.M₂) (c₁ := X.c₁) (c₂ := X.c₂) hX.he hX.h₁ hX.h₂
    hX.hγ hX.hΛ hX.ht hD).2

/-- The level-`1` counterterms of group I(d) without photon counterterm are the total of the split
of the one-particle irreducible classes. -/
theorem quenchedShare_eq_split (hX : Physical X) (hD : lower X D) :
    (quenchedShare X D).1 = ctSplitTotal X X.mγ X.Λ := by
  have hm : ∀ g, X.m ≤ (flavors X).mass g := DressedLoop.Flavour.mass_ge hX.toRegulated
  have h1 := GradedProof.GEx2.sum_eq_zero_of_blocks Graded.leptonRep
    GradedProof.RPi4.leptonRep_idem _
    (DressedLoop.PolarizationValue.block_charge hX.toRegulated)
  have h2 := GradedProof.GEx2.sum_eq_zero_of_blocks Graded.leptonRep
    GradedProof.RPi4.leptonRep_idem _
    (DressedLoop.PolarizationValue.block_mass hX.toRegulated)
  obtain ⟨-, -, x, ⟨hx, ht⟩, -⟩ := ChainProof.SetESplit.exists_split X (flavors X) D
    Graded.leptonRep X.m
    hX.he hX.hm hm hX.hγ hX.hΛ h1 h2 rfl hD (portion_isVPShareOnShell hX hD)
  rw [ctSplitTotal_eq hX.he hX.hγ hX.hΛ hX.ht ⟨X.M₁, X.M₂, X.c₁, X.c₂, hX.h₁, hX.h₂, hX.ha, hX.hb,
    D, hD, hx⟩, ht, (share_reading hX hD).1]
  simp [ThreeLoop.noLoopRemainder, Graded.Counterterms.withLevel, wholeShare]
  rfl

/-! ### Real integrals -/

/-- A density that is real on the positive axis has a real integral. -/
private theorem regOne_real {g : ℝ → ℂ} (hg : ∀ a, 0 < a → (g a).im = 0) :
    regOne (photonParams X X.mγ X.Λ) g =
      ((∫ a in Ioi 0, photonWeight X a * (g a).re : ℝ) : ℂ) := by
  rw [regOne, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  change (ctReg (X.mγ / X.m) (X.Λ / X.m) a : ℂ) * g a = _
  rw [weight_eq]
  apply Complex.ext <;> simp [hg a ha]

theorem self_real {a : ℝ} (ha : 0 < a) : (ctS₁ 4 a).im = 0 := by
  have h := ctS₁_eq (d := 4) four_pos ha
  rw [show ((4 : ℝ) : ℂ) = 4 by norm_num] at h
  rw [h, Complex.ofReal_im]

theorem slope_real {a : ℝ} (ha : 0 < a) : (ctS₁' 4 a).im = 0 := by
  have h := ctS₁'_eq (d := 4) ha
  rw [show ((4 : ℝ) : ℂ) = 4 by norm_num] at h
  rw [h, Complex.ofReal_im]

theorem one_integrable {g : ℝ → ℂ} (hg : CtOneInt (X.mγ / X.m) (X.Λ / X.m) g) :
    IntegrableOn (fun a => photonWeight X a * (g a).re) (Ioi 0) := by
  refine (Complex.reCLM.integrable_comp hg).congr (ae_of_all _ fun a => ?_)
  simp [weight_eq]

theorem factors_integrable (hX : Physical X) : CtOneInt (X.mγ / X.m) (X.Λ / X.m) (ctS₁ 4) ∧
    CtOneInt (X.mγ / X.m) (X.Λ / X.m) (ctS₁' 4) := by
  have h := ctOneInt_factors (div_pos hX.hγ hX.hm) (div_lt_div_of_pos_right hX.hL hX.hm)
  exact ⟨h _ (by simp), h _ (by simp)⟩

/-- The weight of the first mass shift is integrable. -/
theorem massOne_integrable (hX : Physical X) :
    IntegrableOn (fun a => photonWeight X a * QuenchedLoop.massOne a) (Ioi 0) :=
  ((one_integrable (factors_integrable hX).1).const_mul (-1 / 4)).congr
    (ae_of_all _ fun a => by simp only [QuenchedLoop.massOne]; ring)

/-- **The mass shift at level `0`** as an integral over the photon parameter. -/
theorem shiftZero_photon (hX : Physical X) (hD : lower X D) :
    X.e ^ 2 * shiftZero D =
      X.e ^ 2 / (4 * π ^ 2) * ∫ a in Ioi 0, photonWeight X a * QuenchedLoop.massOne a := by
  obtain ⟨h2, hm⟩ := level_values hX hD
  have h := onShell_mass_eq hX.he hX.hm hX.hγ hX.hL hX.ht
  simp only [regOne_real (X := X) fun _ => self_real, ← h2, ← hm] at h
  have h' : X.e ^ 2 * D.dm electron 0 - X.e ^ 2 * D.d₂ electron 0 =
      -(X.e ^ 2 / (16 * π ^ 2)) * ∫ a in Ioi 0, photonWeight X a * (ctS₁ 4 a).re := by
    exact_mod_cast h
  have e : ∫ a in Ioi 0, photonWeight X a * QuenchedLoop.massOne a =
      -1 / 4 * ∫ a in Ioi 0, photonWeight X a * (ctS₁ 4 a).re := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun a => by simp only [QuenchedLoop.massOne]; ring)
  rw [shiftZero, mul_sub, h', e]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- **The mass shift at level `1`** as an integral over the two photon parameters. The term with
the wave-function counterterm of the rows cancels against the one in the mass counterterm. -/
theorem shiftOne_photon (hX : Physical X) (hD : lower X D) :
    IntegrableOn (fun t : ℝ × ℝ => photonWeight X t.1 * photonWeight X t.2 *
        QuenchedLoop.massTwo t.1 t.2) quadrant ∧
      X.e ^ 4 * (shiftOne X D - D.d₂ electron 0 * shiftZero D) =
        (X.e ^ 2 / (4 * π ^ 2)) ^ 2 * ∫ t in quadrant,
          photonWeight X t.1 * photonWeight X t.2 * QuenchedLoop.massTwo t.1 t.2 := by
  obtain ⟨h2, hm⟩ := level_values hX hD
  have h0 := onShell_mass_eq hX.he hX.hm hX.hγ hX.hL hX.ht
  obtain ⟨hI, h1⟩ := ctSplitTotal_mass_eq hX.he hX.hm hX.hγ hX.hL hX.ht
  simp only [regOne_real (X := X) fun _ => self_real, regOne_real (X := X) fun _ => slope_real,
    ← h2, ← hm] at h0 h1
  obtain ⟨i1, i1'⟩ := factors_integrable hX
  set S := ∫ a in Ioi 0, photonWeight X a * (ctS₁ 4 a).re with hS
  set S' := ∫ a in Ioi 0, photonWeight X a * (ctS₁' 4 a).re with hS'
  have j2 : IntegrableOn (fun t : ℝ × ℝ => photonWeight X t.1 * photonWeight X t.2 *
      (ctS₂ 4 t.1 t.2).re) quadrant := by
    refine (Complex.reCLM.integrable_comp hI).congr (ae_of_all _ fun t => ?_)
    simp [weight_eq, ← Complex.ofReal_mul]
  have r2 : (regTwo (photonParams X X.mγ X.Λ) (ctS₂ 4)).re = ∫ t in quadrant,
      photonWeight X t.1 * photonWeight X t.2 * (ctS₂ 4 t.1 t.2).re := by
    refine (integral_re hI).symm.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
    simp [weight_eq, ← Complex.ofReal_mul]
  have hq : (volume.restrict quadrant : Measure (ℝ × ℝ)) =
      (volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)) := by
    rw [Measure.prod_restrict]; rfl
  have j11 : IntegrableOn (fun t : ℝ × ℝ => (photonWeight X t.1 * (ctS₁ 4 t.1).re) *
      (photonWeight X t.2 * (ctS₁' 4 t.2).re)) quadrant := by
    rw [IntegrableOn, hq]
    exact (one_integrable i1).mul_prod (one_integrable i1')
  have r11 : ∫ t in quadrant, (photonWeight X t.1 * (ctS₁ 4 t.1).re) *
      (photonWeight X t.2 * (ctS₁' 4 t.2).re) = S * S' := by
    rw [hq, integral_prod_mul (fun a => photonWeight X a * (ctS₁ 4 a).re)
      (fun a => photonWeight X a * (ctS₁' 4 a).re)]
  have hw : (fun t : ℝ × ℝ => photonWeight X t.1 * photonWeight X t.2 *
      QuenchedLoop.massTwo t.1 t.2) = fun t => 1 / 16 * ((photonWeight X t.1 * (ctS₁ 4 t.1).re) *
        (photonWeight X t.2 * (ctS₁' 4 t.2).re) -
          photonWeight X t.1 * photonWeight X t.2 * (ctS₂ 4 t.1 t.2).re) := by
    funext t
    simp only [QuenchedLoop.massTwo]
    ring
  rw [hw]
  refine ⟨(j11.sub j2).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub j11 j2, r11, ← r2]
  have k0 : X.e ^ 2 * D.dm electron 0 - X.e ^ 2 * D.d₂ electron 0 =
      -(X.e ^ 2 / (16 * π ^ 2)) * S := by exact_mod_cast h0
  have hx : ((X.e : ℂ) ^ 2 / (16 * π ^ 2)) = ((X.e ^ 2 / (16 * π ^ 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [hx] at h1
  have k1 := congrArg Complex.re h1
  have key (y a s s' : ℝ) (T : ℂ) :
      ((y : ℂ) ^ 2 * (-T + s * s') - y * a * s).re = y ^ 2 * (-T.re + s * s') - y * a * s := by
    rw [show ((y : ℂ) ^ 2 * (-T + s * s') - y * a * s) =
      ((y ^ 2 : ℝ) : ℂ) * -T + ((y ^ 2 * (s * s') - y * a * s : ℝ) : ℂ) by push_cast; ring,
      Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.neg_re]
    ring
  rw [key, Complex.ofReal_re] at k1
  rw [shiftOne, quenchedShare_eq_split hX hD, shiftZero]
  have hu : X.e ^ 2 / (4 * π ^ 2) = 4 * (X.e ^ 2 / (16 * π ^ 2)) := by ring
  rw [hu]
  linear_combination k1 - X.e ^ 2 * D.d₂ electron 0 * k0

end

end QED.FourLoop.QuenchedLoop.Rows
end
