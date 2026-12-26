/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.InsertTransform
public import QED.FourLoop.SetOne.InsertTail
public import QED.FourLoop.Quadrature.CornerResult
public import QED.FourLoop.Statement.OrderNineBlocks
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordered regulator removal for the dressed vertex with the three on-shell spectra
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.Corner
open QED.Chain QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp QED.ChainProof.SetAKS
namespace QED.ChainPilot.Insert
noncomputable section

open QED.OrderNine
open QED.WickModel (Params)

theorem vertex_size : Bound lambdaRoot 408 := lambda_bound ax_covers
theorem spectral_size : Bound rhoRoot 204 := rho_bound bx_covers

def kernelAt (P : Params) (s : ℝ) := reg (outer P) s (profile s)
def heavy (a b c d : ℝ) := part 1 + (c*part a + d*part b)
def cutAt (P : Params) (a b c d : ℝ) (p : Cut) :=
  kernelAt P 1 p + (c*kernelAt P a p + d*kernelAt P b p)

def ok (P : Params) (s : ℝ) (p : Cut) :=
  Integrable (line (outer P) s (profile s) p) μ

theorem physical : part 1 = result := one.trans representation.2.2

variable {P : Params} {a b c d s : ℝ}

theorem at_mass (he : P.e ≠ 0) (hm : 0 < P.m) (hs : 1 ≤ s) :
    (∀ᶠ p in photon, ok P s p) ∧ Tendsto (kernelAt P s) photon (𝓝 (part s)) :=
  transform (isRegPieceAE_setCKerRe P he hm) hs (damped_profile spectral_size hs)

theorem at_photons (he : P.e ≠ 0) (hm : 0 < P.m) (ha : 1 ≤ a) (hb : 1 ≤ b) (c d : ℝ) :
    (∀ᶠ p in photon, ok P 1 p ∧ ok P a p ∧ ok P b p) ∧
    Tendsto (cutAt P a b c d) photon (𝓝 (heavy a b c d)) := by
  obtain ⟨h₀,h₁⟩ := at_mass he hm le_rfl
  obtain ⟨h₂,h₃⟩ := at_mass he hm ha
  obtain ⟨h₄,h₅⟩ := at_mass he hm hb
  exact ⟨h₀.and (h₂.and h₄),h₁.add ((h₃.const_mul c).add (h₅.const_mul d))⟩

theorem at_heavy (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1+c+d=0) (hm : 1+c*a+d*b=0) :
    |heavy a b c d - result| ≤ tail (min a b) := by
  rw [heavy,physical,add_sub_cancel_left]
  exact signed vertex_size spectral_size ha hb hc hm

def testValue (P X : Params) :=
  cutAt P (X.M₁^2/X.m^2) (X.M₂^2/X.m^2) X.c₁ X.c₂ (X.mγ,X.Λ)

def testOk (P X : Params) :=
  ok P 1 (X.mγ,X.Λ) ∧ ok P (X.M₁^2/X.m^2) (X.mγ,X.Λ) ∧ ok P (X.M₂^2/X.m^2) (X.mγ,X.Λ)

theorem ordered (he : P.e ≠ 0) (hm : 0 < P.m) {η : ℝ} (hη : 0 < η) :
    Cutoffs P fun X => testOk P X ∧ |testValue P X - result| < η := by
  obtain ⟨K,hK⟩ := eventually_atTop.1
    ((eventually_ge_atTop 1).and (decay.eventually (gt_mem_nhds (half_pos hη))))
  have hv := (hK K le_rfl).1
  have hM (M : ℝ) (h : K*P.m < M) : K ≤ M^2/P.m^2 := by
    have hg := (lt_div_iff₀ hm).mpr h
    rw [← div_pow]
    nlinarith
  refine ⟨K*P.m,fun M N c d _ _ hA hB hc hd => ?_⟩
  let a := M^2/P.m^2
  let b := N^2/P.m^2
  have ha : K ≤ a := hM _ hA
  have hb : K ≤ b := hM _ hB
  have hg : 1+c*a+d*b = 0 := by
    unfold a b
    field_simp
    linarith
  have hi := at_heavy (hv.trans ha) (hv.trans hb) hc hg
  have hh := hi.trans_lt (hK _ (le_min ha hb)).2
  obtain ⟨h₀,h₁⟩ := at_photons he hm (hv.trans ha) (hv.trans hb) c d
  have hr := h₀.and (h₁.eventually (Metric.ball_mem_nhds _ (half_pos hη)))
  obtain ⟨δ,hδ,L,hL⟩ := exists_of_eventually_regRange hr
  refine ⟨δ,hδ,L,fun u v hu _ h₁ h₂ => ?_⟩
  obtain ⟨hi,hj⟩ := hL u v hu h₁ h₂
  rw [Real.dist_eq] at hj
  exact ⟨hi,(abs_sub_le (cutAt P a b c d (u,v)) (heavy a b c d) result).trans_lt
    (by linarith only [hj,hh])⟩

end
end QED.ChainPilot.Insert
end
