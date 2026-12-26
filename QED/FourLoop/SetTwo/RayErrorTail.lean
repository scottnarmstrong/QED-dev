/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RayErrorGlobal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Changing logarithmic growth to a vanishing square-root budget
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open scoped Real
open QED.Graded QED.GradedProof.RPi4
open QED.GradedProof.VP2
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
noncomputable section

variable {P : Params} {m s x y a b r C : ℝ}
variable {F : Type} [Fintype F] [DecidableEq F] {Φ : Lepton.Flavors F} {rep : F → F}

theorem far {K ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x : ℝ, R ≤ x → K * majW x ≤ ε * Real.sqrt x := by
  have hlog : Real.log =o[atTop] fun x => Real.sqrt x := by
    simpa only [Real.sqrt_eq_rpow] using
      isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)
  have hone : (fun _ : ℝ => (1:ℝ)) =o[atTop] fun x => Real.sqrt x := by
    apply Asymptotics.isLittleO_const_left.mpr
    right
    simpa only [Function.comp_def,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using Real.tendsto_sqrt_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (((hone.add hlog).const_mul_left K).def (half_pos hε))
  refine ⟨max 1 M, le_max_left _ _, fun x hx => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hx
  have ht := hM (1+x) (by linarith)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at ht
  have hs : Real.sqrt (1+x) ≤ 2*Real.sqrt x := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1+x), Real.sq_sqrt (by linarith : 0 ≤ x),
      Real.sqrt_nonneg x, Real.sqrt_nonneg (1+x)]
  exact (le_abs_self _).trans (ht.trans ((mul_le_mul_of_nonneg_left hs (half_pos hε).le).trans_eq
    (by ring)))

/-- The neighborhood may depend on `x`. The same constant works at every momentum. -/
structure Weighted (ε : ℝ) (f : ℝ → ℂ) : Prop where
  value : ∀ x : ℝ, 0 < x → ‖f x‖ ≤ ε*Real.sqrt x
  near : ∀ x : ℝ, 0 < x → ∀ᶠ y in 𝓝 x,
    x*‖f y-f x‖ ≤ 2*ε*Real.sqrt x*|y-x|

private theorem far_near {K ε R : ℝ} {f : ℝ → ℂ} (hε : 0 < ε) (hR : 1 ≤ R)
    (ht : ∀ z : ℝ, R ≤ z → K * majW z ≤ ε * Real.sqrt z)
    (hi : ∀ z w, 1 ≤ w → w ≤ z → z ≤ 2*w →
      ‖f z - f w‖ ≤ K*majW z*((z-w)/w)) (hx : 2*R ≤ x) :
    ∀ᶠ y in 𝓝 x, x*‖f y-f x‖ ≤ 2*ε*Real.sqrt x*|y-x| := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 := one_pos.trans_le hx1
  filter_upwards [lt_mem_nhds (show x/2 < x by linarith),
    gt_mem_nhds (show x < 2*x by linarith)] with y hl hu
  have hy : 0 < y := by linarith
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hs : Real.sqrt y ≤ 2*Real.sqrt x := by
      nlinarith [Real.sq_sqrt hx0.le, Real.sq_sqrt hy.le,
        Real.sqrt_nonneg y,Real.sqrt_nonneg x]
    have hk : K*majW y ≤ 2*ε*Real.sqrt x := (ht y (by linarith)).trans
      ((mul_le_mul_of_nonneg_left hs hε.le).trans_eq (by ring))
    refine (mul_le_mul_of_nonneg_left (hi y x hx1 h hu.le) hx0.le).trans ?_
    rw [show x*(K*majW y*((y-x)/x)) = K*majW y*(y-x) by field_simp]
    exact mul_le_mul_of_nonneg_right hk (by linarith)
  rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  refine (mul_le_mul_of_nonneg_left (hi x y (by linarith) h (by linarith)) hx0.le).trans ?_
  have hm := mul_le_mul_of_nonneg_right (ht x (by linarith))
    (div_nonneg (sub_nonneg.mpr h) hy.le)
  refine (mul_le_mul_of_nonneg_left hm hx0.le).trans ?_
  calc
    _ ≤ (2*y)*(ε*Real.sqrt x*((x-y)/y)) :=
      mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr h) hy.le))
    _ = _ := by field_simp
/-- With the fermion regulator fixed, the weighted value and local increment
bounds become arbitrarily small as the two photon cutoffs are removed. -/
theorem weighted (w : Config P Φ rep m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in photons, Weighted ε (remainder Φ rep P.e p.1 p.2) := by
  obtain ⟨K,_,hK⟩ := uniform w
  obtain ⟨R,hR,ht⟩ := far (K := K) hε
  let S := 2*R+1
  have hS : 0 < S := by unfold S; linarith
  have hs := Real.sqrt_pos.mpr hS
  filter_upwards [hK, small_on w hS (div_pos hε hs)] with p hp hc
  have hmid : ∀ x : ℝ, 0 < x → x ≤ S → x*(ε/Real.sqrt S) ≤ ε*Real.sqrt x := by
    intro x hx hxS
    rw [← mul_div_assoc, div_le_iff₀ hs]
    have hb := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxS) (Real.sqrt_nonneg x)
    rw [← sq,Real.sq_sqrt hx.le] at hb
    exact (mul_comm x ε).le.trans ((mul_le_mul_of_nonneg_left hb hε.le).trans_eq (by ring))
  constructor
  · intro x hx
    rcases le_total R x with h | h
    · exact (hp.1 x hx.le).trans (ht x h)
    have hxS : x ≤ S := by unfold S; linarith
    have hh := hc x ⟨hx.le,hxS⟩ 0 ⟨le_rfl,hS.le⟩
    rw [at_zero w, sub_zero, sub_zero, abs_of_pos hx, mul_comm] at hh
    exact hh.trans (hmid x hx hxS)
  intro x hx
  rcases le_total (2*R) x with h | h
  · exact far_near hε hR ht hp.2 h
  have hxS : x < S := by unfold S; linarith
  filter_upwards [lt_mem_nhds hx,gt_mem_nhds hxS] with y hy hyS
  refine (mul_le_mul_of_nonneg_left (hc y ⟨hy.le,hyS.le⟩ x ⟨hx.le,hxS.le⟩) hx.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hmid x hx hxS.le).trans
    (by nlinarith [Real.sqrt_nonneg x])) (abs_nonneg _)

end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
end
