/-
Released under Apache 2.0.
-/
module

public import QED.ChainProof.HCBB2Links
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# A cubic reparametrization for three spectral factors

Extracting one of the three spectral denominators loses 1/(x(1-x)).
Use x=t²(3-2t) on each copy. Choose the larger of the first two t(1-t)
when doing the extraction. Their two Jacobians absorb the entire loss.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

namespace QED.ChainPilot.Spectral
noncomputable section

abbrev Vec := Fin 4 → ℝ
abbrev Spatial := Fin 3 → ℝ
abbrev Scalar := ℝ → ℝ → ℂ
abbrev AtZero (c : ℝ → ℂ) := Tendsto c (𝓝[>] (0:ℝ)) (𝓝 (c 0))

def X (t : ℝ) := t^2*(3-2*t)
def B (t : ℝ) := t*(1-t)
def J (t : ℝ) := 6*B t

theorem x_deriv (t : ℝ) : HasDerivAt X (J t) t := by
  unfold X J B
  have hh := ((hasDerivAt_pow 2 t).mul ((hasDerivAt_const t (3:ℝ)).sub
      ((hasDerivAt_id' t).const_mul 2)))
  exact hh.congr_deriv (by norm_num; ring)

theorem x_open {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : X t ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := ht
  constructor
  · exact mul_pos (by positivity) (by linarith)
  rw [← sub_pos, show 1-X t = (1-t)^2*(1+2*t) by unfold X; ring]
  exact mul_pos (by have := sub_pos.mpr hb; positivity) (by positivity)

theorem x_closed {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : X t ∈ Icc (0:ℝ) 1 := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]; norm_num [X]
  rcases ht.2.eq_or_lt with g|g
  · rw [g]; norm_num [X]
  exact Ioo_subset_Icc_self (x_open ⟨h,g⟩)

theorem b_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < B t :=
  mul_pos ht.1 (sub_pos.mpr ht.2)

theorem b_le {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : B t ≤ 1 :=
  (mul_le_of_le_one_left (sub_nonneg.mpr ht.2.le) ht.2.le).trans
    (sub_le_self _ ht.1.le)

theorem b_square {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : B t ^ 2 ≤ B (X t) := by
  have hx := b_pos ht
  calc
    _ ≤ B t^2 * (3+4*B t) :=
      le_mul_of_one_le_right (sq_nonneg _) (by linarith)
    _ = _ := by unfold B X; ring

def ν := volume.restrict (Ioc (0:ℝ) 1)
instance : IsFiniteMeasure ν := by unfold ν; infer_instance

def cube (r : ℕ) : Measure (Fin r → ℝ) := Measure.pi fun _ => ν
instance (r : ℕ) : IsFiniteMeasure (cube r) := by unfold cube; infer_instance

def Inside {r : ℕ} (t : Fin r → ℝ) := ∀ i, t i ∈ Ioo (0:ℝ) 1

theorem inside (r : ℕ) : ∀ᵐ t ∂cube r, Inside t := by
  have he : ∀ᵐ t ∂ν, t ∈ Ioo (0:ℝ) 1 := by
    rw [ν, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  exact ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin r => ν) i).ae he

structure Slot (m : ℝ) where
  mass : ℝ
  lower : m ≤ mass
  w : ℝ → ℂ
  cont : Continuous w

variable {m : ℝ} {r : ℕ}

def Slot.coef (a : Slot m) (t : ℝ) := (J t : ℂ) * a.w (X t)
def coeff (a : Fin r → Slot m) (t : Fin r → ℝ) := ∏ i, (a i).coef (t i)
def ms (a : Fin r → Slot m) := fun i => (a i).mass
def xs (t : Fin r → ℝ) := fun i => X (t i)

theorem coef_cont (a : Slot m) : Continuous a.coef := by
  unfold Slot.coef J B
  exact Continuous.mul (by fun_prop) (a.cont.comp (by unfold X; fun_prop))

theorem coeff_cont (a : Fin r → Slot m) : Continuous (coeff a) :=
  continuous_finsetProd _ fun i _ => (coef_cont (a i)).comp (continuous_apply _)

theorem price (a : Fin r → Slot m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Fin r → ℝ, Inside t →
      ‖coeff a t‖ ≤ C * ∏ i, B (t i) := by
  choose D hD using fun i => isCompact_Icc.exists_bound_of_continuousOn
    ((a i).cont.continuousOn (s:=Icc (0:ℝ) 1))
  have hd : ∀ i, 0 ≤ D i := fun i =>
    (norm_nonneg _).trans (hD i 0 (left_mem_Icc.mpr zero_le_one))
  refine ⟨∏ i, (6*D i),Finset.prod_nonneg (fun i _ => mul_nonneg (by norm_num) (hd i)),?_⟩
  intro t ht
  rw [coeff,norm_prod,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  have hi := b_pos (ht i)
  rw [Slot.coef, norm_mul,Complex.norm_real,Real.norm_eq_abs, J, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hD i _ (Ioo_subset_Icc_self (x_open (ht i))))
    (by positivity : 0 ≤ 6 * B (t i))).trans_eq (by ring)

theorem prod_B_le {t : Fin r → ℝ} (ht : Inside t) : (∏ i, B (t i)) ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => (b_pos (ht i)).le) (fun i _ => b_le (ht i))

theorem choose_extract {t : Fin 3 → ℝ} (ht : Inside t) :
    ∃ i, (∏ j, B (t j)) ≤ B (X (t i)) := by
  have h0 := b_pos (ht 0)
  have h1 := b_pos (ht 1)
  have h : (∏ j, B (t j)) ≤ B (t 0)*B (t 1) := by
    rw [Fin.prod_univ_three]
    exact mul_le_of_le_one_right (by positivity) (b_le (ht 2))
  rcases le_total (B (t 0)) (B (t 1)) with h'|h'
  · exact ⟨1,h.trans ((mul_le_mul_of_nonneg_right h' h1.le).trans
      ((sq _).symm.le.trans (b_square (ht 1))))⟩
  exact ⟨0,h.trans ((mul_le_mul_of_nonneg_left h' h0.le).trans
    ((sq _).symm.le.trans (b_square (ht 0))))⟩

end
end QED.ChainPilot.Spectral
end
