/-
Released under Apache 2.0.
-/
module

public import QED.ChainProof.SetALinkIntVRot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating a product of fifth powers along any injective family of linear forms
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section

section
variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Interchange X with the image of A and fix a complement. -/
def swap (A : X →ₗ[ℝ] Y) (B : Y →ₗ[ℝ] X) : (X × Y) →ₗ[ℝ] X × Y :=
  let x := LinearMap.fst ℝ X Y
  let y := LinearMap.snd ℝ X Y
  (B.comp y).prod (A.comp x + (y - A.comp (B.comp y)))

theorem involution (A : X →ₗ[ℝ] Y) (B : Y →ₗ[ℝ] X) (h : B.comp A = LinearMap.id) :
    (swap A B).comp (swap A B) = LinearMap.id := by
  have hi (x : X) : B (A x) = x := DFunLike.congr_fun h x
  apply LinearMap.ext
  rintro ⟨x,y⟩
  change (B (A x + (y - A (B y))), A (B y) +
    ((A x + (y - A (B y))) - A (B (A x + (y - A (B y)))))) = (x,y)
  simp only [map_add B,map_sub B,hi,sub_self,add_zero]
  congr 1
  abel

theorem abs_det (A : X →ₗ[ℝ] Y) (B : Y →ₗ[ℝ] X) (h : B.comp A = LinearMap.id) :
    |LinearMap.det (swap A B)| = 1 := by
  have hh := congrArg LinearMap.det (involution A B h)
  rw [LinearMap.det_comp,LinearMap.det_id] at hh
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,sq,hh,one_pow])

end

variable {E : Type} [NormedAddCommGroup E] {ι : Type} [Fintype ι]

def fifthProduct (x : ι → E) := ∏ i, (nu (x i)^5)⁻¹

theorem fifthProduct_pos (x : ι → E) : 0 < fifthProduct x :=
  Finset.prod_pos fun _ _ => inv_pos.mpr (pow_pos (nu_pos _) _)

theorem fifthProduct_continuous : Continuous (fifthProduct (E:=E) (ι:=ι)) := by
  have h (i : ι) : Continuous (fun x : ι → E => (nu (x i)^5)⁻¹) :=
    ((continuous_const.add (continuous_apply i).norm).pow _).inv₀ fun x =>
      (pow_pos (nu_pos (x i)) 5).ne'
  exact continuous_finsetProd _ fun i _ => h i

theorem fifthProduct_shift (x y : ι → E) : fifthProduct x ≤ (fifthProduct y)⁻¹ * fifthProduct (x+y) := by
  rw [← div_eq_inv_mul,le_div_iff₀ (fifthProduct_pos y)]
  unfold fifthProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · exact fun _ _ => (mul_pos (inv_pos.mpr (pow_pos (nu_pos _) _))
      (inv_pos.mpr (pow_pos (nu_pos _) _))).le
  intro i _
  rw [← mul_inv,← mul_pow,Pi.add_apply]
  apply inv_anti₀ (pow_pos (nu_pos _) 5)
  apply pow_le_pow_left₀ (nu_pos _).le
  unfold nu
  nlinarith [norm_add_le (x i) (y i),mul_nonneg (norm_nonneg (x i)) (norm_nonneg (y i))]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Choose one integrable translate by Fubini. The shift estimate then
controls the particular slice through the origin. -/
theorem restrict_integrable {n : ℕ} (A : (Fin n → E) →ₗ[ℝ] (ι → E))
    (ha : Function.Injective A) (hi : Integrable fun x : E => (nu x^5)⁻¹) :
    Integrable fun x => fifthProduct (A x) := by
  classical
  obtain ⟨B,hB⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  let μ := (volume : Measure (Fin n → E))
  let ν := (volume : Measure (ι → E))
  have : (μ.prod ν).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure μ ν
  obtain ⟨hp,he⟩ := QED.TwoLoop.NestedVP.measurePreserving_linear_add
    (μ.prod ν) _
    (abs_det A B hB) 0
  have hi₀ : Integrable (fifthProduct (ι:=Fin n) (E:=E)) :=
    Integrable.fintype_prod (f:=fun _ => fun t => (nu t ^ 5)⁻¹) fun _ => hi
  have hi₁ : Integrable (fifthProduct (ι:=ι) (E:=E)) :=
    Integrable.fintype_prod (f:=fun _ => fun t => (nu t ^ 5)⁻¹) fun _ => hi
  have hj := (hp.integrable_comp_emb he).mpr (hi₀.mul_prod hi₁)
  simp only [add_zero] at hj
  obtain ⟨y,hy⟩ := hj.prod_left_ae.exists
  let t := y - A (B y)
  change Integrable (fun x => fifthProduct (B y) * fifthProduct (A x + t)) at hy
  have hs : Integrable (fun x => fifthProduct (A x+t)) :=
    (hy.const_mul (fifthProduct (B y))⁻¹).congr (.of_forall fun x =>
      inv_mul_cancel_left₀ (fifthProduct_pos _).ne' _)
  apply (hs.const_mul (fifthProduct t)⁻¹).mono'
    (fifthProduct_continuous.comp A.continuous_of_finiteDimensional).aestronglyMeasurable
  exact .of_forall fun x => (Real.norm_of_nonneg (fifthProduct_pos _).le).le.trans (fifthProduct_shift _ t)

end
end QED.PowerCounting
end
