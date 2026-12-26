/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.Body
public import QED.FourLoop.Shares.Trace
public import QED.FourLoop.SetTwo.TubeReal

/-!
# The dressed photon line is transverse

An insertion `c(k) (k² η - k k)` between massive photon lines gives `K η - k k` times a function of
`k`, for one and for two insertions. The rest matrix element of the integrand follows.
-/

@[expose] public section
open QED.WickModel QED.OrderNine
namespace QED.FourLoop.Shares
open QED.ChainPilot QED.ChainPilot.Marked QED.ChainPilot.Marked.Coil
open Mixed (Id Duo)
open Complex QED.Dirac QED.ChainProof.RepsIntBB QED.PowerCounting
open Tube (tensor)
noncomputable section

variable {P : Params} {k : CVec} {W : Panel.Link} {c : ℂ}

/-- The regulated photon function at complex virtuality. -/
def light (P : Params) (K : ℂ) : ℂ := (K+P.mγ^2)⁻¹-(K+P.Λ^2)⁻¹

theorem wire_neg (P : Params) (k : CVec) (i j : Id) :
    wire P (-k) i j = (1/I) * (Minkowski.metric i j * light P (dotC k k)) := by
  rw [wire,phC,denC,denC,show dotC (-k) (-k) = dotC k k by simp [dotC],light]
  simp

theorem metric_expand (F : Id → ℂ) (i : Id) :
    ∑ j, (Minkowski.metric i j : ℂ) * F j = Minkowski.metric i i * F i := by
  rw [Finset.sum_eq_single i]
  · intro j _ h
    simp [Minkowski.metric,h.symm]
  · simp

theorem metric_expand' (F : Id → ℂ) (i : Id) :
    ∑ j, (Minkowski.metric j i : ℂ) * F j = Minkowski.metric i i * F i := by
  rw [Finset.sum_eq_single i]
  · intro j _ h
    simp [Minkowski.metric,h]
  · simp

theorem metric_square (i j : Id) :
    (Minkowski.metric i i : ℂ) * Minkowski.metric j j * Minkowski.metric i j =
      Minkowski.metric i j := by
  fin_cases i <;> fin_cases j <;> simp [Minkowski.metric]

theorem lower_tensor (k : CVec) (b : Duo) :
    (∑ a : Duo, (Minkowski.metric b.1 a.1 : ℂ) * Minkowski.metric a.2 b.2 * tensor k a) =
      lowT k b := by
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc]
  simp only [← Finset.mul_sum]
  simp only [metric_expand' (fun j => tensor k (_,j)),metric_expand
    (fun i => (Minkowski.metric b.2 b.2 : ℂ) * tensor k (i,b.2))]
  rw [tensor,lowT]
  linear_combination dotC k k * metric_square b.1 b.2

theorem once_eq (hW : ∀ a, W k a = c * tensor k a) (b : Duo) :
    once P W k b = (1/I)^2*c*light P (dotC k k)^2 * lowT k b := by
  rw [← lower_tensor,Finset.mul_sum,once]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [wire_neg,wire_neg,hW]
  ring

theorem tensor_square (k : CVec) (i j : Id) :
    (∑ a : Duo, tensor k (i,a.1) * Minkowski.metric a.1 a.2 * tensor k (a.2,j)) =
      dotC k k * tensor k (i,j) := by
  fin_cases i <;> fin_cases j <;>
    simp [Fintype.sum_prod_type,Fin.sum_univ_four,tensor,Minkowski.metric,dotC] <;> ring

theorem regroup (F : Id → Id → Id → Id → ℂ) :
    ∑ a : Duo, ∑ c : Duo, F a.1 a.2 c.1 c.2 = ∑ a : Duo, ∑ c : Duo, F a.1 c.1 c.2 a.2 := by
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ =>
    (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans Finset.sum_comm

theorem twice_eq (hW : ∀ a, W k a = c * tensor k a) (b : Duo) :
    twice P W k b =
      (1/I)^3*c^2*light P (dotC k k)^3*dotC k k * lowT k b := by
  have h := regroup fun i j l r => wire P (-k) b.1 i * wire P (-k) j l * wire P (-k) r b.2 *
    (W k (i,j) * W k (l,r))
  refine Eq.trans h ?_
  rw [← lower_tensor,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e := tensor_square k a.1 a.2
  trans (1/I)^3*c^2*light P (dotC k k)^3 * ((Minkowski.metric b.1 a.1 : ℂ) *
    Minkowski.metric a.2 b.2) * (dotC k k * tensor k (a.1,a.2))
  · rw [← e,Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [wire_neg,wire_neg,wire_neg,hW,hW]
    ring
  · ring

/-- **The rest matrix element of a dressed self-energy integrand.** -/
theorem self_rest {M : CVec → Duo → ℂ} {g : ℂ} (hM : ∀ b, M k b = g * lowT k b) (w : ℝ) :
    restOf (Matrix.of fun i j => selfBody P (still w) M i j k) =
      Mixed.norm 1 * ((I*P.e)^2*(1/I)) * (g *
        restOf (closed k (epC P.m 0 (cv (still w)+k)))) := by
  have h : (Matrix.of fun i j => selfBody P (still w) M i j k) =
      (Mixed.norm 1 * ((I*P.e)^2*(1/I)) * g) • closed k (epC P.m 0 (cv (still w)+k)) := by
    ext i j
    simp only [Matrix.of_apply,selfBody,closed,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,hM,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h,rest_smul,mul_assoc]

/-- **The rest matrix element of a dressed vertex integrand at zero transfer.** -/
theorem vertex_rest {M : CVec → Duo → ℂ} {g : ℂ} (hM : ∀ b, M k b = g * lowT k b) (w : ℝ) :
    restOf (Matrix.of fun i j => vertexBody P (still w) M i j 0 k) =
      Mixed.norm 1 * ((I*P.e)^3*(1/I)^2) * (g *
        restOf (closed k (epC P.m 0 (cv (still w)+k) * gamma 0 * epC P.m 0 (cv (still w)+k)))) := by
  have h : (Matrix.of fun i j => vertexBody P (still w) M i j 0 k) =
      (Mixed.norm 1 * ((I*P.e)^3*(1/I)^2) * g) •
        closed k (epC P.m 0 (cv (still w)+k) * gamma 0 * epC P.m 0 (cv (still w)+k)) := by
    ext i j
    simp only [Matrix.of_apply,vertexBody,closed,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,hM,
      Finset.mul_sum,← Matrix.mul_assoc]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h,rest_smul,mul_assoc]

end
end QED.FourLoop.Shares
end
