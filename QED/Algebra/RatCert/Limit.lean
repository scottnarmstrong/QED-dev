/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.FieldSimp

/-!
# A limit from the convergence of the functions alone

`I` are integrals that may diverge at the limit. The rows of `T` give combinations of them that
converge; the rows of `D` give the combinations whose limits are wanted. A change of columns `V`
with regular products `T V` and `D V` shows that the combinations `D I` differ from fixed
combinations of `T I` by terms that tend to `0`. The rate of divergence of `I` and of `V` does not
enter.
-/

@[expose] public section

open Filter Topology Matrix

namespace QED.Algebra.RatCert

variable {α 𝕜 ρ J ι : Type*} [NormedField 𝕜] [Fintype ρ] [DecidableEq ρ] [Fintype J] [DecidableEq J]

/-- If `T V` is invertible and `T` is square, then `D = (D V) (T V)⁻¹ T`. -/
theorem eq_mul_of_change (hc : Fintype.card ρ = Fintype.card J) (T : Matrix ρ J 𝕜)
    (V : Matrix J ρ 𝕜)
    (D : Matrix ι J 𝕜) (h : (T * V).det ≠ 0) : D = D * V * (T * V)⁻¹ * T := by
  have h1 : T * (V * (T * V)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h)]
  have h2 : V * (T * V)⁻¹ * T = 1 := (mul_eq_one_comm_of_card_eq (R := 𝕜) (eq := hc)).1 h1
  rw [Matrix.mul_assoc D, Matrix.mul_assoc D, h2, Matrix.mul_one]

/-- **The limit by a change of columns.** `P₀` and `Q₀` are the limits of `T V` and `D V`; `C` is a
factor for each row, `A` the matrix of the limit. Only the convergence of `T I` is used. -/
theorem tendsto_of_change {l : Filter α} (hc : Fintype.card ρ = Fintype.card J)
    {T : α → Matrix ρ J 𝕜} {V : α → Matrix J ρ 𝕜} {D : α → Matrix ι J 𝕜}
    {P₀ : Matrix ρ ρ 𝕜} {Q₀ : Matrix ι ρ 𝕜}
    (hP : ∀ i j, Tendsto (fun x => (T x * V x) i j) l (𝓝 (P₀ i j)))
    (hQ : ∀ i j, Tendsto (fun x => (D x * V x) i j) l (𝓝 (Q₀ i j)))
    (h0 : P₀.det ≠ 0) {C : ι → 𝕜} {A : Matrix ι ρ 𝕜} (hA : ∀ i j, C i * Q₀ i j = (A * P₀) i j)
    {I : α → J → 𝕜} {g : ρ → 𝕜} (hI : ∀ i, Tendsto (fun x => (T x *ᵥ I x) i) l (𝓝 (g i))) (i : ι) :
    Tendsto (fun x => C i * (D x *ᵥ I x) i - ∑ j, A i j * (T x *ᵥ I x) j) l (𝓝 0) := by
  have hP' : Tendsto (fun x => T x * V x) l (𝓝 P₀) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hP i j
  have hdet : Tendsto (fun x => (T x * V x).det) l (𝓝 P₀.det) :=
    ((continuous_id.matrix_det).tendsto P₀).comp hP'
  have hinv : Tendsto (fun x => (T x * V x)⁻¹) l (𝓝 P₀⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hdet.inv₀ h0).smul (((continuous_id.matrix_adjugate).tendsto P₀).comp hP')
  have hW (j : ρ) : Tendsto (fun x => (D x * V x * (T x * V x)⁻¹) i j) l (𝓝 ((Q₀ * P₀⁻¹) i j)) := by
    have h1 : (fun x => (D x * V x * (T x * V x)⁻¹) i j) =
        fun x => ∑ k, (D x * V x) i k * (T x * V x)⁻¹ k j := funext fun x => Matrix.mul_apply
    rw [h1, Matrix.mul_apply]
    exact tendsto_finsetSum _ fun k _ => (hQ i k).mul
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hinv k) j)
  have hlim : C i * ∑ j, (Q₀ * P₀⁻¹) i j * g j - ∑ j, A i j * g j = 0 := by
    have h1 (j : ρ) : C i * (Q₀ * P₀⁻¹) i j = A i j := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      simp only [← mul_assoc, hA]
      rw [← Matrix.mul_apply, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h0),
        Matrix.mul_one]
    rw [Finset.mul_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, h1]
  rw [← hlim]
  refine Tendsto.sub ?_ (tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hI j))
  refine Tendsto.const_mul _ ((tendsto_finsetSum Finset.univ
    fun j _ => (hW j).mul (hI j)).congr' ?_)
  filter_upwards [hdet.eventually_ne h0] with x hx
  conv_rhs => rw [eq_mul_of_change hc (T x) (V x) (D x) hx, ← Matrix.mulVec_mulVec]
  rfl

/-- The form in which some rows of `T` are relations, so that their values are `0`: `R` gives the
functions, `H` the relations, and the multipliers `L` of the relations do not enter the
result. -/
theorem tendsto_of_change_relations {σ : Type*} [Fintype σ] [DecidableEq σ] {l : Filter α}
    (hc : Fintype.card ρ + Fintype.card σ = Fintype.card J)
    {R : α → Matrix ρ J 𝕜} {H : α → Matrix σ J 𝕜} {V : α → Matrix J (ρ ⊕ σ) 𝕜}
    {D : α → Matrix ι J 𝕜}
    {P₀ : Matrix (ρ ⊕ σ) (ρ ⊕ σ) 𝕜} {Q₀ : Matrix ι (ρ ⊕ σ) 𝕜}
    (hR : ∀ i j, Tendsto (fun x => (R x * V x) i j) l (𝓝 (P₀ (.inl i) j)))
    (hH : ∀ i j, Tendsto (fun x => (H x * V x) i j) l (𝓝 (P₀ (.inr i) j)))
    (hQ : ∀ i j, Tendsto (fun x => (D x * V x) i j) l (𝓝 (Q₀ i j)))
    (h0 : P₀.det ≠ 0) {C : ι → 𝕜} {A : Matrix ι ρ 𝕜} {L : Matrix ι σ 𝕜}
    (hA : ∀ i j, C i * Q₀ i j = ∑ k, A i k * P₀ (.inl k) j + ∑ k, L i k * P₀ (.inr k) j)
    {I : α → J → 𝕜} {g : ρ → 𝕜} (hI : ∀ i, Tendsto (fun x => (R x *ᵥ I x) i) l (𝓝 (g i)))
    (hrel : ∀ᶠ x in l, ∀ i, (H x *ᵥ I x) i = 0) (i : ι) :
    Tendsto (fun x => C i * (D x *ᵥ I x) i - ∑ j, A i j * (R x *ᵥ I x) j) l (𝓝 0) := by
  refine (tendsto_of_change (T := fun x => Matrix.fromRows (R x) (H x)) (V := V) (D := D) (I := I)
    (g := Sum.elim g 0) (P₀ := P₀) (Q₀ := Q₀) (C := C) (A := Matrix.fromCols A L)
    (by rw [Fintype.card_sum, hc]) (fun i j => ?_) hQ h0 (fun i j => ?_) (fun i => ?_) i).congr' ?_
  · rcases i with i | i
    exacts [hR i j, hH i j]
  · rw [hA, Matrix.mul_apply, Fintype.sum_sum_type]
    rfl
  · rcases i with i | i
    · exact hI i
    · exact tendsto_const_nhds.congr' (hrel.mono fun x hx => (hx i).symm)
  · filter_upwards [hrel] with x hx
    rw [Fintype.sum_sum_type]
    have h1 : ∑ j, (Matrix.fromCols A L) i (.inr j) *
        (Matrix.fromRows (R x) (H x) *ᵥ I x) (.inr j) =
        0 := Finset.sum_eq_zero fun j _ => by
      rw [show (Matrix.fromRows (R x) (H x) *ᵥ I x) (.inr j) = (H x *ᵥ I x) j from rfl, hx j,
        mul_zero]
    rw [h1, add_zero]
    rfl

end QED.Algebra.RatCert

end
