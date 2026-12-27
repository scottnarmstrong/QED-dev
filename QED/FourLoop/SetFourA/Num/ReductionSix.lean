/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.ReductionMoment
public import QED.FourLoop.SetFourA.Num.ReductionElectron
public import QED.FourLoop.SetFourA.Num.ReductionOrder
import QED.TotalProof.LblStd
import QED.TotalProof.LblSplitKernel
import Mathlib.Tactic.FieldSimp

/-!
# The sum over the six orders

For the lengths `Q₀, Q₁, Q₂` of a triangle, `sixSum Q` is the sum of three roots and three angle
terms, each multiplied by the integral over the triangle of one of the functions `rootFun`,
`angleFun` (`sixSum_eq`). The rational rest drops out by `integral_restFun`.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.SetFourA.Num.Reduction

/-! ### One order -/

section Std

variable {s₁ s₂ s₃ : ℝ}

private def closedTri : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

private theorem isCompact_closedTri : IsCompact closedTri := by
  refine (isCompact_Icc (a := ((0, 0) : ℝ × ℝ)) (b := (1, 1))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    exact ⟨⟨h1, h2⟩, ⟨by simp only; linarith, by simp only; linarith⟩⟩

/-- The loop integrands are integrable on the triangle. -/
theorem integrableOn_loopStd (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) (i : Fin 12) :
    IntegrableOn (fun p : ℝ × ℝ => loopStd s₁ s₂ s₃ p.1 p.2 i) tri := by
  refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact isCompact_closedTri ?_)
    fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  have hD : ContinuousOn (fun p : ℝ × ℝ => denA s₃ s₁ s₂ p.1 p.2) closedTri :=
    continuous_denA_pair.continuousOn
  have hpos (p : ℝ × ℝ) (hp : p ∈ closedTri) : 0 < denA s₃ s₁ s₂ p.1 p.2 :=
    one_pos.trans_le (denA_ge_one h₃.le h₁.le h₂.le hp.1 hp.2.1 hp.2.2)
  obtain ⟨D, he⟩ : ∃ D : ℝ × ℝ → ℝ, ∀ p : ℝ × ℝ, denA s₃ s₁ s₂ p.1 p.2 = D p :=
    ⟨_, fun _ => rfl⟩
  simp only [he] at hD hpos
  unfold loopStd
  simp only [he]
  fin_cases i <;>
    simp only [Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    fun_prop (disch := intro z hz; first | (have := hpos z hz; positivity) | fail)

theorem integrableOn_loopSum (k : ℝ → ℝ → ℝ → Fin 12 → ℝ) (h₁ : 0 < s₁) (h₂ : 0 < s₂)
    (h₃ : 0 < s₃) : IntegrableOn (fun p : ℝ × ℝ => loopSum k s₁ s₂ s₃ p.1 p.2) tri :=
  integrable_finsetSum _ fun i _ => (integrableOn_loopStd h₁ h₂ h₃ i).const_mul _

/-- The integral of `loopSum` over the triangle. -/
noncomputable def loopMean (k : ℝ → ℝ → ℝ → Fin 12 → ℝ) (s₁ s₂ s₃ : ℝ) : ℝ :=
  ∫ p in tri, loopSum k s₁ s₂ s₃ p.1 p.2

theorem loopMean_eq (k : ℝ → ℝ → ℝ → Fin 12 → ℝ) (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) :
    loopMean k s₁ s₂ s₃ = ∑ i, k s₁ s₂ ((s₁ + s₂ - s₃) / 2) i *
      ∫ p in tri, loopStd s₁ s₂ s₃ p.1 p.2 i := by
  simp only [loopMean, loopSum]
  rw [integral_finsetSum _ fun i _ => (integrableOn_loopStd h₁ h₂ h₃ i).const_mul _]
  simp only [integral_const_mul]

/-- The five other parametrizations of the triangle. -/
theorem integral_perms (f : ℝ × ℝ → ℝ) (hf : IntegrableOn f tri) :
    (IntegrableOn (fun p : ℝ × ℝ => f (p.2, p.1)) tri ∧
      ∫ p in tri, f (p.2, p.1) = ∫ p in tri, f p) ∧
    (IntegrableOn (fun p : ℝ × ℝ => f (1 - p.1 - p.2, p.2)) tri ∧
      ∫ p in tri, f (1 - p.1 - p.2, p.2) = ∫ p in tri, f p) ∧
    (IntegrableOn (fun p : ℝ × ℝ => f (p.2, 1 - p.1 - p.2)) tri ∧
      ∫ p in tri, f (p.2, 1 - p.1 - p.2) = ∫ p in tri, f p) ∧
    (IntegrableOn (fun p : ℝ × ℝ => f (1 - p.1 - p.2, p.1)) tri ∧
      ∫ p in tri, f (1 - p.1 - p.2, p.1) = ∫ p in tri, f p) ∧
    IntegrableOn (fun p : ℝ × ℝ => f (p.1, 1 - p.1 - p.2)) tri ∧
      ∫ p in tri, f (p.1, 1 - p.1 - p.2) = ∫ p in tri, f p := by
  have sw (g : ℝ × ℝ → ℝ) (hg : IntegrableOn g tri) :
      IntegrableOn (fun p : ℝ × ℝ => g (p.2, p.1)) tri ∧
        ∫ p in tri, g (p.2, p.1) = ∫ p in tri, g p :=
    ⟨integrableOn_tri_swap hg, setIntegral_tri_swap g⟩
  have sh (g : ℝ × ℝ → ℝ) (hg : IntegrableOn g tri) :
      IntegrableOn (fun p : ℝ × ℝ => g (p.1, 1 - p.1 - p.2)) tri ∧
        ∫ p in tri, g (p.1, 1 - p.1 - p.2) = ∫ p in tri, g p :=
    ⟨integrableOn_tri_shear hg, setIntegral_tri_shear g⟩
  have h1 := sw f hf
  have h2 := sh f hf
  have h3 := sh _ h1.1
  have h4 := sw _ h2.1
  have h5 := sw _ h3.1
  have e (p : ℝ × ℝ) : 1 - p.2 - p.1 = 1 - p.1 - p.2 := by ring
  simp only [e] at h3 h4 h5
  exact ⟨h1, ⟨h5.1, h5.2.trans (h3.2.trans h1.2)⟩, ⟨h4.1, h4.2.trans h2.2⟩,
    ⟨h3.1, h3.2.trans h1.2⟩, h2⟩

end Std

/-- One order in terms of a root, a second root, an angle term and the rational rest. -/
theorem orderTerm_eq {Q₁ Q₂ Q₃ : ℝ} (h₁ : 0 < Q₁) (h₂ : 0 < Q₂) (h₃ : 0 < Q₃)
    (hl : -1 < outerCos Q₁ Q₂ Q₃) (hu : outerCos Q₁ Q₂ Q₃ < 1) :
    orderTerm Q₁ Q₂ Q₃ =
      angleTerm Q₁ Q₂ (outerCos Q₁ Q₂ Q₃) 1 * loopMean certT (Q₁ ^ 2) (Q₂ ^ 2) (Q₃ ^ 2) +
      (root Q₁ 1 - 1) * loopMean certA (Q₁ ^ 2) (Q₂ ^ 2) (Q₃ ^ 2) +
      (root Q₂ 1 - 1) * loopMean certB (Q₁ ^ 2) (Q₂ ^ 2) (Q₃ ^ 2) +
      loopMean certO (Q₁ ^ 2) (Q₂ ^ 2) (Q₃ ^ 2) := by
  have p₁ : 0 < Q₁ ^ 2 := by positivity
  have p₂ : 0 < Q₂ ^ 2 := by positivity
  have p₃ : 0 < Q₃ ^ 2 := by positivity
  have e1 : thirdSq Q₁ Q₂ (outerCos Q₁ Q₂ Q₃) = Q₃ ^ 2 := by
    rw [thirdSq, outerCos]; field_simp; ring
  have e2 : -(Q₁ * Q₂ * outerCos Q₁ Q₂ Q₃) = (Q₁ ^ 2 + Q₂ ^ 2 - Q₃ ^ 2) / 2 := by
    rw [outerCos]; field_simp; ring
  simp only [orderTerm, loopMean_eq _ p₁ p₂ p₃, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kernelSplit Q₁ Q₂ _ 1 h₁ h₂ hl hu one_pos i, loopStdForm Q₁ Q₂ _ h₁ h₂ hl hu i, e1, e2]
  simp only [partA, partB, partO, certT]
  ring

/-! ### The six orders -/

theorem sum_perm (f : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 3), f (σ 0) (σ 1) (σ 2) =
      f 0 1 2 + f 1 0 2 + f 0 2 1 + f 2 0 1 + f 1 2 0 + f 2 1 0 := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 0 2,
        Equiv.swap 0 2 * Equiv.swap 0 1, Equiv.swap 0 2} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [← add_assoc]
  rfl

variable {a b c : ℝ}

theorem integral_rootFun_eq (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ p in tri, rootFun a b c p.1 p.2 = loopMean certA a b c + loopMean certB b a c +
      (loopMean certA a c b + loopMean certB c a b) := by
  have i1 := integrableOn_loopSum certA ha hb hc
  have i2 := (integral_perms _ (integrableOn_loopSum certB hb ha hc)).1
  have i3 := (integral_perms _ (integrableOn_loopSum certA ha hc hb)).2.1
  have i4 := (integral_perms _ (integrableOn_loopSum certB hc ha hb)).2.2.1
  simp only [rootFun]
  rw [integral_add (integrableOn_add i1 i2.1) (integrableOn_add i3.1 i4.1),
    integral_add i1 i2.1, integral_add i3.1 i4.1,
    i2.2, i3.2, i4.2]
  rfl

theorem integral_angleFun_eq (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ p in tri, angleFun a b c p.1 p.2 = loopMean certT a b c + loopMean certT b a c := by
  have i1 := integrableOn_loopSum certT ha hb hc
  have i2 := (integral_perms _ (integrableOn_loopSum certT hb ha hc)).1
  simp only [angleFun]
  rw [integral_add i1 i2.1, i2.2]
  rfl

theorem integral_restFun_eq (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    loopMean certO a b c + loopMean certO b a c + (loopMean certO a c b + loopMean certO c a b) +
      (loopMean certO b c a + loopMean certO c b a) = 0 := by
  rw [← integral_restFun ha hb hc]
  have i1 := integrableOn_loopSum certO ha hb hc
  have i2 := (integral_perms _ (integrableOn_loopSum certO hb ha hc)).1
  have i3 := (integral_perms _ (integrableOn_loopSum certO ha hc hb)).2.1
  have i4 := (integral_perms _ (integrableOn_loopSum certO hc ha hb)).2.2.1
  have i5 := (integral_perms _ (integrableOn_loopSum certO hb hc ha)).2.2.2.1
  have i6 := (integral_perms _ (integrableOn_loopSum certO hc hb ha)).2.2.2.2
  simp only [restFun]
  rw [integral_add (integrableOn_add (integrableOn_add i1 i2.1) (integrableOn_add i3.1 i4.1))
      (integrableOn_add i5.1 i6.1),
    integral_add (integrableOn_add i1 i2.1) (integrableOn_add i3.1 i4.1),
    integral_add i1 i2.1, integral_add i3.1 i4.1,
    integral_add i5.1 i6.1, i2.2, i3.2, i4.2, i5.2, i6.2]
  rfl

theorem outerCos_swap (Q₁ Q₂ Q₃ : ℝ) : outerCos Q₁ Q₂ Q₃ = outerCos Q₂ Q₁ Q₃ := by
  rw [outerCos, outerCos]; congr 1 <;> ring

/-- **The sum over the six orders.** -/
theorem sixSum_eq {Q : Fin 3 → ℝ} (h : ∀ i, 0 < Q i) (h₀ : Q 0 < Q 1 + Q 2)
    (h₁ : Q 1 < Q 0 + Q 2) (h₂ : Q 2 < Q 0 + Q 1) :
    sixSum Q =
      (root (Q 0) 1 - 1) * (∫ p in tri, rootFun (Q 0 ^ 2) (Q 1 ^ 2) (Q 2 ^ 2) p.1 p.2) +
      (root (Q 1) 1 - 1) * (∫ p in tri, rootFun (Q 1 ^ 2) (Q 0 ^ 2) (Q 2 ^ 2) p.1 p.2) +
      (root (Q 2) 1 - 1) * (∫ p in tri, rootFun (Q 2 ^ 2) (Q 0 ^ 2) (Q 1 ^ 2) p.1 p.2) +
      angleTerm (Q 1) (Q 2) (outerCos (Q 1) (Q 2) (Q 0)) 1 *
        (∫ p in tri, angleFun (Q 1 ^ 2) (Q 2 ^ 2) (Q 0 ^ 2) p.1 p.2) +
      angleTerm (Q 2) (Q 0) (outerCos (Q 2) (Q 0) (Q 1)) 1 *
        (∫ p in tri, angleFun (Q 0 ^ 2) (Q 2 ^ 2) (Q 1 ^ 2) p.1 p.2) +
      angleTerm (Q 0) (Q 1) (outerCos (Q 0) (Q 1) (Q 2)) 1 *
        (∫ p in tri, angleFun (Q 0 ^ 2) (Q 1 ^ 2) (Q 2 ^ 2) p.1 p.2) := by
  have p (i : Fin 3) : 0 < Q i ^ 2 := pow_pos (h i) 2
  have t {i j k : Fin 3} (h1 : Q i < Q j + Q k) (h2 : Q j < Q i + Q k) (h3 : Q k < Q i + Q j) :=
    outerCos_mem (h i) (h j) h1 h2 h3 (h k)
  have o {i j k : Fin 3} (h1 : Q i < Q j + Q k) (h2 : Q j < Q i + Q k) (h3 : Q k < Q i + Q j) :=
    orderTerm_eq (h i) (h j) (h k) (t h1 h2 h3).1 (t h1 h2 h3).2
  have r := integral_restFun_eq (p 0) (p 1) (p 2)
  rw [sixSum, sum_perm fun i j k => orderTerm (Q i) (Q j) (Q k)]
  rw [o h₀ h₁ h₂, o h₁ h₀ (by linarith), o (i := 0) (j := 2) (k := 1) (by linarith) h₂ h₁,
    o (i := 2) (j := 0) (k := 1) h₂ (by linarith) (by linarith),
    o (i := 1) (j := 2) (k := 0) (by linarith) (by linarith) h₀,
    o (i := 2) (j := 1) (k := 0) (by linarith) (by linarith) (by linarith),
    integral_rootFun_eq (p 0) (p 1) (p 2), integral_rootFun_eq (p 1) (p 0) (p 2),
    integral_rootFun_eq (p 2) (p 0) (p 1), integral_angleFun_eq (p 1) (p 2) (p 0),
    integral_angleFun_eq (p 0) (p 2) (p 1), integral_angleFun_eq (p 0) (p 1) (p 2),
    outerCos_swap (Q 1) (Q 0), angle_swap (Q 1) (Q 0), outerCos_swap (Q 0) (Q 2),
    angle_swap (Q 0) (Q 2), outerCos_swap (Q 2) (Q 1), angle_swap (Q 2) (Q 1)]
  linear_combination r

end QED.FourLoop.SetFourA.Num.Reduction

end
