/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterRayWord
public import QED.ThreeLoopE.SetEMastersI4OuterMappedSectorDiff
public import QED.ThreeLoopE.SetEMastersI4P1OuterFinitePart
import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic

/-!
# Set (e), master I₄: integer combinations of ray words

A combination of ray words of pure weight is stored as a trie: the
children of a node are indexed by the first letter. The coefficient of a
word is an integer times the zeta constant of the complementary weight.
Adding two tries collects equal words without comparing them.
-/

@[expose] public section

open Set Real Filter Topology Polynomial
open QED.Polylog

namespace QED.ThreeLoopE

/-- The constants of each weight: `1`, `0`, `π ^ 2 / 6`, `ζ(3)`, `π ^ 4 / 360`. -/
noncomputable def i4P2RayZeta : ℕ → ℝ
  | 0 => 1
  | 2 => π ^ 2 / 6
  | 3 => zeta3
  | 4 => π ^ 4 / 360
  | _ => 0

/-- Combinations of ray words, indexed by the first letter. -/
inductive I4P2RayTree
  | nil
  | node (c : ℤ) (zero one negOne quad : I4P2RayTree)
  deriving DecidableEq, Repr

/-- Integer combination of the four ray kernels. -/
structure I4P2RayGap where
  /-- Coefficient of `1 / x`. -/
  zero : ℤ
  /-- Coefficient of `1 / (1 - x)`. -/
  one : ℤ
  /-- Coefficient of `1 / (1 + x)`. -/
  negOne : ℤ
  /-- Coefficient of `(1 + 2 x) / (1 + x + x ^ 2)`. -/
  quad : ℤ
  deriving DecidableEq

namespace I4P2RayTree

/-- Collected sum. -/
def add : I4P2RayTree → I4P2RayTree → I4P2RayTree
  | nil, U => U
  | node c z o m q, nil => node c z o m q
  | node c z o m q, node c' z' o' m' q' =>
    node (c + c') (z.add z') (o.add o') (m.add m') (q.add q')

/-- Multiply all coefficients by a nonzero integer. -/
def scale (k : ℤ) : I4P2RayTree → I4P2RayTree
  | nil => nil
  | node c z o m q => node (k * c) (z.scale k) (o.scale k) (m.scale k) (q.scale k)

/-- Multiple by an integer. -/
def smul (k : ℤ) (T : I4P2RayTree) : I4P2RayTree := if k = 0 then nil else T.scale k

/-- Prepend a combination of letters. -/
def spread (v : I4P2RayGap) (T : I4P2RayTree) : I4P2RayTree :=
  node 0 (T.smul v.zero) (T.smul v.one) (T.smul v.negOne) (T.smul v.quad)

/-- All coefficients vanish. -/
def isZero : I4P2RayTree → Bool
  | nil => true
  | node c z o m q => decide (c = 0) && (z.isZero && (o.isZero && (m.isZero && q.isZero)))

/-- The coefficient of the empty word. -/
def root : I4P2RayTree → ℤ
  | nil => 0
  | node c _ _ _ _ => c

/-- Value for a given value of each word. Words longer than the weight are dropped. -/
noncomputable def eval (F : List I4RayLetter → ℝ) : ℕ → I4P2RayTree → ℝ
  | _, nil => 0
  | 0, node c _ _ _ _ => c * i4P2RayZeta 0 * F []
  | n + 1, node c z o m q => c * i4P2RayZeta (n + 1) * F [] +
      z.eval (fun u => F (.harmonic .zero :: u)) n +
      o.eval (fun u => F (.harmonic .one :: u)) n +
      m.eval (fun u => F (.harmonic .negOne :: u)) n +
      q.eval (fun u => F (.quadratic :: u)) n

/-- The value of a combination of weight `n` at a point of the ray. -/
noncomputable def value (n : ℕ) (T : I4P2RayTree) (x : ℝ) : ℝ := T.eval (fun u => i4RayWord u x) n

/-- The derivative of the value. -/
noncomputable def slope (n : ℕ) (T : I4P2RayTree) (x : ℝ) : ℝ :=
  match n, T with
  | _, nil => 0
  | 0, node _ _ _ _ _ => 0
  | n + 1, node _ z o m q =>
    (I4RayLetter.harmonic .zero).kernel x * z.value n x +
      (I4RayLetter.harmonic .one).kernel x * o.value n x +
      (I4RayLetter.harmonic .negOne).kernel x * m.value n x +
      I4RayLetter.quadratic.kernel x * q.value n x

theorem eval_add (F : List I4RayLetter → ℝ) (n : ℕ) (T U : I4P2RayTree) :
    (T.add U).eval F n = T.eval F n + U.eval F n := by
  induction T generalizing F n U with
  | nil => simp [add, eval]
  | node c z o m q hz ho hm hq =>
    cases U with
    | nil => simp [add, eval]
    | node c' z' o' m' q' =>
      cases n <;> simp only [add, eval, hz, ho, hm, hq, Int.cast_add] <;> ring

private theorem eval_scale (F : List I4RayLetter → ℝ) (n : ℕ) (k : ℤ) (T : I4P2RayTree) :
    (T.scale k).eval F n = k * T.eval F n := by
  induction T generalizing F n with
  | nil => simp [scale, eval]
  | node c z o m q hz ho hm hq =>
    cases n <;> simp only [scale, eval, hz, ho, hm, hq, Int.cast_mul] <;> ring

theorem eval_smul (F : List I4RayLetter → ℝ) (n : ℕ) (k : ℤ) (T : I4P2RayTree) :
    (T.smul k).eval F n = k * T.eval F n := by
  unfold smul
  split_ifs with h
  · simp [h, eval]
  · exact eval_scale F n k T

theorem eval_of_isZero (F : List I4RayLetter → ℝ) (n : ℕ) {T : I4P2RayTree}
    (h : T.isZero = true) : T.eval F n = 0 := by
  induction T generalizing F n with
  | nil => cases n <;> rfl
  | node c z o m q hz ho hm hq =>
    simp only [isZero, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h₁, h₂, h₃, h₄⟩ := h
    cases n <;> simp [eval, hz _ _ h₁, ho _ _ h₂, hm _ _ h₃, hq _ _ h₄]

theorem value_add (n : ℕ) (T U : I4P2RayTree) (x : ℝ) :
    (T.add U).value n x = T.value n x + U.value n x := eval_add _ n T U

theorem value_smul (n : ℕ) (k : ℤ) (T : I4P2RayTree) (x : ℝ) :
    (T.smul k).value n x = k * T.value n x := eval_smul _ n k T

theorem value_of_isZero (n : ℕ) {T : I4P2RayTree} (h : T.isZero = true) (x : ℝ) :
    T.value n x = 0 := eval_of_isZero _ n h

theorem slope_add (n : ℕ) (T U : I4P2RayTree) (x : ℝ) :
    (T.add U).slope n x = T.slope n x + U.slope n x := by
  cases T with
  | nil => simp [add, slope]
  | node c z o m q =>
    cases U with
    | nil => simp [add, slope]
    | node c' z' o' m' q' =>
      cases n
      · simp [add, slope]
      · simp only [add, slope, value_add]
        ring

theorem slope_spread (n : ℕ) (v : I4P2RayGap) (T : I4P2RayTree) (x : ℝ) :
    (spread v T).slope (n + 1) x = (v.zero * (I4RayLetter.harmonic .zero).kernel x +
      v.one * (I4RayLetter.harmonic .one).kernel x +
      v.negOne * (I4RayLetter.harmonic .negOne).kernel x +
      v.quad * I4RayLetter.quadratic.kernel x) * T.value n x := by
  simp only [spread, slope, value_smul]
  ring

private theorem eval_hasDerivAt {F : ℝ → List I4RayLetter → ℝ} {F' : List I4RayLetter → ℝ}
    {x : ℝ} (h : ∀ u, HasDerivAt (fun t => F t u) (F' u) x) (n : ℕ) (T : I4P2RayTree) :
    HasDerivAt (fun t => T.eval (F t) n) (T.eval F' n) x := by
  induction T generalizing F F' n with
  | nil => cases n <;> exact hasDerivAt_const x (0 : ℝ)
  | node c z o m q hz ho hm hq =>
    cases n with
    | zero => exact (h []).const_mul _
    | succ n =>
      exact (((((h []).const_mul _).add (hz (fun u => h _) _)).add (ho (fun u => h _) _)).add
        (hm (fun u => h _) _)).add (hq (fun u => h _) _)

private theorem eval_const_mul (F : List I4RayLetter → ℝ) (c : ℝ) (n : ℕ) (T : I4P2RayTree) :
    T.eval (fun u => c * F u) n = c * T.eval F n := by
  induction T generalizing F n with
  | nil => simp [eval]
  | node c z o m q hz ho hm hq =>
    cases n <;> simp only [eval, hz, ho, hm, hq] <;> ring

theorem value_hasDerivAt (n : ℕ) (T : I4P2RayTree) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (T.value n) (T.slope n x) x := by
  cases T with
  | nil => cases n <;> exact hasDerivAt_const x (0 : ℝ)
  | node c z o m q =>
    have h₀ (n : ℕ) : HasDerivAt (fun t => c * i4P2RayZeta n * i4RayWord [] t) 0 x :=
      hasDerivAt_const x (c * i4P2RayZeta n * 1)
    cases n with
    | zero => exact h₀ 0
    | succ n =>
      have h (a : I4RayLetter) (T : I4P2RayTree) :
          HasDerivAt (fun t => T.eval (fun u => i4RayWord (a :: u) t) n)
            (a.kernel x * T.value n x) x :=
        (eval_hasDerivAt (F := fun t u => i4RayWord (a :: u) t)
          (fun u => i4_ray_word_deriv a u hx) n T).congr_deriv (eval_const_mul _ _ _ T)
      exact (((((h₀ (n + 1)).add (h _ z)).add (h _ o)).add (h _ m)).add (h _ q)).congr_deriv (by
        simp only [slope, zero_add])

private theorem eval_expansion (n : ℕ) (v : List I4RayLetter) (hv : v ≠ []) (T : I4P2RayTree) :
    ∃ P : Polynomial ℝ, P.coeff 0 = 0 ∧
      I4OuterLogExpansion (𝓝[>] 0) (fun x => T.eval (fun u => i4RayWord (v ++ u) x) n) P := by
  induction T generalizing n v with
  | nil =>
    exact ⟨0, coeff_zero 0, by
      simpa only [eval, map_zero] using i4_outer_log_expansion_const (𝓝[>] 0) 0⟩
  | node c z o m q hz ho hm hq =>
    have H₀ (n : ℕ) : ∃ P : Polynomial ℝ, P.coeff 0 = 0 ∧ I4OuterLogExpansion (𝓝[>] 0)
        (fun x => c * i4P2RayZeta n * i4RayWord (v ++ []) x) P := by
      refine ⟨_, ?_, i4_outer_log_expansion_mul_const (i4_ray_word_expansion (v ++ []))
        (c * i4P2RayZeta n)⟩
      have hl : 0 ≠ v.length := fun h => hv (List.length_eq_zero_iff.mp h.symm)
      rw [List.append_nil]
      split_ifs <;> simp [mul_coeff_zero, coeff_X_pow, hl]
    cases n with
    | zero => exact H₀ 0
    | succ n =>
      have hs (a : I4RayLetter) {T : I4P2RayTree}
          (h : ∀ (n : ℕ) (v : List I4RayLetter), v ≠ [] → ∃ P : Polynomial ℝ, P.coeff 0 = 0 ∧
            I4OuterLogExpansion (𝓝[>] 0) (fun x => T.eval (fun u => i4RayWord (v ++ u) x) n) P) :
          ∃ P : Polynomial ℝ, P.coeff 0 = 0 ∧ I4OuterLogExpansion (𝓝[>] 0)
            (fun x => T.eval (fun u => i4RayWord (v ++ a :: u) x) n) P := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          h n (v ++ [a]) (by simp)
      obtain ⟨P₀, h₀, H₀⟩ := H₀ (n + 1)
      obtain ⟨P₁, h₁, H₁⟩ := hs (.harmonic .zero) hz
      obtain ⟨P₂, h₂, H₂⟩ := hs (.harmonic .one) ho
      obtain ⟨P₃, h₃, H₃⟩ := hs (.harmonic .negOne) hm
      obtain ⟨P₄, h₄, H₄⟩ := hs .quadratic hq
      exact ⟨P₀ + P₁ + P₂ + P₃ + P₄, by simp [h₀, h₁, h₂, h₃, h₄],
        i4_outer_log_expansion_add (i4_outer_log_expansion_add
          (i4_outer_log_expansion_add (i4_outer_log_expansion_add H₀ H₁) H₂) H₃) H₄⟩

theorem value_expansion (n : ℕ) (T : I4P2RayTree) :
    ∃ P : Polynomial ℝ, P.coeff 0 = T.root * i4P2RayZeta n ∧
      I4OuterLogExpansion (𝓝[>] 0) (T.value n) P := by
  cases T with
  | nil =>
    refine ⟨C 0, by simp [root], ?_⟩
    cases n <;> exact i4_outer_log_expansion_const (𝓝[>] 0) 0
  | node c z o m q =>
    have H₀ (n : ℕ) : I4OuterLogExpansion (𝓝[>] 0)
        (fun x => c * i4P2RayZeta n * i4RayWord [] x) (C (c * i4P2RayZeta n * 1)) :=
      i4_outer_log_expansion_const (𝓝[>] 0) (c * i4P2RayZeta n * 1)
    cases n with
    | zero => exact ⟨_, by simp [root], H₀ 0⟩
    | succ n =>
      obtain ⟨P₁, h₁, H₁⟩ := eval_expansion n [.harmonic .zero] (by simp) z
      obtain ⟨P₂, h₂, H₂⟩ := eval_expansion n [.harmonic .one] (by simp) o
      obtain ⟨P₃, h₃, H₃⟩ := eval_expansion n [.harmonic .negOne] (by simp) m
      obtain ⟨P₄, h₄, H₄⟩ := eval_expansion n [.quadratic] (by simp) q
      refine ⟨C (c * i4P2RayZeta (n + 1) * 1) + P₁ + P₂ + P₃ + P₄,
        by simp [h₁, h₂, h₃, h₄, root], ?_⟩
      exact i4_outer_log_expansion_add (i4_outer_log_expansion_add (i4_outer_log_expansion_add
        (i4_outer_log_expansion_add (H₀ (n + 1)) H₁) H₂) H₃) H₄

end I4P2RayTree

namespace I4P2RayGap

/-- Value of a kernel combination. -/
noncomputable def kernel (v : I4P2RayGap) (x : ℝ) : ℝ :=
  v.zero * (I4RayLetter.harmonic .zero).kernel x + v.one * (I4RayLetter.harmonic .one).kernel x +
    v.negOne * (I4RayLetter.harmonic .negOne).kernel x + v.quad * I4RayLetter.quadratic.kernel x

/-- Difference of two combinations. -/
def sub (v w : I4P2RayGap) : I4P2RayGap :=
  ⟨v.zero - w.zero, v.one - w.one, v.negOne - w.negOne, v.quad - w.quad⟩

theorem kernel_sub (v w : I4P2RayGap) (x : ℝ) : (v.sub w).kernel x = v.kernel x - w.kernel x := by
  simp only [kernel, sub, Int.cast_sub]
  ring

/-- Add one mapped gap term. -/
def addTerm (q : I4MappedGapTerm) (v : I4P2RayGap) : I4P2RayGap :=
  match q.2 with
  | .zero => { v with zero := q.1 + v.zero }
  | .one => { v with one := v.one - q.1 }
  | .negOne => { v with negOne := q.1 + v.negOne }
  | .quadratic => { v with quad := q.1 + v.quad }

/-- Collect a list of mapped gap terms. -/
def ofTerms (u : List I4MappedGapTerm) : I4P2RayGap := u.foldr addTerm ⟨0, 0, 0, 0⟩

theorem kernel_ofTerms (u : List I4MappedGapTerm) (x : ℝ) :
    (ofTerms u).kernel x = i4MappedGapValue x u := by
  induction u with
  | nil => simp [ofTerms, kernel, i4MappedGapValue]
  | cons q u ih =>
    have h : (addTerm q (ofTerms u)).kernel x = q.1 * q.2.kernel x + (ofTerms u).kernel x := by
      obtain ⟨c, a⟩ := q
      cases a
      · simp only [addTerm, kernel, I4RayLetter.kernel, I4MappedGapLetter.kernel,
          HPL.Letter.kernel, Int.cast_add]
        ring
      · have h₁ : (x - 1)⁻¹ = -(1 - x)⁻¹ := by rw [← inv_neg, neg_sub]
        simp only [addTerm, kernel, I4RayLetter.kernel, I4MappedGapLetter.kernel,
          HPL.Letter.kernel, Int.cast_sub, h₁]
        ring
      · simp only [addTerm, kernel, I4RayLetter.kernel, I4MappedGapLetter.kernel,
          HPL.Letter.kernel, Int.cast_add, add_comm x 1]
        ring
      · have h₁ : (2 * x + 1) / (x ^ 2 + x + 1) = (1 + 2 * x) / (1 + x + x ^ 2) := by
          congr 1 <;> ring
        simp only [addTerm, kernel, I4RayLetter.kernel, I4MappedGapLetter.kernel,
          Int.cast_add, h₁]
        ring
    rw [show ofTerms (q :: u) = addTerm q (ofTerms u) from rfl, h, ih]
    simp only [i4MappedGapValue, List.map_cons, List.sum_cons]

end I4P2RayGap

end QED.ThreeLoopE

end
