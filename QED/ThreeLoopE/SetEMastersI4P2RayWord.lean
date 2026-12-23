/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayWordConst
import QED.ThreeLoopE.SetEMastersI4OuterLogRemainder

/-!
# Set (e), master I₄: the sector words as combinations of ray words

The derivative of a sector word along the ray is a combination of the four
ray kernels with shorter sector words as coefficients. Prepending the
letters and adding the constant at the lower ray gives a computable
combination of ray words for each sector word of length at most four.
The product of two combinations is computed by shuffles.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

/-- The gap differential of a sector in the ray letters. -/
def i4P2RaySectorGap (j : I4ReciprocalSector) (a b : I4OuterRoot) : I4P2RayGap :=
  I4P2RayGap.ofTerms (i4MappedNormalizedGap j a b)

/-- The combination whose slope is the gap sum of a word. -/
def i4P2RayGapTree {α : Type*} (g : α → α → I4P2RayGap) (s p : α) (F : List α → I4P2RayTree) :
    List α → I4P2RayTree
  | [] => .nil
  | a :: w => (I4P2RayTree.spread ((g p a).sub (g (w.headD s) a)) (F w)).add
      (i4P2RayGapTree g s a (fun u => F (a :: u)) w)

/-- The ray combination of a sector word of length `n`. -/
def i4P2RayWordAux (j : I4ReciprocalSector) : ℕ → List I4OuterRoot → I4P2RayTree
  | 0, _ => .node 1 .nil .nil .nil .nil
  | n + 1, w => (I4P2RayTree.node (i4P2RayConst j w) .nil .nil .nil .nil).add
      (i4P2RayGapTree (i4P2RaySectorGap j) j.start j.finish (i4P2RayWordAux j n) w)

/-- The computable ray combination of a sector word. -/
def i4P2RayWord (j : I4ReciprocalSector) (w : List I4OuterRoot) : I4P2RayTree :=
  i4P2RayWordAux j w.length w

private theorem i4_p2_ray_root_add (T U : I4P2RayTree) : (T.add U).root = T.root + U.root := by
  cases T <;> cases U <;> simp [I4P2RayTree.add, I4P2RayTree.root]

private theorem i4_p2_ray_gap_tree_root {α : Type*} (g : α → α → I4P2RayGap) (s p : α)
    (F : List α → I4P2RayTree) (w : List α) : (i4P2RayGapTree g s p F w).root = 0 := by
  induction w generalizing p F with
  | nil => rfl
  | cons a w ih =>
    rw [i4P2RayGapTree, i4_p2_ray_root_add, ih, add_zero]
    rfl

private theorem i4_p2_ray_gap_tree_slope {α : Type*} (g : α → α → I4P2RayGap) (s p : α)
    (F : List α → I4P2RayTree) (G : List α → ℝ → ℝ) (n : ℕ) (x : ℝ) (w : List α)
    (h : ∀ u, u.length + 1 = w.length → (F u).value n x = G u x) :
    (i4P2RayGapTree g s p F w).slope (n + 1) x =
      i4OuterWordGapSum (fun a b => (g a b).kernel x) s p G w x := by
  induction w generalizing p F G with
  | nil => rfl
  | cons a w ih =>
    simp only [i4P2RayGapTree, i4OuterWordGapSum, I4P2RayTree.slope_add,
      I4P2RayTree.slope_spread]
    rw [ih a (fun u => F (a :: u)) (fun u => G (a :: u))
      fun u hu => h (a :: u) (by simp only [List.length_cons, hu]), h w rfl,
      ← I4P2RayGap.kernel_sub]
    rfl

private theorem i4_p2_ray_word_aux (j : I4ReciprocalSector) (n : ℕ) (hn : n ≤ 4)
    (w : List I4OuterRoot) (hw : w.length = n) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4OuterSectorGPL j w (i4OuterHalfMap x) = (i4P2RayWordAux j n w).value n x := by
  induction n generalizing w x with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hw
    simp [i4OuterSectorGPL, i4OuterMovingEndpoint, i4OuterMovingWord, i4OuterWordTransport,
      i4OuterWord,
      i4P2RayWordAux, I4P2RayTree.value, I4P2RayTree.eval, i4P2RayZeta, i4RayWord]
  | succ n ih =>
    have hw' : w.length ≤ 4 := hw.trans_le hn
    obtain ⟨P, hP, H⟩ := (i4P2RayWordAux j (n + 1) w).value_expansion (n + 1)
    refine i4_outer_eq_of_deriv_of_log_remainders zero_lt_one
      (fun t ht => i4_hasDerivAt_outer_sector_gpl_mapped j w ht)
      (fun t ht => ((i4P2RayWordAux j (n + 1) w).value_hasDerivAt (n + 1) ht).congr_deriv ?_)
      (by simpa only [pow_zero, mul_one] using i4_ray_limit_poly_half_map j w 0)
      (by simpa only [pow_zero, mul_one] using H 0) ?_ hx
    · have h₀ (c : ℤ) : (I4P2RayTree.node c .nil .nil .nil .nil).slope (n + 1) t = 0 := by
        have hv : I4P2RayTree.nil.value n t = 0 := I4P2RayTree.value_of_isZero n rfl t
        simp only [I4P2RayTree.slope, hv, mul_zero, add_zero]
      simp only [i4P2RayWordAux, I4P2RayTree.slope_add, h₀, zero_add]
      rw [i4_p2_ray_gap_tree_slope _ _ _ _
        (fun u t => i4OuterSectorGPL j u (i4OuterHalfMap t)) n t w
        fun u hu => (ih (by omega) u (by omega) ht).symm]
      simp only [i4P2RaySectorGap, I4P2RayGap.kernel_ofTerms]
    · rw [hP, ← i4_p2_ray_const_value j hw', hw]
      simp only [i4P2RayWordAux, i4_p2_ray_root_add, i4_p2_ray_gap_tree_root, add_zero]
      rfl

/-- **The sector words in ray words.** For every sector word of length at most four, its value
along the ray is the value of the computable combination `i4P2RayWord j w`. -/
theorem i4_p2_ray_word_value (j : I4ReciprocalSector) {w : List I4OuterRoot}
    (hw : w.length ≤ 4) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4OuterSectorGPL j w (i4OuterHalfMap x) = (i4P2RayWord j w).value w.length x :=
  i4_p2_ray_word_aux j w.length hw w rfl hx

namespace I4P2RayTree

/-- Product with a node `L` of weight `n + 1`, given the products with its children. -/
def mulNode (L : I4P2RayTree) (c : ℤ) (fz fo fm fq : ℕ → I4P2RayTree → I4P2RayTree) (n : ℕ) :
    ℕ → I4P2RayTree → I4P2RayTree
  | _, nil => nil
  | 0, node d _ _ _ _ => L.smul d
  | k + 1, node d z o m q =>
    node (c * d * i4P2RayZetaMul (n + 1) (k + 1))
      ((fz (k + 1) (node d z o m q)).add (mulNode L c fz fo fm fq n k z))
      ((fo (k + 1) (node d z o m q)).add (mulNode L c fz fo fm fq n k o))
      ((fm (k + 1) (node d z o m q)).add (mulNode L c fz fo fm fq n k m))
      ((fq (k + 1) (node d z o m q)).add (mulNode L c fz fo fm fq n k q))

/-- Shuffle product of a combination of weight `n` and one of weight `k`. -/
def mul : ℕ → I4P2RayTree → ℕ → I4P2RayTree → I4P2RayTree
  | _, nil => fun _ _ => nil
  | 0, node c _ _ _ _ => fun _ U => U.smul c
  | n + 1, node c z o m q =>
    mulNode (node c z o m q) c (mul n z) (mul n o) (mul n m) (mul n q) n

private theorem value_nil (n : ℕ) (x : ℝ) : nil.value n x = 0 := value_of_isZero n rfl x

private theorem value_zero (c : ℤ) (z o m q : I4P2RayTree) (x : ℝ) :
    (node c z o m q).value 0 x = c := by
  simp [value, eval, i4P2RayZeta, i4RayWord, i4OuterWord]

theorem value_mul (T U : I4P2RayTree) {n k : ℕ} (h : n + k ≤ 4) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (mul n T k U).value (n + k) x = T.value n x * U.value k x := by
  induction T generalizing U n k x with
  | nil => cases n <;> simp only [mul, value_nil, zero_mul]
  | node c z o m q hz ho hm hq =>
    cases n with
    | zero => simp only [mul, value_smul, value_zero, zero_add]
    | succ n =>
      induction U generalizing k x with
      | nil => cases k <;> simp only [mul, mulNode, value_nil, mul_zero]
      | node d z' o' m' q' hz' ho' hm' hq' =>
        cases k with
        | zero => simp only [mul, mulNode, value_smul, value_zero, add_zero, mul_comm]
        | succ k =>
          let T := node c z o m q
          let U := node d z' o' m' q'
          obtain ⟨P, hP, HP⟩ := (mul (n + 1) T (k + 1) U).value_expansion (n + 1 + (k + 1))
          obtain ⟨Q, hQ, HQ⟩ := T.value_expansion (n + 1)
          obtain ⟨R, hR, HR⟩ := U.value_expansion (k + 1)
          have HM := i4_outer_log_expansion_mul HQ HR
          refine i4_outer_eq_of_deriv_of_log_remainders zero_lt_one
            (fun t ht => (value_hasDerivAt (n + 1 + (k + 1)) (mul (n + 1) T (k + 1) U)
              ht).congr_deriv ?_)
            (fun t ht => (T.value_hasDerivAt (n + 1) ht).fun_mul (U.value_hasDerivAt (k + 1) ht))
            (by simpa only [pow_zero, mul_one] using HP 0)
            (by simpa only [pow_zero, mul_one] using HM 0) ?_ hx
          · have e : n + 1 + k = n + (k + 1) := by omega
            have a₁ := hz U (n := n) (k := k + 1) (by omega) ht
            have a₂ := ho U (n := n) (k := k + 1) (by omega) ht
            have a₃ := hm U (n := n) (k := k + 1) (by omega) ht
            have a₄ := hq U (n := n) (k := k + 1) (by omega) ht
            have b₁ := hz' (k := k) ht (by omega)
            have b₂ := ho' (k := k) ht (by omega)
            have b₃ := hm' (k := k) ht (by omega)
            have b₄ := hq' (k := k) ht (by omega)
            rw [e] at b₁ b₂ b₃ b₄
            simp only [mul] at b₁ b₂ b₃ b₄
            have hs : (mul (n + 1) T (k + 1) U).slope (n + 1 + (k + 1)) t =
                (I4RayLetter.harmonic .zero).kernel t *
                    (z.value n t * U.value (k + 1) t + T.value (n + 1) t * z'.value k t) +
                  (I4RayLetter.harmonic .one).kernel t *
                    (o.value n t * U.value (k + 1) t + T.value (n + 1) t * o'.value k t) +
                  (I4RayLetter.harmonic .negOne).kernel t *
                    (m.value n t * U.value (k + 1) t + T.value (n + 1) t * m'.value k t) +
                  I4RayLetter.quadratic.kernel t *
                    (q.value n t * U.value (k + 1) t + T.value (n + 1) t * q'.value k t) := by
              rw [← a₁, ← a₂, ← a₃, ← a₄, ← b₁, ← b₂, ← b₃, ← b₄, ← value_add, ← value_add,
                ← value_add, ← value_add, show n + 1 + (k + 1) = n + (k + 1) + 1 by omega]
              rfl
            rw [hs]
            simp only [T, U, slope]
            ring
          · rw [hP, mul_coeff_zero, hQ, hR]
            change ((c * d * i4P2RayZetaMul (n + 1) (k + 1) : ℤ) : ℝ) *
              i4P2RayZeta (n + 1 + (k + 1)) = c * i4P2RayZeta (n + 1) * (d * i4P2RayZeta (k + 1))
            push_cast
            linear_combination (-(c : ℝ) * d) * i4_p2_ray_zeta_mul h

/-- The combination consisting of one ray word. -/
def ofWord : List I4RayLetter → I4P2RayTree
  | [] => node 1 nil nil nil nil
  | .harmonic .zero :: u => node 0 (ofWord u) nil nil nil
  | .harmonic .one :: u => node 0 nil (ofWord u) nil nil
  | .harmonic .negOne :: u => node 0 nil nil (ofWord u) nil
  | .quadratic :: u => node 0 nil nil nil (ofWord u)

private theorem eval_ofWord (F : List I4RayLetter → ℝ) (u : List I4RayLetter) :
    (ofWord u).eval F u.length = F u := by
  have h (G : List I4RayLetter → ℝ) (n : ℕ) : nil.eval G n = 0 := eval_of_isZero G n rfl
  induction u generalizing F with
  | nil => simp [ofWord, eval, i4P2RayZeta]
  | cons a u ih =>
    rcases a with (_ | _ | _) | _ <;>
      simp only [ofWord, eval, List.length_cons, ih, h, Int.cast_zero, zero_mul, zero_add, add_zero]

theorem value_ofWord (u : List I4RayLetter) (x : ℝ) :
    (ofWord u).value u.length x = i4RayWord u x :=
  eval_ofWord _ u

/-- Two combinations have the same value when their difference collects to zero. -/
theorem value_eq_of_isZero (n : ℕ) {T U : I4P2RayTree} (h : (T.add (U.smul (-1))).isZero = true)
    (x : ℝ) : T.value n x = U.value n x := by
  have h' := value_of_isZero n h x
  rw [value_add, value_smul] at h'
  push_cast at h'
  linarith

end I4P2RayTree

end QED.ThreeLoopE

end
