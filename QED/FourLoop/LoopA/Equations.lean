/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.Certificate
public import QED.FourLoop.Passage.RowStored
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# From the certificates to the equations of the 57 functions

A certificate gives a relation for the limits `labVal T (label j)` of the labels, at each `T > 0`
where its first multiplier is not zero. The functions are `fn T j = T ^ pow j * labVal T (label j)`.

* `leadOk l F r`: the polynomial `l` is the product of the factors `T - a` for the numbers `a` of
  the list `F` and of `r`, a polynomial with no negative coefficient, or the negative of one. The
  numbers `a` are `1`, `2`, `4` or `16`;
* `eqnOk`: the test that a system `S` has the equation of the function `i` which follows from its
  certificate by the product rule, and `fn_eqn_of_cert`: this equation, for every `T > 0`;
* `tgtOk`, `target_eq_of_cert`: the same for a target.

At the points `1`, `2`, `4`, `16` the equations hold by continuity.
-/

@[expose] public section

namespace QED.FourLoop.LoopA.Families

open Filter Topology Set
open QED.FourLoop.LoopB QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage
  QED.FourLoop.LoopB.NumberB
open QED.FourLoop.Passage (evp evp_cons evp_nil continuous_evp Col)
open QED.FourLoop.Passage.Leg (eqLead eqCoef)
open QED.FourLoop.Passage.Packed (addL scaleL mulL evp_addL evp_scaleL evp_mulL)
open QED.FourLoop.SetThree.Num (toFour)

/-! ### Polynomials -/

/-- The points where the first multiplier of a certificate may vanish. -/
def badPts : List ℕ := [1, 2, 4, 16]

/-- The product of the factors `T - a` and of `r`. -/
def withRoots (F : List ℕ) (r : List ℤ) : List ℤ := F.foldr (fun a l => mulL [-(a : ℤ), 1] l) r

/-- The test for the zeros of a polynomial, see the head of the file. -/
noncomputable def leadOk (l : List ℤ) (F : List ℕ) (r : List ℤ) : Bool :=
  zeroL (addL l (scaleL (-1) (withRoots F r))) && (F.all (fun a => badPts.contains a) &&
    (posOk r || posOk (scaleL (-1) r)))

theorem evp_ne_zero_of_leadOk {l : List ℤ} {F : List ℕ} {r : List ℤ} (h : leadOk l F r = true)
    {T : ℝ} (hT : 0 < T) (hb : ∀ a ∈ badPts, T ≠ a) : evp l T ≠ 0 := by
  simp only [leadOk, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := evp_of_zeroL h1 T
  rw [evp_addL, evp_scaleL] at h4
  have h5 : evp l T = evp (withRoots F r) T := by push_cast at h4; linarith
  rw [h5]
  clear h1 h4 h5
  have h6 : evp r T ≠ 0 := h3.elim (fun h => evp_ne_of_pos h hT) fun h h0 =>
    evp_ne_of_pos h hT (by rw [evp_scaleL, h0, mul_zero])
  induction F with
  | nil => exact h6
  | cons a F ih =>
    rw [List.all_cons, Bool.and_eq_true] at h2
    change evp (mulL [-(a : ℤ), 1] (withRoots F r)) T ≠ 0
    rw [evp_mulL]
    refine mul_ne_zero ?_ (ih h2.2)
    simp only [evp_cons, evp_nil]
    push_cast
    intro h0
    exact hb a (List.contains_iff_mem.1 h2.1) (by linarith)

/-- The polynomial `T ^ n`. -/
def powL (n : ℕ) : List ℤ := List.replicate n 0 ++ [1]

theorem evp_powL (n : ℕ) (T : ℝ) : evp (powL n) T = T ^ n := by
  induction n with
  | zero => simp [powL, evp_cons]
  | succ n ih =>
    change evp (0 :: powL n) T = _
    rw [evp_cons, ih]
    push_cast
    ring

/-- Two polynomials have the same coefficients, up to zeros at the end. -/
noncomputable def sameL (l l' : List ℤ) : Bool := zeroL (addL l (scaleL (-1) l'))

theorem evp_eq_of_sameL {l l' : List ℤ} (h : sameL l l' = true) (T : ℝ) : evp l T = evp l' T := by
  have h1 := evp_of_zeroL h T
  rw [evp_addL, evp_scaleL] at h1
  push_cast at h1
  linarith

/-- The coefficient of the function `j` in the relation of a certificate. -/
def coefOf (c : List (ℕ × List ℤ)) (j : Fin 57) : List ℤ :=
  c.foldr (fun f l => bif decide (Fin.ofNat 57 f.1 = j) then addL f.2 l else l) []

theorem sum_coefOf (c : List (ℕ × List ℤ)) (T : ℝ) (v : Fin 57 → ℝ) :
    (c.map fun f => evp f.2 T * v (Fin.ofNat 57 f.1)).sum = ∑ j, evp (coefOf c j) T * v j := by
  induction c with
  | nil => simp [coefOf]
  | cons f c ih =>
    have h (j : Fin 57) : evp (coefOf (f :: c) j) T * v j =
        (if Fin.ofNat 57 f.1 = j then evp f.2 T * v j else 0) + evp (coefOf c j) T * v j := by
      change evp (bif decide (Fin.ofNat 57 f.1 = j) then addL f.2 (coefOf c j) else coefOf c j) T *
        v j = _
      by_cases h : Fin.ofNat 57 f.1 = j
      · rw [decide_eq_true h, Bool.cond_true, evp_addL, ite_eq_left h, add_mul]
      · rw [decide_eq_false h, Bool.cond_false, ite_eq_right h, zero_add]
    rw [List.map_cons, List.sum_cons, ih, Finset.sum_congr rfl fun j _ => h j,
      Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp

/-! ### Continuity at the exceptional points -/

/-- Two continuous functions which agree outside the exceptional points agree everywhere. -/
theorem eq_of_continuousOn {f g : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hg : ContinuousOn g (Ioi 0)) (h : ∀ T : ℝ, 0 < T → (∀ a ∈ badPts, T ≠ a) → f T = g T)
    {T : ℝ} (hT : 0 < T) : f T = g T := by
  have h1 : ∀ᶠ x in 𝓝[≠] T, f x = g x := by
    have h2 : ∀ᶠ x in 𝓝[≠] T, x ∉ ((badPts.map fun a : ℕ => (a : ℝ)).toFinset : Set ℝ) \ {T} := by
      refine mem_nhdsWithin_of_mem_nhds ?_
      exact ((Finset.finite_toSet _).sdiff).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [h2, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)] with x h3 h4 h5
    refine h x h5 fun a ha hx => h3 ⟨?_, h4⟩
    rw [Finset.mem_coe, List.mem_toFinset]
    exact List.mem_map.2 ⟨a, ha, hx.symm⟩
  have h2 := (hf.continuousAt (Ioi_mem_nhds hT)).tendsto.mono_left (nhdsWithin_le_nhds (s := {T}ᶜ))
  have h3 := (hg.continuousAt (Ioi_mem_nhds hT)).tendsto.mono_left (nhdsWithin_le_nhds (s := {T}ᶜ))
  exact tendsto_nhds_unique_of_eventuallyEq h2 h3 h1

theorem continuousOn_sum {S : Fin 57 → List ℤ} (hc : ∀ j, ContinuousOn (fun T => fn T j) (Ioi 0)) :
    ContinuousOn (fun T => ∑ j, evp (S j) T * fn T j) (Ioi 0) :=
  continuousOn_finsetSum _ fun j _ => (continuous_evp _).continuousOn.mul (hc j)

/-! ### The equations -/

variable {X : ℕ → QED.Algebra.RowCert.Side} {M : ℕ} {t : SysTab} {u : ℕ → Bool} {q : OrdCert}

theorem analyticOnNhd_fn_of (h : ∀ j, convLab (label j) = true) (j : Fin 57) :
    AnalyticOnNhd ℝ (fun T => fn T j) (Ioi 0) := fun T hT =>
  (analyticAt_id.pow _).mul (analyticOnNhd_labVal (h j) T hT)

/-- The test of one coefficient of the equation of the function `i`: with the first multiplier `a`
and the coefficients `c` of the certificate, `e (δ p a T ^ p - T ^ (p + 1) c_j)` is
`T a m T ^ pow j`, where `p = pow i`, and `e`, `m` are the polynomials of the equation. -/
noncomputable def eqnOk (S : List Col) (i : Fin 57) (a : List ℤ) (c : List (ℕ × List ℤ))
    (j : Fin 57) : Bool :=
  sameL (mulL (eqLead S i) (addL (bif decide (i = j) then
      scaleL (pow i) (mulL a (powL (pow i))) else [])
        (scaleL (-1) (mulL (powL (pow i + 1)) (coefOf c j)))))
    (mulL (powL (pow j + 1)) (mulL a (eqCoef S i j)))

/-- **The equation of the function `i`**, for every `T > 0`, from its certificate. -/
theorem fn_eqn_of_cert (S : List Col) (i : Fin 57) (hc : OrdCert.Ok label X M t u q)
    (h : SysTab.Ready label X M t u) (hX : X (q.c.b - 57) = slopeSide (one (label i)))
    (hw : q.c.r.w = []) (hs : seedsOk (one (label i)) = true) {F : List ℕ} {r : List ℤ}
    (lead : leadOk (OrdCert.lead t q) F r = true)
    (test : ∀ j, eqnOk S i (OrdCert.lead t q) (OrdCert.coefs t q) j = true) {T : ℝ} (hT : 0 < T) :
    evp (eqLead S i) T * deriv (fun T => fn T i) T =
      ∑ j : Fin 57, evp (eqCoef S i j) T * fn T j := by
  have an := analyticOnNhd_fn_of h.labels
  refine eq_of_continuousOn (f := fun T => evp (eqLead S i) T * deriv (fun T => fn T i) T)
    ((continuous_evp _).continuousOn.mul (an i).deriv.continuousOn)
    (continuousOn_sum fun j => (an j).continuousOn) (fun T hT hb => ?_) hT
  have ha := evp_ne_zero_of_leadOk lead hT hb
  have h1 := hc.deriv_eq h hX hw (h.labels i) hs hT ha
  rw [sum_coefOf _ T fun j => labVal T (label j)] at h1
  have h2 : HasDerivAt (fun T => fn T i) ((pow i : ℝ) * T ^ (pow i - 1) * labVal T (label i) +
      T ^ pow i * deriv (fun t => labVal t (label i)) T) T := (hasDerivAt_pow (pow i) T).mul
    (analyticOnNhd_labVal (h.labels i) T hT).differentiableAt.hasDerivAt
  rw [h2.deriv]
  have h3 : T * (T ^ (pow i - 1) * (pow i : ℝ)) = pow i * T ^ pow i := by
    rcases Nat.eq_zero_or_pos (pow i) with h0 | h0
    · rw [h0]; simp
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt h0
      rw [hn]
      simp only [zero_add, Nat.add_sub_cancel]
      ring
  refine mul_left_cancel₀ (mul_ne_zero hT.ne' ha) ?_
  have h4 (j : Fin 57) := evp_eq_of_sameL (test j) T
  simp only [evp_mulL, evp_addL, evp_scaleL, evp_powL] at h4
  have h5 : T * evp (OrdCert.lead t q) T * ∑ j : Fin 57, evp (eqCoef S i j) T * fn T j =
      ∑ j, evp (eqLead S i) T * ((if i = j then (pow i : ℝ) * (evp (OrdCert.lead t q) T *
        T ^ pow i) else 0) - T ^ (pow i + 1) * evp (coefOf (OrdCert.coefs t q) j) T) *
          labVal T (label j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h6 := h4 j
    have h7 : evp (bif decide (i = j) then scaleL (pow i) (mulL (OrdCert.lead t q)
        (powL (pow i))) else []) T = if i = j then (pow i : ℝ) * (evp (OrdCert.lead t q) T *
          T ^ pow i) else 0 := by
      by_cases h : i = j
      · rw [decide_eq_true h, Bool.cond_true, ite_eq_left h, evp_scaleL, evp_mulL, evp_powL]
        push_cast
        ring
      · rw [decide_eq_false h, Bool.cond_false, ite_eq_right h, evp_nil]
    rw [h7] at h6
    push_cast at h6
    rw [fn, pow_succ] at *
    linear_combination -labVal T (label j) * h6
  rw [h5]
  have h6 : ∑ j, evp (eqLead S i) T * ((if i = j then (pow i : ℝ) * (evp (OrdCert.lead t q) T *
        T ^ pow i) else 0) - T ^ (pow i + 1) * evp (coefOf (OrdCert.coefs t q) j) T) *
          labVal T (label j) = evp (eqLead S i) T * ((pow i : ℝ) * (evp (OrdCert.lead t q) T *
        T ^ pow i) * labVal T (label i)) - evp (eqLead S i) T * T ^ (pow i + 1) *
          ∑ j, evp (coefOf (OrdCert.coefs t q) j) T * labVal T (label j) := by
    have h7 (j : Fin 57) : evp (eqLead S i) T * ((if i = j then (pow i : ℝ) *
        (evp (OrdCert.lead t q) T * T ^ pow i) else 0) - T ^ (pow i + 1) *
          evp (coefOf (OrdCert.coefs t q) j) T) * labVal T (label j) =
        (if i = j then evp (eqLead S i) T * ((pow i : ℝ) * (evp (OrdCert.lead t q) T *
          T ^ pow i) * labVal T (label j)) else 0) - evp (eqLead S i) T * T ^ (pow i + 1) *
            (evp (coefOf (OrdCert.coefs t q) j) T * labVal T (label j)) := by
      split_ifs <;> ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => h7 j, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
  rw [h6, ← neg_neg (∑ j, evp (coefOf (OrdCert.coefs t q) j) T * labVal T (label j)), ← h1]
  linear_combination evp (eqLead S i) T * evp (OrdCert.lead t q) T * labVal T (label i) * h3

/-- The equation of a function which does not depend on `T`. -/
theorem fn_eqn_of_const (S : List Col) (i : Fin 57)
    (hf : ∀ {T T' : ℝ}, 0 < T → 0 < T' → fn T i = fn T' i)
    (test : ∀ j : Fin 57, zeroL (eqCoef S i j) = true) {T : ℝ} (hT : 0 < T) :
    evp (eqLead S i) T * deriv (fun T => fn T i) T =
      ∑ j : Fin 57, evp (eqCoef S i j) T * fn T j := by
  have h1 : (fun T => fn T i) =ᶠ[𝓝 T] fun _ => fn T i :=
    (lt_mem_nhds hT).mono fun x hx => hf hx hT
  rw [h1.deriv_eq, deriv_const, mul_zero, Finset.sum_eq_zero]
  intro j _
  rw [evp_of_zeroL (test j), zero_mul]

/-! ### The target -/

/-- The test of one coefficient of the target: `c a n T ^ pow j` is `f c_j`, with the first
multiplier `a` and the coefficients `c_j` of the certificate. -/
noncomputable def tgtOk (k : ℤ) (f n a : List ℤ) (c : List (ℕ × List ℤ)) (j : Fin 57) : Bool :=
  sameL (scaleL k (mulL a (mulL n (powL (pow j))))) (mulL f (coefOf c j))

/-- **The target as a combination of the functions**, for every `T > 0`, from its certificate. The
own combination of the certificate has the limit `-k H T`. -/
theorem target_eq_of_cert {H : ℝ → ℝ} (hH : ContinuousOn H (Ioi 0)) {k : ℕ} (hk : 0 < k)
    (hc : OrdCert.Ok label X M t u q) (h : SysTab.Ready label X M t u)
    (lim : ∀ T : ℝ, 0 < T → Tendsto (fun d : ℝ => OrdCert.own 57 X q (d, T)) toFour
      (𝓝 (-k * H T))) {F : List ℕ} {r : List ℤ}
    (lead : leadOk (OrdCert.lead t q) F r = true) {f : List ℤ} {n : Fin 57 → List ℤ}
    (test : ∀ j, tgtOk k f (n j) (OrdCert.lead t q) (OrdCert.coefs t q) j = true)
    {T : ℝ} (hT : 0 < T) : evp f T * H T = ∑ j, evp (n j) T * fn T j := by
  refine eq_of_continuousOn (f := fun T => evp f T * H T)
    ((continuous_evp _).continuousOn.mul hH)
    (continuousOn_sum fun j => (analyticOnNhd_fn_of h.labels j).continuousOn)
    (fun T hT hb => ?_) hT
  have ha := evp_ne_zero_of_leadOk lead hT hb
  have h1 := tendsto_nhds_unique ((lim T hT).const_mul _) (hc.limit h hT ha)
  rw [sum_coefOf _ T fun j => labVal T (label j)] at h1
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine mul_left_cancel₀ (mul_ne_zero hk' ha) ?_
  have h2 : (k : ℝ) * evp (OrdCert.lead t q) T * ∑ j, evp (n j) T * fn T j =
      evp f T * ∑ j, evp (coefOf (OrdCert.coefs t q) j) T * labVal T (label j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 := evp_eq_of_sameL (test j) T
    simp only [evp_mulL, evp_scaleL, evp_powL] at h3
    push_cast at h3
    rw [fn]
    linear_combination labVal T (label j) * h3
  rw [h2]
  linear_combination -evp f T * h1

end QED.FourLoop.LoopA.Families

end
