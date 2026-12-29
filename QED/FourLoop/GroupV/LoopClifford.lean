/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.LoopGaussian
public import QED.DimReg.FormalTraceMatrix
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Trace

/-!
# Traces in a Clifford algebra and Wick's rule for multilinear functions

* The formal trace of a word in dimension `N` is the sum over the values of its indices of a trace
  in the Clifford algebra of `N` generators (`clifford_wordTrace`).
* The Gaussian integral of a multilinear function of affine vectors is a sum over the involutions of
  its arguments, in which the two arguments of a pair are replaced by the same unit vector, summed
  over all directions (`gaussian_multilinear`).
-/

@[expose] public section

open QED.DimReg QED.DimReg.F3cJet QED.DimReg.FormalTrace Matrix MvPolynomial

namespace QED.FourLoop.GroupV.Word

noncomputable section

section CliffordTrace

variable (ι : Type) [Fintype ι] [LinearOrder ι]

/-- The Euclidean Clifford form for the convention `γᵢ² = -1`. -/
def cliffordForm : QuadraticForm ℂ (ι → ℂ) :=
  LinearMap.BilinMap.toQuadraticMap
    (-(dotProductBilin ℂ ℂ : LinearMap.BilinMap ℂ (ι → ℂ) ℂ))

/-- The Clifford algebra with one generator for each direction. -/
abbrev Clifford := CliffordAlgebra (cliffordForm ι)

/-- The Clifford generator of the chosen coordinate axis. -/
def cliffordAxis (i : ι) : Clifford ι :=
  CliffordAlgebra.ι (cliffordForm ι) (Pi.single i 1)

/-- The trace of left multiplication, normalized to four on the identity. -/
def cliffordTrace : Clifford ι →ₗ[ℂ] ℂ :=
  (4 / (Fintype.card (Finset ι) : ℂ)) •
    (LinearMap.trace ℂ (Clifford ι)).comp (Algebra.lmul ℂ (Clifford ι)).toLinearMap

/-- The axis generators anticommute with the prescribed normalization. -/
private theorem cliffordAxis_anti (i j : ι) :
    cliffordAxis ι i * cliffordAxis ι j + cliffordAxis ι j * cliffordAxis ι i =
      if i = j then -2 else 0 := by
  rw [cliffordAxis, cliffordAxis, CliffordAlgebra.ι_mul_ι_add_swap]
  have h (i j : ι) : (Pi.single i (1 : ℂ) : ι → ℂ) ⬝ᵥ Pi.single j 1 = if i = j then 1 else 0 := by
    simp [dotProduct_single, Pi.single_apply, eq_comm]
  have hPolar (x y : ι → ℂ) : QuadraticMap.polar (cliffordForm ι) x y = -(x ⬝ᵥ y) + -(y ⬝ᵥ x) := by
    rw [cliffordForm, LinearMap.BilinMap.polar_toQuadraticMap]
    rfl
  rw [hPolar, h i j, h j i]
  by_cases h : i = j
  · subst j
    simp only [ite_true, ← neg_add, map_neg]
    norm_num [map_ofNat]
  · simp [h, Ne.symm h]

omit [LinearOrder ι] in

/-- Cyclicity of the normalized Clifford trace. -/
private theorem cliffordTrace_cycle (x y : Clifford ι) :
    cliffordTrace ι (x * y) = cliffordTrace ι (y * x) := by
  simp only [cliffordTrace, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      map_mul]
  rw [LinearMap.trace_mul_comm]

/-- The exterior basis computes the dimension of the regular representation. -/
private theorem cliffordTrace_one : cliffordTrace ι 1 = 4 := by
  let : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  let b := (Pi.basisFun ℂ ι).ExteriorAlgebra.map (CliffordAlgebra.equivExterior (cliffordForm
      ι)).symm
  let : Module.Finite ℂ (Clifford ι) := Module.Finite.of_basis b
  have hCard : (Fintype.card (Finset ι) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [cliffordTrace, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_one, LinearMap.trace_one, Module.finrank_eq_card_basis b, smul_eq_mul]
  exact div_mul_cancel₀ _ hCard

omit [LinearOrder ι] in

/-- The trace is invariant under the involution changing the sign of every generator. -/
private theorem cliffordTrace_involute (x : Clifford ι) :
    cliffordTrace ι (CliffordAlgebra.involute x) = cliffordTrace ι x := by
  let e := (CliffordAlgebra.involuteEquiv (Q := cliffordForm ι)).toLinearEquiv
  have h : (Algebra.lmul ℂ (Clifford ι)) (CliffordAlgebra.involute x) =
      e.conj ((Algebra.lmul ℂ (Clifford ι)) x) := by
    ext y
    simp [e, LinearEquiv.conj_apply, Algebra.coe_lmul_eq_mul, map_mul]
  simp only [cliffordTrace, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    h, LinearMap.trace_conj']

/-- An odd product has trace zero. -/
private theorem cliffordTrace_odd (l : List (ι → ℂ)) (hl : Odd l.length) :
    cliffordTrace ι (l.map (slash (cliffordAxis ι))).prod = 0 := by
  have h (z : ι → ℂ) : CliffordAlgebra.involute (slash (cliffordAxis ι) z) =
      -slash (cliffordAxis ι) z := by
    simp [slash, cliffordAxis, Finset.sum_neg_distrib]
  have h1 := cliffordTrace_involute ι (l.map (slash (cliffordAxis ι))).prod
  have hList : (l.map (slash (cliffordAxis ι))).map (CliffordAlgebra.involute (Q :=
      cliffordForm ι)) =
      (l.map (slash (cliffordAxis ι))).map Neg.neg := by
    refine List.map_congr_left fun z hz => ?_
    obtain ⟨v, _, rfl⟩ := List.mem_map.1 hz
    exact h v
  rw [map_list_prod, hList, List.prod_map_neg, List.length_map, hl.neg_one_pow, neg_one_mul,
      map_neg] at h1
  linear_combination -(1 / 2 : ℂ) * h1

/-- A factor in the Clifford algebra with the contracted coordinate names assigned. -/
def cliffordFactor {V : Type} (x : V → ι → ℂ) (g : ℕ → ι) : Factor V → Clifford ι
  | .site z => letterVal (cliffordAxis ι) x g z
  | .prop z => 1 - slash (cliffordAxis ι) (x z)

/-- Summing the contracted names in the regular representation gives the formal word trace. -/
theorem clifford_wordTrace {V : Type} (x : V → ι → ℂ) (q₀ : ι) (Q : Finset ℕ)
    (w : List (Factor V)) (hQ : ∀ q, countF q w = if q ∈ Q then 2 else 0) :
    (∑ a : Q → ι, cliffordTrace ι
      (w.map (cliffordFactor ι x (fun q => if h : q ∈ Q then a ⟨q, h⟩ else q₀))).prod) =
      wordTrace (Fintype.card ι : ℂ) (fun v z => dot (x v) (x z)) 1 w := by
  let g (a : Q → ι) (q : ℕ) := if h : q ∈ Q then a ⟨q, h⟩ else q₀
  let f (a : Q → ι) (l : List (Letter V)) :=
    cliffordTrace ι (l.map (letterVal (cliffordAxis ι) x (g a))).prod
  have hProd (a : Q → ι) (w : List (Factor V)) :
      cliffordTrace ι (w.map (cliffordFactor ι x (g a))).prod = ev (f a) 1 w := by
    have key (w : List (Factor V)) (p : Clifford ι) :
        cliffordTrace ι (p * (w.map (cliffordFactor ι x (g a))).prod) =
          ev (fun l => cliffordTrace ι (p *
              (l.map (letterVal (cliffordAxis ι) x (g a))).prod)) 1 w := by
      induction w generalizing p with
      | nil => simp [ev_nil]
      | cons z w ih =>
        cases z with
        | site z => simp [cliffordFactor, ← mul_assoc, ih, ev_site]
        | prop z =>
          simp only [List.map_cons, List.prod_cons, cliffordFactor, ev_prop, one_mul,
            ← mul_assoc, mul_sub, sub_mul, map_sub, ih, letterVal]
          have hSub (f g : List (Letter V) → ℂ) :
              ev (fun l => f l - g l) 1 w = ev f 1 w - ev g 1 w := by
            rw [show (fun l => f l - g l) = (fun l => f l + (-1) * g l) from
              funext fun l => by ring, ev_add, ev_mul]
            ring
          rw [hSub]
    simpa [f] using key w (1 : Clifford ι)
  change (∑ a, cliffordTrace ι (w.map (cliffordFactor ι x (g a))).prod) = _
  simp_rw [hProd]
  rw [← ev_sum, wordTrace_eq_ev]
  refine ev_congr fun l hl => ?_
  exact sum_eq_letterTrace (cliffordTrace_cycle ι) (cliffordTrace_one ι) (cliffordAxis_anti ι)
    (cliffordTrace_odd ι) x q₀ Q l fun q => (hl q).trans (hQ q)

end CliffordTrace

section MultilinearWick

open MeasureTheory

variable {ι J U Z :
    Type} [Fintype ι] [Fintype J] [LinearOrder J] [Fintype U] [DecidableEq U] [Fintype Z]

/-- The smaller endpoints of the transpositions of `σ`. -/
def pairRoots (σ : Equiv.Perm J) : Finset J := Finset.univ.filter fun e => e < σ e

/-- The smaller element of a pair is its representative. -/
theorem min_mem_pairRoots {σ : Equiv.Perm J} (hσ : Function.Involutive σ) {e : J}
    (he : σ e ≠ e) : min e (σ e) ∈ pairRoots σ := by
  simp only [pairRoots, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_or_gt_of_ne he.symm with hl | hl
  · simpa [min_eq_left hl.le] using hl
  · simpa [min_eq_right hl.le, hσ e] using hl

/-- The covariance product with one factor for each transposition. -/
def covarianceWeight (σ : Equiv.Perm J) (c : J → J → ℂ) : ℂ :=
  ∏ e ∈ pairRoots σ, c e (σ e)

/-- A pair of positions receives the same direction. Fixed points receive the mean. -/
def pairedArguments (σ : Equiv.Perm J) (μ : pairRoots σ → Z) (b : Z → U → ℂ)
    (m : J → U → ℂ) (e : J) : U → ℂ :=
  if σ e = e then m e else if h : min e (σ e) ∈ pairRoots σ then b (μ ⟨min e (σ e), h⟩) else 0

/-- Each occupied fiber of the representative map is an orbit of size one or two. -/
theorem min_fiber {σ : Equiv.Perm J} (hσ : Function.Involutive σ) (e : J) :
    Finset.univ.filter (fun i => min i (σ i) = e) =
      if e ≤ σ e then {e, σ e} else ∅ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h (h : min i (σ i) = e) : (i = e ∨ i = σ e) ∧ e ≤ σ e := by
    rcases le_total i (σ i) with hle | hle
    · rw [min_eq_left hle] at h
      subst e
      exact ⟨Or.inl rfl, hle⟩
    · rw [min_eq_right hle] at h
      subst e
      rw [hσ i]
      exact ⟨Or.inr rfl, hle⟩
  split_ifs with he
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hi => (h hi).1, ?_⟩
    rintro (rfl | rfl)
    · exact min_eq_left he
    · rw [hσ e, min_eq_right he]
  · exact ⟨fun hi => (he (h hi).2).elim, fun hi => (Finset.notMem_empty i hi).elim⟩

omit [Fintype U] [DecidableEq U] [Fintype Z] in

/-- In a product evaluated at paired arguments, each pair contributes its two coordinate values. -/
private theorem prod_pairedArguments {σ : Equiv.Perm J} (hσ : Function.Involutive σ)
    (μ : pairRoots σ → Z) (b : Z → U → ℂ) (m : J → U → ℂ) (k : J → U) :
    (∏ e, pairedArguments σ μ b m e (k e)) =
      (∏ e ∈ Finset.univ.filter (fun e => σ e = e), m e (k e)) *
      ∏ r : pairRoots σ, b (μ r) (k r) * b (μ r) (k (σ r)) := by
  let f (e : J) := pairedArguments σ μ b m e (k e)
  let g (e : J) := if h : e ∈ pairRoots σ then b (μ ⟨e, h⟩) (k e) * b (μ ⟨e, h⟩) (k (σ e)) else 1
  have hf (r : J) : (∏ i ∈ Finset.univ.filter (fun i => min i (σ i) = r), f i) =
      (if σ r = r then m r (k r) else 1) * g r := by
    rw [min_fiber hσ]
    rcases lt_trichotomy r (σ r) with hl | hEq | hl
    · have hr : r ∈ pairRoots σ := by simp [pairRoots, hl]
      simp [hl.le, Finset.prod_insert, hl.ne, hl.ne', f, g, pairedArguments, hσ r,
        hr]
    · simp [hEq.symm, f, g, pairedArguments, pairRoots]
    · simp [not_le_of_gt hl, hl.ne, f, g, pairRoots, not_lt_of_gt hl]
  change (∏ e, f e) = _
  rw [← Finset.prod_fiberwise Finset.univ (fun i => min i (σ i)) f]
  simp_rw [hf, Finset.prod_mul_distrib, ← Finset.prod_filter]
  congr 1
  have h (r : J) (hr : r ∈ pairRoots σ) : g r = b (μ ⟨r, hr⟩) (k r) * b (μ ⟨r, hr⟩) (k (σ r)) := by
    simp [g, hr]
  calc
    (∏ r, g r) = ∏ r ∈ pairRoots σ, g r :=
      (Finset.prod_subset (Finset.subset_univ _) (fun r _ hr => by simp [g, hr])).symm
    _ = ∏ r : pairRoots σ, g r := (Finset.prod_coe_sort (pairRoots σ) g).symm
    _ = ∏ r : pairRoots σ, b (μ r) (k r) * b (μ r) (k (σ r)) :=
      Finset.prod_congr rfl fun r _ => h r r.2
    _ = _ := Finset.prod_mul_distrib

/-- Expansion of a multilinear map in the coordinate bases of its arguments. -/
theorem multilinear_coordinate_sum
    (F : MultilinearMap ℂ (fun _ : J => U → ℂ) ℂ) (x : J → U → ℂ) :
    F x = ∑ k : J → U, (∏ e, x e (k e)) * F (fun e => Pi.single (k e) 1) := by
  have h (e : J) : (∑ u : U, x e u • Pi.single u (1 : ℂ)) = x e := by
    ext u
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [← funext h]
  rw [F.map_sum]
  simp [MultilinearMap.map_smul_univ, smul_eq_mul]

omit [Fintype U] [DecidableEq U] in

/-- The covariance product for each coordinate assignment is the sum over shared directions. -/
private theorem coordinate_wickWeight {σ : Equiv.Perm J} (hσ : Function.Involutive σ)
    (c : J → J → ℂ) (b : Z → U → ℂ) (m : J → U → ℂ) (k : J → U) :
    wickWeight Finset.univ (fun e => m e (k e))
      (fun e f => c e f * ∑ u, b u (k e) * b u (k f)) σ =
    covarianceWeight σ c * ∑ μ : pairRoots σ → Z, ∏ e, pairedArguments σ μ b m e (k e) := by
  have hTerm (e : J) :
      (if σ e = e then m e (k e) else if e < σ e then c e (σ e) * ∑ u, b u (k e) *
          b u (k (σ e)) else 1) =
        (if σ e = e then m e (k e) else 1) *
          (if e < σ e then c e (σ e) * ∑ u, b u (k e) * b u (k (σ e)) else 1) := by
    by_cases h : σ e = e <;> simp [h]
  simp_rw [wickWeight, hTerm, Finset.prod_mul_distrib, ← Finset.prod_filter,
    prod_pairedArguments hσ, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (r : pairRoots σ) (u : Z) => b u (k r) * b u (k (σ r))),
    Finset.prod_coe_sort (pairRoots σ) (fun r => ∑ u : Z, b u (k r) * b u (k (σ r)))]
  simp only [covarianceWeight, pairRoots, Finset.prod_mul_distrib]
  ring

/-- Wick's formula with an arbitrary multilinear functional of the affine variables. -/
theorem gaussian_multilinear [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (F : MultilinearMap ℂ (fun _ : J => U → ℂ) ℂ) (m : J → U → ℂ) (a : J → U → ι → ℝ)
    (b : Z → U → ℂ) (c : J → J → ℂ)
    (hCov : ∀ e f k j, ((a e k ⬝ᵥ A⁻¹ *ᵥ a f j : ℝ) : ℂ) / 2 =
      c e f * ∑ u, b u k * b u j) :
    (∫ x, F (fun e k => m e k + ((a e k ⬝ᵥ x : ℝ) : ℂ)) * centeredDensity A x) =
      (∫ x, centeredDensity A x) * ∑ σ ∈ involutionsOn Finset.univ,
        covarianceWeight σ c * ∑ μ : pairRoots σ → Z, F (pairedArguments σ μ b m) := by
  classical
  let basisValue (k : J → U) := F (fun e => Pi.single (k e) 1)
  let H (k : J → U) (x : ι → ℝ) := ∏ e, (m e (k e) + ((a e (k e) ⬝ᵥ x : ℝ) : ℂ))
  have hInt (k : J → U) : Integrable (fun x => H k x * centeredDensity A x) := by
    simpa [H, eval_affinePolynomial] using integrable_poly_gaussian hA
      (∏ e, affinePolynomial (m e (k e)) (a e (k e)))
  have hInt' (k : J → U) : Integrable (fun x => H k x * basisValue k * centeredDensity A x) := by
    simpa only [mul_right_comm (H k _) (centeredDensity A _)] using (hInt k).mul_const (basisValue
        k)
  calc
    _ = ∑ k : J → U, affineMoment A (fun e => m e (k e)) (fun e => a e (k e)) Finset.univ *
        basisValue k := by
      have h (x : ι → ℝ) : F (fun e k => m e k + ((a e k ⬝ᵥ x : ℝ) : ℂ)) =
          ∑ k : J → U, H k x * basisValue k := multilinear_coordinate_sum F _
      simp only [h, Finset.sum_mul]
      change (∫ x, ∑ k : J → U, H k x * basisValue k * centeredDensity A x) = _
      rw [integral_finsetSum _ (fun k _ => hInt' k)]
      exact Finset.sum_congr rfl fun k _ => by
        simp only [mul_right_comm (H k _) (basisValue k), integral_mul_const]
        rfl
    _ = _ := by
      simp only [affineMoment_eq_wickSum hA, mul_assoc, ← Finset.mul_sum, hCov, wickSum,
          Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      simp_rw [coordinate_wickWeight (mem_involutionsOn.mp hσ).1 c b m, mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul, Finset.sum_comm (s := (Finset.univ : Finset (J → U)))]
      refine Finset.sum_congr rfl fun μ _ => ?_
      exact (multilinear_coordinate_sum F (pairedArguments σ μ b m)).symm

end MultilinearWick

end

end QED.FourLoop.GroupV.Word

end
