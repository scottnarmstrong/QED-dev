/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Functions
public import QED.FourLoop.Passage.System
public import QED.Algebra.RowCert.Main
public import QED.FourLoop.Passage.RowStored
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The equations along the path

`e = d - 4`, and `z` is the parameter with `p² = -z`. Polynomials `Poly` are lists of terms
`(a, b, c)` for `c z^a e^b`. The filter `l` goes to `d = 4` along irrational dimensions.
This file has the theorems that lead from relations between labels to the differential equations of
the limits for `d → 4`.
-/

@[expose] public section

open Filter Topology Set QED.DimReg QED.DimReg.GaussCert
open QED.Algebra.RowCert (Side Poly)
open QED.Algebra.CompactCert (dgt idx)
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.GroupV.Path

/-! ### 1. Identities for generic `z` -/

/-- `p d z` holds for all `z` in `(0, 1)` outside a finite set, and for `d` near `4`; how near may
depend on `z`. -/
def Gen (l : Filter ℝ) (p : ℝ → ℝ → Prop) : Prop :=
  ∃ bad : Finset ℝ, ∀ z, 0 < z → z < 1 → z ∉ bad → ∀ᶠ d in l, p d z

/-- The value of a polynomial at the dimension `d` and the parameter `z`. -/
noncomputable def pv (p : Poly) (d z : ℝ) : ℂ := Poly.eval (z : ℂ) ((d : ℂ) - 4) p


/-! ### Auxiliary -/

/-- A weaker statement holds outside a finite set as well. -/
theorem Gen.mono {l : Filter ℝ} {p q : ℝ → ℝ → Prop} (h : Gen l p) (hpq : ∀ d z, p d z → q d z) :
    Gen l q := by
  obtain ⟨b, h⟩ := h
  exact ⟨b, fun z h0 h1 h2 => (h z h0 h1 h2).mono fun d => hpq d z⟩

/-- Two statements that hold outside finite sets hold together outside a finite set. -/
theorem Gen.and {l : Filter ℝ} {p q : ℝ → ℝ → Prop} (h : Gen l p) (h' : Gen l q) :
    Gen l fun d z => p d z ∧ q d z := by
  classical
  obtain ⟨b, h⟩ := h
  obtain ⟨b', h'⟩ := h'
  refine ⟨b ∪ b', fun z h0 h1 h2 => ?_⟩
  rw [Finset.mem_union, not_or] at h2
  exact (h z h0 h1 h2.1).and (h' z h0 h1 h2.2)

/-- A statement that always holds. -/
theorem gen_true {l : Filter ℝ} {p : ℝ → ℝ → Prop} (h : ∀ d z, p d z) : Gen l p :=
  ⟨∅, fun z _ _ _ => Eventually.of_forall fun d => h d z⟩

/-- The statements for the members of a list hold together outside a finite set. -/
theorem gen_list {l : Filter ℝ} {A : Type*} (L : List A) {p : A → ℝ → ℝ → Prop}
    (h : ∀ a ∈ L, Gen l (p a)) : Gen l fun d z => ∀ a ∈ L, p a d z := by
  induction L with
  | nil => exact gen_true (by simp)
  | cons a L ih =>
    refine ((h a (by simp)).and (ih fun b hb => h b (by simp [hb]))).mono fun d z h1 b hb => ?_
    rcases List.mem_cons.1 hb with rfl | hb
    exacts [h1.1, h1.2 b hb]

/-- Finitely many statements hold together outside a finite set. -/
theorem gen_fin {l : Filter ℝ} {n : ℕ} {p : Fin n → ℝ → ℝ → Prop} (h : ∀ i, Gen l (p i)) :
    Gen l fun d z => ∀ i, p i d z :=
  (gen_list (List.finRange n) fun i _ => h i).mono fun _ _ h i => h i (List.mem_finRange i)

open Polynomial in
/-- The polynomial of a list, in `e` with coefficients in `z`. -/
noncomputable def pol (p : Poly) : ℤ[X][X] :=
  (p.map fun u => C (C u.2.2 * X ^ u.1) * X ^ u.2.1).sum

open Polynomial in
/-- Evaluation at `z = x`, `e = y`. -/
noncomputable def evh {K : Type*} [CommRing K] (x y : K) : ℤ[X][X] →+* K :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom K) x) y

/-- Both forms of the value of a polynomial agree. -/
theorem evh_pol {K : Type*} [CommRing K] (x y : K) (p : Poly) :
    evh x y (pol p) = Poly.eval x y p := by
  rw [pol, map_list_sum, Poly.eval, List.map_map]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  have h1 : evh x y (Polynomial.C (Polynomial.C u.2.2)) = (u.2.2 : K) := by
    simp only [evh, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    simp
  have h2 : evh x y (Polynomial.C Polynomial.X) = x := by simp [evh]
  have h3 : evh x y Polynomial.X = y := by simp [evh]
  simp only [Function.comp_apply, map_mul, map_pow, h1, h2, h3, mul_assoc]

open Polynomial in
/-- A polynomial that is not zero has no zeros outside a finite set of `z`, for `d` near `4`. -/
theorem gen_pol {l : Filter ℝ} (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4) {P : ℤ[X][X]} (hP : P ≠ 0) :
    Gen l fun d z => evh (z : ℂ) ((d : ℂ) - 4) P ≠ 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, P.coeff k ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (Polynomial.ext fun n => by simp [h n])
  have hq : (P.coeff k).map (Int.castRingHom ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hk
  refine ⟨((P.coeff k).map (Int.castRingHom ℝ)).roots.toFinset, fun z _ _ hz => ?_⟩
  have hz' : ((P.coeff k).map (Int.castRingHom ℝ)).eval z ≠ 0 := by
    intro h
    exact hz (by rw [Multiset.mem_toFinset, mem_roots hq]; exact h)
  set R : ℂ[X] := P.map (eval₂RingHom (Int.castRingHom ℂ) (z : ℂ)) with hR
  have hR0 : R ≠ 0 := by
    intro h
    have h1 : R.coeff k = 0 := by rw [h]; simp
    rw [hR, coeff_map, coe_eval₂RingHom] at h1
    refine hz' ?_
    have h2 : ((((P.coeff k).map (Int.castRingHom ℝ)).eval z : ℝ) : ℂ) = 0 := by
      rw [← h1, eval_map]
      have := Polynomial.hom_eval₂ (P.coeff k) (Int.castRingHom ℝ) Complex.ofRealHom z
      refine (show ((_ : ℝ) : ℂ) = _ from this).trans ?_
      congr 1
    exact_mod_cast h2
  have h5 : ∀ᶠ d : ℝ in 𝓝 4, ∀ r ∈ R.roots.toFinset.erase 0, (d : ℂ) - 4 ≠ r := by
    refine (Finset.eventually_all _).2 fun r hr => ?_
    have h6 : ContinuousAt (fun d : ℝ => (d : ℂ) - 4) 4 := by fun_prop
    refine h6.eventually_ne ?_
    simpa using (Finset.ne_of_mem_erase hr).symm
  filter_upwards [hl h5, h4] with d h6 h7 h8
  have h9 : R.eval ((d : ℂ) - 4) = 0 := by
    rw [hR, eval_map]; exact h8
  have h10 : (d : ℂ) - 4 ≠ 0 := by
    intro h; exact h7 (by exact_mod_cast sub_eq_zero.1 h)
  exact h6 _ (Finset.mem_erase.2 ⟨h10, by rw [Multiset.mem_toFinset, mem_roots hR0]; exact h9⟩) rfl

/-- **A polynomial that is not zero at one point modulo some `m`** is generically not zero. -/
theorem gen_ne {l : Filter ℝ} (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4) {p : Poly} {m : ℕ}
    {x y : ZMod m} (h : Poly.eval x y p ≠ 0) : Gen l fun d z => pv p d z ≠ 0 := by
  refine (gen_pol hl h4 (P := pol p) ?_).mono fun d z h1 => by rwa [evh_pol] at h1
  intro h1
  exact h (by rw [← evh_pol, h1, map_zero])

/-- **Uniqueness**: a homogeneous square system with polynomial coefficients has generically only
the solution `0`, if its determinant is not zero at one point modulo some `m`. -/
theorem gen_unique {l : Filter ℝ} (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4) {n : ℕ}
    (C : Fin n → Fin n → Poly) {m : ℕ} {x y : ZMod m}
    (h : (Matrix.of fun i j => Poly.eval x y (C i j)).det ≠ 0) (u : Fin n → ℝ → ℝ → ℂ)
    (hu : Gen l fun d z => ∀ i, ∑ j, pv (C i j) d z * u j d z = 0) :
    Gen l fun d z => ∀ j, u j d z = 0 := by
  classical
  set P : Matrix (Fin n) (Fin n) (Polynomial (Polynomial ℤ)) := Matrix.of fun i j => pol (C i j)
  have hd (K : Type) [CommRing K] (a b : K) :
      evh a b P.det = (Matrix.of fun i j => Poly.eval a b (C i j)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [P, evh_pol]
  have hP : P.det ≠ 0 := fun h1 => h (by rw [← hd, h1, map_zero])
  refine ((gen_pol hl h4 hP).and hu).mono fun d z h1 => ?_
  have h2 := h1.1
  rw [hd] at h2
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero h2 (funext fun i => h1.2 i))

/-! ### 2. The values of the labels -/

/-- The value of a combination of labels of the seventeen hosts. -/
noncomputable def sideVal (S : Side) (d z : ℝ) : ℂ :=
  (S.map fun u => pv u.2 d z * prob.packVal 14 d z u.1).sum

/-- A table of values: for each label a denominator, and a combination of the usual integrals. -/
structure Values where
  den : ℕ → Poly
  num : ℕ → Side

/-- The value of the label `κ` in the table, as a number. -/
noncomputable def Values.at (T : Values) (κ : ℕ) (d z : ℝ) : ℂ :=
  sideVal (T.num κ) d z / pv (T.den κ) d z

/-- The table is right for the label `κ`. -/
def Values.Right (T : Values) (l : Filter ℝ) (κ : ℕ) : Prop :=
  Gen l fun d z => prob.packVal 14 d z κ = T.at κ d z

/-- **One block of coupled labels.** The labels `lab j` are coupled by the relations `rel i`, which
are true for the integrals. The other labels of a relation are right already. The values of the
table satisfy the relations too, and the coefficients of the labels `lab j` in the relations are a
matrix whose determinant is not zero at one point modulo `m`. Then the table is right for all labels
of the block. -/
theorem right_of_block {l : Filter ℝ} (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4) (T : Values) {n : ℕ}
    (lab : Fin n → ℕ) (C : Fin n → Fin n → Poly) (low : Fin n → Side)
    (hlow : ∀ i, ∀ u ∈ low i, T.Right l u.1)
    (htrue : Gen l fun d z => ∀ i,
      ∑ j, pv (C i j) d z * prob.packVal 14 d z (lab j) + sideVal (low i) d z = 0)
    (htab : Gen l fun d z => ∀ i, ∑ j, pv (C i j) d z * T.at (lab j) d z +
      ((low i).map fun u => pv u.2 d z * T.at u.1 d z).sum = 0)
    {m : ℕ} {x y : ZMod m} (hdet : (Matrix.of fun i j => Poly.eval x y (C i j)).det ≠ 0) :
    ∀ j, T.Right l (lab j) := by
  have h1 := gen_unique hl h4 C hdet
    (fun j d z => prob.packVal 14 d z (lab j) - T.at (lab j) d z) ?_
  · exact fun j => h1.mono fun d z h => sub_eq_zero.1 (h j)
  have h2 := gen_fin fun i => gen_list (low i) (hlow i)
  refine ((htrue.and htab).and h2).mono fun d z h i => ?_
  have h3 : sideVal (low i) d z = ((low i).map fun u => pv u.2 d z * T.at u.1 d z).sum := by
    rw [sideVal]
    congr 1
    exact List.map_congr_left fun u hu => by rw [h.2 i u hu]
  have h4 := h.1.1 i
  rw [h3] at h4
  simp only [mul_sub, Finset.sum_sub_distrib]
  linear_combination h4 - h.1.2 i

/-! ### 3. The derivative of a combination of labels -/

/-- The sum of the fourteen powers of a packed label. -/
def powSum (κ : ℕ) : ℤ := ((List.range 14).map fun v => (dgt κ v : ℤ) - 6).sum

/-- `2 z` times the derivative in `z` of a combination of labels, as a combination of labels. For
one label it is `(4 d - 2 ∑ n v) I(n) + 2 ∑ n v I(n + e_v)`; the second sum runs over the electrons.
-/
def slope (S : Side) : Side := S.flatMap fun u =>
  (u.1, (u.2.flatMap fun c =>
    [(c.1, c.2.1, (2 * c.1 + 16 - 2 * powSum u.1) * c.2.2), (c.1, c.2.1 + 1, 4 * c.2.2)])) ::
  ((List.range 14).filter fun v => ((prob.sec (u.1 / 16 ^ 14)).var v).a == 1).map fun v =>
    (u.1 + 16 ^ v, u.2.map fun c => (c.1, c.2.1, 2 * ((dgt u.1 v : ℤ) - 6) * c.2.2))

/-- The value of a polynomial with one more term. -/
theorem pv_cons (c : ℕ × ℕ × ℤ) (p : Poly) (d z : ℝ) :
    pv (c :: p) d z = (c.2.2 : ℂ) * ((z : ℂ) ^ c.1 * ((d : ℂ) - 4) ^ c.2.1) + pv p d z := by
  simp [pv, Poly.eval]

/-- The value of a polynomial with all coefficients multiplied by `k`. -/
theorem pv_scale (k : ℤ) (p : Poly) (d z : ℝ) :
    pv (p.map fun c => (c.1, c.2.1, k * c.2.2)) d z = k * pv p d z := by
  induction p with
  | nil => simp [pv, Poly.eval]
  | cons c p ih => rw [List.map_cons, pv_cons, ih, pv_cons]; push_cast; ring

/-- The derivative in `z` of the value of a polynomial. -/
theorem hasDerivAt_pv (p : Poly) (d : ℝ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun z => pv p d z)
      ((2 * (z : ℂ))⁻¹ * pv (p.map fun c => (c.1, c.2.1, 2 * c.1 * c.2.2)) d z) z := by
  have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz
  induction p with
  | nil => simpa [pv, Poly.eval] using hasDerivAt_const z (0 : ℂ)
  | cons c p ih =>
    simp only [List.map_cons, pv_cons]
    have h1 : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt
    have h2 := (((h1.pow c.1).mul_const (((d : ℂ) - 4) ^ c.2.1)).const_mul (c.2.2 : ℂ)).add ih
    refine h2.congr_deriv ?_
    rcases c with ⟨a, b, c⟩
    rcases a with _ | a
    · simp
    · push_cast
      field_simp
      simp
      ring

/-- The value of the polynomial in the first part of the derivative of a label. -/
theorem pv_head (s : ℤ) (p : Poly) (d z : ℝ) :
    pv (p.flatMap fun c => [(c.1, c.2.1, (2 * c.1 + 16 - 2 * s) * c.2.2),
      (c.1, c.2.1 + 1, 4 * c.2.2)]) d z =
    (4 * d - 2 * s) * pv p d z + pv (p.map fun c => (c.1, c.2.1, 2 * c.1 * c.2.2)) d z := by
  induction p with
  | nil => simp [pv, Poly.eval]
  | cons c p ih =>
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, pv_cons, pv_cons,
      ih, List.map_cons, pv_cons, pv_cons]
    push_cast
    ring

/-- A sum over the numbers below `n` with a property. -/
theorem sum_filter_range (n : ℕ) (q : ℕ → Bool) (f : ℕ → ℂ) :
    (((List.range n).filter q).map f).sum = ∑ v : Fin n, if q v then f v else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Fin.sum_univ_castSucc]
    congr 1
    by_cases h : q n <;> simp [h]

/-- The value of two combinations together. -/
theorem sideVal_append (S S' : Side) (d z : ℝ) :
    sideVal (S ++ S') d z = sideVal S d z + sideVal S' d z := by simp [sideVal]

/-- The sum of the powers as a sum over the fourteen variables. -/
theorem powSum_eq (κ : ℕ) : powSum κ = ∑ v : Fin 14, idx 14 κ v := by
  rw [powSum, ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range, Finset.sum_range]
  rfl

/-- The mass coefficient of each variable is `0` or `1`. -/
theorem var_a : ∀ k : Fin 17, ∀ v : Fin 14, ((prob.sec k).var v).a = 0 ∨
    ((prob.sec k).var v).a = 1 := by decide

/-- The derivative in `z` of a combination of labels. -/
theorem hasDerivAt_sideVal {d z : ℝ} (hd : Irr d) (h0 : 0 < d) (hz₀ : z ≠ 0) (hz : z < 1) {S : Side}
    (hS : ∀ u ∈ S, ∃ k : Fin 17, prob.Seed 14 k u.1) :
    HasDerivAt (fun z => sideVal S d z) ((2 * (z : ℂ))⁻¹ * sideVal (slope S) d z) z := by
  induction S with
  | nil => simpa [sideVal, slope] using hasDerivAt_const z (0 : ℂ)
  | cons u S ih =>
    obtain ⟨κ, p⟩ := u
    have h1 := ih fun u hu => hS u (by simp [hu])
    obtain ⟨k, hk⟩ := hS (κ, p) (by simp)
    change prob.Seed 14 k κ at hk
    have h2 := ((hasDerivAt_pv p d hz₀).mul (slope_pack hd h0 hz hz₀ k hk)).add h1
    have h3 : slope ((κ, p) :: S) = slope [(κ, p)] ++ slope S := by simp [slope]
    have h4 : sideVal (slope [(κ, p)]) d z =
        ((4 * d - 2 * (powSum κ : ℤ)) * pv p d z +
          pv (p.map fun c => (c.1, c.2.1, 2 * c.1 * c.2.2)) d z) * prob.packVal 14 d z κ +
        pv p d z * (2 * ∑ v : Fin 14, (((prob.sec k).var v).a : ℂ) * idx 14 κ v *
          prob.packVal 14 d z (κ + 16 ^ (v : ℕ))) := by
      rw [slope, List.flatMap_cons, List.flatMap_nil, List.append_nil, sideVal, List.map_cons,
        List.sum_cons, pv_head, List.map_map]
      congr 1
      rw [Function.comp_def, sum_filter_range, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pv_scale, hk.sec]
      have h5 : idx 14 κ v = (dgt κ v : ℤ) - 6 := rfl
      rw [h5]
      rcases var_a k v with h | h
      · simp [h]
      · simp only [h]
        push_cast
        simp
        ring
    refine (h2.congr_deriv ?_)
    rw [h3, sideVal_append, h4, powSum_eq]
    push_cast
    ring

/-! ### 4. The system -/

/-- **The system with a limit instead of an identity in `d`**: `hrow` asks only that the difference
of the two sides tends to `0` for `d → 4`, at each `z` outside a finite set. -/
theorem exists_solution_of_tendsto {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {n : ℕ}
    (fn : Fin n → Side) (den : Fin n → ℕ) (hden : ∀ i, 0 < den i)
    (hS : ∀ i, ∀ u ∈ fn i, ∃ k : Fin 17, prob.Seed 14 k u.1)
    (hext : ∀ i, ∀ z₀ < 1, Ext l z₀ 0 fun x => sideVal (fn i) x.1 x.2)
    (E : Fin n → Poly) (M : Fin n → Fin n → Poly)
    (hrow : ∀ i, ∃ bad : Finset ℝ, ∀ z : ℝ, 0 < z → z < 1 → z ∉ bad →
      Tendsto (fun d => Poly.eval (z : ℂ) 0 (E i) * sideVal (slope (fn i)) d z -
        ∑ j, Poly.eval (z : ℂ) 0 (M i j) * sideVal (fn j) d z) l (𝓝 0))
    (e : Fin n → Polynomial ℤ) (m : Fin n → Fin n → Polynomial ℤ) (c : Fin n → Polynomial ℤ)
    (hc : ∀ i, c i ≠ 0)
    (he : ∀ i, ∀ t : ℝ, -(2 * (1 - t) * den i * Poly.eval (1 - t) 0 (E i)) =
      (c i).aeval t * (e i).aeval t)
    (hm : ∀ i j, ∀ t : ℝ, den j * Poly.eval (1 - t) 0 (M i j) =
      (c i).aeval t * (m i j).aeval t) :
    ∃ G : ℝ → Fin n → ℝ,
      Passage.Solution (fun i t => (e i).aeval t) (fun i j t => (m i j).aeval t) G ∧
      ∀ t, 0 < t → ∀ i, Tendsto (fun x : ℝ × ℝ => (sideVal (fn i) x.1 (1 - x.2)).re / den i)
        (l ×ˢ 𝓝 t) (𝓝 (G t i)) := by
  classical
  choose g hg hg' using fun i => limit_of_ext hl (hext i)
  have hre (i) : AnalyticOnNhd ℝ (fun t => (g i t).re / den i) (Ioi 0) := fun t ht =>
    ((Complex.reCLM.analyticAt _).comp (hg i t ht)).div analyticAt_const
      (by exact_mod_cast (hden i).ne')
  have hG : AnalyticOnNhd ℝ (fun t => fun i => (g i t).re / (den i : ℝ)) (Ioi 0) := fun t ht =>
    AnalyticAt.pi fun i => hre i t ht
  refine ⟨fun t i => (g i t).re / den i, ⟨hG, fun x hx i => ?_⟩, fun t ht i => ?_⟩
  swap
  · exact ((Complex.continuous_re.tendsto _).comp (hg' i t ht).1).div_const _
  have hder (y : ℝ) (hy : 0 < y) :
      deriv (fun t => fun i => (g i t).re / (den i : ℝ)) y i = (deriv (g i) y).re / den i := by
    have h1 : HasDerivAt (fun t => fun i => (g i t).re / (den i : ℝ))
        (fun i => (deriv (g i) y).re / (den i : ℝ)) y := by
      refine hasDerivAt_pi.2 fun i => ?_
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
        (hg i y hy).differentiableAt.hasDerivAt).div_const _
    rw [h1.deriv]
  rw [hder x hx]
  -- the difference is analytic
  have han (p : Polynomial ℤ) : AnalyticOnNhd ℝ (fun t : ℝ => p.aeval t) (Ioi 0) := fun t _ =>
    (analyticAt_id (𝕜 := ℝ) (z := t)).aeval_polynomial p
  have hf : AnalyticOnNhd ℝ (fun t => (e i).aeval t * ((deriv (g i) t).re / den i) -
      ∑ j, (m i j).aeval t * ((g j t).re / den j)) (Ioi 0) := by
    intro t ht
    refine ((han _ t ht).mul (((Complex.reCLM.analyticAt _).comp (hg i t ht).deriv).div
      analyticAt_const (by exact_mod_cast (hden i).ne'))).sub ?_
    exact Finset.analyticAt_fun_sum _ fun j _ => (han _ t ht).mul (hre j t ht)
  obtain ⟨bad, hrow⟩ := hrow i
  -- the equation at the good points
  have key (t : ℝ) (h0 : 0 < t) (h1 : t < 1) (h2 : 1 - t ∉ bad) (h3 : (c i).aeval t ≠ 0) :
      (e i).aeval t * ((deriv (g i) t).re / den i) -
      ∑ j, (m i j).aeval t * ((g j t).re / den j) = 0 := by
    have h4 : Tendsto (fun d : ℝ => (d, t)) l (l ×ˢ 𝓝 t) := Passage.tendsto_single
    have h5 : Tendsto (fun d => sideVal (slope (fn i)) d (1 - t)) l
        (𝓝 (-(2 * ((1 - t : ℝ) : ℂ)) * deriv (g i) t)) := by
      refine (((hg' i t h0).2.comp h4).const_mul (-(2 * ((1 - t : ℝ) : ℂ)))).congr' ?_
      have h6 : ∀ᶠ d : ℝ in l, 0 < d := hl (lt_mem_nhds (by norm_num))
      filter_upwards [hi, h6] with d hd hd0
      have h7 := (hasDerivAt_sideVal hd hd0 (z := 1 - t) (by linarith) (by linarith)
        (hS i)).scomp t ((hasDerivAt_id t).const_sub 1)
      have h8 : ((1 - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 - t : ℝ) ≠ 0)
      have h9 : deriv (fun s => sideVal (fn i) d (1 - s)) t = _ := h7.deriv
      simp only [Function.comp_apply]
      rw [h9, neg_one_smul]
      field_simp
    have h6 := tendsto_nhds_unique (hrow (1 - t) (by linarith) (by linarith) h2)
      ((h5.const_mul (Poly.eval (((1 - t : ℝ) : ℂ)) 0 (E i))).sub
        (tendsto_finsetSum _ fun j _ =>
          ((hg' j t h0).1.comp h4).const_mul (Poly.eval (((1 - t : ℝ) : ℂ)) 0 (M i j))))
    have hP (p : Poly) : Poly.eval (((1 - t : ℝ) : ℂ)) 0 p = ((Poly.eval (1 - t) 0 p : ℝ) : ℂ) := by
      rw [← evh_pol, ← evh_pol]
      have : (evh (((1 - t : ℝ) : ℂ)) 0) = Complex.ofRealHom.comp (evh (1 - t) (0 : ℝ)) := by
        refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_) ?_ <;>
          simp [evh]
      rw [this]; rfl
    have h7 := congrArg Complex.re h6
    simp only [hP] at h7
    have h8 : (0 : ℝ) = Poly.eval (1 - t) 0 (E i) * (-(2 * (1 - t)) * (deriv (g i) t).re) -
        ∑ j, Poly.eval (1 - t) 0 (M i j) * (g j t).re := by
      have a1 (r s : ℝ) (w : ℂ) : ((r : ℂ) * ((s : ℂ) * w)).re = r * (s * w.re) := by
        rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      rw [Complex.zero_re, Complex.sub_re, Complex.re_sum,
        show (-(2 * ((1 - t : ℝ) : ℂ))) = ((-(2 * (1 - t)) : ℝ) : ℂ) by push_cast; ring, a1] at h7
      refine h7.trans ?_
      simp only [Complex.re_ofReal_mul]
    have hn (j) : (den j : ℝ) ≠ 0 := by exact_mod_cast (hden j).ne'
    refine (mul_eq_zero.1 ?_).resolve_left h3
    rw [mul_sub, ← mul_assoc, ← he, Finset.mul_sum]
    have h10 : ∑ j, (c i).aeval t * ((m i j).aeval t * ((g j t).re / den j)) =
        ∑ j, Poly.eval (1 - t) 0 (M i j) * (g j t).re := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← hm]
      field_simp [hn j]
    rw [h10]
    refine Eq.trans ?_ h8.symm
    field_simp [hn i]
  -- continuation
  have hfin : ∀ᶠ t in 𝓝[≠] (1 / 2 : ℝ), (e i).aeval t * ((deriv (g i) t).re / den i) -
      ∑ j, (m i j).aeval t * ((g j t).re / den j) = 0 := by
    have hc' : (c i).map (Int.castRingHom ℝ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 (hc i)
    set B : Finset ℝ := (bad.image fun z => 1 - z) ∪
      ((c i).map (Int.castRingHom ℝ)).roots.toFinset with hB
    have h1 : ∀ᶠ t in 𝓝[≠] (1 / 2 : ℝ), t ∉ B := by
      have h5 : ∀ᶠ y in 𝓝 (1 / 2 : ℝ), y ∉ (B.erase (1 / 2) : Finset ℝ) :=
        (B.erase (1 / 2)).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds h5, self_mem_nhdsWithin] with y h6 h7 h8
      exact h6 (Finset.mem_erase.2 ⟨h7, h8⟩)
    filter_upwards [h1, nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1))] with t h2 h3
    rw [hB, Finset.mem_union, not_or] at h2
    refine key t h3.1 h3.2 (fun h => h2.1 (Finset.mem_image.2 ⟨_, h, by ring⟩)) fun h => h2.2 ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hc', Polynomial.IsRoot, Polynomial.eval_map]
    exact h
  have := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioi
    (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num [mem_Ioi]) hfin.frequently hx
  exact sub_eq_zero.1 this

/-- The value of a polynomial tends to its value at `d = 4`. -/
theorem tendsto_eval {l : Filter ℝ} (hl : l ≤ 𝓝 4) (p : Poly) (z : ℝ) :
    Tendsto (fun d => pv p d z) l (𝓝 (Poly.eval (z : ℂ) 0 p)) := by
  have h : Continuous fun y : ℂ => Poly.eval (z : ℂ) y p := by
    simp only [← evh_pol, evh, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_eval_map]
    exact Polynomial.continuous _
  refine (h.tendsto 0).comp ?_
  have h1 : Tendsto (fun d : ℝ => (d : ℂ) - 4) (𝓝 4) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  exact h1.mono_left hl

/-- **The functions solve the stored system.** The function `i` is `1 / den i` times the combination
`fn i` of labels.

* `hext`: the functions have no pole at `d = 4`, for all `z < 1`;
* `hrow`: generically, `E i` times `2 z ∂/∂z (fn i)` is `∑ j, M i j * fn j`, where `E`, `M` are
  polynomials in `z` and `e`;
* `he`, `hm`: at `e = 0` these polynomials are `c i` times the stored polynomials `e i`, `m i j` in
  `t = 1 - z`, where `c i` is not the zero polynomial. The minus sign is `∂/∂t = - ∂/∂z`.

Then the limits `G t i` for `d → 4` exist for all `t > 0`, they are analytic, and they satisfy
`e i G i' = ∑ j, m i j G j` for **all** `t > 0`: also at the zeros of `c i` and `e i`, at `z = 0`,
and for negative `z`. -/
theorem exists_solution {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {n : ℕ}
    (fn : Fin n → Side) (den : Fin n → ℕ) (hden : ∀ i, 0 < den i)
    (hS : ∀ i, ∀ u ∈ fn i, ∃ k : Fin 17, prob.Seed 14 k u.1)
    (hext : ∀ i, ∀ z₀ < 1, Ext l z₀ 0 fun x => sideVal (fn i) x.1 x.2)
    (E : Fin n → Poly) (M : Fin n → Fin n → Poly)
    (hrow : ∀ i, Gen l fun d z =>
      pv (E i) d z * sideVal (slope (fn i)) d z = ∑ j, pv (M i j) d z * sideVal (fn j) d z)
    (e : Fin n → Polynomial ℤ) (m : Fin n → Fin n → Polynomial ℤ) (c : Fin n → Polynomial ℤ)
    (hc : ∀ i, c i ≠ 0)
    (he : ∀ i, ∀ t : ℝ, -(2 * (1 - t) * den i * Poly.eval (1 - t) 0 (E i)) =
      (c i).aeval t * (e i).aeval t)
    (hm : ∀ i j, ∀ t : ℝ, den j * Poly.eval (1 - t) 0 (M i j) =
      (c i).aeval t * (m i j).aeval t) :
    ∃ G : ℝ → Fin n → ℝ,
      Passage.Solution (fun i t => (e i).aeval t) (fun i j t => (m i j).aeval t) G ∧
      ∀ t, 0 < t → ∀ i, Tendsto (fun x : ℝ × ℝ => (sideVal (fn i) x.1 (1 - x.2)).re / den i)
        (l ×ˢ 𝓝 t) (𝓝 (G t i)) := by
  refine exists_solution_of_tendsto hl hi fn den hden hS hext E M (fun i => ?_) e m c hc he hm
  obtain ⟨bad, h⟩ := hrow i
  refine ⟨bad, fun z h0 h1 h2 => ?_⟩
  have ht : 0 < 1 - z := by linarith
  have h4 : Tendsto (fun d : ℝ => (d, 1 - z)) l (l ×ˢ 𝓝 (1 - z)) := Passage.tendsto_single
  -- all functions and their derivatives have limits
  have hF (j) : ∃ v, Tendsto (fun d => sideVal (fn j) d z) l (𝓝 v) := by
    obtain ⟨g, _, hg⟩ := limit_of_ext hl (hext j)
    exact ⟨_, by simpa [Function.comp_def] using (hg _ ht).1.comp h4⟩
  have hD : ∃ v, Tendsto (fun d => sideVal (slope (fn i)) d z) l (𝓝 v) := by
    obtain ⟨g, _, hg⟩ := limit_of_ext hl (hext i)
    refine ⟨_, (((hg _ ht).2.comp h4).const_mul (-(2 * (z : ℂ)))).congr' ?_⟩
    have h6 : ∀ᶠ d : ℝ in l, 0 < d := hl (lt_mem_nhds (by norm_num))
    filter_upwards [hi, h6] with d hd hd0
    have h7 := (hasDerivAt_sideVal hd hd0 (z := 1 - (1 - z)) (by simpa using h0.ne')
      (by linarith) (hS i)).scomp (1 - z) ((hasDerivAt_id (1 - z)).const_sub 1)
    have h8 : (z : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have h9 : deriv (fun s => sideVal (fn i) d (1 - s)) (1 - z) = _ := h7.deriv
    simp only [Function.comp_apply]
    rw [h9, neg_one_smul, sub_sub_cancel]
    field_simp
  obtain ⟨D, hD⟩ := hD
  choose F hF using hF
  have h5 := ((tendsto_eval hl (E i) z).sub_const (Poly.eval (z : ℂ) 0 (E i))).mul hD
  have h6 := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) =>
    ((tendsto_eval hl (M i j) z).sub_const (Poly.eval (z : ℂ) 0 (M i j))).mul (hF j)
  have h7 := h6.sub h5
  simp only [sub_self, zero_mul, Finset.sum_const_zero] at h7
  refine h7.congr' ((h z h0 h1 h2).mono fun d hd => ?_)
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hd]
  ring

/-! ### Composition -/

/-- A usual integral is its own value. -/
theorem right_base {l : Filter ℝ} (T : Values) {κ : ℕ} (h : T.den κ = [(0, 0, 1)])
    (h' : T.num κ = [(κ, [(0, 0, 1)])]) : T.Right l κ :=
  gen_true fun d z => by simp [Values.at, h, h', sideVal, pv, Poly.eval]

/-- The data of a block of coupled labels. -/
structure Blk where
  n : ℕ
  lab : Fin n → ℕ
  C : Fin n → Fin n → Poly
  low : Fin n → Side

/-- What has to be known of a block, if the table is right for the labels of `K`. -/
structure Blk.Ok (B : Blk) (l : Filter ℝ) (T : Values) (K : Set ℕ) : Prop where
  low : ∀ i, ∀ u ∈ B.low i, u.1 ∈ K
  true' : Gen l fun d z => ∀ i,
    ∑ j, pv (B.C i j) d z * prob.packVal 14 d z (B.lab j) + sideVal (B.low i) d z = 0
  tab : Gen l fun d z => ∀ i, ∑ j, pv (B.C i j) d z * T.at (B.lab j) d z +
    ((B.low i).map fun u => pv u.2 d z * T.at u.1 d z).sum = 0
  det : ∃ (m : ℕ) (x y : ZMod m), (Matrix.of fun i j => Poly.eval x y (B.C i j)).det ≠ 0

/-- The blocks from below. -/
def Chain (l : Filter ℝ) (T : Values) : Set ℕ → List Blk → Prop
  | _, [] => True
  | K, B :: L => B.Ok l T K ∧ Chain l T (K ∪ Set.range B.lab) L

/-- The tables are right for all labels of a chain of blocks. -/
theorem right_chain {l : Filter ℝ} (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4) (T : Values)
    (L : List Blk) (K : Set ℕ) (hK : ∀ κ ∈ K, T.Right l κ) (h : Chain l T K L) :
    (∀ κ ∈ K, T.Right l κ) ∧ ∀ B ∈ L, ∀ j, T.Right l (B.lab j) := by
  refine ⟨hK, ?_⟩
  induction L generalizing K with
  | nil => simp
  | cons B L ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨m, x, y, hdet⟩ := h1.det
    have h3 := right_of_block hl h4 T B.lab B.C B.low (fun i u hu => hK _ (h1.low i u hu))
      h1.true' h1.tab hdet
    have h5 := ih (K ∪ Set.range B.lab) (fun κ hκ => by
      rcases hκ with hκ | ⟨j, rfl⟩
      exacts [hK κ hκ, h3 j]) h2
    intro B' hB'
    rcases List.mem_cons.1 hB' with rfl | hB'
    exacts [h3, h5 B' hB']

/-- The value of a combination by the table. -/
noncomputable def tabVal (T : Values) (S : Side) (d z : ℝ) : ℂ :=
  (S.map fun u => pv u.2 d z * T.at u.1 d z).sum

/-- The values of the table may be inserted. Labels whose coefficient is the zero polynomial need
no value. -/
theorem sideVal_eq_tabVal {l : Filter ℝ} {T : Values} {S : Side}
    (h : ∀ u ∈ S, T.Right l u.1 ∨ ∀ c ∈ u.2, c.2.2 = 0) :
    Gen l fun d z => sideVal S d z = tabVal T S d z := by
  refine (gen_list S (p := fun u d z =>
    pv u.2 d z * prob.packVal 14 d z u.1 = pv u.2 d z * T.at u.1 d z) fun u hu => ?_).mono
      fun d z h => ?_
  · rcases h u hu with h | h
    · exact h.mono fun d z h => by rw [h]
    · refine gen_true fun d z => ?_
      have : pv u.2 d z = 0 := by
        rw [pv, Poly.eval]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        simp [h c hc]
      simp [this]
  · rw [sideVal, tabVal]
    exact congrArg _ (List.map_congr_left h)

/-- The remainder of a truncated identity: `(d - 4) ^ 5` times a label tends to `0`. -/
theorem tendsto_rem {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {κ : ℕ}
    (hk : κ / 16 ^ 14 < 17) (hκ : ∀ a < 14, 11 ≤ a → dgt κ a ≤ 6) (p : Poly) {z : ℝ} (hz : z < 1) :
    Tendsto (fun d => pv p d z * (((d : ℂ) - 4) ^ 5 * prob.packVal 14 d z κ)) l (𝓝 0) := by
  have h1 : Tendsto (fun d : ℝ => (d, z)) l (l ×ˢ 𝓝 z) := Passage.tendsto_single
  have h2 := (pole_label hk hκ hl hi hz).comp_tendsto h1
  have h3 : Tendsto (fun d : ℝ => (d : ℂ) - 4) l (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp) : Tendsto _ (𝓝 (4 : ℝ)) _).mono_left hl
  have h4 := ne_four_of_irr hi
  have h5 : (fun d : ℝ => ((d : ℂ) - 4) ^ 5 * prob.packVal 14 d z κ) =O[l]
      fun d : ℝ => (d : ℂ) - 4 := by
    refine ((Asymptotics.isBigO_refl (fun d : ℝ => ((d : ℂ) - 4) ^ 5) l).mul h2).trans ?_
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [h4] with d hd
    have h6 : (d : ℂ) - 4 ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hd
    have h7 : (d - 4 : ℝ) ≠ 0 := sub_ne_zero.2 hd
    simp only [Function.comp_apply, norm_mul, norm_pow, one_mul]
    have h8 : ‖(d : ℂ) - 4‖ = |d - 4| := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simp [h8]
    field_simp
    exact le_refl _
  have h9 := (tendsto_eval hl p z).mul (h5.trans_tendsto h3)
  simpa using h9

/-- **The composition**: blocks from below, true relations among the usual integrals (`hid`), and
an identity for the values of the table up to a remainder that tends to `0`. -/
theorem solution_of_table {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d)
    -- the table
    (T : Values) (K : Set ℕ) (hK : ∀ κ ∈ K, T.den κ = [(0, 0, 1)] ∧ T.num κ = [(κ, [(0, 0, 1)])])
    (L : List Blk) (hL : Chain l T K L)
    -- the functions
    {n : ℕ} (fn : Fin n → Side) (den : Fin n → ℕ) (hden : ∀ i, 0 < den i)
    (hS : ∀ i, ∀ u ∈ fn i, ∃ k : Fin 17, prob.Seed 14 k u.1)
    (hext : ∀ i, ∀ z₀ < 1, Ext l z₀ 0 fun x => sideVal (fn i) x.1 x.2)
    (hfn : ∀ i, ∀ u ∈ slope (fn i) ++ fn i,
      (u.1 ∈ K ∨ ∃ B ∈ L, ∃ j, B.lab j = u.1) ∨ ∀ c ∈ u.2, c.2.2 = 0)
    -- the matrix
    (E : Fin n → Poly) (M : Fin n → Fin n → Poly)
    (hid : List Side) (hhid : ∀ H ∈ hid, Gen l fun d z => sideVal H d z = 0)
    (f : Fin n → Side → ℝ → ℝ → ℂ) (rem : Fin n → ℝ → ℝ → ℂ)
    (hrem : ∀ i, ∀ z : ℝ, 0 < z → z < 1 → Tendsto (fun d => rem i d z) l (𝓝 0))
    (hmat : ∀ i, Gen l fun d z => Poly.eval (z : ℂ) 0 (E i) * tabVal T (slope (fn i)) d z -
      ∑ j, Poly.eval (z : ℂ) 0 (M i j) * tabVal T (fn j) d z =
        (hid.map fun H => f i H d z * sideVal H d z).sum + rem i d z)
    (e : Fin n → Polynomial ℤ) (m : Fin n → Fin n → Polynomial ℤ) (c : Fin n → Polynomial ℤ)
    (hc : ∀ i, c i ≠ 0)
    (he : ∀ i, ∀ t : ℝ, -(2 * (1 - t) * den i * Poly.eval (1 - t) 0 (E i)) =
      (c i).aeval t * (e i).aeval t)
    (hm : ∀ i j, ∀ t : ℝ, den j * Poly.eval (1 - t) 0 (M i j) =
      (c i).aeval t * (m i j).aeval t) :
    ∃ G : ℝ → Fin n → ℝ,
      Passage.Solution (fun i t => (e i).aeval t) (fun i j t => (m i j).aeval t) G ∧
      ∀ t, 0 < t → ∀ i, Tendsto (fun x : ℝ × ℝ => (sideVal (fn i) x.1 (1 - x.2)).re / den i)
        (l ×ˢ 𝓝 t) (𝓝 (G t i)) := by
  have hR := right_chain hl (ne_four_of_irr hi) T L K
    (fun κ h => right_base T (hK κ h).1 (hK κ h).2) hL
  have hR' (i) (u) (hu : u ∈ slope (fn i) ++ fn i) :
      T.Right l u.1 ∨ ∀ c ∈ u.2, c.2.2 = 0 := by
    refine (hfn i u hu).imp_left ?_
    rintro (h | ⟨B, hB, j, h⟩)
    exacts [hR.1 _ h, h ▸ hR.2 B hB j]
  refine exists_solution_of_tendsto hl hi fn den hden hS hext E M (fun i => ?_) e m c hc he hm
  obtain ⟨bad, h⟩ := ((sideVal_eq_tabVal fun u hu => hR' i u (List.mem_append_left _ hu)).and
    (gen_fin fun j => sideVal_eq_tabVal fun u hu => hR' j u (List.mem_append_right _ hu))).and
    ((gen_list hid hhid).and (hmat i))
  refine ⟨bad, fun z h0 h1 h2 => (hrem i z h0 h1).congr' ((h z h0 h1 h2).mono fun d hd => ?_)⟩
  obtain ⟨⟨h3, h4⟩, h5, h6⟩ := hd
  have h7 : (hid.map fun H => f i H d z * sideVal H d z).sum = 0 :=
    List.sum_eq_zero fun x hx => by
      obtain ⟨H, hH, rfl⟩ := List.mem_map.1 hx
      rw [h5 H hH, mul_zero]
  rw [h7, zero_add] at h6
  simp only [← h6, h3, h4]

/-! ### The form that the theorems on rows take -/

/-- The index type of a stored row with the order `0` for all functions. -/
theorem solution_ord {N : ℕ} {e : Fin N → ℝ → ℝ} {m : Fin N → Fin N → ℝ → ℝ} {G : ℝ → Fin N → ℝ}
    (h : Passage.Solution e m G) {S : List QED.FourLoop.Passage.Col}
    (he : ∀ i x, Passage.Leg.eqE S ⟨i, 0⟩ x = e i x)
    (hm : ∀ i j x, Passage.Leg.eqM S ⟨i, 0⟩ ⟨j, 0⟩ x = m i j x) :
    Passage.Solution (Passage.Leg.eqE S) (Passage.Leg.eqM S)
      fun x (s : Passage.Ord fun _ : Fin N => 0) => G x s.1 := by
  have hA : AnalyticOnNhd ℝ (fun x (s : Passage.Ord fun _ : Fin N => 0) => G x s.1) (Ioi 0) :=
    fun x hx => AnalyticAt.pi fun s => analyticAt_pi_iff.1 (h.smooth x hx) s.1
  refine ⟨hA, fun x hx s => ?_⟩
  obtain ⟨i, a⟩ := s
  obtain rfl : a = 0 := by ext; have := a.2; simp only [zero_add, Nat.lt_one_iff] at this; simp
  have h1 : deriv (fun x (s : Passage.Ord fun _ : Fin N => 0) => G x s.1) x ⟨i, 0⟩ =
      deriv G x i := by
    have h2 := hasDerivAt_pi.1 (hA x hx).differentiableAt.hasDerivAt ⟨i, 0⟩
    have h3 := hasDerivAt_pi.1 (h.smooth x hx).differentiableAt.hasDerivAt i
    exact h2.unique h3
  rw [he, h1, h.eqn x hx i, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun j _ => by simp [hm]

/-- `hext` for a function without a numerator, and for `t = 1 - z` times such a function. -/
theorem hext_functions {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d)
    {κ p : ℕ} {ws : List (ℕ × ℕ)} (hk : κ / 16 ^ 14 < 17)
    (hκ : prob.mixOk 14 baseTable κ p ws = true) {z₀ : ℝ} (hz : z₀ < 1) :
    Ext l z₀ 0 fun x => sideVal [(κ, [(0, 0, 1)])] x.1 x.2 :=
  (ext_mix hk hκ hl hi hz).congr (Eventually.of_forall fun x => by simp [sideVal, pv, Poly.eval])


/-- The function of a label times `1 - z` extends continuously to `d = 4`. -/
theorem hext_functions_mul {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d)
    {κ p : ℕ} {ws : List (ℕ × ℕ)} (hk : κ / 16 ^ 14 < 17)
    (hκ : prob.mixOk 14 baseTable κ p ws = true) {z₀ : ℝ} (hz : z₀ < 1) :
    Ext l z₀ 0 fun x => sideVal [(κ, [(0, 0, 1), (1, 0, -1)])] x.1 x.2 := by
  have h1 : Ext l z₀ 0 fun x : ℝ × ℝ => (1 - (x.2 : ℂ)) :=
    Ext.right (g := fun t => 1 - t) (Eventually.of_forall fun t => by fun_prop)
  refine (h1.mul_left (ext_mix hk hκ hl hi hz)).congr (Eventually.of_forall fun x => ?_)
  simp only [sideVal, pv, Poly.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

/-- All 400 stored labels may stand in `fn`. -/
theorem seed_functions : (functions.all fun u => (List.range 14).all fun a =>
    Nat.ble 1 (dgt u.1 a) && Nat.ble (dgt u.1 a) 14 &&
      (Nat.blt a 11 || Nat.ble (dgt u.1 a) 6)) = true := by decide +kernel


end QED.FourLoop.GroupV.Path

end
