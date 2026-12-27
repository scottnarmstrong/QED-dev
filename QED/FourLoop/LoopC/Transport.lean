/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.Tadpoles
public import QED.FourLoop.LoopC.TraceSymm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Group IV(c): values of the same product on different lines

* `transport`: a value of a form whose lines are lines of the union, with the momenta in another
  order, as a value of a function of the momenta of the union;
* `valueU_moved`: the same for the union itself, with `k₁` and `k₃` exchanged;
* `valueF_five`, `valueF_six`, `valueF_seven`: the same for the three families.
-/

@[expose] public section

open Matrix Set MvPolynomial QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace QED.DimReg.Frac
open QED.DimReg.LineCone QED.FourLoop.LoopB
open QED.FourLoop.SetThree.Num (Dims irr_of_dims)

namespace QED.FourLoop.LoopC

/-! ### A change of the order of the momenta -/

section Order

variable (s : Fin 5 → Fin 5)

/-- The matrix that puts the momenta into another order. -/
def orderMat : Matrix (Fin 5) (Fin 5) ℝ := of fun i j => if i = s j then 1 else 0

variable {s} (hs : ∀ a, s (s a) = a) (h4 : s 4 = 4)

include hs h4 in
theorem fix_order : FixExt (L := 4) (orderMat s) where
  last j := ite_eq_right fun h => by
    have h1 : s (Fin.last 4) = j.castSucc := by rw [h, hs]
    exact (Fin.castSucc_lt_last j).ne (h1.symm.trans h4)
  ext := by
    have h : orderMat s (Fin.last 4) (Fin.last 4) = 1 := ite_eq_left h4.symm
    rw [h, one_pow]

include hs in
theorem order_mul : orderMat s * orderMat s = 1 := by
  ext i j
  rw [mul_apply, Finset.sum_eq_single (s j)]
  · simp only [orderMat, of_apply, hs, ite_true, mul_one, one_apply]
  · intro b _ hb
    simp [orderMat, hb]
  · simp

include hs h4 in
theorem order_det : |(loopBlock (L := 4) (orderMat s)).det| = 1 := by
  have h : loopBlock (L := 4) (orderMat s) * loopBlock (L := 4) (orderMat s) = 1 := by
    ext i j
    have h1 := congrFun (congrFun (order_mul hs) i.castSucc) j.castSucc
    rw [mul_apply, Fin.sum_univ_castSucc, (fix_order hs h4).last j, mul_zero, add_zero] at h1
    rw [mul_apply]
    refine h1.trans ?_
    simp [one_apply]
  have h2 := congrArg det h
  rw [det_mul, det_one] at h2
  have h3 : |(loopBlock (L := 4) (orderMat s)).det| * |(loopBlock (L := 4) (orderMat s)).det| =
      1 := by rw [← abs_mul, h2, abs_one]
  nlinarith [abs_nonneg (loopBlock (L := 4) (orderMat s)).det]

include hs in
theorem order_conj (B : Matrix (Fin 5) (Fin 5) ℝ) :
    B = (orderMat s)ᵀ * (of fun a b => B (s a) (s b)) * orderMat s := by
  ext i j
  rw [mul_apply, Finset.sum_eq_single (s j)]
  · rw [mul_apply, Finset.sum_eq_single (s i)]
    · simp [orderMat, hs]
    · intro b _ hb
      simp [orderMat, hb]
    · simp
  · intro b _ hb
    simp [orderMat, hb]
  · simp

end Order

/-- A momentum in the other order. -/
def reorder (s : Fin 5 → Fin 5) (v : Mom) : Mom := fun a => v (s a)

theorem dotV_reorder {s : Fin 5 → Fin 5} (hs : ∀ a, s (s a) = a) (v w : Mom) :
    dotOf (fun a b => (Frac.dot (s a) (s b) : Fld 4)) v w =
      dotV (reorder s v) (reorder s w) := by
  let e : Fin 5 ≃ Fin 5 := ⟨s, s, hs, hs⟩
  rw [dotOf, dotV]
  refine (e.sum_comp _).symm.trans (Finset.sum_congr rfl fun a _ => ?_)
  refine (e.sum_comp _).symm.trans (Finset.sum_congr rfl fun b _ => ?_)
  change (v (s a) : Fld 4) * (w (s b) : Fld 4) * Frac.dot (s (s a)) (s (s b)) = _
  rw [hs, hs]
  rfl

/-- The product of the inverse lines of a list, by the powers of the lines `f`. -/
theorem prod_lines {M : ℝ} (hM : 0 < M) {n : ℕ} (f : Fin n ↪ Fin 13) : ∀ D : List ℕ,
    (∀ a ∈ D, ∃ i, (f i).val = a) →
      ∏ i, line lineU (massU M) (f i) ^ (-(D.count (f i).val : ℤ)) =
        (D.map fun a => (ell M a)⁻¹).prod
  | [], _ => by simp
  | a :: D, h => by
    obtain ⟨j, hj⟩ := h a (by simp)
    have h0 (i : Fin 13) := line_ne_zero (shell_union hM).on i
    have e (i : Fin n) : line lineU (massU M) (f i) ^ (-((a :: D).count (f i).val : ℤ)) =
        (if i = j then (ell M a)⁻¹ else 1) *
          line lineU (massU M) (f i) ^ (-(D.count (f i).val : ℤ)) := by
      by_cases hi : i = j
      · subst hi
        rw [ite_eq_left rfl, ← hj, List.count_cons_self, Nat.cast_add, Nat.cast_one,
          neg_add_rev, zpow_add₀ (h0 _), _root_.zpow_neg_one,
          show ell M (f i).val = _ from ell_eq M (f i)]
      · rw [ite_eq_right hi, one_mul, List.count_cons_of_ne fun e => hi (f.injective
          (Fin.ext (e.symm.trans hj.symm)))]
    rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      ite_eq_left (Finset.mem_univ _), prod_lines hM f D fun b hb => h b (by simp [hb]),
      List.map_cons, List.prod_cons]

/-- The value of a coefficient, two words and a list of lines. -/
noncomputable def valueW (d M : ℝ) (c : ℤ) (l w : List (Factor Mom)) (D : List ℕ) : ℂ :=
  val M d (c * twoWord (algebraMap ℝ (Fld 4) d) dotV (algebraMap ℝ (Fld 4) M) 1 l w *
    (D.map fun a => (ell M a)⁻¹).prod)

theorem valueU_eq_valueW {d M : ℝ} (hM : 0 < M) (hd : d ∈ Dims)
    {τ : List (Factor Mom) × Term} (hτ : ∀ a ∈ τ.2.den, a < 13) :
    valueU d M τ = valueW d M τ.2.coef τ.1 τ.2.word τ.2.den :=
  valueU_eq hM (irr_of_dims hd) (by linarith [hd.1]) hτ

/-- **Values of a form in the momenta of the union.** The lines `g` of the form `E` are the lines
`f` of the union, with the momenta in the order `s`. -/
theorem transport {d M : ℝ} (hM : 0 < M) (hd : d ∈ Dims) {K n : ℕ} {E : GaussForm 4 K}
    {g : Fin n ↪ Fin K} (f : Fin n ↪ Fin 13) {s : Fin 5 → Fin 5} (hs : ∀ a, s (s a) = a)
    (h4 : s 4 = 4) (hB : ∀ h, (E.B h).IsSymm)
    (hline : ∀ i a b, E.B (g i) (s a) (s b) = lineU (f i) a * lineU (f i) b)
    (hm : ∀ i, E.m (g i) = massU M (f i))
    (hb : ∃ b, IsBase (loopPart (L := 4) (lineU ∘ f)) b)
    {P : Fin 5 → Fin 5 → MvPolynomial (Fin K) ℝ}
    (hP : ∀ a b, aeval (fun h => ∑ i, ∑ j, algebraMap ℝ (Fld 4) (E.B h i j) *
      Frac.dot (s i) (s j) + algebraMap ℝ (Fld 4) (E.m h)) (P a b) = Frac.dot (s a) (s b))
    (τ : List (Factor Mom) × Term) {k : Fin K → ℕ} (hk : ∀ b ∉ range g, k b = 0) {D : List ℕ}
    (hD : ∀ a ∈ D, ∃ i, (f i).val = a) (hkD : ∀ i, k (g i) = D.count (f i).val) :
    E.polyVal g d (-1) (fun h => (k h : ℤ)) (numer (C d) (C M) P τ) =
      valueW d M τ.2.coef (τ.1.map (Factor.on (reorder s)))
        (τ.2.word.map (Factor.on (reorder s))) D := by
  have h1 := polyVal_eq_value (E := E) (g := g) (f := f) (A := orderMat s)
    (Q := fun h => of fun a b => E.B h (s a) (s b)) (shell_union hM) (irr_of_dims hd)
    (by linarith [hd.1]) (fix_order hs h4) (order_det hs h4)
    (fun h => by ext a b; exact (hB h).apply (s a) (s b)) (fun h => order_conj hs (E.B h))
    (fun i => by ext a b; exact hline i a b) hm hb (n := fun h => (k h : ℤ))
    (fun b h => by rw [hk b h]; rfl) (numer (C d) (C M) P τ)
  rw [h1, valueW]
  congr 1
  have e : (fun h => toFld 4 (quadP (of fun a b => E.B h (s a) (s b)) + C (E.m h))) =
      fun h => ∑ i, ∑ j, algebraMap ℝ (Fld 4) (E.B h i j) * Frac.dot (s i) (s j) +
        algebraMap ℝ (Fld 4) (E.m h) := by
    funext h
    have hC (r : ℝ) : toFld 4 (C r) = algebraMap ℝ (Fld 4) r := (toFld 4).commutes r
    simp only [quadP, map_add, map_sum, map_mul, hC]
    congr 1
    let p : Fin 5 ≃ Fin 5 := ⟨s, s, hs, hs⟩
    refine (p.sum_comp _).symm.trans (Finset.sum_congr rfl fun a _ => ?_)
    refine (p.sum_comp _).symm.trans (Finset.sum_congr rfl fun b _ => ?_)
    change algebraMap ℝ (Fld 4) (E.B h (s (s a)) (s (s b))) * Frac.dot (s a) (s b) = _
    rw [hs, hs]
  rw [e]
  congr 1
  · refine (map_numer (aeval _ : MvPolynomial (Fin K) ℝ →ₐ[ℝ] Fld 4).toRingHom (C d) (C M) P
      τ).trans ?_
    change numer ((aeval _ : MvPolynomial (Fin K) ℝ →ₐ[ℝ] Fld 4) (C d))
      ((aeval _ : MvPolynomial (Fin K) ℝ →ₐ[ℝ] Fld 4) (C M)) (fun a b => (aeval _ :
        MvPolynomial (Fin K) ℝ →ₐ[ℝ] Fld 4) (P a b)) τ = _
    have h3 (φ : Fin K → Fld 4) (r : ℝ) :
        (aeval φ : MvPolynomial (Fin K) ℝ →ₐ[ℝ] Fld 4) (C r) = algebraMap ℝ (Fld 4) r := by simp
    simp only [h3, hP]
    rw [numer, ← twoWord_on _ (reorder s) (dotV_reorder hs)]
  · rw [← prod_lines hM f D hD]
    exact Finset.prod_congr rfl fun i _ => by rw [hkD]

/-! ### The union with `k₁` and `k₃` exchanged -/

/-- The first two momenta are exchanged. -/
def swapK : Fin 5 → Fin 5 := ![1, 0, 2, 3, 4]

/-- The lines after the exchange. -/
def swapLines : Fin 13 ↪ Fin 13 := ⟨![2, 1, 0, 3, 5, 4, 6, 8, 7, 9, 11, 10, 12], by decide⟩

theorem symm_union (M : ℝ) (h : Fin 15) : ((formU M).B h).IsSymm :=
  (Unions.prob.sec 1).form_symm 4 (M ^ 2) h

theorem valueU_moved {d M : ℝ} (hM : 0 < M) (hd : d ∈ Dims) (τ : List (Factor Mom) × Term)
    {D : List ℕ} (hD : ∀ a ∈ D, a < 13) (hτ : ∀ a ∈ τ.2.den, a < 13)
    (hc : ∀ i : Fin 13, τ.2.den.count i.val = D.count (swapLines i).val) :
    valueU d M τ = valueW d M τ.2.coef (τ.1.map (Factor.on (reorder swapK)))
      (τ.2.word.map (Factor.on (reorder swapK))) D := by
  have hs : ∀ a, swapK (swapK a) = a := by decide
  refine transport hM hd (E := formU M) (g := linesU) swapLines hs rfl (symm_union M)
    (fun i a b => ?_) (fun i => ?_) ?_ (fun a b => ?_) τ (k := powers τ) (fun b hb => ?_)
    (fun a ha => ?_) hc
  · have h : ∀ (i : Fin 13) (a b : Fin 5), (Unions.secC.var i).mat (swapK a) (swapK b) =
        2 * (rowU (swapLines i) a * rowU (swapLines i) b) := by decide +kernel
    change ((Unions.secC.var i).mat (swapK a) (swapK b) : ℝ) / 2 = _
    rw [h, lineU, lineU]
    push_cast
    ring
  · have h : ∀ i : Fin 13, (Unions.secC.var i).a = (Unions.secC.var (swapLines i)).a ∧
        (Unions.secC.var i).b = (Unions.secC.var (swapLines i)).b := by decide
    change massU M i = _
    rw [massU, massU, (h i).1, (h i).2]
  · refine ⟨![2, 0, 9, 3], ?_⟩
    have h1 : ∀ a b : Fin 4, rowU (swapLines (![2, 0, 9, 3] a)) b.castSucc =
        if a = b then 1 else 0 := by decide
    have h2 : (of fun k => loopPart (L := 4) (lineU ∘ swapLines) (![2, 0, 9, 3] k)) = 1 := by
      ext a b
      change ((rowU (swapLines (![2, 0, 9, 3] a)) b.castSucc : ℤ) : ℝ) = _
      rw [h1, one_apply]
      split_ifs <;> simp
    rw [IsBase, h2, det_one]
    exact one_ne_zero
  · refine (map_gramU _ M _ a b).trans ?_
    have e := gramU_values M (G := fun i j => (Frac.dot (swapK i) (swapK j) : Fld 4))
      (fun a b => dot_comm _ _) dot_last
    refine Eq.trans (congrArg (fun x => gramU M x a b) (funext fun h => ?_))
      (congrFun (congrFun e a) b)
    exact (aeval_X _ _).trans (sum_values M (fun a b => dot_comm _ _) h)
  · exact List.count_eq_zero.2 fun h1 => hb ⟨⟨b.val, hτ _ h1⟩, rfl⟩
  · have h : ∀ i : Fin 13, swapLines (swapLines i) = i := by decide
    exact ⟨swapLines ⟨a, hD a ha⟩, congrArg Fin.val (h _)⟩

/-! ### The three families -/

/-- The momenta `r` and `l` are exchanged. -/
def swapR : Fin 5 → Fin 5 := ![0, 1, 3, 2, 4]

theorem map_gramF {R S : Type*} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    (f : R →ₐ[ℝ] S) (F : Fin 3) (M : ℝ) (x : Fin 14 → R) (a b : Fin 5) :
    f (gramF F M x a b) = gramF F M (fun i => f (x i)) a b := by
  fin_cases F <;> fin_cases a <;> fin_cases b <;> simp [gramF]

/-- The number of each line of the union in a family. -/
def renumbered (F : Fin 3) (D : List ℕ) : List ℕ := D.map fun a => (renumber F).getD a 14

section Values

variable {R : Type*} [Field R] [CharZero R] [Algebra ℝ R]

/-- The values of the variables of the family `5` at the scalar products `G`. -/
def values5 (M : ℝ) (G : Fin 5 → Fin 5 → R) : Fin 14 → R :=
  ![G 0 0, G 0 0 - 2 * G 0 1 + G 1 1, G 1 1, G 2 2, G 2 2 + 2 * G 2 4 + G 4 4 + 1,
    G 0 0 + 2 * G 0 2 + 2 * G 0 4 + G 2 2 + 2 * G 2 4 + G 4 4 + 1,
    G 1 1 + 2 * G 1 2 + 2 * G 1 4 + G 2 2 + 2 * G 2 4 + G 4 4 + 1, G 1 1 + 2 * G 1 4 + G 4 4 + 1,
    G 3 3 + algebraMap ℝ R M ^ 2, G 0 0 + 2 * G 0 3 + G 3 3 + algebraMap ℝ R M ^ 2,
    G 1 1 + 2 * G 1 3 + G 3 3 + algebraMap ℝ R M ^ 2, G 0 4, G 3 4, G 2 3]

theorem sum_values5 (M : ℝ) {G : Fin 5 → Fin 5 → R} (hG : ∀ a b, G a b = G b a) (h : Fin 14) :
    ∑ a : Fin 5, ∑ b : Fin 5, algebraMap ℝ R ((Families.sec5.form 4 (M ^ 2)).B h a b) * G a b +
      algebraMap ℝ R ((Families.sec5.form 4 (M ^ 2)).m h) = values5 M G h := by
  have s0 := hG 1 0
  have s1 := hG 2 0
  have s2 := hG 3 0
  have s3 := hG 4 0
  have s4 := hG 2 1
  have s5 := hG 3 1
  have s6 := hG 4 1
  have s7 := hG 3 2
  have s8 := hG 4 2
  have s9 := hG 4 3
  have h2 : algebraMap ℝ R 2 = 2 := map_ofNat _ 2
  change ∑ a : Fin 5, ∑ b : Fin 5, algebraMap ℝ R (((Families.sec5.var h).mat a b : ℝ) / 2) *
    G a b + algebraMap ℝ R ((Families.sec5.var h).a + (Families.sec5.var h).b * M ^ 2) = _
  fin_cases h <;>
    simp [values5, Families.sec5, Sec.var, Var.mat, Fin.sum_univ_five, s0, s1, s2, s3, s4, s5,
      s6, s7, s8, s9, h2] <;> ring

theorem gramF_values5 (M : ℝ) {G : Fin 5 → Fin 5 → R} (hG : ∀ a b, G a b = G b a)
    (h4 : G 4 4 = -1) : gramF 0 M (values5 M G) = G := by
  have s0 := hG 1 0
  have s1 := hG 2 0
  have s2 := hG 3 0
  have s3 := hG 4 0
  have s4 := hG 2 1
  have s5 := hG 3 1
  have s6 := hG 4 1
  have s7 := hG 3 2
  have s8 := hG 4 2
  have s9 := hG 4 3
  have h2 : algebraMap ℝ R 2 = 2 := map_ofNat _ 2
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp [gramF, values5, h4, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, h2] <;> ring

/-- The values of the variables of the family `6` at the scalar products `G`. -/
def values6 (M : ℝ) (G : Fin 5 → Fin 5 → R) : Fin 14 → R :=
  ![G 0 0, G 0 0 - 2 * G 0 1 + G 1 1, G 1 1, G 2 2, G 2 2 + 2 * G 2 4 + G 4 4 + 1,
    G 0 0 + 2 * G 0 2 + 2 * G 0 4 + G 2 2 + 2 * G 2 4 + G 4 4 + 1, G 0 0 + 2 * G 0 4 + G 4 4 + 1,
    G 1 1 + 2 * G 1 4 + G 4 4 + 1, G 3 3 + algebraMap ℝ R M ^ 2,
    G 0 0 + 2 * G 0 3 + G 3 3 + algebraMap ℝ R M ^ 2,
    G 1 1 + 2 * G 1 3 + G 3 3 + algebraMap ℝ R M ^ 2, G 3 4, G 1 2, G 2 3]

theorem sum_values6 (M : ℝ) {G : Fin 5 → Fin 5 → R} (hG : ∀ a b, G a b = G b a) (h : Fin 14) :
    ∑ a : Fin 5, ∑ b : Fin 5, algebraMap ℝ R ((Families.sec6.form 4 (M ^ 2)).B h a b) * G a b +
      algebraMap ℝ R ((Families.sec6.form 4 (M ^ 2)).m h) = values6 M G h := by
  have s0 := hG 1 0
  have s1 := hG 2 0
  have s2 := hG 3 0
  have s3 := hG 4 0
  have s4 := hG 2 1
  have s5 := hG 3 1
  have s6 := hG 4 1
  have s7 := hG 3 2
  have s8 := hG 4 2
  have s9 := hG 4 3
  have h2 : algebraMap ℝ R 2 = 2 := map_ofNat _ 2
  change ∑ a : Fin 5, ∑ b : Fin 5, algebraMap ℝ R (((Families.sec6.var h).mat a b : ℝ) / 2) *
    G a b + algebraMap ℝ R ((Families.sec6.var h).a + (Families.sec6.var h).b * M ^ 2) = _
  fin_cases h <;>
    simp [values6, Families.sec6, Sec.var, Var.mat, Fin.sum_univ_five, s0, s1, s2, s3, s4, s5,
      s6, s7, s8, s9, h2] <;> ring

theorem gramF_values6 (M : ℝ) {G : Fin 5 → Fin 5 → R} (hG : ∀ a b, G a b = G b a)
    (h4 : G 4 4 = -1) : gramF 1 M (values6 M G) = G := by
  have s0 := hG 1 0
  have s1 := hG 2 0
  have s2 := hG 3 0
  have s3 := hG 4 0
  have s4 := hG 2 1
  have s5 := hG 3 1
  have s6 := hG 4 1
  have s7 := hG 3 2
  have s8 := hG 4 2
  have s9 := hG 4 3
  have h2 : algebraMap ℝ R 2 = 2 := map_ofNat _ 2
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp [gramF, values6, h4, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, h2] <;> ring

/-- The values of the variables of the family `7` at the scalar products `G`. -/
def values7 (M : ℝ) (G : Fin 5 → Fin 5 → R) : Fin 14 → R :=
  ![G 0 0, G 0 0 - 2 * G 0 1 + G 1 1, G 1 1, G 2 2, G 0 0 + 2 * G 0 4 + G 4 4 + 1,
    G 0 0 + 2 * G 0 2 + 2 * G 0 4 + G 2 2 + 2 * G 2 4 + G 4 4 + 1,
    G 1 1 + 2 * G 1 2 + 2 * G 1 4 + G 2 2 + 2 * G 2 4 + G 4 4 + 1, G 1 1 + 2 * G 1 4 + G 4 4 + 1,
    G 3 3 + algebraMap ℝ R M ^ 2, G 0 0 + 2 * G 0 3 + G 3 3 + algebraMap ℝ R M ^ 2,
    G 1 1 + 2 * G 1 3 + G 3 3 + algebraMap ℝ R M ^ 2, G 2 4, G 3 4, G 2 3]

theorem sum_values7 (M : ℝ) {G : Fin 5 → Fin 5 → R} (hG : ∀ a b, G a b = G b a) (h : Fin 14) :
    ∑ a : Fin 5, ∑ b : Fin 5, algebraMap ℝ R ((Families.sec7.form 4 (M ^ 2)).B h a b) * G a b +
      algebraMap ℝ R ((Families.sec7.form 4 (M ^ 2)).m h) = values7 M G h := by
  have s0 := hG 1 0
  have s1 := hG 2 0
  have s2 := hG 3 0
  have s3 := hG 4 0
  have s4 := hG 2 1
  have s5 := hG 3 1
  have s6 := hG 4 1
  have s7 := hG 3 2
  have s8 := hG 4 2
  have s9 := hG 4 3
  have h2 : algebraMap ℝ R 2 = 2 := map_ofNat _ 2
  change ∑ a : Fin 5, ∑ b : Fin 5, algebraMap ℝ R (((Families.sec7.var h).mat a b : ℝ) / 2) *
    G a b + algebraMap ℝ R ((Families.sec7.var h).a + (Families.sec7.var h).b * M ^ 2) = _
  fin_cases h <;>
    simp [values7, Families.sec7, Sec.var, Var.mat, Fin.sum_univ_five, s0, s1, s2, s3, s4, s5,
      s6, s7, s8, s9, h2] <;> ring

theorem gramF_values7 (M : ℝ) {G : Fin 5 → Fin 5 → R} (hG : ∀ a b, G a b = G b a)
    (h4 : G 4 4 = -1) : gramF 2 M (values7 M G) = G := by
  have s0 := hG 1 0
  have s1 := hG 2 0
  have s2 := hG 3 0
  have s3 := hG 4 0
  have s4 := hG 2 1
  have s5 := hG 3 1
  have s6 := hG 4 1
  have s7 := hG 3 2
  have s8 := hG 4 2
  have s9 := hG 4 3
  have h2 : algebraMap ℝ R 2 = 2 := map_ofNat _ 2
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp [gramF, values7, h4, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, h2] <;> ring

end Values

/-- The lines of the family `5` in the union. -/
def lines5 : Fin 11 ↪ Fin 13 := ⟨![0, 1, 2, 3, 6, 7, 8, 5, 9, 10, 11], by decide⟩

/-- **Values in the family `5`.** -/
theorem valueF_five {d M : ℝ} (hM : 0 < M) (hd : d ∈ Dims) (τ : List (Factor Mom) × Term)
    (hD : ∀ a ∈ τ.2.den, ∃ i, (lines5 i).val = a)
    (hc : ∀ i : Fin 11, (renumbered 0 τ.2.den).count i.val = τ.2.den.count (lines5 i).val)
    (h0 : ∀ b : Fin 14, 11 ≤ b.val → (renumbered 0 τ.2.den).count b.val = 0) :
    valueF 0 d M τ = valueW d M τ.2.coef (τ.1.map (Factor.on (reorder swapR)))
      (τ.2.word.map (Factor.on (reorder swapR))) τ.2.den := by
  have hs : ∀ a, swapR (swapR a) = a := by decide
  refine transport hM hd (K := 14) (n := 11) (E := Families.sec5.form 4 (M ^ 2))
    (g := Fin.castAddEmb 3) lines5 hs rfl
    (Families.sec5.form_symm 4 (M ^ 2)) (fun i a b => ?_) (fun i => ?_) ?_ (fun a b => ?_)
    τ (k := fun h => (renumbered 0 τ.2.den).count h.val) (fun b hb => h0 b ?_) hD hc
  · have h : ∀ (i : Fin 11) (a b : Fin 5), (Families.sec5.var i).mat (swapR a) (swapR b) =
        2 * (rowU (lines5 i) a * rowU (lines5 i) b) := by decide +kernel
    change ((Families.sec5.var i).mat (swapR a) (swapR b) : ℝ) / 2 = _
    rw [h, lineU, lineU]
    push_cast
    ring
  · have h : ∀ i : Fin 11, (Families.sec5.var i).a = (Unions.secC.var (lines5 i)).a ∧
        (Families.sec5.var i).b = (Unions.secC.var (lines5 i)).b := by decide
    change ((Families.sec5.var i).a : ℝ) + (Families.sec5.var i).b * M ^ 2 = _
    rw [massU, (h i).1, (h i).2]
  · refine ⟨![0, 2, 8, 3], ?_⟩
    have h1 : ∀ a b : Fin 4, rowU (lines5 (![0, 2, 8, 3] a)) b.castSucc =
        if a = b then 1 else 0 := by decide
    have h2 : (of fun k => loopPart (L := 4) (lineU ∘ lines5) (![0, 2, 8, 3] k)) = 1 := by
      ext a b
      change ((rowU (lines5 (![0, 2, 8, 3] a)) b.castSucc : ℤ) : ℝ) = _
      rw [h1, one_apply]
      split_ifs <;> simp
    rw [IsBase, h2, det_one]
    exact one_ne_zero
  · refine (map_gramF _ 0 M _ a b).trans ?_
    have e := gramF_values5 M (G := fun i j => (Frac.dot (swapR i) (swapR j) : Fld 4))
      (fun a b => dot_comm _ _) dot_last
    refine Eq.trans (congrArg (fun x => gramF 0 M x a b) (funext fun h => ?_))
      (congrFun (congrFun e a) b)
    exact (aeval_X _ _).trans (sum_values5 M (fun a b => dot_comm _ _) h)
  · by_contra h
    exact hb ⟨⟨b.val, by omega⟩, rfl⟩

/-- The lines of the family `6` in the union. -/
def lines6 : Fin 11 ↪ Fin 13 := ⟨![0, 1, 2, 3, 6, 7, 4, 5, 9, 10, 11], by decide⟩

/-- **Values in the family `6`.** -/
theorem valueF_six {d M : ℝ} (hM : 0 < M) (hd : d ∈ Dims) (τ : List (Factor Mom) × Term)
    (hD : ∀ a ∈ τ.2.den, ∃ i, (lines6 i).val = a)
    (hc : ∀ i : Fin 11, (renumbered 1 τ.2.den).count i.val = τ.2.den.count (lines6 i).val)
    (h0 : ∀ b : Fin 14, 11 ≤ b.val → (renumbered 1 τ.2.den).count b.val = 0) :
    valueF 1 d M τ = valueW d M τ.2.coef (τ.1.map (Factor.on (reorder swapR)))
      (τ.2.word.map (Factor.on (reorder swapR))) τ.2.den := by
  have hs : ∀ a, swapR (swapR a) = a := by decide
  refine transport hM hd (K := 14) (n := 11) (E := Families.sec6.form 4 (M ^ 2))
    (g := Fin.castAddEmb 3) lines6 hs rfl
    (Families.sec6.form_symm 4 (M ^ 2)) (fun i a b => ?_) (fun i => ?_) ?_ (fun a b => ?_)
    τ (k := fun h => (renumbered 1 τ.2.den).count h.val) (fun b hb => h0 b ?_) hD hc
  · have h : ∀ (i : Fin 11) (a b : Fin 5), (Families.sec6.var i).mat (swapR a) (swapR b) =
        2 * (rowU (lines6 i) a * rowU (lines6 i) b) := by decide +kernel
    change ((Families.sec6.var i).mat (swapR a) (swapR b) : ℝ) / 2 = _
    rw [h, lineU, lineU]
    push_cast
    ring
  · have h : ∀ i : Fin 11, (Families.sec6.var i).a = (Unions.secC.var (lines6 i)).a ∧
        (Families.sec6.var i).b = (Unions.secC.var (lines6 i)).b := by decide
    change ((Families.sec6.var i).a : ℝ) + (Families.sec6.var i).b * M ^ 2 = _
    rw [massU, (h i).1, (h i).2]
  · refine ⟨![0, 2, 8, 3], ?_⟩
    have h1 : ∀ a b : Fin 4, rowU (lines6 (![0, 2, 8, 3] a)) b.castSucc =
        if a = b then 1 else 0 := by decide
    have h2 : (of fun k => loopPart (L := 4) (lineU ∘ lines6) (![0, 2, 8, 3] k)) = 1 := by
      ext a b
      change ((rowU (lines6 (![0, 2, 8, 3] a)) b.castSucc : ℤ) : ℝ) = _
      rw [h1, one_apply]
      split_ifs <;> simp
    rw [IsBase, h2, det_one]
    exact one_ne_zero
  · refine (map_gramF _ 1 M _ a b).trans ?_
    have e := gramF_values6 M (G := fun i j => (Frac.dot (swapR i) (swapR j) : Fld 4))
      (fun a b => dot_comm _ _) dot_last
    refine Eq.trans (congrArg (fun x => gramF 1 M x a b) (funext fun h => ?_))
      (congrFun (congrFun e a) b)
    exact (aeval_X _ _).trans (sum_values6 M (fun a b => dot_comm _ _) h)
  · by_contra h
    exact hb ⟨⟨b.val, by omega⟩, rfl⟩

/-- The lines of the family `7` in the union. -/
def lines7 : Fin 11 ↪ Fin 13 := ⟨![0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 11], by decide⟩

/-- **Values in the family `7`.** -/
theorem valueF_seven {d M : ℝ} (hM : 0 < M) (hd : d ∈ Dims) (τ : List (Factor Mom) × Term)
    (hD : ∀ a ∈ τ.2.den, ∃ i, (lines7 i).val = a)
    (hc : ∀ i : Fin 11, (renumbered 2 τ.2.den).count i.val = τ.2.den.count (lines7 i).val)
    (h0 : ∀ b : Fin 14, 11 ≤ b.val → (renumbered 2 τ.2.den).count b.val = 0) :
    valueF 2 d M τ = valueW d M τ.2.coef (τ.1.map (Factor.on (reorder swapR)))
      (τ.2.word.map (Factor.on (reorder swapR))) τ.2.den := by
  have hs : ∀ a, swapR (swapR a) = a := by decide
  refine transport hM hd (K := 14) (n := 11) (E := Families.sec7.form 4 (M ^ 2))
    (g := Fin.castAddEmb 3) lines7 hs rfl
    (Families.sec7.form_symm 4 (M ^ 2)) (fun i a b => ?_) (fun i => ?_) ?_ (fun a b => ?_)
    τ (k := fun h => (renumbered 2 τ.2.den).count h.val) (fun b hb => h0 b ?_) hD hc
  · have h : ∀ (i : Fin 11) (a b : Fin 5), (Families.sec7.var i).mat (swapR a) (swapR b) =
        2 * (rowU (lines7 i) a * rowU (lines7 i) b) := by decide +kernel
    change ((Families.sec7.var i).mat (swapR a) (swapR b) : ℝ) / 2 = _
    rw [h, lineU, lineU]
    push_cast
    ring
  · have h : ∀ i : Fin 11, (Families.sec7.var i).a = (Unions.secC.var (lines7 i)).a ∧
        (Families.sec7.var i).b = (Unions.secC.var (lines7 i)).b := by decide
    change ((Families.sec7.var i).a : ℝ) + (Families.sec7.var i).b * M ^ 2 = _
    rw [massU, (h i).1, (h i).2]
  · refine ⟨![0, 2, 8, 3], ?_⟩
    have h1 : ∀ a b : Fin 4, rowU (lines7 (![0, 2, 8, 3] a)) b.castSucc =
        if a = b then 1 else 0 := by decide
    have h2 : (of fun k => loopPart (L := 4) (lineU ∘ lines7) (![0, 2, 8, 3] k)) = 1 := by
      ext a b
      change ((rowU (lines7 (![0, 2, 8, 3] a)) b.castSucc : ℤ) : ℝ) = _
      rw [h1, one_apply]
      split_ifs <;> simp
    rw [IsBase, h2, det_one]
    exact one_ne_zero
  · refine (map_gramF _ 2 M _ a b).trans ?_
    have e := gramF_values7 M (G := fun i j => (Frac.dot (swapR i) (swapR j) : Fld 4))
      (fun a b => dot_comm _ _) dot_last
    refine Eq.trans (congrArg (fun x => gramF 2 M x a b) (funext fun h => ?_))
      (congrFun (congrFun e a) b)
    exact (aeval_X _ _).trans (sum_values7 M (fun a b => dot_comm _ _) h)
  · by_contra h
    exact hb ⟨⟨b.val, by omega⟩, rfl⟩

end QED.FourLoop.LoopC

end
