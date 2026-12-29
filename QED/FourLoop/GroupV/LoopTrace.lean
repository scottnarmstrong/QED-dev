/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.LoopClifford
public import QED.FourLoop.GroupV.Words
public import QED.DimReg.NumExps
public import Mathlib.Algebra.Polynomial.Roots

/-!
# The trace of a word in the variables of a Gaussian integral

The numerator of a word is written with loop momenta: each line has the numerator of its momentum,
and the scalar products of the momenta are linear in the variables of a `GaussForm` (`IsDotTable`).
This makes the trace a polynomial in these variables (`loopTrace`). A variable is inserted into the
Gaussian by a derivative in its parameter. The result is Wick's rule as in `traceMoment`, in every
real dimension (`sum_insPow_loopTrace`), and the Gaussian is the weight of the word
(`gauss_eq_gaussianWeight`).

The loop momenta are minus the momenta of the photons, so that all coefficients are `0` or `1`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.F3cJet QED.DimReg.FormalTrace Matrix MvPolynomial
open QED.FourLoop.ProperTime (pairings)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

section PhotonMomenta

variable {n : ℕ} (v : List (Point n))

/-- The momentum of line `e`: the loop momenta, then the external momentum. -/
def lineCoefficients (e : Fin (lineCount v)) : Fin (n + 1) → ℝ := Fin.snoc (lineVector v e) 1

/-- A multiple of the external momentum as a vector of all momenta. -/
def liftFactor : Factor ℝ → Factor (Fin (n + 1) → ℝ)
  | .prop x => .prop (Pi.single (Fin.last n) x)
  | .site (.vec x) => .site (.vec (Pi.single (Fin.last n) x))
  | .site (.idx q) => .site (.idx q)

/-- The word with loop momenta, outgoing end first. Compare `string`. -/
def loopFactors (pr ki : Letter ℝ) : List (Factor (Fin (n + 1) → ℝ)) :=
  (List.ofFn fun k : Fin v.length =>
    (if h : k.val < lineCount v then [.prop (lineCoefficients v ⟨k.val, h⟩)] else []) ++
        (pointFactors pr ki (v.get k)).map liftFactor).reverse.flatten

/-- The quadratic form of all momenta. -/
def momentumForm (t : Fin n → ℝ) (s : Fin (lineCount v) → ℝ) : Matrix (Fin (n + 1)) (Fin (n +
    1)) ℝ :=
  ∑ i, photonTime v t i • Matrix.single i.castSucc i.castSucc 1 + ∑ e,
      s e • Matrix.vecMulVec (lineCoefficients v e) (lineCoefficients v e)

/-- Every index of the trace occurs twice, and its name is not one of the names for pairs of lines.
-/
def HasPairedIndices (F : List (Factor ℝ)) (pr ki : Letter ℝ) : Prop :=
  (∀ i, v.count (.photon i) = 0 ∨ v.count (.photon i) = 2) ∧
  ∀ q, countF q (F ++ v.flatMap (pointFactors pr ki)) = 0 ∨ countF q (F ++
      v.flatMap (pointFactors pr ki)) = 2 ∧ q < 2 + n

end PhotonMomenta

/-- **`D` expresses the scalar products** by the variables of `E`, for the external square `-1`. -/
def IsDotTable {L K : ℕ} (E : GaussForm L K) (D : Fin (L + 1) → Fin (L + 1) →
    MvPolynomial (Fin K) ℝ) : Prop :=
  ∀ i j, ∃ (c : Fin K → ℝ) (g : ℝ),
    symProd (Pi.single i 1) (Pi.single j 1) = ∑ b, c b • E.B b + g • extSq L ∧
    D i j = MvPolynomial.C (-g - ∑ b, c b * E.m b) + ∑ b, MvPolynomial.C (c b) * MvPolynomial.X b

/-- The scalar product of two vectors. -/
def dotPoly {L K : ℕ} (D : Fin (L + 1) → Fin (L + 1) → MvPolynomial (Fin K) ℝ) (a b : Fin (L + 1) →
    ℝ) :
    MvPolynomial (Fin K) ℝ := ∑ i, ∑ j, MvPolynomial.C (a i * b j) * D i j

/-- **The trace of a word as a polynomial** in the variables of the host. -/
def loopTrace {L K : ℕ} (D : Fin (L + 1) → Fin (L + 1) → MvPolynomial (Fin K) ℝ) (d : ℝ) (v :
    List (Point L))
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) : MvPolynomial (Fin K) ℝ :=
  wordTrace (MvPolynomial.C d) (dotPoly D) 1 (F.map liftFactor ++ loopFactors v pr ki)

section Form

variable {n : ℕ} (v : List (Point n)) (t : Fin n → ℝ) (s : Fin (lineCount v) → ℝ)

/-- The loop block of the form of the word. -/
theorem loopBlock_momentumForm : loopBlock (momentumForm v t s) = gram v t s := by
  classical
  ext i j
  simp only [loopBlock, Matrix.submatrix_apply, momentumForm, gram, Matrix.add_apply,
      Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, lineCoefficients, Fin.snoc_castSucc]
  congr 1
  by_cases h : i = j
  · subst j
    simp [Matrix.single, Fin.castSucc_inj, eq_comm]
  · rw [Matrix.diagonal_apply_ne _ h, Finset.sum_eq_zero]
    intro k _
    rw [Matrix.single_apply_of_ne, smul_zero]
    exact fun hk => h (Fin.castSucc_inj.mp (hk.1.symm.trans hk.2))

/-- The external column restricted to the loop momenta. -/
private theorem momentumForm_column : (fun i : Fin n =>
    momentumForm v t s i.castSucc (Fin.last n)) = source v s := by
  funext i
  simp [momentumForm, source, Matrix.sum_apply, Fin.castSucc_ne_last,
    Matrix.vecMulVec_apply, lineCoefficients, Finset.sum_apply]

/-- Each line carries one copy of the external momentum. -/
private theorem momentumForm_last : momentumForm v t s (Fin.last n) (Fin.last n) = ∑ e, s e := by
  simp [momentumForm, Matrix.sum_apply, Fin.castSucc_ne_last,
    Matrix.vecMulVec_apply, lineCoefficients]

end Form

/-- **The Gaussian of the host is the weight of the word**, if the parameters of the host give the
quadratic form of the word and its total length. -/
theorem gauss_eq_gaussianWeight {L K : ℕ} (E : GaussForm L K) (v : List (Point L)) (d : ℝ)
    {t : Fin L → ℝ} {s : Fin (lineCount v) → ℝ} {y : Fin K → ℝ} (hQ : E.Q y = momentumForm v t s)
    (hm : ∑ b, y b * E.m b = ∑ e, s e) :
    E.gauss d (-1) y = gaussianWeight v d t 1 s := by
  rw [GaussForm.gauss, hQ, loopBlock_momentumForm, hm, schur, loopBlock_momentumForm,
    momentumForm_column, momentumForm_last, gaussianWeight, exponent, gramInv]
  congr 1
  congr 1
  ring

section ScalarProducts

variable {L K : ℕ}

/-- The host variables evaluate each entry of `D` to its scalar product. -/
private theorem eval_dots (E : GaussForm L K) {D} (hD : IsDotTable E D)
    (G : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) (hG : G.IsSymm)
    (hLast : G (Fin.last L) (Fin.last L) = -1) (i j : Fin (L + 1)) :
    aeval (fun b => formValue G (E.B b) + (E.m b : ℂ)) (D i j) = G i j := by
  obtain ⟨c, g, hForm, hPoly⟩ := hD i j
  have he := congrArg (formValue G) hForm
  rw [formValue_symProd G hG, map_add, map_sum, map_smul, extSq, formValue_single, hLast] at he
  simp only [map_smul, Complex.real_smul] at he
  rw [hPoly, map_add, aeval_C, map_sum, he]
  simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    Complex.real_smul, mul_one, mul_add, Finset.sum_add_distrib]
  push_cast
  ring

/-- Substituting the host variables evaluates the trace at the actual scalar products. -/
private theorem eval_loopTrace (E : GaussForm L K) {D} (hD : IsDotTable E D)
    (G : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) (hG : G.IsSymm)
    (hLast : G (Fin.last L) (Fin.last L) = -1) (d : ℝ) (v : List (Point L))
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) :
    aeval (fun b => formValue G (E.B b) + (E.m b : ℂ)) (loopTrace D d v F pr ki) =
      wordTrace (d : ℂ) (fun a b => ∑ i, ∑ j, (a i * b j : ℝ) * G i j) 1
        (F.map liftFactor ++ loopFactors v pr ki) := by
  let f : MvPolynomial (Fin K) ℝ →+* ℂ :=
    (aeval (fun b => formValue G (E.B b) + (E.m b : ℂ))).toRingHom
  change f (loopTrace D d v F pr ki) = _
  rw [loopTrace, map_wordTrace f]
  simp [f, dotPoly, eval_dots E hD G hG hLast, Algebra.algebraMap_eq_smul_one, Complex.real_smul]

end ScalarProducts

section ScheduledWord

variable {L : ℕ}

/-- The ordered word with one position marked for each line numerator. -/
private def wordSchedule (v : List (Point L)) (F : List (Factor ℝ)) (pr ki : Letter ℝ) :
    List (Fin (lineCount v) ⊕ Factor ℝ) :=
  F.map Sum.inr ++ (List.ofFn fun k : Fin v.length =>
    (if h : k.val < lineCount v then [Sum.inl ⟨k.val, h⟩] else []) ++
      (pointFactors pr ki (v.get k)).map Sum.inr).reverse.flatten

/-- Filling the scheduled line positions leaves the original order of the factors. -/
private theorem map_wordSchedule {B : Type} (v : List (Point L)) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) (f : Fin (lineCount v) → B) (g : Factor ℝ → B) :
    (wordSchedule v F pr ki).map (Sum.elim f g) =
      F.map g ++ (List.ofFn fun k : Fin v.length =>
        (if h : k.val < lineCount v then [f ⟨k.val, h⟩] else []) ++
          (pointFactors pr ki (v.get k)).map g).reverse.flatten := by
  simp only [wordSchedule, List.map_append, List.map_map, List.map_flatten, List.map_reverse,
    List.map_ofFn, Function.comp_def, Sum.elim_inr]
  congr 1
  apply congrArg (fun l : List (List B) => l.reverse.flatten)
  apply congrArg List.ofFn
  funext k
  split_ifs <;> simp

/-- The eligible positions in the list of points are exactly the lines. -/
private theorem sum_linePositions (v : List (Point L)) (f : Fin (lineCount v) → ℕ) :
    (∑ k : Fin v.length, if h : k.val < lineCount v then f ⟨k.val, h⟩ else 0) = ∑ e, f e := by
  let S := Finset.univ.filter (fun k : Fin v.length => k.val < lineCount v)
  have hS (k : Fin v.length) : k ∈ S ↔ k.val < lineCount v := by simp [S]
  conv_lhs => rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk =>
    dite_eq_right (fun h => hk ((hS k).2 h)))]
  refine Finset.sum_bij (fun k hk => (⟨k.val, (hS k).1 hk⟩ : Fin (lineCount v)))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro i hi j hj hij
    exact Fin.ext (congrArg (fun n : Fin (lineCount v) => n.val) hij)
  · intro e _
    let k : Fin v.length := Fin.castLE (Nat.sub_le _ _) e
    exact ⟨k, (hS k).2 e.isLt, rfl⟩
  · intro k hk
    exact dite_eq_left ((hS k).1 hk)

/-- Counting in the scheduled word counts each line once and each fixed factor at its site. -/
private theorem countP_wordSchedule (v : List (Point L)) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (p : Fin (lineCount v) ⊕ Factor ℝ → Bool) :
    (wordSchedule v F pr ki).countP p =
      (∑ e : Fin (lineCount v), if p (.inl e) then 1 else 0) +
      (F ++ v.flatMap (pointFactors pr ki)).countP (p ∘ Sum.inr) := by
  simp only [wordSchedule, List.countP_append, List.countP_map, List.countP_flatten,
    List.countP_flatMap, List.map_reverse, List.map_ofFn, List.sum_reverse]
  have hTerm (k : Fin v.length) :
      (((if h : k.val < lineCount v then [Sum.inl (⟨k.val, h⟩ : Fin (lineCount v))] else []) ++
        (pointFactors pr ki (v.get k)).map Sum.inr).countP p) =
        (if h : k.val < lineCount v then (if p (.inl ⟨k.val, h⟩) then 1 else 0) else 0) +
          (pointFactors pr ki (v.get k)).countP (p ∘ Sum.inr) := by
    simp only [List.countP_append, List.countP_map]
    split_ifs <;> simp_all
  simp only [Function.comp_apply, Fin.sum_ofFn, hTerm, Finset.sum_add_distrib]
  rw [sum_linePositions v (fun e => if p (.inl e) then 1 else 0)]
  have hSite : (∑ k : Fin v.length, (pointFactors pr ki (v.get k)).countP (p ∘ Sum.inr)) =
      (v.map fun z => (pointFactors pr ki z).countP (p ∘ Sum.inr)).sum := by
    rw [← Fin.sum_ofFn]
    have hMap := congrArg (List.map (fun z =>
        (pointFactors pr ki z).countP (p ∘ Sum.inr))) (List.ofFn_get v)
    simp only [List.map_ofFn, Function.comp_def] at hMap
    exact congrArg List.sum hMap
  rw [hSite]
  simp only [Function.comp_def]
  omega

/-- Ordered multiplication is linear in a marked factor at its sole occurrence. -/
private theorem product_update {J E B : Type} [DecidableEq J] [Ring B] [Algebra ℂ B]
    [AddCommGroup E] [Module ℂ E] (f : J → E →ₗ[ℂ] B) (w : List (J ⊕ B))
    (u : J → E) (i : J) (hi : w.countP (Sum.elim (fun j => decide (j = i)) (fun _ => false)) = 1) :
    ∃ a b : B, ∀ x, (w.map (Sum.elim (fun j => f j (Function.update u i x j)) id)).prod =
      a * f i x * b := by
  let p : J ⊕ B → Bool := Sum.elim (fun j => decide (j = i)) (fun _ => false)
  change w.countP p = 1 at hi
  have hpt (z : J ⊕ B) : p z ↔ z = .inl i := by cases z <;> simp [p]
  have hm : (Sum.inl i : J ⊕ B) ∈ w := by
    by_contra h
    have hz : w.countP p = 0 := List.countP_eq_zero.2 (fun z hz he => h ((hpt z).1 he ▸ hz))
    omega
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
  have hZero : (a ++ b).countP p = 0 := by
    simp only [List.countP_append, List.countP_cons, p, Sum.elim_inl, decide_true, ite_true] at hi ⊢
    omega
  have hOff (l : List (J ⊕ B)) (hl : ∀ x ∈ l, x ∈ a ++ b) (x : E) :
      l.map (Sum.elim (fun j => f j (Function.update u i x j)) id) =
        l.map (Sum.elim (fun j => f j (u j)) id) := by
    refine List.map_congr_left fun z hz => ?_
    cases z with
    | inr z => rfl
    | inl j =>
      have hji : j ≠ i := fun h => by
        subst j
        exact (List.countP_eq_zero.1 hZero _ (hl _ hz)) ((hpt _).2 rfl)
      simp [Function.update_of_ne hji]
  refine ⟨(a.map (Sum.elim (fun j => f j (u j)) id)).prod,
    (b.map (Sum.elim (fun j => f j (u j)) id)).prod, fun x => ?_⟩
  simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons, Sum.elim_inl,
    Function.update_self, ← mul_assoc]
  rw [hOff a (fun z hz => List.mem_append_left b hz), hOff b (fun z hz =>
      List.mem_append_right a hz)]

/-- The ordered product followed by a linear functional is multilinear in the line factors. -/
private def multilinear_schedule {E B : Type} [Ring B] [Algebra ℂ B] [AddCommGroup E] [Module ℂ E]
    (v : List (Point L)) (F : List (Factor ℝ)) (pr ki : Letter ℝ) (g : Factor ℝ → B)
    (f : Fin (lineCount v) → E →ₗ[ℂ] B) (τ : B →ₗ[ℂ] ℂ) :
    MultilinearMap ℂ (fun _ : Fin (lineCount v) => E) ℂ where
  toFun u := τ ((wordSchedule v F pr ki).map (Sum.elim (fun j => f j (u j)) g)).prod
  map_update_add' {dec} u i x y := by
    let w := (wordSchedule v F pr ki).map (Sum.map id g)
    have h : w.countP (Sum.elim (fun j => decide (j = i)) (fun _ => false)) = 1 := by
      simp only [w, List.countP_map, countP_wordSchedule]
      simp [Function.comp_def, Finset.sum_ite_eq']
    obtain ⟨a, b, hab⟩ := product_update f w u i h
    simp only [w, List.map_map, Sum.elim_comp_map, Function.comp_id, Function.id_comp] at hab
    simp [hab, mul_add, add_mul]
  map_update_smul' {dec} u i c x := by
    let w := (wordSchedule v F pr ki).map (Sum.map id g)
    have h : w.countP (Sum.elim (fun j => decide (j = i)) (fun _ => false)) = 1 := by
      simp only [w, List.countP_map, countP_wordSchedule]
      simp [Function.comp_def, Finset.sum_ite_eq']
    obtain ⟨a, b, hab⟩ := product_update f w u i h
    simp only [w, List.map_map, Sum.elim_comp_map, Function.comp_id, Function.id_comp] at hab
    simp [hab]

end ScheduledWord

section LineMomenta

open Complex MeasureTheory QED.ChainProof.SetDModel QED.Integration.LoopWick

variable {L N : ℕ}

/-- The spacetime vector associated with a combination of the loop and external momenta. -/
def momentumVector (μ₀ : Fin N) (z : Fin L × Fin N → ℂ)
    (a : Fin (L + 1) → ℝ) (μ : Fin N) : ℂ :=
  ∑ i, (a i : ℂ) * complexMomentumCoordinates μ₀ z i μ

/-- A multiple of the external momentum in its chosen coordinate direction. -/
private def externalVector (μ₀ : Fin N) (r : ℝ) (μ : Fin N) : ℂ :=
  (r : ℂ) * (Pi.single μ₀ Complex.I : Fin N → ℂ) μ

private theorem momentumVector_single_last (μ₀ : Fin N) (z : Fin L × Fin N → ℂ) (r : ℝ) :
    momentumVector μ₀ z (Pi.single (Fin.last L) r) = externalVector μ₀ r := by
  funext μ
  unfold momentumVector externalVector
  rw [Finset.sum_eq_single (Fin.last L)]
  · simp only [Pi.single_eq_same, complexMomentumCoordinates, Fin.snoc_last]
  · intro i _ hi
    simp [hi]
  · simp

/-- The scalar products computed with the Gram matrix agree with the coordinate dot products. -/
theorem momentumVector_dot (μ₀ : Fin N) (z : Fin L × Fin N → ℂ)
    (a b : Fin (L + 1) → ℝ) :
    (∑ i, ∑ j, (a i * b j : ℝ) * complexMomentumGram μ₀ z i j) =
      dot (momentumVector μ₀ z a) (momentumVector μ₀ z b) := by
  simp only [dot, momentumVector, complexMomentumGram, Matrix.of_apply, ofReal_mul,
    Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The host trace evaluated on the momentum coordinates. -/
theorem eval_loopTrace_momenta {K : ℕ} (E : GaussForm L K) {D} (hD : IsDotTable E D)
    (μ₀ : Fin N) (z : Fin L × Fin N → ℂ) (d : ℝ) (v : List (Point L))
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) :
    aeval (fun b => complexHostLine E μ₀ b z) (loopTrace D d v F pr ki) =
      wordTrace (d : ℂ) (fun a b => dot (momentumVector μ₀ z a) (momentumVector μ₀ z b)) 1
        (F.map liftFactor ++ loopFactors v pr ki) := by
  unfold complexHostLine
  rw [eval_loopTrace E hD _ (momentumGram_symm μ₀ z) (momentumGram_last μ₀ z)]
  simp_rw [momentumVector_dot]

/-- The real coefficient of one line's fluctuation in one coordinate. -/
private def lineProjection (v : List (Point L)) (e : Fin (lineCount v)) (k : Option (Fin N))
    (i : Fin L × Fin N) : ℝ := if some i.2 = k then lineVector v e i.1 else 0

/-- The constant part of a numerator has no fluctuating coordinates. -/
private theorem lineProjection_none (v : List (Point L)) (e : Fin (lineCount v)) :
    lineProjection v e (none : Option (Fin N)) = 0 := by
  funext i
  simp [lineProjection]

/-- The mass and the mean coordinates of one numerator after the shift. -/
private def lineMeanArgs (v : List (Point L)) (t : Fin L → ℝ) (s : Fin (lineCount v) → ℝ)
    (μ₀ : Fin N) (e : Fin (lineCount v)) : Option (Fin N) → ℂ
  | none => 1
  | some μ => externalVector μ₀ (lineMean v t s e) μ

/-- Resolving a covariance inserts two Clifford axes, each with its numerator sign. -/
private def axisArgs (μ : Fin N) : Option (Fin N) → ℂ := -Pi.single (some μ) 1

/-- In centered coordinates the momentum of a line is its mean plus a real linear fluctuation. -/
private theorem centered_lineCoefficients (v : List (Point L)) (t : Fin L → ℝ) (s :
    Fin (lineCount v) → ℝ)
    (μ₀ μ : Fin N) (e : Fin (lineCount v)) (x : Fin L × Fin N → ℝ) :
    momentumVector μ₀ (fun i => (x i : ℂ) - Complex.I * (imaginaryShift (momentumForm v t s) μ₀ i :
        ℂ))
      (lineCoefficients v e) μ =
    lineMeanArgs v t s μ₀ e (some μ) + ((lineProjection v e (some μ) ⬝ᵥ x : ℝ) : ℂ) := by
  have hpt : (lineProjection v e (some μ) ⬝ᵥ x) = ∑ i, lineVector v e i * x (i, μ) := by
    simp [lineProjection, dotProduct, Fintype.sum_prod_type, ite_mul]
  rw [hpt]
  simp only [momentumVector, Fin.sum_univ_castSucc, complexMomentumCoordinates, lineCoefficients,
    Fin.snoc_castSucc, Fin.snoc_last, ofReal_one, one_mul, lineMeanArgs, externalVector,
    imaginaryShift, loopBlock_momentumForm, show externalCol (momentumForm v t s) =
        source v s from momentumForm_column v t s]
  by_cases h : μ = μ₀
  · simp only [h, ite_true, Pi.single_eq_same, lineMean, gramInv, dotProduct, ofReal_sub,
      ofReal_one,
      ofReal_sum, ofReal_mul, mul_sub, Finset.sum_sub_distrib]
    have hEq : (∑ i, (lineVector v e i : ℂ) * (Complex.I * (((gram v t s)⁻¹ *ᵥ source v s) i :
        ℂ))) =
        ∑ i, (lineVector v e i : ℂ) * (((gram v t s)⁻¹ *ᵥ source v s) i : ℂ) * Complex.I :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hEq, ← Finset.sum_mul]
    ring
  · simp [h]

/-- The inverse of a repeated loop form acts separately on each spacetime direction. -/
private theorem solve_lineProjection (v : List (Point L)) (t : Fin L → ℝ) (s : Fin (lineCount v) →
    ℝ)
    (hA : (gram v t s).PosDef) (e : Fin (lineCount v)) (μ : Fin N) (i : Fin L × Fin N) :
    ((blockDiagonal fun _ : Fin N => gram v t s)⁻¹ *ᵥ lineProjection v e (some μ)) i =
      if i.2 = μ then ((gram v t s)⁻¹ *ᵥ lineVector v e) i.1 else 0 := by
  let B := blockDiagonal fun _ : Fin N => gram v t s
  let x (i : Fin L × Fin N) := if i.2 = μ then ((gram v t s)⁻¹ *ᵥ lineVector v e) i.1 else 0
  have hB : B.PosDef := posDef_blockDiagonal_loopWick hA
  have h : B *ᵥ x = lineProjection v e (some μ) := by
    funext j
    obtain ⟨r, ν⟩ := j
    change (blockDiagonal (fun _ : Fin N => gram v t s) *ᵥ x) (r, ν) = _
    rw [blockDiagonal_mulVec_apply_loopWick]
    by_cases hh : ν = μ
    · simp only [x, hh, ite_true, lineProjection]
      have he : gram v t s *ᵥ ((gram v t s)⁻¹ *ᵥ lineVector v e) = lineVector v e := by
        rw [mulVec_mulVec, mul_nonsing_inv _ hA.det_pos.ne'.isUnit, one_mulVec]
      simp [he]
    · simp [x, hh, lineProjection, mulVec, dotProduct]
  change (B⁻¹ *ᵥ lineProjection v e (some μ)) i = x i
  rw [← h, mulVec_mulVec, nonsing_inv_mul _ hB.det_pos.ne'.isUnit, one_mulVec]

/-- Covariance in spacetime coordinates is a loop pairing times the coordinate delta. -/
private theorem lineProjection_cov (v : List (Point L)) (t : Fin L → ℝ) (s : Fin (lineCount v) → ℝ)
    (hA : (gram v t s).PosDef) (e f : Fin (lineCount v)) (i j : Option (Fin N)) :
    (((lineProjection v e i ⬝ᵥ (blockDiagonal fun _ : Fin N => gram v t s)⁻¹ *ᵥ
      lineProjection v f j : ℝ)) : ℂ) / 2 =
      (gramInv v t s (lineVector v e) (lineVector v f) / 2 : ℝ) * ∑ μ : Fin N, axisArgs μ i *
          axisArgs μ j := by
  cases i with
  | none => simp [lineProjection_none, axisArgs, Pi.single_apply]
  | some i =>
    cases j with
    | none => simp [lineProjection_none, axisArgs, Pi.single_apply]
    | some j =>
      simp only [dotProduct, Fintype.sum_prod_type, solve_lineProjection v t s hA,
        lineProjection, Option.some.injEq, axisArgs, Pi.neg_apply, neg_mul_neg, Pi.single_apply]
      by_cases h : i = j
      · subst j
        simp [ite_mul, mul_ite, gramInv, dotProduct, ofReal_div]
      · simp [ite_mul, mul_ite, h, eq_comm]

/-- A real argument in the complex quadratic form has the real quadratic value. -/
theorem centeredDensity_eq_quadratic {ι : Type} [Fintype ι]
    (A : Matrix ι ι ℝ) (x : ι → ℝ) : centeredDensity A x =
      exp (-sdModelGaussianQuadratic A (fun i => (x i : ℂ))) := by
  unfold centeredDensity
  congr 2
  simp only [sdModelGaussianQuadratic, dotProduct, mulVec, ofReal_sum, ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end LineMomenta

section ContractionNames

variable {L : ℕ}

/-- The contracted names already present in the frame and the sites. -/
private def originalNames (v : List (Point L)) (F : List (Factor ℝ)) (pr ki : Letter ℝ) :
    Finset ℕ :=
  (Finset.range (2 + L)).filter fun q => countF q (F ++ v.flatMap (pointFactors pr ki)) = 2

/-- The contraction name introduced for the smaller endpoint of a pair. -/
private def pairName (L : ℕ) {N : ℕ} (e : Fin N) : ℕ := 2 + L + e.val

private theorem pairName_injective (L N : ℕ) : Function.Injective (@pairName L N) := by
  intro e f h
  apply Fin.ext
  dsimp [pairName] at h
  omega

/-- The new names are those associated with the roots of the pairs. -/
private def pairNames (L : ℕ) {N : ℕ} (σ : Equiv.Perm (Fin N)) : Finset ℕ :=
  (pairRoots σ).image (pairName L)

private theorem originalNames_count {v : List (Point L)} {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hClosed : HasPairedIndices v F pr ki) (q : ℕ) :
    countF q (F ++ v.flatMap (pointFactors pr ki)) = if q ∈ originalNames v F pr ki then 2 else 0 :=
        by
  rcases hClosed.2 q with h | ⟨h, hq⟩
  · simp [originalNames, h]
  · simp [originalNames, Finset.mem_range, h, hq]

/-- A Boolean test for the occurrence of one contracted name in a factor. -/
private def hasIndex {V : Type} (q : ℕ) : Factor V → Bool
  | .site (.idx r) => decide (r = q)
  | _ => false

private theorem countF_hasIndex {V : Type} (q : ℕ) (w : List (Factor V)) :
    countF q w = w.countP (hasIndex q) := rfl

private theorem countF_schedule {V : Type} (v : List (Point L)) (F : List (Factor ℝ)) (pr ki :
    Letter ℝ)
    (q : ℕ) (f : Fin (lineCount v) → Factor V) (g : Factor ℝ → Factor V)
    (hg : ∀ z, hasIndex q (g z) = hasIndex q z) :
    countF q ((wordSchedule v F pr ki).map (Sum.elim f g)) =
      (∑ e : Fin (lineCount v), countF q [f e]) + countF q (F ++ v.flatMap (pointFactors pr ki)) :=
          by
  rw [countF_hasIndex, List.countP_map, countP_wordSchedule]
  simp only [Function.comp_apply, Sum.elim_inl, countF_hasIndex, List.countP_cons, List.countP_nil,
      zero_add]
  congr 1
  apply congrArg (fun p => (F ++ v.flatMap (pointFactors pr ki)).countP p)
  exact funext hg

private theorem liftFactor_hasIndex (q : ℕ) (z : Factor ℝ) :
    hasIndex q (liftFactor (n := L) z) = hasIndex q z := by
  rcases z with z | z
  · cases z <;> rfl
  · rfl

/-- The unintegrated word has exactly the original contracted names. -/
private theorem loopWord_count {v : List (Point L)} {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hClosed : HasPairedIndices v F pr ki) (q : ℕ) :
    countF q (F.map liftFactor ++ loopFactors v pr ki) =
        if q ∈ originalNames v F pr ki then 2 else 0 := by
  have hh := countF_schedule v F pr ki q (fun e =>
      Factor.prop (lineCoefficients v e)) liftFactor (liftFactor_hasIndex q)
  rw [map_wordSchedule, originalNames_count hClosed q] at hh
  simpa [loopFactors, countF_hasIndex, hasIndex] using hh

/-- The new name of a pair occurs at its two endpoints. -/
private theorem sum_pairName_count {N : ℕ} (σ : Equiv.Perm (Fin N)) (hσ :
    Function.Involutive σ) (q : ℕ) :
    (∑ e, if σ e = e then 0 else if pairName L (min e (σ e)) = q then 1 else 0) =
      if q ∈ pairNames L σ then 2 else 0 := by
  by_cases hq : q ∈ pairNames L σ
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    have hr' : r < σ r := (Finset.mem_filter.1 hr).2
    have hTerm (e : Fin N) :
        (if σ e = e then 0 else if pairName L (min e (σ e)) = pairName L r then 1 else 0) =
          if min e (σ e) = r then (1 : ℕ) else 0 := by
      simp only [(pairName_injective L N).eq_iff]
      by_cases he : σ e = e
      · have hne : e ≠ r := fun h => by subst e; exact hr'.ne he.symm
        simp [he, hne]
      · simp [he]
    simp_rw [hTerm, ← Finset.sum_filter]
    rw [min_fiber hσ r, ite_eq_left hr'.le, ite_eq_left hq]
    simp [hr'.ne]
  · rw [ite_eq_right hq]
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases he : σ e = e
    · simp [he]
    · have hr := min_mem_pairRoots hσ he
      have hne : pairName L (min e (σ e)) ≠ q := fun h =>
        hq (Finset.mem_image.2 ⟨_, hr, h⟩)
      simp [he, hne]

private theorem disjoint_original_pairNames (v : List (Point L)) (F : List (Factor ℝ)) (pr ki :
    Letter ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) :
    Disjoint (originalNames v F pr ki) (pairNames L σ) := by
  refine Finset.disjoint_left.2 fun q hq hpt => ?_
  have hlt := Finset.mem_range.1 (Finset.mem_filter.1 hq).1
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hpt
  dsimp [pairName] at hlt
  omega

/-- All names in the integrated word occur twice, including the new names of its pairs. -/
private theorem pairedWord_count {v : List (Point L)} {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hClosed : HasPairedIndices v F pr ki) (t : Fin L → ℝ) (s : Fin (lineCount v) → ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) (hσ : Function.Involutive σ) (q : ℕ) :
    countF q (F ++ wordFactors v pr ki t 1 s σ) =
      if q ∈ originalNames v F pr ki ∪ pairNames L σ then 2 else 0 := by
  have h := countF_schedule v F pr ki q (lineNumerator v t 1 s σ) id (fun _ => rfl)
  rw [map_wordSchedule] at h
  simp only [List.map_id] at h
  change countF q (F ++ wordFactors v pr ki t 1 s σ) = _ at h
  rw [h, originalNames_count hClosed]
  have hNumer (e : Fin (lineCount v)) : countF q [lineNumerator v t 1 s σ e] =
      if σ e = e then 0 else if pairName L (min e (σ e)) = q then 1 else 0 := by
    simp only [lineNumerator, countF_hasIndex, List.countP_cons, List.countP_nil, pairName]
    split_ifs <;> simp_all [hasIndex]
  simp_rw [hNumer]
  rw [sum_pairName_count σ hσ]
  simp only [Finset.mem_union]
  have hd := Finset.disjoint_left.1 (disjoint_original_pairNames v F pr ki σ)
  by_cases ho : q ∈ originalNames v F pr ki
  · simp [ho, fun hpt => hd ho hpt]
  · simp [ho]

/-- The finite-dimensional pairing set is the set of involutions on all line positions. -/
private theorem pairings_eq_involutionsOn (N : ℕ) :
    pairings N = involutionsOn (Finset.univ : Finset (Fin N)) := by
  ext σ
  simp [pairings, mem_involutionsOn, Function.Involutive]

private theorem originalNames_of_mem_word {v : List (Point L)} {F : List (Factor ℝ)} {pr ki :
    Letter ℝ}
    (hClosed : HasPairedIndices v F pr ki) {q : ℕ} (h : .site (.idx q) ∈ F ++
        v.flatMap (pointFactors pr ki)) :
    q ∈ originalNames v F pr ki := by
  by_contra hn
  have hCount : countF q (F ++ v.flatMap (pointFactors pr ki)) = 0 := by
    rw [originalNames_count hClosed, ite_eq_right hn]
  rw [countF_hasIndex, List.countP_eq_zero] at hCount
  exact hCount _ h (by simp [hasIndex])

private theorem wordSchedule_mem_inr {v : List (Point L)} {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    {f : Factor ℝ} (h : Sum.inr f ∈ wordSchedule v F pr ki) : f ∈ F ++
        v.flatMap (pointFactors pr ki) := by
  classical
  by_contra hn
  let p : Fin (lineCount v) ⊕ Factor ℝ → Bool := Sum.elim (fun _ => false) (fun z => decide (z = f))
  have h0 : (F ++ v.flatMap (pointFactors pr ki)).countP (p ∘ Sum.inr) = 0 := by
    refine List.countP_eq_zero.2 fun z hz he => hn ?_
    have he' : z = f := of_decide_eq_true he
    exact he' ▸ hz
  have h1 : (wordSchedule v F pr ki).countP p = 0 := by rw [countP_wordSchedule, h0]; simp [p]
  exact List.countP_eq_zero.1 h1 _ h (by simp [p])

end ContractionNames

section WordModel

variable {L N : ℕ}

/-- A letter assignment extended away from the contracted names. -/
private def assignName (μ₀ : Fin N) {Q : Finset ℕ} (a : Q → Fin N) (q : ℕ) : Fin N :=
  if h : q ∈ Q then a ⟨q, h⟩ else μ₀

/-- The Clifford numerator as a linear function of its mass and vector coordinates. -/
private def slotNumerator (N : ℕ) : (Option (Fin N) → ℂ) →ₗ[ℂ] Clifford (Fin N) where
  toFun z := z none • 1 - slash (cliffordAxis (Fin N)) (fun μ => z (some μ))
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, slash, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, slash, smul_sub, Finset.smul_sum, smul_smul,
      RingHom.id_apply]

private theorem slotNumerator_axis (μ : Fin N) :
    slotNumerator N (axisArgs μ) = cliffordAxis (Fin N) μ := by
  simp only [slotNumerator, LinearMap.coe_mk, AddHom.coe_mk, axisArgs, Pi.neg_apply, slash]
  simp [Pi.single_apply, ite_smul]

private theorem slotNumerator_prop (z : Fin N → ℂ) :
    slotNumerator N (fun k => k.elim 1 z) = 1 - slash (cliffordAxis (Fin N)) z := by
  simp [slotNumerator]

/-- The trace with the original contracted names assigned and all line positions left multilinear.
-/
private def wordFunctional (v : List (Point L)) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (μ₀ : Fin N) (a : originalNames v F pr ki → Fin N) :
    MultilinearMap ℂ (fun _ : Fin (lineCount v) => Option (Fin N) → ℂ) ℂ :=
  multilinear_schedule v F pr ki (cliffordFactor (Fin N) (externalVector μ₀) (assignName μ₀ a))
    (fun _ => slotNumerator N) (cliffordTrace (Fin N))

private theorem cliffordFactor_liftFactor (μ₀ : Fin N) (z : Fin L × Fin N → ℂ) (a : ℕ → Fin N)
    (f : Factor ℝ) :
    cliffordFactor (Fin N) (momentumVector μ₀ z) a (liftFactor f) =
      cliffordFactor (Fin N) (externalVector μ₀) a f := by
  rcases f with f | f
  · cases f <;> simp [liftFactor, cliffordFactor, letterVal, momentumVector_single_last]
  · simp [liftFactor, cliffordFactor, momentumVector_single_last]

/-- The pointwise centered loop trace is the sum of its multilinear evaluations. -/
private theorem loopWord_functional {v : List (Point L)} {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hClosed : HasPairedIndices v F pr ki) (t : Fin L → ℝ) (s : Fin (lineCount v) → ℝ) (μ₀ : Fin N)
    (x : Fin L × Fin N → ℝ) :
    let z (i : Fin L × Fin N) := (x i : ℂ) - Complex.I * (imaginaryShift (momentumForm v t s) μ₀ i :
        ℂ)
    wordTrace (N : ℂ) (fun a b => dot (momentumVector μ₀ z a) (momentumVector μ₀ z b)) 1
      (F.map liftFactor ++ loopFactors v pr ki) =
      ∑ a : originalNames v F pr ki → Fin N, wordFunctional v F pr ki μ₀ a
        (fun e k => lineMeanArgs v t s μ₀ e k + ((lineProjection v e k ⬝ᵥ x : ℝ) : ℂ)) := by
  dsimp only
  let z (i : Fin L × Fin N) := (x i : ℂ) - Complex.I * (imaginaryShift (momentumForm v t s) μ₀ i :
      ℂ)
  change wordTrace (N : ℂ) (fun a b => dot (momentumVector μ₀ z a) (momentumVector μ₀ z b)) 1 _ = _
  have hTrace := clifford_wordTrace (Fin N) (momentumVector μ₀ z) μ₀
    (originalNames v F pr ki) _ (loopWord_count hClosed)
  simp only [Fintype.card_fin] at hTrace
  rw [← hTrace]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hSchedule := map_wordSchedule v F pr ki (fun e =>
      Factor.prop (lineCoefficients v e)) liftFactor
  change (wordSchedule v F pr ki).map (Sum.elim (fun e =>
      Factor.prop (lineCoefficients v e)) liftFactor) =
    F.map liftFactor ++ loopFactors v pr ki at hSchedule
  rw [← hSchedule]
  change cliffordTrace (Fin N) ((wordSchedule v F pr ki).map _ |>.map _).prod =
    cliffordTrace (Fin N) ((wordSchedule v F pr ki).map _).prod
  rw [List.map_map]
  apply congrArg (fun w : List (Clifford (Fin N)) => cliffordTrace (Fin N) w.prod)
  refine List.map_congr_left fun z₀ _ => ?_
  cases z₀ with
  | inr f => exact cliffordFactor_liftFactor μ₀ z (assignName μ₀ a) f
  | inl e =>
    change 1 - slash (cliffordAxis (Fin N)) (momentumVector μ₀ z (lineCoefficients v e)) =
      slotNumerator N (fun k => lineMeanArgs v t s μ₀ e k + ((lineProjection v e k ⬝ᵥ x : ℝ) : ℂ))
    rw [← slotNumerator_prop]
    congr 1
    funext k
    cases k with
    | none => simp [lineMeanArgs, lineProjection_none]
    | some μ => exact centered_lineCoefficients v t s μ₀ μ e x

/-- The old names and the pair roots label the full set of names in the integrated word. -/
private def joinedNamesEquiv (v : List (Point L)) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) :
    (originalNames v F pr ki ⊕ pairRoots σ) ≃ ↥(originalNames v F pr ki ∪ pairNames L σ) := by
  let f : (originalNames v F pr ki ⊕ pairRoots σ) → ↥(originalNames v F pr ki ∪ pairNames L σ) :=
    Sum.elim (fun q => ⟨q, Finset.mem_union_left _ q.2⟩)
      (fun e => ⟨pairName L e.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ e.2)⟩)
  have hDisj := Finset.disjoint_left.1 (disjoint_original_pairNames v F pr ki σ)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    have h' := congrArg Subtype.val h
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (Subtype.ext h')
    · exact (hDisj a.2 (h'.symm ▸ Finset.mem_image_of_mem (pairName L) b.2)).elim
    · exact (hDisj b.2 (h' ▸ Finset.mem_image_of_mem (pairName L) a.2)).elim
    · exact congrArg Sum.inr (Subtype.ext (pairName_injective L _ h'))
  · rintro ⟨q, hq⟩
    rcases Finset.mem_union.1 hq with hq | hq
    · exact ⟨.inl ⟨q, hq⟩, rfl⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨.inr ⟨e, he⟩, rfl⟩

/-- The dot product of the external vectors reads their scalar product at external square `-1`. -/
private theorem dot_externalVector (μ₀ : Fin N) (r s : ℝ) :
    dot (externalVector μ₀ r) (externalVector μ₀ s) = ((-(r * s) : ℝ) : ℂ) := by
  unfold dot externalVector
  rw [Finset.sum_eq_single μ₀]
  · simp [mul_assoc, mul_left_comm Complex.I (s : ℂ), ← sq, Complex.I_sq]
  · intro μ _ hμ
    simp [hμ]
  · simp

/-- Summing the pair directions restores the new contracted names in the formal word. -/
private theorem pairedWord_functional {v : List (Point L)} {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hClosed : HasPairedIndices v F pr ki) (t : Fin L → ℝ) (s : Fin (lineCount v) → ℝ) (μ₀ : Fin N)
    (σ : Equiv.Perm (Fin (lineCount v))) (hσ : Function.Involutive σ) :
    (∑ a : originalNames v F pr ki → Fin N, ∑ μ : pairRoots σ → Fin N,
      wordFunctional v F pr ki μ₀ a (pairedArguments σ μ axisArgs (lineMeanArgs v t s μ₀))) =
      ((wordTrace (N : ℝ) (fun r s : ℝ => -(r * s)) 1 (F ++ wordFactors v pr ki t 1 s σ) : ℝ) :
          ℂ) := by
  let Q := originalNames v F pr ki
  let Q' := Q ∪ pairNames L σ
  let e := joinedNamesEquiv v F pr ki σ
  let e' : (Q' → Fin N) ≃ (Q → Fin N) × (pairRoots σ → Fin N) :=
    (Equiv.arrowCongr e.symm (Equiv.refl (Fin N))).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hall (a : Q' → Fin N) (q : Q) : (e' a).1 q = assignName μ₀ a q := by
    have hq : q.val ∈ Q' := Finset.mem_union_left _ q.2
    rw [assignName, dite_eq_left hq]
    rfl
  have hpair (a : Q' → Fin N) (r : pairRoots σ) : (e' a).2 r = assignName μ₀ a (pairName L r.1) :=
      by
    have hr : pairName L r.1 ∈ Q' := Finset.mem_union_right _ (Finset.mem_image_of_mem _ r.2)
    rw [assignName, dite_eq_left hr]
    rfl
  have hTrace := clifford_wordTrace (Fin N) (externalVector μ₀) μ₀ Q' _
    (pairedWord_count hClosed t s σ hσ)
  simp only [Fintype.card_fin] at hTrace
  change _ = Complex.ofRealHom _
  rw [map_wordTrace Complex.ofRealHom]
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_natCast, Complex.ofReal_one,
    ← dot_externalVector μ₀]
  rw [← hTrace]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv e' _ _ fun a => ?_
  have hs := map_wordSchedule v F pr ki (lineNumerator v t 1 s σ) id
  simp only [List.map_id] at hs
  change _ = F ++ wordFactors v pr ki t 1 s σ at hs
  rw [← hs]
  change cliffordTrace (Fin N) ((wordSchedule v F pr ki).map _ |>.map _).prod =
    cliffordTrace (Fin N) ((wordSchedule v F pr ki).map _).prod
  rw [List.map_map]
  apply congrArg (fun w : List (Clifford (Fin N)) => cliffordTrace (Fin N) w.prod)
  refine List.map_congr_left fun z hz => ?_
  cases z with
  | inr f =>
    have hf := wordSchedule_mem_inr hz
    rcases f with f | f
    · rcases f with f | q
      · rfl
      · have hq : q ∈ Q := originalNames_of_mem_word hClosed hf
        change cliffordAxis (Fin N) (assignName μ₀ a q) =
          cliffordAxis (Fin N) (assignName μ₀ (e' a).1 q)
        rw [show assignName μ₀ (e' a).1 q = (e' a).1 ⟨q, hq⟩ by simp [assignName, hq], hall]
    · rfl
  | inl i =>
    change cliffordFactor (Fin N) (externalVector μ₀) (assignName μ₀ a) (lineNumerator v t 1 s σ i)
        =
      slotNumerator N (pairedArguments σ (e' a).2 axisArgs (lineMeanArgs v t s μ₀) i)
    by_cases hi : σ i = i
    · simp only [lineNumerator, hi, ite_true, one_mul, pairedArguments, cliffordFactor]
      exact (slotNumerator_prop (externalVector μ₀ (lineMean v t s i))).symm
    · have hr := min_mem_pairRoots hσ hi
      simp only [lineNumerator, hi, ite_false, pairedArguments, hr, dite_true, slotNumerator_axis,
        cliffordFactor, letterVal]
      change cliffordAxis (Fin N) (assignName μ₀ a (pairName L (min i (σ i)))) = _
      rw [hpair]

end WordModel

section WordIntegral

open Complex MeasureTheory QED.ChainProof.SetDModel QED.Integration.LoopWick

/-- A multilinear functional of affine variables has polynomial growth in the loop momenta. -/
private theorem integrable_multilinear_gaussian {ι J U :
    Type} [Fintype ι] [Fintype J] [LinearOrder J]
    [Fintype U] [DecidableEq U] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (F : MultilinearMap ℂ (fun _ : J => U → ℂ) ℂ) (m : J → U → ℂ) (a : J → U → ι → ℝ) :
    Integrable (fun x => F (fun e k => m e k + ((a e k ⬝ᵥ x : ℝ) : ℂ)) * centeredDensity A x) := by
  have he (x : ι → ℝ) := multilinear_coordinate_sum F (fun e k => m e k + ((a e k ⬝ᵥ x : ℝ) : ℂ))
  simp_rw [he, Finset.sum_mul]
  refine integrable_finsetSum _ fun k _ => ?_
  let P := ∏ e, affinePolynomial (m e (k e)) (a e (k e))
  have h := (integrable_poly_gaussian hA P).mul_const (F (fun e => Pi.single (k e) 1))
  simpa [P, eval_affinePolynomial, mul_right_comm] using h

/-- After centering, the integral of the trace is the scalar Gaussian integral times `moment`. -/
theorem centeredWord_integral {L N : ℕ} {v : List (Point L)} {F : List (Factor ℝ)}
    {pr ki : Letter ℝ} (hClosed : HasPairedIndices v F pr ki) (t : Fin L → ℝ) (s :
        Fin (lineCount v) → ℝ)
    (hA : (gram v t s).PosDef) (μ₀ : Fin N) :
    let B := blockDiagonal fun _ : Fin N => gram v t s
    let z (x : Fin L × Fin N → ℝ) (i : Fin L × Fin N) :=
      (x i : ℂ) - Complex.I * (imaginaryShift (momentumForm v t s) μ₀ i : ℂ)
    (∫ x, wordTrace (N : ℂ) (fun a b =>
        dot (momentumVector μ₀ (z x) a) (momentumVector μ₀ (z x) b)) 1
      (F.map liftFactor ++ loopFactors v pr ki) * centeredDensity B x) =
      (∫ x, centeredDensity B x) * (traceMoment v (N : ℝ) F pr ki t 1 s : ℂ) := by
  dsimp only
  let B := blockDiagonal fun _ : Fin N => gram v t s
  let c (e f : Fin (lineCount v)) : ℂ := (gramInv v t s (lineVector v e) (lineVector v f) / 2 : ℝ)
  let Q := originalNames v F pr ki
  let W := wordFunctional v F pr ki μ₀
  have hB : B.PosDef := posDef_blockDiagonal_loopWick hA
  simp_rw [loopWord_functional hClosed t s μ₀, Finset.sum_mul]
  rw [integral_finsetSum _ (fun a _ => integrable_multilinear_gaussian hB (W a)
    (lineMeanArgs v t s μ₀) (lineProjection v))]
  have hW (a : Q → Fin N) := gaussian_multilinear hB (W a) (lineMeanArgs v t s μ₀)
    (lineProjection v) axisArgs c (lineProjection_cov v t s hA)
  simp only [hW, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm, ← pairings_eq_involutionsOn, traceMoment, ofReal_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hs := (mem_involutionsOn.1 (pairings_eq_involutionsOn _ ▸ hσ)).1
  rw [← Finset.mul_sum, pairedWord_functional hClosed t s μ₀ σ hs, ofReal_mul]
  congr 1
  rw [covarianceWeight, pairRoots, Finset.prod_filter, ofReal_prod]
  exact Finset.prod_congr rfl fun i _ => by by_cases h : i < σ i <;> simp [c, h]

/-- The normalizing factor for the centered scalar Gaussian including the Schur term. -/
theorem centered_normalization {L K : ℕ} (E : GaussForm L K) (hE : ∀ b, (E.B b).IsSymm)
    (m : ℕ) (μ₀ : Fin (2 * m)) (y : Fin K → ℝ) (hy : (loopBlock (E.Q y)).PosDef) :
    (∫ x, centeredDensity (blockDiagonal fun _ : Fin (2 * m) => loopBlock (E.Q y)) x) *
        exp (-(((∑ b, y b * E.m b) - schur (E.Q y) : ℝ) : ℂ)) =
      ((Real.sqrt Real.pi) ^ (L * (2 * m)) : ℝ) * (E.gauss (2 * m) (-1) y : ℂ) := by
  symm
  have hz (g : (Fin K → ℝ) → ℂ) : insPow (fun _ => 0) g = g := insPow_zero g
  simpa [insPoly_apply, hz, centeredDensity_eq_quadratic] using
    integral_host_insPoly_centered E hE m μ₀ y hy (1 : MvPolynomial (Fin K) ℝ)

/-- Wick's rule for the host insertions in every positive even dimension. -/
private theorem sum_insPow_loopTrace_even {L K : ℕ} (E : GaussForm L K)
    {D : Fin (L + 1) → Fin (L + 1) → MvPolynomial (Fin K) ℝ} (hE : ∀ b, (E.B b).IsSymm)
    (hD : IsDotTable E D) {v : List (Point L)} {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hClosed : HasPairedIndices v F pr ki) {m : ℕ} (hm : 0 < m) {t : Fin L → ℝ} {s :
        Fin (lineCount v) → ℝ}
    {y : Fin K → ℝ} (hForm : E.Q y = momentumForm v t s) (hA : (gram v t s).PosDef) :
    ∑ α ∈ (loopTrace D (2 * m) v F pr ki).support, ((loopTrace D (2 * m) v F pr ki).coeff α : ℂ) *
      insPow (fun b => α b) (fun y => (E.gauss (2 * m) (-1) y : ℂ)) y =
      ((E.gauss (2 * m) (-1) y * traceMoment v (2 * m) F pr ki t 1 s : ℝ) : ℂ) := by
  let μ₀ : Fin (2 * m) := ⟨0, by omega⟩
  let P := loopTrace D (2 * m) v F pr ki
  have hy : (loopBlock (E.Q y)).PosDef := by rw [hForm, loopBlock_momentumForm]; exact hA
  let r : ℂ := ((Real.sqrt Real.pi) ^ (L * (2 * m)) : ℝ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.2
    (pow_ne_zero _ (Real.sqrt_pos.2 Real.pi_pos).ne')
  rw [← insPoly_apply]
  change insPoly (fun y => (E.gauss (2 * m) (-1) y : ℂ)) y P = _
  apply mul_left_cancel₀ hr
  have hCenter := integral_host_insPoly_centered E hE m μ₀ y hy P
  have hNorm := centered_normalization E hE m μ₀ y hy
  rw [hForm, loopBlock_momentumForm] at hCenter hNorm
  change r * insPoly (fun y => (E.gauss (2 * m) (-1) y : ℂ)) y P = _
  rw [show r * insPoly (fun y => (E.gauss (2 * m) (-1) y : ℂ)) y P = _ from hCenter]
  have hInt := centeredWord_integral hClosed t s hA μ₀
  simp only [P, eval_loopTrace_momenta E hD, ← centeredDensity_eq_quadratic,
    Nat.cast_mul, Nat.cast_ofNat, ofReal_mul, ofReal_ofNat, Complex.ofReal_natCast] at hInt ⊢
  rw [hInt, mul_right_comm, hNorm]
  ring

end WordIntegral

section Dimension

variable {L K : ℕ} (E : GaussForm L K)

/-- The derivative rule for `GaussForm.rep`, with dimension as a polynomial variable. -/
private def dimTerm (b : Fin K) (t : MvPolynomial (Fin K) (Polynomial ℝ) × ℕ) :
    List (MvPolynomial (Fin K) (Polynomial ℝ) × ℕ) :=
  [(-pderiv b t.1 + C (Polynomial.C (E.m b)) * t.1, t.2),
    (t.1 * (C (Polynomial.C (1 / 2) * Polynomial.X + (t.2 : Polynomial ℝ)) *
      GaussForm.cst (pderiv b E.polyU) -
      GaussForm.cst (pderiv b E.polyV)), t.2 + 1),
    (t.1 * GaussForm.cst E.polyV * GaussForm.cst (pderiv b E.polyU), t.2 + 2)]

/-- Evaluation in dimension commutes with the derivative rule. -/
private theorem dimTerm_eval (d : ℝ) (b : Fin K)
    (t : MvPolynomial (Fin K) (Polynomial ℝ) × ℕ) :
    (dimTerm E b t).map (Prod.map (GaussForm.evT d) id) =
      E.dTerm d (-1) b (GaussForm.evT d t.1, t.2) := by
  simp [dimTerm, GaussForm.dTerm, GaussForm.evT_pderiv, GaussForm.evT_C,
    GaussForm.evT_cst, div_eq_mul_inv, sub_eq_add_neg, C_add, C_mul,
    mul_comm (C (2 : ℝ)⁻¹) (C d)]

/-- The coefficients of the iterated insertions are polynomial in dimension. -/
private theorem exists_dim_rep (hE : ∀ b, (E.B b).IsSymm) (k : Fin K → ℕ) :
    ∃ l : List (MvPolynomial (Fin K) (Polynomial ℝ) × ℕ), ∀ d y, 0 < eval y E.polyU →
      insPow k (fun y => (E.gauss d (-1) y : ℂ)) y =
        (E.rep d (-1) (l.map (Prod.map (GaussForm.evT d) id)) y : ℂ) := by
  refine insPow_induction (ι := ℝ) (p := fun _ f =>
    ∃ l : List (MvPolynomial (Fin K) (Polynomial ℝ) × ℕ), ∀ d y, 0 < eval y E.polyU →
      f d y = (E.rep d (-1) (l.map (Prod.map (GaussForm.evT d) id)) y : ℂ))
    (f := fun d y => (E.gauss d (-1) y : ℂ)) (fun _ b f ⟨l, hl⟩ => ?_)
    ⟨[(1, 0)], fun d y hy => by rw [E.gauss_eq_rep _ _ hE hy]; simp⟩ k
  refine ⟨l.flatMap (dimTerm E b), fun d y hy => ?_⟩
  have hOpen : IsOpen {z : Fin K → ℝ | 0 < eval z E.polyU} :=
    isOpen_lt continuous_const (MvPolynomial.continuous_eval _)
  refine (Smooth.ins_congr hOpen (fun z hz => hl d z hz) b hy).trans ?_
  have hDeriv := E.hasDerivAt_rep (d := d) (s := -1)
    (l.map (Prod.map (GaussForm.evT d) id)) b hy
  have hList : (l.flatMap (dimTerm E b)).map (Prod.map (GaussForm.evT d) id) =
      (l.map (Prod.map (GaussForm.evT d) id)).flatMap (E.dTerm d (-1) b) := by
    rw [List.map_flatMap, List.flatMap_map]
    exact List.flatMap_congr fun t _ => dimTerm_eval E d b t
  rw [hList, ins, hDeriv.ofReal_comp.deriv]
  simp

/-- After the Gaussian is factored out, each iterated insertion is polynomial in dimension. -/
private theorem exists_dim_insPow (hE : ∀ b, (E.B b).IsSymm) (k : Fin K → ℕ)
    (y : Fin K → ℝ) (hy : 0 < eval y E.polyU) :
    ∃ p : Polynomial ℝ, ∀ d, insPow k (fun y => (E.gauss d (-1) y : ℂ)) y =
      ((E.gauss d (-1) y * p.eval d : ℝ) : ℂ) := by
  obtain ⟨l, hl⟩ := exists_dim_rep E hE k
  let q (p : MvPolynomial (Fin K) (Polynomial ℝ)) : Polynomial ℝ :=
    eval₂Hom (RingHom.id _) (fun b => Polynomial.C (y b)) p
  have hEval (d : ℝ) (p : MvPolynomial (Fin K) (Polynomial ℝ)) :
      (q p).eval d = eval y (GaussForm.evT d p) := by
    dsimp only [q]
    rw [GaussForm.eval_evT, coe_eval₂Hom, eval₂_eq']
    change (Polynomial.evalRingHom d) (∑ α ∈ p.support, p.coeff α * ∏ b, _) = _
    simp only [map_sum, map_mul, map_prod, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  refine ⟨(l.map fun t => q t.1 * Polynomial.C ((eval y E.polyU)⁻¹ ^ t.2)).sum, fun d => ?_⟩
  rw [hl d y hy]
  apply Complex.ofReal_injective.eq_iff.mpr
  have hPower (a : ℕ) : eval y E.polyU ^ (-(d / 2) - a) =
      eval y E.polyU ^ (-d / 2) * (eval y E.polyU)⁻¹ ^ a := by
    rw [Real.rpow_sub hy, Real.rpow_natCast, inv_pow, div_eq_mul_inv, neg_div]
  rw [E.gauss_eq_rep d (-1) hE hy]
  simp only [GaussForm.rep, List.map_map, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, map_one, one_mul,
    Nat.cast_zero, sub_zero]
  rw [mul_right_comm (eval y E.polyU ^ (-(d / 2)))]
  congr 1
  change _ = _ * (Polynomial.evalRingHom d) _
  rw [map_list_sum, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  change eval y (GaussForm.evT d t.1) * eval y E.polyU ^ (-(d / 2) - t.2) = _
  simp only [hPower, Function.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
    Polynomial.eval_C, hEval, neg_div]
  ring

/-- A polynomial family of insertions still has polynomial dependence on dimension. -/
theorem exists_dim_insPoly (hE : ∀ b, (E.B b).IsSymm)
    (q : MvPolynomial (Fin K) (Polynomial ℝ)) (y : Fin K → ℝ) (hy : 0 < eval y E.polyU) :
    ∃ p : Polynomial ℝ, ∀ d, insPoly (fun y => (E.gauss d (-1) y : ℂ)) y (GaussForm.evT d q) =
      ((E.gauss d (-1) y * p.eval d : ℝ) : ℂ) := by
  classical
  choose P hP using fun α : Fin K →₀ ℕ => exists_dim_insPow E hE (fun b => α b) y hy
  refine ⟨∑ α ∈ q.support, q.coeff α * P α, fun d => ?_⟩
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff q]
  simp only [map_sum, GaussForm.evT, MvPolynomial.map_monomial, insPoly_monomial, hP,
    Polynomial.coe_evalRingHom, Polynomial.eval_finsetSum, Polynomial.eval_mul]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Dimension

/-- The word trace with dimension left as an indeterminate. -/
def loopTraceInDim {L K : ℕ}
    (D : Fin (L + 1) → Fin (L + 1) → MvPolynomial (Fin K) ℝ)
    (v : List (Point L)) (F : List (Factor ℝ)) (pr ki : Letter ℝ) :
    MvPolynomial (Fin K) (Polynomial ℝ) :=
  wordTrace (C Polynomial.X) (fun a b => GaussForm.cst (dotPoly D a b)) 1
    (F.map liftFactor ++ loopFactors v pr ki)

/-- Specializing the dimension in the polynomial trace recovers `traceP`. -/
theorem eval_loopTraceInDim {L K : ℕ}
    (D : Fin (L + 1) → Fin (L + 1) → MvPolynomial (Fin K) ℝ) (d : ℝ)
    (v : List (Point L)) (F : List (Factor ℝ)) (pr ki : Letter ℝ) :
    GaussForm.evT d (loopTraceInDim D v F pr ki) = loopTrace D d v F pr ki := by
  rw [loopTraceInDim, map_wordTrace, loopTrace]
  simp [GaussForm.evT_cst, GaussForm.evT_C]

/-- The parametric moment with dimension left as an indeterminate. -/
def momentInDim {L : ℕ} (v : List (Point L)) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (t : Fin L → ℝ) (s : Fin (lineCount v) → ℝ) : Polynomial ℝ :=
  ∑ σ ∈ pairings (lineCount v),
    Polynomial.C (∏ e,
        if e < σ e then gramInv v t s (lineVector v e) (lineVector v (σ e)) / 2 else 1) *
      wordTrace Polynomial.X (fun x y : ℝ => Polynomial.C (-(x * y))) 1
        (F ++ wordFactors v pr ki t 1 s σ)

/-- Specializing the dimension in the polynomial moment recovers `moment`. -/
theorem eval_momentInDim {L : ℕ} (v : List (Point L)) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) (t : Fin L → ℝ) (s : Fin (lineCount v) → ℝ) (d : ℝ) :
    (momentInDim v F pr ki t s).eval d = traceMoment v d F pr ki t 1 s := by
  unfold momentInDim traceMoment
  change (Polynomial.evalRingHom d) (∑ σ ∈ _, _) = _
  simp only [map_sum, map_mul, map_wordTrace, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]

/-- **Insertions into the Gaussian give Wick's rule**, in every real dimension: inserting the
variables of the host as in the trace of the word gives the Gaussian times the numerator
`traceMoment`. Both sides are polynomials in the dimension times the Gaussian, and in even
dimensions
they are Gaussian integrals of a trace of matrices. -/
theorem sum_insPow_loopTrace {L K : ℕ} (E : GaussForm L K)
    {D : Fin (L + 1) → Fin (L + 1) → MvPolynomial (Fin K) ℝ} (hE : ∀ b, (E.B b).IsSymm)
    (hD : IsDotTable E D) {v : List (Point L)} {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (hClosed : HasPairedIndices v F pr ki) (d : ℝ) {t : Fin L → ℝ} {s : Fin (lineCount v) → ℝ} {y :
        Fin K → ℝ}
    (hQ : E.Q y = momentumForm v t s) (hA : (gram v t s).PosDef) :
    ∑ α ∈ (loopTrace D d v F pr ki).support, ((loopTrace D d v F pr ki).coeff α : ℂ) *
      insPow (fun b => α b) (fun y => (E.gauss d (-1) y : ℂ)) y =
      ((E.gauss d (-1) y * traceMoment v d F pr ki t 1 s : ℝ) : ℂ) := by
  have hy : 0 < eval y E.polyU := by rw [E.eval_polyU, hQ, loopBlock_momentumForm]; exact hA.det_pos
  have hg (x : ℝ) : 0 < E.gauss x (-1) y := by
    rw [GaussForm.gauss, hQ, loopBlock_momentumForm]
    exact mul_pos (Real.rpow_pos_of_pos hA.det_pos _) (Real.exp_pos _)
  obtain ⟨p, hpt⟩ := exists_dim_insPoly E hE (loopTraceInDim D v F pr ki) y hy
  simp only [eval_loopTraceInDim, insPoly_apply] at hpt
  let q := momentInDim v F pr ki t s
  have hRoot (m : ℕ) : p.eval ((2 : ℝ) * (m + 1 : ℕ)) = q.eval ((2 : ℝ) * (m + 1 : ℕ)) := by
    have he := sum_insPow_loopTrace_even E hE hD hClosed (Nat.succ_pos m) hQ hA
    rw [← eval_momentInDim] at he
    exact mul_left_cancel₀ (hg _).ne' (Complex.ofReal_injective ((hpt _).symm.trans he))
  have hInf : Set.Infinite (Set.range fun m : ℕ => (2 : ℝ) * (m + 1 : ℕ)) := by
    apply Set.infinite_range_of_injective
    intro a b hab
    have hab' : ((a + 1 : ℕ) : ℝ) = (b + 1 : ℕ) := by linarith
    exact Nat.succ_inj.mp (Nat.cast_injective hab')
  have hpq : p = q := Polynomial.eq_of_infinite_eval_eq p q (hInf.mono (by
    rintro x ⟨m, rfl⟩
    exact hRoot m))
  simpa [hpq, q, eval_momentInDim] using hpt d

end

end QED.FourLoop.GroupV.Word

end
