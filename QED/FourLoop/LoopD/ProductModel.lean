/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.MeanSlot
public import QED.FourLoop.LoopD.PathLines

/-!
# Group IV(d): a certificate for the convergence of a product of powers

The lines of one order of the photons have nine different momenta: `k₀`, `k₁`, `k₂`, `k₁ - k₀`,
`k₂ - k₁` and the four momenta of the closed loop. The factor of each of the first five momenta is
a function for small momenta or a function for large momenta. The closed loop has a mass, so only
large momenta occur there. A product of nine such factors is integrable if its exponents are a mean
of bases.

* `rowQ`, `momQ`: the nine momenta;
* `validOn`, `integrable_sizesOn`: **a product with a certificate is integrable**, for any nine
  combinations of the four loop momenta;
* `Powers`: the powers of one momentum; `sizeQ`: the factors for a choice of small and
  large momenta;
* `model`: the product of the sums over the choices; `integrable_model`: **it is integrable** if
  each choice has a certificate.
-/

@[expose] public section

noncomputable section

open MeasureTheory QED.DimReg
open QED.FourLoop.LoopB.Link (pathElec loopFac loopFac_nonneg)
open QED.FourLoop.LoopC (Size Weight Certificate weight_pathElec)

namespace QED.FourLoop.LoopD

/-- The coefficients of `k₀, k₁, k₂, l` in the nine momenta. -/
def rowQ (F : Fin 3) : Fin 9 → Fin 4 → ℤ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0],
  ![-1, 1, 0, 0], ![0, -1, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 1],
  ![![0, -1, 0, 1], ![0, -1, 0, 1], ![-1, 1, -1, 1]] F,
  ![![0, 0, -1, 1], ![0, -1, 1, 1], ![0, 0, -1, 1]] F]

/-- The number of the line of the union with this momentum. -/
def lineQ : Fin 9 → ℕ := ![11, 12, 13, 1, 2, 7, 8, 9, 10]

theorem rowU_lineQ : ∀ (F : Fin 3) (h : Fin 9) (i : Fin 4),
    rowU F (lineQ h) i.castSucc = rowQ F h i := by decide

/-- The nine momenta. -/
def momQ (F : Fin 3) (h : Fin 9) (q : Fin 4 → Fin 4 → ℝ) : Fin 4 → ℝ :=
  ∑ i, (rowQ F h i : ℝ) • q i

theorem momQ_eq (F : Fin 3) (h : Fin 9) (q : Fin 4 → Fin 4 → ℝ) :
    momQ F h q = LoopC.momOf (rowU F (lineQ h)) q := by
  simp only [momQ, LoopC.momOf, rowU_lineQ]

/-! ### Certificates -/

/-- The conditions on a certificate alone, for the nine combinations `v`. -/
def validOn (v : Fin 9 → Fin 4 → ℤ) (c : Certificate) : Bool :=
  (c.map Prod.fst).sum == 17 && c.all fun p =>
    LineCone.detL 4 (List.ofFn fun i => List.ofFn (v (p.2 i))) != 0

theorem isBase_of_validOn {v : Fin 9 → Fin 4 → ℤ} {c : Certificate} (hc : validOn v c = true) :
    ∀ p ∈ c, LineCone.IsBase (fun h i => (v h i : ℝ)) p.2 := by
  intro p hp
  have h1 := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hc).2 p hp
  let A : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i => v (p.2 i)
  have h2 : A.det ≠ 0 := fun h => by
    rw [bne_iff_ne] at h1
    exact h1 ((LineCone.detL_eq 4 A).trans h)
  have h3 : ((A.det : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 h2
  rw [Int.cast_det] at h3
  exact h3

private theorem cast_sum_div {α : Type*} (f : α → ℕ) (l : List α) :
    ((l.map f).sum : ℝ) / 17 = (l.map fun p => (f p : ℝ) / 17).sum := by
  induction l with
  | nil => simp
  | cons p l ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih,
      Nat.cast_add, add_div]

private theorem sum_expo (c : Certificate) (hc : ∀ p ∈ c, Function.Injective p.2) (h : Fin 9) :
    (c.expo h : ℝ) / 17 =
      ∑ j : Fin c.length, ∑ a, if (c.get j).2 a = h then ((c.get j).1 : ℝ) / 17 else 0 := by
  have h1 (p) (hp : p ∈ c) :
      ((if p.2 0 = h ∨ p.2 1 = h ∨ p.2 2 = h ∨ p.2 3 = h then p.1 else 0 : ℕ) : ℝ) / 17 =
        ∑ a, if p.2 a = h then (p.1 : ℝ) / 17 else 0 := by
    by_cases h2 : ∃ a, p.2 a = h
    · obtain ⟨a, ha⟩ := h2
      have h3 : p.2 0 = h ∨ p.2 1 = h ∨ p.2 2 = h ∨ p.2 3 = h := by
        fin_cases a <;> simp_all
      rw [ite_eq_left h3, Finset.sum_eq_single a (fun b _ hb => ite_eq_right fun h4 =>
        hb (hc p hp (h4.trans ha.symm))) (by simp), ite_eq_left ha]
    · push Not at h2
      simp [h2]
  have h2 := Fin.sum_univ_fun_getElem c fun p => ∑ a, if p.2 a = h then (p.1 : ℝ) / 17 else 0
  refine Eq.trans ?_ h2.symm
  rw [Certificate.expo, cast_sum_div]
  exact congrArg List.sum (List.map_congr_left h1)

/-- **A product with a certificate is integrable.** -/
theorem integrable_sizesOn {e : (Fin 4 → ℝ) → ℝ} (he : Weight e) {v : Fin 9 → Fin 4 → ℤ}
    {c : Certificate} (hc : validOn v c = true) {z : Fin 9 → Size}
    (hz : ∀ h, (z h).ok (c.expo h) = true) :
    Integrable fun q : Fin 4 → Fin 4 → ℝ => ∏ h, (z h).fac e (∑ i, (v h i : ℝ) • q i) := by
  have hb := isBase_of_validOn hc
  have hinj : ∀ p ∈ c, Function.Injective p.2 := fun p hp a a' ha => by
    by_contra hne
    exact hb p hp (Matrix.det_zero_of_row_eq hne (by funext i; simp [ha]))
  refine integrable_prod_of_bases (fun h i => (v h i : ℝ))
    (fun j : Fin c.length => (c.get j).2) (fun j => hb _ (c.get_mem j))
    (fun j => ((c.get j).1 : ℝ) / 17) (fun j => by positivity) ?_
    (g := fun h => (z h).fac e) (fun h => (z h).measurable_fac he) (fun h => (z h).fac_nonneg he)
    (sum_expo c hinj) ?_ ?_
  · refine (Fin.sum_univ_fun_getElem c fun p => (p.1 : ℝ) / 17).trans ?_
    rw [← cast_sum_div Prod.fst, eq_of_beq (Bool.and_eq_true_iff.1 hc).1]
    norm_num
  · intro h h1
    refine ((Size.ok_spec he (hz h)).resolve_right fun h2 => ?_).2
    rw [h2.1] at h1
    simp at h1
  · intro h h1
    refine ((Size.ok_spec he (hz h)).resolve_left fun h2 => ?_).2
    have h3 : (0 : ℝ) < c.expo h := by exact_mod_cast h2.1
    exact (div_pos h3 (by norm_num)).ne' h1

/-! ### The choices of small and large momenta -/

/-- The powers of one momentum: `s` of the inverse length and `a` of the electron weight for small
momenta, `u` of the inverse length for large momenta. -/
structure Powers where
  /-- The power of the inverse length for small momenta. -/
  s : ℕ
  /-- The power of the electron weight for small momenta. -/
  a : ℕ
  /-- The power of the inverse length for large momenta. -/
  u : ℕ
  deriving DecidableEq

/-- The powers `P` have weaker singularities and a stronger decay than the powers `Q`. -/
def Powers.Below (P Q : Powers) : Prop := P.s ≤ Q.s ∧ P.a ≤ Q.a ∧ Q.u ≤ P.u

instance (P Q : Powers) : Decidable (P.Below Q) := inferInstanceAs (Decidable (_ ∧ _))

/-- The factor of a small or of a large momentum. -/
def Powers.size (P : Powers) (b : Bool) : Size := if b then .small P.s P.a else .large P.u

/-- The factors of the nine momenta for the choice `b`: small if `b` is true. -/
def sizeQ (P : Fin 5 → Powers) (p : Fin 4 → ℕ) (b : Fin 5 → Bool) : Fin 9 → Size :=
  Fin.append (fun h => (P h).size (b h)) fun i => .large (p i)

/-- Weaker singularities and a stronger decay keep the condition on the exponent. -/
theorem Powers.Below.ok {P Q : Powers} (h : P.Below Q) {b : Bool} {t : ℕ}
    (hQ : (Q.size b).ok t = true) : (P.size b).ok t = true := by
  obtain ⟨h1, h2, h3⟩ := h
  cases b
  · simp only [Powers.size, Bool.false_eq_true, ite_false, Size.ok, Bool.or_eq_true, Nat.beq_eq,
      Nat.blt_eq] at hQ ⊢
    omega
  · simp only [Powers.size, ite_true, Size.ok, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq,
      Nat.ble_eq, Nat.blt_eq] at hQ ⊢
    omega

/-- **The bound of a product**: the outer momenta with the sum of the factors for small and for
large momenta, and the closed loop. -/
def model (F : Fin 3) (P : Fin 5 → Powers) (p : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (∏ h : Fin 5, (((P h).size true).fac pathElec (momQ F (Fin.castAdd 4 h) q) +
    ((P h).size false).fac pathElec (momQ F (Fin.castAdd 4 h) q))) *
      ∏ i : Fin 4, loopFac (p i) (momQ F (Fin.natAdd 5 i) q)

theorem model_nonneg (F : Fin 3) (P : Fin 5 → Powers) (p : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → ℝ) :
    0 ≤ model F P p q :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => add_nonneg (Size.fac_nonneg weight_pathElec _ _)
    (Size.fac_nonneg weight_pathElec _ _)) (Finset.prod_nonneg fun _ _ => loopFac_nonneg _ _)

theorem model_eq (F : Fin 3) (P : Fin 5 → Powers) (p : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → ℝ) :
    model F P p q = ∑ b : Fin 5 → Bool, ∏ h, (sizeQ P p b h).fac pathElec (momQ F h q) := by
  have h1 (b : Fin 5 → Bool) : ∏ h, (sizeQ P p b h).fac pathElec (momQ F h q) =
      (∏ h : Fin 5, ((P h).size (b h)).fac pathElec (momQ F (Fin.castAdd 4 h) q)) *
        ∏ i : Fin 4, loopFac (p i) (momQ F (Fin.natAdd 5 i) q) := by
    refine (Fin.prod_univ_add (a := 5) (b := 4) _).trans ?_
    simp only [sizeQ, Fin.append_left, Fin.append_right]
    rfl
  simp only [h1, ← Finset.sum_mul, model]
  congr 1
  have h2 := Finset.prod_univ_sum (fun _ : Fin 5 => (Finset.univ : Finset Bool))
    fun h b => ((P h).size b).fac pathElec (momQ F (Fin.castAdd 4 h) q)
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  exact Finset.prod_congr rfl fun h _ => by rw [Fintype.sum_bool]

/-- **The bound is integrable** if each choice of small and large momenta has a certificate. -/
theorem integrable_model {F : Fin 3} {P : Fin 5 → Powers} {p : Fin 4 → ℕ}
    (h : ∀ b : Fin 5 → Bool, ∃ c : Certificate, validOn (rowQ F) c = true ∧
      ∀ i, (sizeQ P p b i).ok (c.expo i) = true) : Integrable (model F P p) := by
  have e : model F P p = fun q => ∑ b : Fin 5 → Bool,
      ∏ h, (sizeQ P p b h).fac pathElec (momQ F h q) := funext fun q => model_eq F P p q
  rw [e]
  refine integrable_finsetSum _ fun b _ => ?_
  obtain ⟨c, hc, hz⟩ := h b
  exact integrable_sizesOn weight_pathElec hc hz

end QED.FourLoop.LoopD

end

end
