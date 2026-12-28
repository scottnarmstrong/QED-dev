/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Limit
public import QED.DimReg.GaussCert.Mirror
public import QED.DimReg.GaussCert.Relation
public import QED.FourLoop.LoopB.Families
public import QED.FourLoop.LoopB.LinkForms

/-!
# From polynomials in the line variables to labels of the eight families

A product of the integrand is a numerator over powers of the lines. If it is multiplied by the
powers of the lines that are missing, such that all products have the same powers `T`, then their
sum is one polynomial in the fourteen variables of the family, and each monomial is a label.

* `famForm`, `appK`: a family at the loop mass `1`, and the combination of values that belongs to a
  polynomial, as a linear map;
* `mono`, `listPoly`: the monomial of a label, and the polynomial of a list of labels;
* `total`: the value of a list of labels with polynomials in the dimension as coefficients;
* `sum_polyVal`: **a sum of products is the value of a list**, if the polynomials agree;
* `total_merged`: lists that are merged in groups of labels;
* `labelsOf`, `target`, `sideVal_target`: the lists in the form that the certificate of the
  reduction reads.
-/

@[expose] public section

open QED.DimReg
open QED.DimReg.GaussCert (Prob Sec polyVal_C_mul polyVal_one)
open QED.Algebra.CompactCert (dgt idx)
open QED.Algebra.RowCert
open QED.FourLoop.LoopB.Link (lines)

namespace QED.FourLoop.LoopB.Table

/-! ### Labels -/

/-- The monomial of the label `κ` if the lines have the powers `T` before it is applied. -/
noncomputable def mono (T : Fin 14 → ℕ) (κ : ℕ) : MvPolynomial (Fin 14) ℝ :=
  ∏ h : Fin 14, MvPolynomial.X h ^ (T h + 6 - dgt κ h)

/-- The label `κ` can be reached from the powers `T`. -/
def Under (T : Fin 14 → ℕ) (κ : ℕ) : Prop := ∀ h : Fin 14, dgt κ h ≤ T h + 6

/-- The value of the label `κ` of the family `k` at the loop mass `1`. -/
noncomputable def labVal (d : ℝ) (k κ : ℕ) : ℂ :=
  Families.prob.packVal 14 d 1 (κ + k * 16 ^ 14)

/-! ### The families -/

/-- The family `k`, with the numbers of lines and numerators as literals. -/
def famSec (k : Fin 8) : Sec := ⟨11, 3, (Families.prob.sec k).vars⟩

theorem sec_fam (k : Fin 8) : Families.prob.sec k = famSec k := by fin_cases k <;> rfl

/-- The fourteen variables of the family `k` at the loop mass `1`. -/
noncomputable def famForm (k : Fin 8) : GaussForm 4 14 := (famSec k).form 4 1

/-- A combination of values, as a linear map on the polynomials in the line variables. -/
noncomputable def appK (k : Fin 8) (d : ℝ) (n : Fin 14 → ℤ) : MvPolynomial (Fin 14) ℝ →ₗ[ℝ] ℂ :=
  (MvPolynomial.basisMonomials (Fin 14) ℝ).constr ℝ
    fun α => (famForm k).val lines d (-1) fun b => n b - α b

theorem appK_eq (k : Fin 8) (d : ℝ) (n : Fin 14 → ℤ) (q : MvPolynomial (Fin 14) ℝ) :
    appK k d n q = (famForm k).polyVal lines d (-1) n q :=
  (GaussForm.polyVal_eq n q).symm

theorem appK_X_pow (k : Fin 8) (d : ℝ) (n : Fin 14 → ℤ) (b : Fin 14) (a : ℕ)
    (q : MvPolynomial (Fin 14) ℝ) :
    appK k d n (MvPolynomial.X b ^ a * q) = appK k d (n - Pi.single b (a : ℤ)) q := by
  rw [appK_eq, appK_eq, GaussForm.polyVal_X_pow_mul]

theorem appK_C (k : Fin 8) (d : ℝ) (n : Fin 14 → ℤ) (r : ℝ) (q : MvPolynomial (Fin 14) ℝ) :
    appK k d n (MvPolynomial.C r * q) = r * appK k d n q := by
  rw [appK_eq, appK_eq, polyVal_C_mul]

theorem dgt_add_mul (κ k : ℕ) {j : ℕ} (hj : j < 14) : dgt (κ + k * 16 ^ 14) j = dgt κ j := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hj
  have h : κ + k * 16 ^ 14 = κ + 16 ^ j * (16 * (k * 16 ^ c)) := by
    rw [hc]; ring
  rw [dgt, dgt, h, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

theorem packVal_sec {k : ℕ} {S : Sec} (hS : Families.prob.sec k = S) (d : ℝ) (κ : ℕ)
    (hκ : κ / 16 ^ 14 = k) : Families.prob.packVal 14 d 1 κ =
      (S.form 4 1).val S.lines d (-1) (idx _ κ) := by
  subst hS
  rw [Prob.packVal, hκ, Prob.val]
  congr 1
  norm_num [Prob.sq, Families.prob]

/-- **A packed label of the family `k`.** -/
theorem labVal_fam (k : Fin 8) (d : ℝ) {κ : ℕ} (hκ : κ < 16 ^ 14) :
    labVal d k κ = (famForm k).val lines d (-1) fun h : Fin 14 => (dgt κ h : ℤ) - 6 := by
  rw [labVal, packVal_sec (sec_fam k) d _ (by
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hκ, zero_add])]
  have h1 : (idx 14 (κ + k * 16 ^ 14)) = fun h : Fin 14 => (dgt κ h : ℤ) - 6 := by
    funext h
    rw [idx, dgt_add_mul κ _ h.2]
  rw [← h1]
  rfl

/-- **The value of a monomial is the value of its label.** -/
theorem appK_mono (k : Fin 8) (d : ℝ) {T : Fin 14 → ℕ} {κ : ℕ} (hκ : κ < 16 ^ 14)
    (h : Under T κ) : appK k d (fun h => (T h : ℤ)) (mono T κ) = labVal d k κ := by
  rw [appK_eq, ← mul_one (mono T κ), mono, GaussForm.polyVal_prod_X_mul, polyVal_one,
    labVal_fam k d hκ]
  congr 1
  funext b
  have := h b
  simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_pi_single, Finset.mem_univ, ite_true]
  omega

/-! ### Lists of labels -/

/-- **The value of a list** of labels with the values `V`. The coefficients are polynomials in one
variable with the value `z`. -/
noncomputable def total (V : ℕ → ℂ) (z : ℂ) (L : ℕ →₀ Polynomial ℤ) : ℂ :=
  L.sum fun κ P => P.aeval z * V κ

section Total

variable (V : ℕ → ℂ) (z : ℂ)

theorem total_zero : total V z 0 = 0 := Finsupp.sum_zero_index

theorem total_single (κ : ℕ) (P : Polynomial ℤ) :
    total V z (.single κ P) = P.aeval z * V κ :=
  Finsupp.sum_single_index (by simp)

theorem total_add (L L' : ℕ →₀ Polynomial ℤ) : total V z (L + L') = total V z L + total V z L' :=
  Finsupp.sum_add_index' (by simp) fun _ _ _ => by rw [map_add, add_mul]

/-- The value of a list as an additive map. -/
noncomputable def totalHom : (ℕ →₀ Polynomial ℤ) →+ ℂ where
  toFun := total V z
  map_zero' := total_zero V z
  map_add' := total_add V z

theorem total_sum {ι : Type*} (s : Finset ι) (L : ι → ℕ →₀ Polynomial ℤ) :
    total V z (∑ i ∈ s, L i) = ∑ i ∈ s, total V z (L i) := map_sum (totalHom V z) L s

theorem total_list_sum (l : List (ℕ →₀ Polynomial ℤ)) :
    total V z l.sum = (l.map (total V z)).sum := map_list_sum (totalHom V z) l

/-- All coefficients multiplied by one polynomial. -/
theorem total_mul (Q : Polynomial ℤ) (L : ℕ →₀ Polynomial ℤ) :
    total V z (L.mapRange (fun P => Q * P) (mul_zero _)) = Q.aeval z * total V z L := by
  rw [total, Finsupp.sum_mapRange_index fun _ => by simp, total, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by rw [map_mul, mul_assoc]

/-- The variable is replaced by a polynomial in all coefficients. -/
theorem total_comp (Q : Polynomial ℤ) (L : ℕ →₀ Polynomial ℤ) :
    total V z (L.mapRange (fun P => P.comp Q) Polynomial.zero_comp) = total V (Q.aeval z) L := by
  rw [total, Finsupp.sum_mapRange_index fun _ => by simp, total]
  exact Finsupp.sum_congr fun _ _ => by rw [Polynomial.aeval_comp]

end Total

theorem aeval_ofReal (P : Polynomial ℤ) (d : ℝ) : P.aeval (d : ℂ) = ((P.aeval d : ℝ) : ℂ) :=
  Polynomial.aeval_algebraMap_apply ℂ d P

/-! ### Products and lists -/

/-- The polynomial of a list of labels in the dimension `d`, for the powers `T`. -/
noncomputable def listPoly (d : ℝ) (T : Fin 14 → ℕ) (L : ℕ →₀ Polynomial ℤ) :
    MvPolynomial (Fin 14) ℝ :=
  L.sum fun κ P => MvPolynomial.C (P.aeval d) * mono T κ

/-- **The value of the polynomial of a list.** -/
theorem appK_listPoly (k : Fin 8) (d : ℝ) {T : Fin 14 → ℕ} {L : ℕ →₀ Polynomial ℤ}
    (hL : ∀ κ ∈ L.support, κ < 16 ^ 14 ∧ Under T κ) :
    appK k d (fun h => (T h : ℤ)) (listPoly d T L) = total (labVal d k) d L := by
  rw [listPoly, Finsupp.sum, map_sum, total, Finsupp.sum]
  exact Finset.sum_congr rfl fun κ hκ => by
    rw [appK_C, appK_mono k d (hL κ hκ).1 (hL κ hκ).2, aeval_ofReal]

/-- The powers of the lines that are missing: `n` instead of `T`. -/
noncomputable def missing (T n : Fin 14 → ℕ) : MvPolynomial (Fin 14) ℝ :=
  ∏ h : Fin 14, MvPolynomial.X h ^ (T h - n h)

theorem appK_missing (k : Fin 8) (d : ℝ) {T n : Fin 14 → ℕ} (hn : ∀ h, n h ≤ T h)
    (q : MvPolynomial (Fin 14) ℝ) :
    appK k d (fun h => (T h : ℤ)) (missing T n * q) = appK k d (fun h => (n h : ℤ)) q := by
  rw [appK_eq, appK_eq, missing, GaussForm.polyVal_prod_X_mul]
  congr 1
  funext b
  have := hn b
  simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_pi_single, Finset.mem_univ, ite_true]
  omega

/-- **A sum of products is the value of a list of labels.** The product `t` has the powers `n t` of
the lines and the numerator `q t`. -/
theorem sum_polyVal (k : Fin 8) (d : ℝ) {τ : Type*} (l : List τ) {T : Fin 14 → ℕ}
    {n : τ → Fin 14 → ℕ} {q : τ → MvPolynomial (Fin 14) ℝ} {L : ℕ →₀ Polynomial ℤ}
    (hn : ∀ t ∈ l, ∀ h, n t h ≤ T h) (hL : ∀ κ ∈ L.support, κ < 16 ^ 14 ∧ Under T κ)
    (h : (l.map fun t => missing T (n t) * q t).sum = listPoly d T L) :
    (l.map fun t => (famForm k).polyVal lines d (-1) (fun h => (n t h : ℤ)) (q t)).sum =
      total (labVal d k) d L := by
  rw [← appK_listPoly k d hL, ← h, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  rw [Function.comp_apply, appK_missing k d (hn t ht), appK_eq]

/-! ### Merged lists -/

section Merge

variable {ι J : Type*} [Fintype J] {s : Finset ι} {fam : ι → ℕ} {f : J → ℕ}
  {q : J → Polynomial ℤ} {lists : J → ι → ℕ →₀ Polynomial ℤ} {goal : ι → ℕ →₀ Polynomial ℤ} {u : ℕ}

/-- **Lists of labels that are merged in groups.** The groups `g` have the families `fam g`, the
lists `j` have the families `f j` and the coefficients `q j`, which are polynomials in the
dimension. The sum in a group is `u` times the merged list `goal g`, whose variable is `d - 4`. -/
structure MergedLists (s : Finset ι) (fam : ι → ℕ) (f : J → ℕ) (q : J → Polynomial ℤ)
    (lists : J → ι → ℕ →₀ Polynomial ℤ) (u : ℕ) (goal : ι → ℕ →₀ Polynomial ℤ) : Prop where
  fam_eq : ∀ g ∈ s, ∀ j, lists j g = 0 ∨ fam g = f j
  eq : ∀ g ∈ s, ∑ j, Finsupp.mapRange (fun P => q j * P) (mul_zero _) (lists j g) =
    Finsupp.mapRange (fun P => Polynomial.C (u : ℤ) * P) (mul_zero _)
      (Finsupp.mapRange (fun P => P.comp (Polynomial.X - 4)) Polynomial.zero_comp (goal g))

/-- **The values of the lists with their coefficients are `u` times the value of the merged
lists.** -/
theorem total_merged (d : ℝ) (H : MergedLists s fam f q lists u goal) :
    ∑ j, (q j).aeval (d : ℂ) * total (labVal d (f j)) d (∑ g ∈ s, lists j g) =
      u * ∑ g ∈ s, total (labVal d (fam g)) ((d : ℂ) - 4) (goal g) := by
  simp only [total_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg => ?_
  have h := congrArg (total (labVal d (fam g)) d) (H.eq g hg)
  rw [total_sum, total_mul, total_comp] at h
  simp only [map_sub, Polynomial.aeval_X, map_ofNat, map_natCast] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [total_mul]
  rcases H.fam_eq g hg j with h1 | h1
  · rw [h1, total_zero, total_zero]
  · rw [h1]

theorem mem_support_sum {κ : ℕ} {L : ι → ℕ →₀ Polynomial ℤ}
    (h : κ ∈ (∑ g ∈ s, L g).support) : ∃ g ∈ s, κ ∈ (L g).support := by
  classical
  exact Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)

end Merge

/-! ### The form of the certificate -/

/-- A list of coefficients as a polynomial in the second variable; the first one is `1`. -/
noncomputable def polyOf (p : Poly) : Polynomial ℤ :=
  (p.map fun u => Polynomial.C u.2.2 * Polynomial.X ^ u.2.1).sum

/-- A part of a certificate as a list of labels. -/
noncomputable def labelsOf (u : Side) : ℕ →₀ Polynomial ℤ :=
  (u.map fun v => Finsupp.single v.1 (polyOf v.2)).sum

/-- The labels of the family `k`. -/
def shift (k : ℕ) (u : Side) : Side := u.map fun v => (v.1 + k * 16 ^ 14, v.2)

theorem aeval_polyOf (z : ℂ) (p : Poly) : (polyOf p).aeval z = Poly.eval 1 z p := by
  rw [polyOf, map_list_sum, List.map_map, Poly.eval]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  simp

/-- **The value of a part of a certificate at `x = 1`.** -/
theorem sideVal_eq (V : ℕ → ℂ) (z : ℂ) (u : Side) : sideVal V 1 z u = total V z (labelsOf u) := by
  rw [labelsOf, total_list_sum, List.map_map, sideVal]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  rw [Function.comp_apply, total_single, aeval_polyOf]

theorem sideVal_shift (d : ℝ) (k : ℕ) (z : ℂ) (u : Side) :
    sideVal (Families.prob.packVal 14 d 1) 1 z (shift k u) =
      total (labVal d k) z (labelsOf u) := by
  rw [← sideVal_eq, shift, sideVal, sideVal, List.map_map]
  rfl

theorem sideVal_flatten (V : ℕ → ℂ) (x z : ℂ) (l : List Side) :
    sideVal V x z l.flatten = (l.map (sideVal V x z)).sum := by
  induction l with
  | nil => simp [sideVal]
  | cons u l ih =>
    rw [List.flatten_cons, List.map_cons, List.sum_cons, ← ih, sideVal, List.map_append,
      List.sum_append]
    rfl

/-- **The target.** The groups are given by a list of families and merged lists. -/
def target (l : List (ℕ × Side)) : Side := (l.map fun g => shift g.1 g.2).flatten

/-- **The value of the target.** -/
theorem sideVal_target (d : ℝ) (z : ℂ) (l : List (ℕ × Side)) :
    sideVal (Families.prob.packVal 14 d 1) 1 z (target l) =
      ∑ g : Fin l.length, total (labVal d (l.get g).1) z (labelsOf (l.get g).2) := by
  rw [target, sideVal_flatten, List.map_map, ← Fin.sum_univ_fun_getElem]
  exact Finset.sum_congr rfl fun g _ => sideVal_shift d _ _ _

end QED.FourLoop.LoopB.Table

end
