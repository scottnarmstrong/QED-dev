/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopLabelRouteInt

/-!
# The route of the external momentum does not matter

`classRing E c` is the sum of the words of one arrangement `E` if the external momentum leaves the
loop at the photon `c`. Its integral over both momenta, with the propagator of the inner photon,
does not depend on `c` (`integral_classRing_route`).

A word is a loop with five sites: the external photon `u`, the derivative `ρ` and the three outer
photons. Take one of `u`, `ρ` away and keep the other one. The relations of `LoopLabelRouteInt`
for the loop with four sites give, for each order of the photons and each arrangement, sums of six
integrals that vanish. The difference of the coefficients of two routes is a function of the order
read from `ρ` minus the same function of the order read from `u` (`routeCoeff_sub`). Both parts
vanish by the relations (`sum_order`).

The assignment of the 360 words with a place to the relations is a finite table, which the kernel
checks (`code_spec`, `code_inv`).
-/

@[expose] public section

open MeasureTheory
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB.Labels

open QED.FourLoop.Ring

/-! ### Words of labels -/

/-- The momentum that leaves the loop at a label: `0`, `1`, `2` are the outer photons, `3` is the
external photon and `4` the derivative. -/
def labOut (k₁ k₃ : E4) : Fin 5 → E4 := ![k₁, k₃ - k₁, -k₃, 0, 0]

/-- The index of a label. -/
def labIdx (a : Fin 3 → Fin 4) (u ρ : Fin 4) : Fin 5 → Fin 4 := ![a 0, a 1, a 2, u, ρ]

/-- The momentum, without `L`, on the line after the site `j`. -/
def labMom {n : ℕ} (k₁ k₃ : E4) (w : Fin n → Fin 5) (j : Fin n) : E4 :=
  -∑ s, if j < s then labOut k₁ k₃ (w s) else 0

/-- The word with one more label `x` on the line `t`. -/
def labAt (v : Fin 4 → Fin 5) (x : Fin 5) (t : Fin 4) : Fin 5 → Fin 5 :=
  Fin.insertNth (α := fun _ => Fin 5) t.succ x v

/-- The three photons in the order `i`, behind the label `y`. -/
def labBase (y : Fin 5) (i : Fin 6) : Fin 4 → Fin 5 :=
  Fin.cons y fun r => (source i r).castLE (by norm_num)

/-- The word `(i, t)`: the external photon, then the photons in the order `i`, with the derivative
on the line `t`. -/
def labWord (i : Fin 6) (t : Fin 4) : Fin 5 → Fin 5 := labAt (labBase 3 i) 4 t

section Words

variable (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4)

private theorem comp_labAt {α : Type*} (f : Fin 5 → α) (v : Fin 4 → Fin 5) (x : Fin 5)
    (t : Fin 4) : (fun j => f (labAt v x t j)) =
      Fin.insertNth (α := fun _ => α) t.succ (f x) fun j => f (v j) := by
  funext j
  rw [labAt]
  induction j using Fin.succAboveCases t.succ with
  | x => rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  | p j => rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

private theorem lt_iff (t : Fin 4) (j : Fin 5) (s : Fin 4) :
    j < t.succ.succAbove s ↔ t.predAbove j < s := by
  revert t j s
  decide

/-- A label that carries no momentum divides a line into two lines with the same momentum. -/
private theorem labMom_at (v : Fin 4 → Fin 5) {x : Fin 5} (hx : labOut k₁ k₃ x = 0) (t : Fin 4) :
    labMom k₁ k₃ (labAt v x t) = momAt (labMom k₁ k₃ v) t := by
  funext j
  rw [momAt, labMom, labMom, Fin.sum_univ_succAbove _ t.succ]
  simp only [labAt, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hx, ite_self,
    zero_add, lt_iff]

private theorem idx_photon (r : Fin 3) (h : 3 ≤ 5) : labIdx a u ρ (r.castLE h) = a r := by
  fin_cases r <;> rfl

private theorem out_photon (r : Fin 3) (h : 3 ≤ 5) :
    labOut k₁ k₃ (r.castLE h) = outMom k₁ k₃ r := by
  fin_cases r <;> rfl

private theorem wordSite_lab (i : Fin 6) (t : Fin 4) :
    wordSite i t a u ρ = fun j => labIdx a u ρ (labWord i t j) := by
  rw [labWord, comp_labAt, wordSite]
  congr 1
  funext j
  induction j using Fin.cases with
  | zero => rfl
  | succ r => simp only [labBase, Fin.cons_succ, idx_photon]

private theorem wordMom_lab (i : Fin 6) (t : Fin 4) :
    wordMom i t k₁ k₃ = labMom k₁ k₃ (labWord i t) := by
  rw [labWord, labMom_at _ _ _ rfl]
  funext j
  rw [wordMom, momAt, baseMom, labMom, Fin.sum_univ_succ (n := 3),
    ite_eq_right (Fin.not_lt_zero _), zero_add]
  simp only [labBase, Fin.cons_succ, out_photon, Fin.lt_def, Fin.val_succ, Nat.lt_succ_iff]

/-- The integral of a place in a word. -/
noncomputable def labInt (w : Fin 5 → Fin 5) (p : Place) : ℂ :=
  placeInt (fun j => labIdx a u ρ (w j)) (labMom k₁ k₃ w) p

private theorem labInt_step (w : Fin 5 → Fin 5) (hw : ∑ s, labOut k₁ k₃ (w s) = 0) (k : Fin 3)
    (j : Fin 5) : labInt k₁ k₃ a u ρ (fun i => w (i + 1)) (k, j) =
      labInt k₁ k₃ a u ρ w (k, j + 1) := by
  rw [labInt, labInt, ← placeInt_rotate, ← placeInt_shift _ (fun i => labMom k₁ k₃ w (i + 1))
    (-labOut k₁ k₃ (w 0))]
  congr 1
  funext i
  rw [Fin.sum_univ_five] at hw
  have h : ∀ x y z s t : E4, x + y + z + s + t = 0 → x = -(y + z + s + t) := fun x y z s t h =>
    eq_neg_of_add_eq_zero_left (by rw [← h]; abel)
  have h0 := h _ _ _ _ _ hw
  simp only [labMom, Fin.sum_univ_five]
  fin_cases i <;> simp [h0, Fin.lt_def] <;> abel

private theorem labInt_turn (w : Fin 5 → Fin 5) (hw : ∑ s, labOut k₁ k₃ (w s) = 0) (r : Fin 5)
    (k : Fin 3) (j : Fin 5) : labInt k₁ k₃ a u ρ (fun i => w (i + r)) (k, j) =
      labInt k₁ k₃ a u ρ w (k, j + r) := by
  induction r using Fin.induction generalizing j with
  | zero => simp only [Fin.isValue, add_zero]
  | succ r ih =>
    have e (i : Fin 5) : i + r.succ = i + 1 + r.castSucc := by
      rw [← Fin.coeSucc_eq_succ]
      abel
    have h1 : ∑ s, labOut k₁ k₃ (w (s + r.castSucc)) = 0 :=
      (Equiv.sum_comp (Equiv.addRight r.castSucc) fun s => labOut k₁ k₃ (w s)).trans hw
    simp only [e]
    rw [labInt_step k₁ k₃ a u ρ (fun i => w (i + r.castSucc)) h1, ih]

private theorem labWord_out (i : Fin 6) (t : Fin 4) :
    ∑ s, labOut k₁ k₃ (labWord i t s) = 0 := by
  rw [Fin.sum_univ_succAbove _ t.succ]
  simp only [labWord, labAt, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [Fin.sum_univ_succ]
  simp only [labBase, Fin.cons_zero, Fin.cons_succ, out_photon]
  have h : Function.Bijective (source i) := by
    revert i
    decide
  have h1 : ∑ r, outMom k₁ k₃ (source i r) = ∑ r, outMom k₁ k₃ r :=
    Equiv.sum_comp (Equiv.ofBijective _ h) (outMom k₁ k₃)
  rw [h1, Fin.sum_univ_three]
  simp [labOut, outMom]

/-! ### The relations -/

/-- The six terms of the three relations: the line with the new label, and the place. -/
def labTerm : Fin 3 → Fin 6 → Fin 4 × Place :=
  ![![(0, (0, 4)), (1, (0, 4)), (2, (0, 4)), (3, (0, 3)), (3, (0, 4)), (3, (1, 4))],
    ![(2, (1, 1)), (3, (1, 1)), (0, (1, 2)), (0, (2, 1)), (1, (1, 1)), (1, (2, 1))],
    ![(3, (2, 1)), (0, (2, 2)), (0, (2, 4)), (1, (2, 4)), (2, (2, 1)), (2, (2, 4))]]

/-- A label without momentum, put on each line of a loop with four sites. -/
private theorem labInt_relation (v : Fin 4 → Fin 5) {x : Fin 5} (hx : labOut k₁ k₃ x = 0)
    (z : Fin 3) : ∑ n, labInt k₁ k₃ a u ρ (labAt v x (labTerm z n).1) (labTerm z n).2 = 0 := by
  have e (t : Fin 4) (p : Place) : labInt k₁ k₃ a u ρ (labAt v x t) p =
      placeInt (siteAt (fun j => labIdx a u ρ (v j)) (labIdx a u ρ x) t)
        (momAt (labMom k₁ k₃ v) t) p := by
    rw [labInt, labMom_at _ _ _ hx, comp_labAt]
    rfl
  simp only [e, Fin.sum_univ_six]
  revert z
  exact Fin.forall_fin_succ.2 ⟨selfSix_int _ _ _, Fin.forall_fin_two.2 ⟨vertSix_int _ _ _,
    pairSix_int _ _ _⟩⟩

end Words

/-! ### The table -/

/-- The label that stays: the external photon or the derivative. -/
def labStay (y : Bool) : Fin 5 := bif y then 4 else 3

/-- The other one of the two labels. -/
def labMove (y : Bool) : Fin 5 := bif y then 3 else 4

/-- The ten relations for one order of the photons: the kind, and the site from which the loop with
four sites is numbered. For a photon around two sites, half of the rotations suffice. -/
def labRel : Fin 10 → Fin 3 × Fin 4 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 3)]

/-- The word in the term `n` of the relation `z`. -/
def relWord (y : Bool) (z : Fin 10) (i : Fin 6) (n : Fin 6) : Fin 5 → Fin 5 :=
  labAt (fun j => labBase (labStay y) i (j + (labRel z).2)) (labMove y) (labTerm (labRel z).1 n).1

/-- The order with the first photon `r` and the second photon `s`. -/
def orderOf (r s : Fin 3) : Fin 6 := ![![0, 0, 1], ![2, 0, 4], ![3, 5, 0]] r s

/-- The site of a label in a word. -/
def labSite (w : Fin 5 → Fin 5) (x : Fin 5) : Fin 5 :=
  if w 0 = x then 0 else if w 1 = x then 1 else if w 2 = x then 2 else if w 3 = x then 3 else 4

/-- The order of the photons, read from the label that stays. -/
def labOrder (y : Bool) (i : Fin 6) (t : Fin 4) : Fin 6 :=
  bif y then orderOf (source i ⟨t.val % 3, Nat.mod_lt _ (by norm_num)⟩)
    (source i ⟨(t.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩) else i

/-- The line with the derivative, if the word `relWord` is numbered from the external photon. -/
def codeLine (y : Bool) (z : Fin 10) (n : Fin 6) : Fin 4 :=
  let w := relWord y z 0 n
  Fin.ofNat 4 ((labSite w 4 - labSite w 3).val - 1)

/-- The order of the photons, if the word `relWord` is numbered from the external photon. -/
def codeOrder (y : Bool) (z : Fin 10) (i : Fin 6) (n : Fin 6) : Fin 6 :=
  bif y then
    let r := (3 - (codeLine y z n).val % 3)
    orderOf (source i ⟨r % 3, Nat.mod_lt _ (by norm_num)⟩)
      (source i ⟨(r + 1) % 3, Nat.mod_lt _ (by norm_num)⟩)
  else i

/-- The place, if the word `relWord` is numbered from the external photon. -/
def codePlace (y : Bool) (z : Fin 10) (n : Fin 6) : Place :=
  ((labTerm (labRel z).1 n).2.1, (labTerm (labRel z).1 n).2.2 - labSite (relWord y z 0 n) 3)

/-- The relation and the term in which a line with the derivative and a place occur. -/
def codeInv (y : Bool) (t : Fin 4) (p : Place) : Fin 10 × Fin 6 :=
  bif y then ![
    ![![(0, 4), (1, 2), (2, 1), (3, 0), (0, 3)],
      ![(0, 5), (7, 2), (4, 1), (5, 0), (6, 4)],
      ![(7, 3), (9, 1), (8, 0), (9, 2), (6, 5)]],
    ![![(3, 4), (0, 2), (1, 1), (2, 0), (3, 3)],
      ![(3, 5), (6, 2), (7, 1), (4, 0), (5, 4)],
      ![(6, 3), (8, 5), (9, 0), (8, 4), (5, 5)]],
    ![![(2, 4), (3, 2), (0, 1), (1, 0), (2, 3)],
      ![(2, 5), (5, 2), (6, 1), (7, 0), (4, 4)],
      ![(5, 3), (9, 5), (8, 3), (9, 4), (4, 5)]],
    ![![(1, 4), (2, 2), (3, 1), (0, 0), (1, 3)],
      ![(1, 5), (4, 2), (5, 1), (6, 0), (7, 4)],
      ![(4, 3), (8, 1), (9, 3), (8, 2), (7, 5)]]] t p.1 p.2
  else ![
    ![![(1, 3), (1, 4), (2, 2), (3, 1), (0, 0)],
      ![(7, 4), (1, 5), (4, 2), (5, 1), (6, 0)],
      ![(7, 5), (4, 3), (8, 1), (9, 3), (8, 2)]],
    ![![(1, 0), (2, 3), (2, 4), (3, 2), (0, 1)],
      ![(7, 0), (4, 4), (2, 5), (5, 2), (6, 1)],
      ![(9, 4), (4, 5), (5, 3), (9, 5), (8, 3)]],
    ![![(1, 1), (2, 0), (3, 3), (3, 4), (0, 2)],
      ![(7, 1), (4, 0), (5, 4), (3, 5), (6, 2)],
      ![(9, 0), (8, 4), (5, 5), (6, 3), (8, 5)]],
    ![![(1, 2), (2, 1), (3, 0), (0, 3), (0, 4)],
      ![(7, 2), (4, 1), (5, 0), (6, 4), (0, 5)],
      ![(9, 1), (8, 0), (9, 2), (6, 5), (7, 3)]]] t p.1 p.2

/-- The word in a relation is a rotation of the word that the table gives. -/
theorem code_spec : ∀ (y : Bool) (z : Fin 10) (i n : Fin 6) (j : Fin 5), relWord y z i n j =
    labWord (codeOrder y z i n) (codeLine y z n) (j + -labSite (relWord y z 0 n) 3) := by
  decide +kernel

/-- All words of one relation have the same order, read from the label that stays, and the same
arrangement. -/
theorem code_order : ∀ (y : Bool) (z : Fin 10) (i n : Fin 6),
    labOrder y (codeOrder y z i n) (codeLine y z n) = i ∧
      arr (codeOrder y z i n) (codeLine y z n) (codePlace y z n) =
        arr (codeOrder y z i 0) (codeLine y z 0) (codePlace y z 0) := by
  decide +kernel

/-- Each word with a place occurs in a relation. -/
theorem code_inv : ∀ (y : Bool) (i : Fin 6) (t : Fin 4) (p : Place),
    codeOrder y (codeInv y t p).1 (labOrder y i t) (codeInv y t p).2 = i ∧
      codeLine y (codeInv y t p).1 (codeInv y t p).2 = t ∧
        codePlace y (codeInv y t p).1 (codeInv y t p).2 = p := by
  decide +kernel

/-- The word with a place that belongs to a term of a relation. -/
private def code (y : Bool) (x : (Fin 10 × Fin 6) × Fin 6) : Fin 6 × Fin 4 × Place :=
  (codeOrder y x.1.1 x.1.2 x.2, codeLine y x.1.1 x.2, codePlace y x.1.1 x.2)

private theorem code_bijective (y : Bool) : Function.Bijective (code y) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun ⟨i, t, p⟩ => ?_, by simp⟩
  obtain ⟨h1, h2, h3⟩ := code_inv y i t p
  exact ⟨(((codeInv y t p).1, labOrder y i t), (codeInv y t p).2),
    Prod.ext h1 (Prod.ext h2 h3)⟩

/-! ### The theorem -/

section Route

variable (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4)

/-- **The sum over the words vanishes** if the coefficients depend only on the arrangement and on
the order of the photons, read from the external photon or from the derivative. -/
theorem sum_order (y : Bool) (h : Fin 6 → Fin 3 → ℂ) :
    ∑ x : Fin 6 × Fin 4 × Place, h (labOrder y x.1 x.2.1) (arr x.1 x.2.1 x.2.2) *
      labInt k₁ k₃ a u ρ (labWord x.1 x.2.1) x.2.2 = 0 := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (code_bijective y)), Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x _ => ?_
  obtain ⟨z, i⟩ := x
  have hx : labOut k₁ k₃ (labMove y) = 0 := by cases y <;> rfl
  have e (n : Fin 6) : labInt k₁ k₃ a u ρ (labWord (codeOrder y z i n) (codeLine y z n))
      (codePlace y z n) = labInt k₁ k₃ a u ρ (labAt (fun j => labBase (labStay y) i
        (j + (labRel z).2)) (labMove y) (labTerm (labRel z).1 n).1)
          (labTerm (labRel z).1 n).2 := by
    have h1 := labInt_turn k₁ k₃ a u ρ _ (labWord_out k₁ k₃ (codeOrder y z i n) (codeLine y z n))
      (-labSite (relWord y z 0 n) 3) (labTerm (labRel z).1 n).2.1 (labTerm (labRel z).1 n).2.2
    rw [← funext (code_spec y z i n), ← sub_eq_add_neg] at h1
    exact h1.symm
  have h2 := labInt_relation k₁ k₃ a u ρ
    (fun j => labBase (labStay y) i (j + (labRel z).2)) hx (labRel z).1
  simp only [Equiv.ofBijective_apply, code, code_order, e]
  rw [← Finset.mul_sum, h2, mul_zero]

/-- The photon `c` comes before the photon `c'`. -/
def before (c c' : Fin 3) (i : Fin 6) : Bool :=
  decide (∃ r s, source i r = c ∧ source i s = c' ∧ r < s)

private theorem route_int : ∀ (c c' : Fin 3) (i : Fin 6) (t : Fin 4),
    ((if ∃ r, source i r = c ∧ t.val ≤ r.val then 1 else 0) -
      if ∃ r, source i r = c' ∧ t.val ≤ r.val then 1 else 0 : ℤ) =
    (if before c c' (labOrder true i t) then 1 else 0) -
      if before c c' (labOrder false i t) then 1 else 0 := by
  decide +kernel

/-- The difference of two routes is a function of the order read from the derivative, minus the
same function of the order read from the external photon. -/
theorem routeCoeff_sub (c c' : Fin 3) (i : Fin 6) (t : Fin 4) :
    routeCoeff c i t - routeCoeff c' i t = (if before c c' (labOrder true i t) then 1 else 0) -
      if before c c' (labOrder false i t) then 1 else 0 := by
  have h := congrArg (Int.cast : ℤ → ℂ) (route_int c c' i t)
  push_cast at h
  exact h

/-- The integral of `classRing` as a sum of integrals of places. -/
theorem integral_classRing (E c : Fin 3) :
    ∫ x : E4 × E4, (((sqE x.2)⁻¹ : ℝ) : ℂ) * classRing E c k₁ k₃ x.1 x.2 a u ρ =
      ∑ x : Fin 6 × Fin 4 × Place, routeCoeff c x.1 x.2.1 *
        ((if arr x.1 x.2.1 x.2.2 = E then 1 else 0) *
          labInt k₁ k₃ a u ρ (labWord x.1 x.2.1) x.2.2) := by
  have e (x : E4 × E4) : (((sqE x.2)⁻¹ : ℝ) : ℂ) * classRing E c k₁ k₃ x.1 x.2 a u ρ =
      ∑ y : Fin 6 × Fin 4 × Place, routeCoeff c y.1 y.2.1 *
        ((if arr y.1 y.2.1 y.2.2 = E then 1 else 0) * (photonE x.2 *
          subPlace (fun j => labIdx a u ρ (labWord y.1 y.2.1 j))
            (fun j => x.1 + labMom k₁ k₃ (labWord y.1 y.2.1) j) x.2 y.2.2)) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type (α₁ := Fin 4) (α₂ := Place), classRing, Finset.mul_sum,
      wordSite_lab, wordMom_lab, photonE]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  simp only [e]
  rw [integral_finsetSum _ fun y _ => ((integrable_place _ _ _).const_mul _).const_mul _]
  simp only [integral_const_mul]
  rfl

end Route

/-- **The route of the external momentum does not matter.** The integral of the words of one
arrangement is the same for each photon at which the external momentum leaves the loop. -/
theorem integral_classRing_route (E c c' : Fin 3) (k₁ k₃ : E4) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) :
    ∫ x : E4 × E4, (((sqE x.2)⁻¹ : ℝ) : ℂ) * classRing E c k₁ k₃ x.1 x.2 a u ρ =
      ∫ x : E4 × E4, (((sqE x.2)⁻¹ : ℝ) : ℂ) * classRing E c' k₁ k₃ x.1 x.2 a u ρ := by
  rw [integral_classRing, integral_classRing, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have h (y : Bool) := sum_order k₁ k₃ a u ρ y fun i E' =>
    (if before c c' i then 1 else 0) * if E' = E then 1 else 0
  refine Eq.trans ?_ (sub_eq_zero.2 ((h true).trans (h false).symm))
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← sub_mul, routeCoeff_sub]
  ring

end QED.FourLoop.LoopB.Labels

end
