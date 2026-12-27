/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.CompactTarget
public import QED.DimReg.GaussCert.Route
public import QED.FourLoop.SetThree.Num.Ct.Labels
public import QED.FourLoop.SetThree.Num.Statement

/-!
# From lists of labels to linear combinations of values

* `val_massTgt`: the terms `massTgt` of a density with a massive photon, which are products of
  linear forms applied to one label, are the combination `shiftLabs` of labels;
* `LabList.comb`: a combination of labels as a `Comb`, with packed labels, and `comb_val`: its value
  is the real part of the value of the combination, if the powers are in the range of the packing.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.ThreeLoop QED.DimReg.DilVal
open QED.DimReg.F3cJet QED.Algebra.IBPCert QED.Algebra.CompactCert QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE

namespace QED.FourLoop.SetThree.Num

variable {P : Prob} {d t : ℝ}

/-! ### Products of linear forms -/

theorem prod_massForms_cast {K : ℕ} (h : 9 = K) (p : Fin 9) (k : ℕ → ℕ) :
    ((massForms p fun b => k b).map fun ℓ => ℓ.poly P t K).prod =
      ∏ b : Fin K, (MvPolynomial.X b +
        MvPolynomial.C (if b = Fin.cast h p then -t else 0)) ^ k b := by
  subst h
  exact prod_massForms p fun b => k b

/-- **The terms of a density with a massive photon are labels.** -/
theorem val_massTgt {κ k : ℕ} (h9 : 9 = (P.sec k).N + (P.sec k).M) (hk : κ / 16 ^ 9 = k)
    {νL : List ℤ} (hν : ∀ j < 9, (dgt κ j : ℤ) - 6 = νL.getD j 0) (p : Fin 9) (sg : List ℤ → ℤ)
    {labels : LinComb} (hl : labelsOk labels νL = true) :
    ((massTgt p νL sg labels).map fun u =>
      evL u.1 (d : ℂ) (t : ℂ) * prodVal P d t u.2 κ).sum =
        LabList.val P d t k (shiftLabs sg 9 p (νL.getD p 0) labels) := by
  have hle : ∀ u ∈ labels, ∀ b < 9, u.1.getD b 0 ≤ νL.getD b 0 := fun u hu b hb => by
    have h := List.all_eq_true.1 hl u hu
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq] at h
    exact h.1 ⟨b, hb⟩
  have h1 := val_shiftLabs P d t k sg (Fin.cast h9 p) νL labels fun u hu => hle u hu p p.2
  have h0 : LabList.val P d t k (shiftLabs sg 9 p (νL.getD p 0) labels) =
      LabList.val P d t k (shiftLabs sg ((P.sec k).N + (P.sec k).M) p (νL.getD p 0) labels) :=
    congrArg (fun K => LabList.val P d t k (shiftLabs sg K p (νL.getD p 0) labels)) h9
  refine Eq.trans ?_ (h0.trans h1).symm
  rw [massTgt, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  simp only [Function.comp_apply]
  have h2 : ((massForms p (gPow νL u.1)).map fun ℓ => ℓ.poly P t _).prod = _ :=
    prod_massForms_cast h9 p fun b : ℕ => (νL.getD b 0 - u.1.getD b 0).toNat
  rw [evL_polyD2, prodVal_eq hk, h2, ← GaussForm.polyVal_shift, pow_zero,
    one_mul, mul_comm (sg u.1 : ℂ)]
  refine congrArg (_ * GaussForm.polyVal _ _ _ _ · _) ?_
  funext b
  have hb : (b : ℕ) < 9 := b.2.trans_eq h9.symm
  have h3 := hle u hu b hb
  rw [idx, hν b hb, toVec]
  omega

/-! ### Packed labels -/

/-- The powers are in the range of the packing. -/
def InRange (n : List ℤ) : Prop := n.length = 9 ∧ ∀ x ∈ n, -6 ≤ x ∧ x ≤ 9

theorem value_packLab {k : ℕ} (h9 : (P.sec k).N + (P.sec k).M = 9) {n : List ℤ} (h : InRange n) :
    P.value d t (packLab k n) = P.val d t k (toVec _ n) := by
  have hlt : shPack n < 16 ^ 9 := (shPack_lt n h.2).trans_eq (by rw [h.1])
  have hsec : packLab k n / 16 ^ 9 = k := by
    rw [packLab, add_comm, Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt hlt, zero_add]
  rw [Prob.value_eq hsec]
  refine congrArg _ (funext fun j => ?_)
  have hj : (j : ℕ) < 9 := j.2.trans_eq h9
  have hj' : (j : ℕ) < n.length := hj.trans_eq h.1.symm
  have hr := h.2 _ (List.getElem_mem hj')
  have hr' : n.getD j 0 = n[(j : ℕ)] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; rfl
  rw [idx, packLab, dgt_add_mul k 9 _ j hj, dgt_shPack n h.2 j hj', toVec, hr']
  omega

theorem evL_ofReal (l : List (ℕ × ℕ × ℤ)) (x y : ℝ) :
    evL l (x : ℂ) (y : ℂ) = ((evL l x y : ℝ) : ℂ) := by
  induction l with
  | nil => simp
  | cons u l ih => rw [evL_cons, evL_cons, ih]; push_cast; ring

/-- A combination of labels of the sector `k`, times a number, as a linear combination of values of
packed labels. -/
noncomputable def LabList.comb (r : ℝ) (k : ℕ) (l : LabList) : Comb :=
  l.map fun u => (fun d T => r * evL u.1 d T, packLab k u.2)

theorem Comb.val_append (E E' : Comb) (P : Prob) (d T : ℝ) :
    Comb.val (E ++ E') P d T = E.val P d T + E'.val P d T := by simp [Comb.val]

theorem Comb.val_flatMap {ι : Type*} (l : List ι) (f : ι → Comb) (P : Prob) (d T : ℝ) :
    Comb.val (l.flatMap f) P d T = (l.map fun i => (f i).val P d T).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, Comb.val_append, ih, List.map_cons, List.sum_cons]

/-- **The value of the linear combination.** -/
theorem comb_val (r : ℝ) {k : ℕ} (h9 : (P.sec k).N + (P.sec k).M = 9) {l : LabList}
    (h : ∀ u ∈ l, InRange u.2) :
    (LabList.comb r k l).val P d t = r * (LabList.val P d t k l).re := by
  induction l with
  | nil => simp [LabList.comb, Comb.val, LabList.val_nil]
  | cons u l ih =>
    have h1 := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [LabList.val_cons, Complex.add_re, evL_ofReal, Complex.re_ofReal_mul, mul_add, ← h1,
      ← value_packLab h9 (h u List.mem_cons_self)]
    simp only [LabList.comb, List.map_cons, Comb.val, List.sum_cons, labelVal]
    ring

/-! ### The range of the powers -/

/-- The powers of a table with `K` lines are in the range of the packing. -/
def rangeOk (K : ℕ) (labels : LinComb) : Bool :=
  labels.all fun u => decide (u.1.length = K) && u.1.all fun x => decide (-6 ≤ x ∧ x ≤ 9)

theorem range_of_rangeOk {K : ℕ} {labels : LinComb} (h : rangeOk K labels = true) :
    ∀ u ∈ labels, u.1.length = K ∧ ∀ x ∈ u.1, -6 ≤ x ∧ x ≤ 9 := fun u hu => by
  have h1 := List.all_eq_true.1 h u hu
  simpa only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using h1

theorem getD_range {n : List ℤ} (h : ∀ x ∈ n, -6 ≤ x ∧ x ≤ 9) (b : ℕ) :
    -6 ≤ n.getD b 0 ∧ n.getD b 0 ≤ 9 := by
  rw [List.getD_eq_getElem?_getD]
  rcases lt_or_ge b n.length with hb | hb
  · rw [List.getElem?_eq_getElem hb]; exact h _ (List.getElem_mem hb)
  · rw [List.getElem?_eq_none hb]; norm_num

theorem range_plainLabs {K : ℕ} {sg : List ℤ → ℤ} {labels : LinComb}
    (h : rangeOk K labels = true) :
    ∀ u ∈ plainLabs sg labels, u.2.length = K ∧ ∀ x ∈ u.2, -6 ≤ x ∧ x ≤ 9 := by
  simp only [plainLabs, List.mem_map]
  rintro _ ⟨u, hu, rfl⟩
  exact range_of_rangeOk h u hu

theorem range_shiftLabs {K q : ℕ} {ν : ℤ} {sg : List ℤ → ℤ} {labels : LinComb}
    (h : rangeOk K labels = true) (hν : -6 ≤ ν ∧ ν ≤ 9) :
    ∀ u ∈ shiftLabs sg K q ν labels, u.2.length = K ∧ ∀ x ∈ u.2, -6 ≤ x ∧ x ≤ 9 := by
  simp only [shiftLabs, List.mem_flatMap, List.mem_map, List.mem_range]
  rintro _ ⟨u, hu, j, hj, rfl⟩
  have h1 := getD_range (range_of_rangeOk h u hu).2
  refine ⟨by simp, fun x hx => ?_⟩
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · have := h1 q
    omega
  · exact h1 b

theorem range_prodLabs {pat : List (ℕ × ℕ)} {l₁ l₂ : LabList}
    (h₁ : ∀ u ∈ l₁, ∀ x ∈ u.2, -6 ≤ x ∧ x ≤ 9) (h₂ : ∀ u ∈ l₂, ∀ x ∈ u.2, -6 ≤ x ∧ x ≤ 9) :
    ∀ u ∈ prodLabs pat l₁ l₂, u.2.length = pat.length ∧ ∀ x ∈ u.2, -6 ≤ x ∧ x ≤ 9 := by
  simp only [prodLabs, List.mem_flatMap, List.mem_map]
  rintro _ ⟨u, hu, v, hv, rfl⟩
  refine ⟨by simp [glueLab], fun x hx => ?_⟩
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · exact getD_range (h₁ u hu) _
  · exact getD_range (h₂ v hv) _
  · norm_num

end QED.FourLoop.SetThree.Num

end
