/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Sector
public import QED.DimReg.GaussSub

/-!
# Kernel checks of linear combinations: integration by parts

The finite checks on integer data for one sector, and what they prove for the values of labels.

* `Sec.ok`: the conditions on the lines of a sector (`Sec.lines_of_ok`).
* `Mov.ok`: an infinitesimal change of the momenta gives a relation by integration by parts for
  each label (`Mov.relation`).
-/

@[expose] public section

open QED.Algebra.CompactCert Matrix Set

namespace QED.DimReg.GaussCert

/-! ### Linear forms and matrices of integers -/

theorem Sec.form_apply (S : Sec) (L : ℕ) (t : ℝ) (h : Fin (S.N + S.M)) (i j : Fin (L + 1)) :
    (S.form L t).B h i j = ((S.var h).mat i j : ℝ) / 2 := rfl

theorem Sec.form_m (S : Sec) (L : ℕ) (t : ℝ) (h : Fin (S.N + S.M)) :
    (S.form L t).m h = (S.var h).a + (S.var h).b * t := rfl

theorem Var.mat_comm (w : Var) (i j : ℕ) : w.mat i j = w.mat j i := by
  unfold Var.mat; ring

theorem Sec.form_symm (S : Sec) (L : ℕ) (t : ℝ) (h) : ((S.form L t).B h).IsSymm := by
  ext i j
  rw [transpose_apply, Sec.form_apply, Sec.form_apply, Var.mat_comm]

/-- The coefficient of the variable `b` in a list of terms. -/
noncomputable def coef (cs : List (ℕ × ℤ)) (b : ℕ) : ℝ :=
  (cs.map fun u => if u.1 = b then (u.2 : ℝ) else 0).sum

theorem sum_coef {K : ℕ} {cs : List (ℕ × ℤ)} (h : ∀ u ∈ cs, u.1 < K) (F : ℕ → ℝ) :
    ∑ b : Fin K, coef cs b * F b = (cs.map fun u => (u.2 : ℝ) * F u.1).sum := by
  induction cs with
  | nil => simp [coef]
  | cons u cs ih =>
    have h1 := h u List.mem_cons_self
    simp only [coef, List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib] at ih ⊢
    rw [ih fun u hu => h u (List.mem_cons_of_mem _ hu),
      Finset.sum_eq_single_of_mem (⟨u.1, h1⟩ : Fin K) (Finset.mem_univ _) fun b _ hb => ?_]
    · simp
    · rw [ite_eq_right fun h => hb (Fin.ext h.symm), zero_mul]

theorem sum_coef' {K : ℕ} {cs : List (ℕ × ℤ)} (h : ∀ u ∈ cs, u.1 < K) (F : ℕ → ℂ) :
    ∑ b : Fin K, (coef cs b : ℂ) * F b = (cs.map fun u => (u.2 : ℂ) * F u.1).sum := by
  induction cs with
  | nil => simp [coef]
  | cons u cs ih =>
    have h1 := h u List.mem_cons_self
    simp only [coef, List.map_cons, List.sum_cons, Complex.ofReal_add, add_mul,
      Finset.sum_add_distrib] at ih ⊢
    rw [ih fun u hu => h u (List.mem_cons_of_mem _ hu),
      Finset.sum_eq_single_of_mem (⟨u.1, h1⟩ : Fin K) (Finset.mem_univ _) fun b _ hb => ?_]
    · simp
    · rw [ite_eq_right fun h => hb (Fin.ext h.symm), Complex.ofReal_zero, zero_mul]

theorem Lin.poly_eq (ℓ : Lin) (P : Prob) (t : ℝ) {K : ℕ} (h : ∀ u ∈ ℓ.cs, u.1 < K) :
    ℓ.poly P t K = ∑ b : Fin K, MvPolynomial.C (coef ℓ.cs b) * MvPolynomial.X b +
      MvPolynomial.C (P.sq t * ℓ.e + (ℓ.m₀ + ℓ.m₁ * t)) := by
  rw [Lin.poly, Lin.const_eq]
  congr 1
  generalize ℓ.cs = cs at h
  induction cs with
  | nil => simp [coef]
  | cons u cs ih =>
    have h1 := h u List.mem_cons_self
    simp only [coef, List.map_cons, List.sum_cons, map_add, add_mul,
      Finset.sum_add_distrib] at ih ⊢
    rw [ih fun u hu => h u (List.mem_cons_of_mem _ hu), dite_eq_left h1,
      add_left_inj, Finset.sum_eq_single_of_mem (⟨u.1, h1⟩ : Fin K) (Finset.mem_univ _)
        fun b _ hb => ?_]
    · simp
    · rw [ite_eq_right fun h => hb (Fin.ext h.symm), map_zero, zero_mul]

theorem extSq_apply {L : ℕ} (a c : Fin (L + 1)) :
    (extSq L) a c = if (a : ℕ) = L ∧ (c : ℕ) = L then 1 else 0 := by
  rw [extSq, single_apply]
  refine if_congr ?_ rfl rfl
  rw [Fin.ext_iff, Fin.ext_iff, Fin.val_last, eq_comm, @eq_comm _ L c]

/-! ### The conditions on the lines -/

/-- The variable is the square of one combination of the momenta with a loop momentum in it, and
its constant is not negative. -/
def Var.isLine (w : Var) (L : ℕ) : Bool :=
  decide (w.u = w.v) && (decide (0 ≤ w.a) && (decide (0 ≤ w.b) &&
    (List.range L).any fun j => decide (w.u.getD j 0 ≠ 0)))

/-- The loop parts of the vectors `us` span: the rows of `C` give `D` times the unit vectors. -/
def spanOk (L : ℕ) (us : List (List ℤ)) (D : ℤ) (C : List (List ℤ)) : Bool :=
  decide (D ≠ 0) && (List.range L).all fun a => (List.range L).all fun c =>
    decide ((List.zipWith (fun x u => x * u.getD c 0) (C.getD a []) us).sum =
      if a = c then D else 0)

theorem zipWith_sum {L : ℕ} {v : Fin L → ℝ} : ∀ (r : List ℤ) (us : List (List ℤ)),
    (∀ u ∈ us, ∑ c : Fin L, (u.getD c 0 : ℝ) * v c = 0) →
      ∑ c : Fin L, (((List.zipWith (fun x u => x * u.getD c 0) r us).sum : ℤ) : ℝ) * v c = 0
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: r, u :: us, h => by
    have h1 := zipWith_sum r us fun u hu => h u (List.mem_cons_of_mem _ hu)
    have h2 := h u List.mem_cons_self
    simp only [List.zipWith_cons_cons, List.sum_cons, Int.cast_add, Int.cast_mul, add_mul,
      Finset.sum_add_distrib, h1, mul_assoc, ← Finset.mul_sum, h2, mul_zero, add_zero]

theorem spanOk_eq_zero {L : ℕ} {us : List (List ℤ)} {D : ℤ} {C : List (List ℤ)}
    (h : spanOk L us D C = true) {v : Fin L → ℝ}
    (hv : ∀ u ∈ us, ∑ c : Fin L, (u.getD c 0 : ℝ) * v c = 0) : v = 0 := by
  simp only [spanOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  funext a
  have h1 := zipWith_sum (C.getD a []) us hv
  rw [Finset.sum_congr rfl fun c _ => by rw [h.2 a a.2 c c.2],
    Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun c _ hc => by
      rw [ite_eq_right fun h => hc (Fin.ext h.symm), Int.cast_zero, zero_mul],
    ite_eq_left rfl] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast h.1)

section Lines

variable {S : Sec} {L : ℕ} {t s : ℝ}

/-- The vector of a line. -/
def Var.vec (w : Var) (L : ℕ) (j : Fin (L + 1)) : ℝ := (w.u.getD j 0 : ℝ)

theorem Sec.form_line {h : Fin (S.N + S.M)} (hl : (S.var h).isLine L = true) :
    (S.form L t).B h = vecMulVec ((S.var h).vec L) ((S.var h).vec L) := by
  simp only [Var.isLine, Bool.and_eq_true, decide_eq_true_eq] at hl
  ext i j
  rw [Sec.form_apply, Var.mat, ← hl.1, vecMulVec_apply, Var.vec, Var.vec]
  push_cast
  ring

theorem Sec.dot_eq_zero {h : Fin (S.N + S.M)} (hl : (S.var h).isLine L = true) {v : Fin L → ℝ}
    (hv : ((S.form L t).B h).mulVec (GaussForm.loopVec v) = 0) :
    ∑ c : Fin L, ((S.var h).u.getD c 0 : ℝ) * v c = 0 := by
  have hl' := hl
  simp only [Var.isLine, Bool.and_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq] at hl'
  obtain ⟨-, -, -, j, hj, h1⟩ := hl'
  rw [Sec.form_line hl, vecMulVec_mulVec, GaussForm.dotProduct_loopVec] at hv
  have h2 := congrFun hv ⟨j, hj.trans L.lt_succ_self⟩
  rw [Pi.smul_apply, op_smul_eq_smul, smul_eq_mul, Pi.zero_apply] at h2
  refine (mul_eq_zero.1 h2).resolve_right ?_
  simpa [Var.vec] using h1

/-- The conditions on the lines `f` of a sector. -/
theorem Sec.lines_of_span {n : ℕ} {f : Fin n ↪ Fin (S.N + S.M)} {us : List (List ℤ)} {D : ℤ}
    {C : List (List ℤ)} (h : spanOk L us D C = true) (hus : ∀ u ∈ us, ∃ i, u = (S.var (f i)).u)
    (hf : ∀ i, (S.var (f i)).isLine L = true) (ht : 0 ≤ t) :
    (S.form L t).Lines f s := by
  refine GaussForm.lines_of_span (S.form_symm L t) (fun i => ?_) (fun i => ?_) fun v hv => ?_
  · refine ⟨_, Sec.form_line (hf i), ?_⟩
    have h1 := hf i
    simp only [Var.isLine, Bool.and_eq_true, List.any_eq_true, List.mem_range,
      decide_eq_true_eq] at h1
    obtain ⟨-, -, -, j, hj, h1⟩ := h1
    exact ⟨⟨j, hj⟩, by simpa [Var.vec] using h1⟩
  · have h1 := hf i
    simp only [Var.isLine, Bool.and_eq_true, decide_eq_true_eq] at h1
    rw [Sec.form_m]
    have h2 : (0 : ℝ) ≤ (S.var (f i)).a := by exact_mod_cast h1.2.1
    have h3 : (0 : ℝ) ≤ (S.var (f i)).b := by exact_mod_cast h1.2.2.1
    positivity
  · refine spanOk_eq_zero h fun u hu => ?_
    obtain ⟨i, rfl⟩ := hus u hu
    exact Sec.dot_eq_zero (hf i) (hv i)

/-- The finite check for the lines of a sector. -/
def Sec.ok (S : Sec) (L : ℕ) (D : ℤ) (C : List (List ℤ)) : Bool :=
  ((List.range S.N).all fun h => (S.var h).isLine L) &&
    spanOk L ((List.range S.N).map fun h => (S.var h).u) D C

/-- **The conditions on the lines of a sector.** -/
theorem Sec.lines_of_check {D : ℤ} {C : List (List ℤ)} (h : S.ok L D C = true) (ht : 0 ≤ t) :
    (S.form L t).Lines S.lines s := by
  simp only [Sec.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  refine Sec.lines_of_span h.2 (fun u hu => ?_) (fun i => h.1 i i.2) ht
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
  exact ⟨⟨i, List.mem_range.1 hi⟩, rfl⟩

/-- The case `0 ≤ s` of `Sec.lines_of_check`. -/
theorem Sec.lines_of_ok {D : ℤ} {C : List (List ℤ)} (h : S.ok L D C = true) (ht : 0 ≤ t)
    (_ : 0 ≤ s) : (S.form L t).Lines S.lines s :=
  Sec.lines_of_check h ht

end Lines

/-! ### Labels -/

section Labels

variable {P : Prob} {d t : ℝ}

theorem Prob.value_eq {κ k : ℕ} (h : κ / 16 ^ 9 = k) :
    P.value d t κ = P.val d t k (idx _ κ) := by subst h; rfl

/-- The powers of the numerators of the label `κ` in the sector `k` are at most `0`. -/
def Prob.Num (P : Prob) (k κ : ℕ) : Prop :=
  κ / 16 ^ 9 = k ∧ ∀ h < (P.sec k).M, dgt κ ((P.sec k).N + h) ≤ 6

theorem mem_range_lines {S : Sec} {b : Fin (S.N + S.M)} : b ∈ range S.lines ↔ (b : ℕ) < S.N :=
  ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun h => ⟨⟨b, h⟩, rfl⟩⟩

theorem Prob.Num.off {k κ : ℕ} (h : P.Num k κ) :
    GaussForm.Off (P.sec k).lines (idx ((P.sec k).N + (P.sec k).M) κ) := by
  intro b hb
  rw [mem_range_lines, not_lt] at hb
  have h1 := h.2 (b - (P.sec k).N) (by omega)
  rw [Nat.add_sub_cancel' hb] at h1
  simp only [idx]
  omega

/-- The value of a linear form applied to the label `κ`. -/
noncomputable def linV (P : Prob) (d t : ℝ) (ℓ : Lin) (κ : ℕ) : ℂ :=
  (ℓ.cs.map fun u => (u.2 : ℂ) * P.value d t (κ - 16 ^ u.1)).sum +
    ((ℓ.c₀ P : ℂ) + ℓ.c₁ P * t) * P.value d t κ

theorem linV_eq {ℓ : Lin} {κ k : ℕ} (hκ : κ / 16 ^ 9 = k) (hK : (P.sec k).N + (P.sec k).M ≤ 9)
    (hℓ : ℓ.In P k) (hd : ∀ u ∈ ℓ.cs, 1 ≤ dgt κ u.1) {c : Fin ((P.sec k).N + (P.sec k).M) → ℝ}
    (hc : ∀ b, c b = coef ℓ.cs b) :
    linV P d t ℓ κ = ∑ b, (c b : ℂ) * P.val d t k (idx _ κ - Pi.single b 1) +
      (P.sq t * ℓ.e + (ℓ.m₀ + ℓ.m₁ * t) : ℝ) * P.val d t k (idx _ κ) := by
  have h1 := sum_coef' (K := (P.sec k).N + (P.sec k).M) hℓ fun u =>
    if h : u < _ then P.val d t k (idx _ κ - Pi.single ⟨u, h⟩ 1) else 0
  simp only [Fin.is_lt, dite_true, Fin.eta] at h1
  simp only [hc]
  rw [linV, h1, ← Lin.const_eq, P.value_eq hκ]
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    have h2 := hℓ u hu
    rw [dite_eq_left h2, P.value_eq ((sec_sub (hd u hu) (h2.trans_le hK)).trans hκ),
      idx_sub (hd u hu) h2]
  · push_cast
    ring

/-! ### Relations by integration by parts -/

/-- **A move**: in the sector `k`, the momentum of number `i` is changed by a multiple of the
momentum of number `j`. The forms `ls` are the changes of the variables. -/
structure Mov where
  /-- The sector. -/
  k : ℕ
  /-- The number of the changed loop momentum. -/
  i : ℕ
  /-- The number of the momentum which is added. -/
  j : ℕ
  /-- The changes of the variables. -/
  ls : List Lin

/-- The form without terms. -/
def Lin.nil : Lin := ⟨[], 0, 0, 0⟩

/-- The finite check of a move. -/
def Mov.ok (m : Mov) (P : Prob) : Bool :=
  let S := P.sec m.k
  let K := S.N + S.M
  decide (m.k < P.secs.length) && (decide (K ≤ 9) && (decide (m.i < P.L) && (decide (m.j ≤ P.L) &&
    (decide (m.ls.length = K) && (List.range K).all fun h =>
      let ℓ := m.ls.getD h Lin.nil
      (ℓ.cs.all fun u => decide (u.1 < K)) &&
      (decide (0 = (ℓ.cs.map fun u => u.2 * (S.var u.1).a).sum + ℓ.m₀) &&
      (decide (0 = (ℓ.cs.map fun u => u.2 * (S.var u.1).b).sum + ℓ.m₁) &&
      (List.range (P.L + 1)).all fun a => (List.range (P.L + 1)).all fun b =>
        decide ((if b = m.j then (S.var h).mat a m.i else 0) +
            (if a = m.j then (S.var h).mat m.i b else 0) =
          (ℓ.cs.map fun u => u.2 * (S.var u.1).mat a b).sum +
            if a = P.L ∧ b = P.L then 2 * ℓ.e else 0)))))))

/-- The sum of the changes of the variables from the number `h` on, times the powers. -/
noncomputable def rowV (P : Prob) (d t : ℝ) : List Lin → ℕ → ℕ → ℂ
  | [], _, _ => 0
  | ℓ :: ls, h, κ => ((dgt κ h : ℤ) - 6 : ℤ) * linV P d t ℓ (κ + 16 ^ h) + rowV P d t ls (h + 1) κ

/-- The labels for which all powers of a row are in range. -/
def RowDom : List Lin → ℕ → ℕ → Prop
  | [], _, _ => True
  | ℓ :: ls, h, κ => (dgt κ h ≠ 6 → dgt κ h ≤ 14 ∧ ∀ u ∈ ℓ.cs, 1 ≤ dgt (κ + 16 ^ h) u.1) ∧
      RowDom ls (h + 1) κ

theorem rowV_eq (κ : ℕ) : ∀ (ls : List Lin) (h : ℕ), rowV P d t ls h κ =
    ∑ i ∈ Finset.range ls.length, ((dgt κ (h + i) : ℤ) - 6 : ℤ) *
      linV P d t (ls.getD i Lin.nil) (κ + 16 ^ (h + i))
  | [], h => by simp [rowV]
  | ℓ :: ls, h => by
    rw [rowV, rowV_eq κ ls (h + 1), List.length_cons, Finset.sum_range_succ', add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero, add_assoc, add_comm 1]

theorem RowDom.get {κ : ℕ} : ∀ {ls : List Lin} {h : ℕ}, RowDom ls h κ → ∀ i < ls.length,
    dgt κ (h + i) ≠ 6 → dgt κ (h + i) ≤ 14 ∧
      ∀ u ∈ (ls.getD i Lin.nil).cs, 1 ≤ dgt (κ + 16 ^ (h + i)) u.1
  | ℓ :: ls, h, H, 0, _, h1 => H.1 h1
  | ℓ :: ls, h, H, i + 1, hi, h1 => by
    have h2 := H.2.get i (by simpa using hi)
    rw [show h + 1 + i = h + (i + 1) by ring] at h2
    exact h2 h1

/-- **Integration by parts**, for the labels of the sector. -/
theorem Mov.relation {m : Mov} (h : m.ok P = true) (hF : P.Fine d t m.k) {κ : ℕ}
    (hκ : P.Num m.k κ) (hr : RowDom m.ls 0 κ) :
    (if m.i = m.j then (d : ℂ) * P.value d t κ else 0) = rowV P d t m.ls 0 κ := by
  simp only [Mov.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨-, hK, hi, hj, hlen, h⟩ := h
  set S := P.sec m.k with hS
  let ℓ (h : ℕ) : Lin := m.ls.getD h Lin.nil
  let X : Matrix (Fin (P.L + 1)) (Fin (P.L + 1)) ℝ :=
    single ⟨m.i, hi.trans P.L.lt_succ_self⟩ ⟨m.j, Nat.lt_succ_of_le hj⟩ 1
  have hm : (S.form P.L t).Move X (fun h b => coef (ℓ h).cs b) (fun h => (ℓ h).e)
      fun h => (ℓ h).m₀ + (ℓ h).m₁ * t := by
    refine ⟨fun j => ?_, fun b => ?_, fun b => ?_⟩
    · exact single_apply_of_row_ne (fun h => hi.ne (congrArg Fin.val h)) _ _ _
    · obtain ⟨h1, -, -, h2⟩ := h b b.2
      ext a c
      have h3 := h2 a a.2 c c.2
      have h4 : ((S.form P.L t).B b * X) a c = if (c : ℕ) = m.j then
          ((S.var b).mat a m.i : ℝ) / 2 else 0 := by
        split_ifs with hc
        · obtain rfl : c = ⟨m.j, Nat.lt_succ_of_le hj⟩ := Fin.ext hc
          rw [mul_single_apply_same, mul_one, Sec.form_apply]
        · rw [mul_single_apply_of_ne _ _ _ _ _ fun h => hc (congrArg Fin.val h)]
      have h5 : (Xᵀ * (S.form P.L t).B b) a c = if (a : ℕ) = m.j then
          ((S.var b).mat m.i c : ℝ) / 2 else 0 := by
        rw [show Xᵀ = single ⟨m.j, Nat.lt_succ_of_le hj⟩ ⟨m.i, hi.trans P.L.lt_succ_self⟩ 1
          from transpose_single _ _ _]
        split_ifs with hc
        · obtain rfl : a = ⟨m.j, Nat.lt_succ_of_le hj⟩ := Fin.ext hc
          rw [single_mul_apply_same, one_mul, Sec.form_apply]
        · rw [single_mul_apply_of_ne _ _ _ _ _ fun h => hc (congrArg Fin.val h)]
      have h6 := extSq_apply a c
      rw [Matrix.add_apply, h4, h5, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, h6]
      simp only [Matrix.smul_apply, smul_eq_mul, Sec.form_apply]
      have h7 := sum_coef h1 fun b => ((S.var b).mat a c : ℝ) / 2
      rw [h7]
      have h8 := congrArg (Int.cast (R := ℝ)) h3
      push_cast [Int.cast_list_sum] at h8
      rw [List.map_map] at h8
      have h9 : ((ℓ b).cs.map fun u => (u.2 : ℝ) * (((S.var u.1).mat a c : ℝ) / 2)).sum =
          ((ℓ b).cs.map fun u => (u.2 : ℝ) * ((S.var u.1).mat a c : ℝ)).sum / 2 := by
        rw [div_eq_mul_inv, ← List.sum_map_mul_right]
        simp only [div_eq_mul_inv, mul_assoc]
      rw [h9]
      have h10 : ((ℓ b).cs.map fun u => (u.2 : ℝ) * ((S.var u.1).mat a c : ℝ)).sum =
          ((ℓ b).cs.map (Int.cast ∘ fun u => u.2 * (S.var u.1).mat a c)).sum := by
        refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
        simp
      rw [h10]
      split_ifs at h8 ⊢ <;> linarith
    · obtain ⟨h1, h2, h3, -⟩ := h b b.2
      simp only [Sec.form_m]
      have h7 := sum_coef h1 fun b => ((S.var b).a : ℝ) + (S.var b).b * t
      rw [h7]
      have h8 := congrArg (Int.cast (R := ℝ)) h2
      have h9 := congrArg (Int.cast (R := ℝ)) h3
      push_cast [Int.cast_list_sum] at h8 h9
      rw [List.map_map] at h8 h9
      have h10 : ((ℓ b).cs.map fun u => (u.2 : ℝ) * (((S.var u.1).a : ℝ) + (S.var u.1).b * t)).sum =
          ((ℓ b).cs.map (Int.cast ∘ fun u => u.2 * (S.var u.1).a)).sum +
            ((ℓ b).cs.map (Int.cast ∘ fun u => u.2 * (S.var u.1).b)).sum * t := by
        rw [← List.sum_map_mul_right, ← List.sum_map_add]
        refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
        simp
        ring
      rw [h10]
      linear_combination h8 + t * h9
  have h1 := hm.relation (d := d) (s := P.sq t)
    (single_apply_of_row_ne (fun h => hi.ne (congrArg Fin.val h)) _ _ _) hF.1 hF.2 hκ.off
  have h2 : ∑ a : Fin P.L, X a.castSucc a.castSucc = if m.i = m.j then 1 else 0 := by
    have h3 (a : Fin P.L) (_ : a ∈ Finset.univ) (ha : a ≠ ⟨m.i, hi⟩) :
        X a.castSucc a.castSucc = 0 :=
      single_apply_of_row_ne
        (fun h => ha (Fin.ext (congrArg (Fin.val (n := P.L + 1)) h).symm)) _ _ _
    rw [Finset.sum_eq_single_of_mem ⟨m.i, hi⟩ (Finset.mem_univ _) h3]
    simp only [X]
    rw [single_apply]
    refine if_congr ⟨fun h => (congrArg Fin.val h.2).symm, fun h => ⟨rfl, Fin.ext h.symm⟩⟩ rfl rfl
  rw [h2] at h1
  have h3 : (if m.i = m.j then (d : ℂ) * P.value d t κ else 0) =
      ((d * if m.i = m.j then 1 else 0 : ℝ) : ℂ) * P.val d t m.k (idx _ κ) := by
    rw [P.value_eq hκ.1]
    split_ifs <;> simp
  refine h3.trans (h1.trans ?_)
  rw [rowV_eq, hlen, GaussForm.moveSum, Finset.sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [zero_add]
  have h4 : idx (S.N + S.M) κ b = (dgt κ b : ℤ) - 6 := rfl
  rw [h4]
  by_cases h5 : dgt κ b = 6
  · simp [h5]
  · obtain ⟨h6, h7⟩ := hr.get b (by rw [hlen]; exact b.2) (by rwa [zero_add])
    rw [zero_add] at h6 h7
    have hb : (b : ℕ) < 9 := b.2.trans_le hK
    rw [linV_eq ((sec_add h6 hb).trans hκ.1) hK (h b b.2).1 h7 fun _ => rfl, idx_add h6 b.2]
    rfl

end Labels

end QED.DimReg.GaussCert
