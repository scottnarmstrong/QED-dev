/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Check
public import QED.DimReg.GaussVanish

/-!
# Kernel checks of linear combinations: changes of routing, vanishing labels

* `Route.ok`: a change of the momenta expresses a label with powers at most `0` on some lines by
  labels of a sector without these lines (`Route.relation`). With all lines kept it is a symmetry or
  a change of the basis.
* `Zer.ok`: labels with powers at most `0` on some lines vanish (`Zer.relation`).
-/

@[expose] public section

open QED.Algebra.CompactCert Matrix Set QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussCert

variable {P : Prob} {d t : ℝ}

theorem prodVal_eq {κ k : ℕ} (h : κ / 16 ^ 9 = k) (ls : List Lin) : prodVal P d t ls κ =
    ((P.sec k).form P.L t).polyVal (P.sec k).lines d (P.sq t) (idx _ κ)
      (ls.map fun ℓ => ℓ.poly P t _).prod := by subst h; rfl

/-! ### Changes of routing -/

/-- What becomes of a variable: a line of the new sector, or a linear form. -/
inductive Ent where
  /-- The line of number `b`. -/
  | kept (b : ℕ)
  /-- A linear form in the new variables. -/
  | lin (ℓ : Lin)

/-- The linear form of an entry. -/
def Ent.form : Ent → Lin
  | .kept b => ⟨[(b, 1)], 0, 0, 0⟩
  | .lin ℓ => ℓ

/-- **A change of routing** from the sector `k` to the sector `k'`. -/
structure Route where
  /-- The old sector. -/
  k : ℕ
  /-- The new sector. -/
  k' : ℕ
  /-- The entries of the variables of the old sector. -/
  es : List Ent
  /-- For each line of the new sector the number of the line in the old sector. -/
  src : List ℕ
  /-- The matrix of the change of the momenta. -/
  A : List (List ℤ)
  /-- The inverse of the block of the loop momenta. -/
  B : List (List ℤ)
  /-- The linear forms of the variables of the new sector after the change. -/
  pul : List (List ℤ × List ℤ)

/-- The entry of a matrix given by rows. -/
def ent (A : List (List ℤ)) (i j : ℕ) : ℤ := (A.getD i []).getD j 0

/-- The entry of number `h`. -/
def Route.es' (r : Route) (h : ℕ) : Ent := r.es.getD h (.lin Lin.nil)

/-- The variable with the forms after the change. -/
def Route.var (r : Route) (b : ℕ) : Var :=
  let p := r.pul.getD b ([], [])
  ⟨0, 0, p.1, p.2⟩

/-- The entry `b` is not a line, or it is a line which comes from `h`. -/
def Route.back (r : Route) (n h : ℕ) : Ent → Bool
  | .kept b => decide (b < n) && decide (r.src.getD b 0 = h)
  | .lin _ => true

/-- The entry is the line `b`. -/
def Ent.isKept (b : ℕ) : Ent → Bool
  | .kept c => decide (c = b)
  | .lin _ => false

/-- The finite check of a change of routing. -/
def Route.ok (r : Route) (P : Prob) : Bool :=
  let S := P.sec r.k
  let S' := P.sec r.k'
  let K := S.N + S.M
  let K' := S'.N + S'.M
  decide (r.k < P.secs.length) && (decide (r.k' < P.secs.length) && (decide (r.es.length = K) &&
  ((List.range S.N).all (fun h => (S.var h).isLine P.L) &&
  ((List.range P.L).all (fun j => decide (ent r.A P.L j = 0)) &&
  (decide (ent r.A P.L P.L * ent r.A P.L P.L = 1) &&
  ((List.range P.L).all (fun i => (List.range P.L).all fun j =>
    decide (((List.range P.L).map fun a => ent r.A i a * ent r.B a j).sum =
      if i = j then 1 else 0)) &&
  ((List.range K').all (fun b => (List.range (P.L + 1)).all fun j =>
    decide ((r.var b).u.getD j 0 =
      ((List.range (P.L + 1)).map fun a => (S'.var b).u.getD a 0 * ent r.A a j).sum) &&
    decide ((r.var b).v.getD j 0 =
      ((List.range (P.L + 1)).map fun a => (S'.var b).v.getD a 0 * ent r.A a j).sum)) &&
  ((List.range S'.N).all (fun b =>
    decide (r.src.getD b 0 < S.N) && (r.es' (r.src.getD b 0)).isKept b) &&
  (List.range K).all fun h =>
    let ℓ := (r.es' h).form
    r.back S'.N h (r.es' h) &&
    ((ℓ.cs.all fun u => decide (u.1 < K')) &&
    (decide ((S.var h).a = (ℓ.cs.map fun u => u.2 * (S'.var u.1).a).sum + ℓ.m₀) &&
    (decide ((S.var h).b = (ℓ.cs.map fun u => u.2 * (S'.var u.1).b).sum + ℓ.m₁) &&
    (List.range (P.L + 1)).all fun a => (List.range (P.L + 1)).all fun b =>
      decide ((S.var h).mat a b = (ℓ.cs.map fun u => u.2 * (r.var u.1).mat a b).sum +
        if a = P.L ∧ b = P.L then 2 * ℓ.e else 0))))))))))))

/-- The numerators of the label `κ`: each form as often as its power, from the entry `h` on. -/
noncomputable def powers (κ : ℕ) (es : List Ent) : ℕ → List Lin :=
  List.rec (motive := fun _ => ℕ → List Lin) (fun _ => [])
    (fun e _ ih h => Ent.rec (motive := fun _ => List Lin) (fun _ => ih (Nat.succ h))
      (fun ℓ => Nat.rec (motive := fun _ => List Lin) (ih (Nat.succ h)) (fun _ l => ℓ :: l)
        (Nat.sub (nat_lit 6) (digit κ h))) e) es

theorem powers_kept (κ b : ℕ) (es : List Ent) (h : ℕ) :
    powers κ (.kept b :: es) h = powers κ es (h + 1) := rfl

theorem powers_lin (κ : ℕ) (ℓ : Lin) (es : List Ent) (h : ℕ) :
    powers κ (.lin ℓ :: es) h = List.replicate (6 - dgt κ h) ℓ ++ powers κ es (h + 1) := by
  have h1 : ∀ n : ℕ, (Nat.rec (motive := fun _ => List Lin) (powers κ es (h + 1))
      (fun _ l => ℓ :: l) n : List Lin) = List.replicate n ℓ ++ powers κ es (h + 1) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.cons_append, ← ih]
  rw [← h1, ← digit_eq]
  rfl

theorem mem_powers {κ : ℕ} {ℓ : Lin} : ∀ {es : List Ent} {h : ℕ}, ℓ ∈ powers κ es h →
    Ent.lin ℓ ∈ es
  | .kept b :: es, h, H => List.mem_cons_of_mem _ (mem_powers (h := h + 1) H)
  | .lin ℓ' :: es, h, H => by
    rw [powers_lin, List.mem_append] at H
    rcases H with H | H
    · rw [List.eq_of_mem_replicate H]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_powers H)

/-- The factor of an entry. -/
noncomputable def Ent.fac (e : Ent) (P : Prob) (t : ℝ) (K n : ℕ) : MvPolynomial (Fin K) ℝ :=
  match e with
  | .kept _ => 1
  | .lin ℓ => ℓ.poly P t K ^ n

theorem powers_prod (κ K : ℕ) : ∀ (es : List Ent) (h : ℕ),
    ((powers κ es h).map fun ℓ => ℓ.poly P t K).prod =
      ∏ i ∈ Finset.range es.length,
        (es.getD i (.lin Lin.nil)).fac P t K (6 - dgt κ (h + i))
  | [], h => by simp [powers]
  | e :: es, h => by
    rw [List.length_cons, Finset.prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    have h1 := powers_prod κ K es (h + 1)
    simp only [add_assoc, add_comm 1] at h1
    rw [← h1]
    cases e with
    | kept b => rw [powers_kept, Ent.fac, mul_one]
    | lin ℓ =>
      rw [powers_lin, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
        Ent.fac, mul_comm]

/-- The labels `κ` and `κ'` fit to the entries: a line keeps its power, and the other powers of `κ`
are at most `0`. -/
def Fits (κ κ' : ℕ) : List Ent → ℕ → Prop
  | [], _ => True
  | .kept b :: es, h => dgt κ h = dgt κ' b ∧ Fits κ κ' es (h + 1)
  | .lin _ :: es, h => dgt κ h ≤ 6 ∧ Fits κ κ' es (h + 1)

theorem Fits.get {κ κ' : ℕ} : ∀ {es : List Ent} {h : ℕ}, Fits κ κ' es h → ∀ i < es.length,
    (∀ b, es.getD i (.lin Lin.nil) = .kept b → dgt κ (h + i) = dgt κ' b) ∧
      ∀ ℓ, es.getD i (.lin Lin.nil) = .lin ℓ → dgt κ (h + i) ≤ 6
  | .kept b :: es, h, H, 0, _ => by
    refine ⟨fun c hc => ?_, fun ℓ hℓ => ?_⟩
    · cases hc
      exact H.1
    · cases hℓ
  | .lin ℓ :: es, h, H, 0, _ => by
    refine ⟨fun c hc => ?_, fun ℓ' hℓ => H.1⟩
    cases hc
  | .kept b :: es, h, H, i + 1, hi => by
    have h2 := Fits.get H.2 i (by simpa using hi)
    rwa [show h + 1 + i = h + (i + 1) by ring] at h2
  | .lin ℓ :: es, h, H, i + 1, hi => by
    have h2 := Fits.get H.2 i (by simpa using hi)
    rwa [show h + 1 + i = h + (i + 1) by ring] at h2

theorem Ent.isKept_iff {b : ℕ} {e : Ent} : e.isKept b = true ↔ e = .kept b := by
  cases e <;> simp [Ent.isKept]

theorem list_sum_eq (n : ℕ) (f : ℕ → ℤ) : ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [← Finset.sum_range]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- A linear form of matrices, entry by entry. -/
theorem cast_sum {cs : List (ℕ × ℤ)} (f : ℕ → ℤ) :
    (((cs.map fun u => u.2 * f u.1).sum : ℤ) : ℝ) = (cs.map fun u => (u.2 : ℝ) * f u.1).sum := by
  induction cs with
  | nil => simp
  | cons u cs ih => simp [ih]

/-- The matrix of a variable after the change of the momenta. -/
theorem mat_pull {S : Sec} {L : ℕ} (b : Fin (S.N + S.M)) {A : List (List ℤ)} {w : Var}
    (hu : ∀ j < L + 1, w.u.getD j 0 =
      ((List.range (L + 1)).map fun a => (S.var b).u.getD a 0 * ent A a j).sum)
    (hv : ∀ j < L + 1, w.v.getD j 0 =
      ((List.range (L + 1)).map fun a => (S.var b).v.getD a 0 * ent A a j).sum)
    (i j : Fin (L + 1)) :
    ((of fun i j : Fin (L + 1) => (ent A i j : ℝ))ᵀ * (S.form L t).B b *
      of fun i j : Fin (L + 1) => (ent A i j : ℝ)) i j = (w.mat i j : ℝ) / 2 := by
  have h1 : (S.form L t).B b = (2 : ℝ)⁻¹ •
      (vecMulVec (fun i : Fin (L + 1) => ((S.var b).u.getD i 0 : ℝ))
        (fun i : Fin (L + 1) => ((S.var b).v.getD i 0 : ℝ)) +
      vecMulVec (fun i : Fin (L + 1) => ((S.var b).v.getD i 0 : ℝ))
        fun i : Fin (L + 1) => ((S.var b).u.getD i 0 : ℝ)) := by
    ext i j
    simp only [Sec.form_apply, Var.mat, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply,
      smul_eq_mul]
    push_cast
    ring
  have h2 (f g : Fin (L + 1) → ℝ) (A : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :
      Aᵀ * vecMulVec f g * A = vecMulVec (vecMul f A) (vecMul g A) := by
    rw [mul_vecMulVec, vecMulVec_mul, mulVec_transpose]
  rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, h2, h2]
  simp only [Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul, vecMul,
    dotProduct, of_apply]
  rw [Var.mat, hu i i.2, hu j j.2, hv i i.2, hv j j.2]
  simp only [list_sum_eq]
  push_cast
  ring

/-- **The change of routing**: the value of the powers in the digits of `κ` is the value of the
product of the forms of its numerators, applied to the label `κ'`. Here `κ` can have more than nine
digits; its sector is `r.k`. -/
theorem Route.relation_idx {r : Route} (h : r.ok P = true) (hd : 0 < d) (hF : P.Fine d t r.k)
    (hF' : P.Fine d t r.k') {κ κ' : ℕ} (hκ' : κ' / 16 ^ 9 = r.k')
    (h0 : ∀ i < (P.sec r.k').M, dgt κ' ((P.sec r.k').N + i) = 6) (hf : Fits κ κ' r.es 0) :
    P.val d t r.k (idx _ κ) = prodVal P d t (powers κ r.es 0) κ' := by
  simp only [Route.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨-, -, hlen, hline, hA0, hA1, hAB, hpul, hsrc, h⟩ := h
  set S := P.sec r.k with hS
  set S' := P.sec r.k' with hS'
  have hsrc' (b : Fin S'.N) : r.es' (r.src.getD b 0) = .kept b :=
    Ent.isKept_iff.1 (hsrc b b.2).2
  let g : Fin S'.N ↪ Fin (S.N + S.M) :=
    ⟨fun b => ⟨r.src.getD b 0, (hsrc b b.2).1.trans_le (Nat.le_add_right _ _)⟩, fun b c hbc => by
      have h1 := hsrc' b
      rw [show r.src.getD b 0 = r.src.getD c 0 from congrArg Fin.val hbc] at h1
      have h2 := h1.symm.trans (hsrc' c)
      exact Fin.ext (by simpa using h2)⟩
  have hgN (b : Fin S'.N) : ((g b : Fin _) : ℕ) < S.N := (hsrc b b.2).1
  -- the entries off the kept lines are forms
  have hoff (b : Fin (S.N + S.M)) (hb : b ∉ range g) : ∃ ℓ, r.es' b = .lin ℓ := by
    have h1 := (h b b.2).1
    cases he : r.es' b with
    | lin ℓ => exact ⟨ℓ, rfl⟩
    | kept c =>
      rw [he, Route.back, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
      exact absurd ⟨⟨c, h1.1⟩, Fin.ext h1.2⟩ hb
  let A : Matrix (Fin (P.L + 1)) (Fin (P.L + 1)) ℝ := of fun i j => (ent r.A i j : ℝ)
  let ℓ (b : ℕ) : Lin := (r.es' b).form
  have hℓg (i : Fin S'.N) : ℓ (g i) = (Ent.kept i).form := congrArg Ent.form (hsrc' i)
  have hC : GaussForm.Change (S.form P.L t) (S'.form P.L t) g S'.lines A
      (fun b c => coef (ℓ b).cs c) (fun b => (ℓ b).e) fun b => (ℓ b).m₀ + (ℓ b).m₁ * t := by
    refine ⟨fun j => ?_, ?_, ?_, fun b => ?_, fun b => ?_, fun i b => ?_, fun i => ?_, fun i => ?_⟩
    · have := hA0 j j.2
      simp only [A, of_apply]
      exact_mod_cast this
    · have : (ent r.A P.L P.L : ℝ) * ent r.A P.L P.L = 1 := by exact_mod_cast hA1
      rw [sq]
      exact this
    · let A₀ : Matrix (Fin P.L) (Fin P.L) ℤ := of fun i j => ent r.A i j
      let B₀ : Matrix (Fin P.L) (Fin P.L) ℤ := of fun i j => ent r.B i j
      have h1 : A₀ * B₀ = 1 := by
        ext i j
        have h2 := hAB i i.2 j j.2
        rw [list_sum_eq] at h2
        rw [Matrix.mul_apply, one_apply]
        exact h2.trans (if_congr Fin.ext_iff.symm rfl rfl)
      have h3 : |A₀.det| = 1 := Int.isUnit_iff_abs_eq.1
        (IsUnit.of_mul_eq_one _ (by rw [← det_mul, h1, det_one]))
      have h4 : loopBlock A = A₀.map (Int.castRingHom ℝ) := rfl
      rw [h4, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      have h5 := congrArg (Int.cast (R := ℝ)) h3
      simpa using h5
    · obtain ⟨-, h1, -, -, h2⟩ := h b b.2
      ext i j
      rw [Matrix.add_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      have h3 (c : Fin (S'.N + S'.M)) : (Aᵀ * coef (ℓ b).cs c • (S'.form P.L t).B c * A) i j =
          coef (ℓ b).cs c * (((r.var c).mat i j : ℝ) / 2) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
        congr 1
        exact mat_pull c (fun j hj => (hpul c c.2 j hj).1) (fun j hj => (hpul c c.2 j hj).2) i j
      simp only [h3]
      have h4 := sum_coef h1 fun c => ((r.var c).mat i j : ℝ) / 2
      rw [h4, Sec.form_apply, h2 i i.2 j j.2, Matrix.smul_apply, extSq_apply, Int.cast_add,
        cast_sum fun c => (r.var c).mat i j]
      simp only [div_eq_mul_inv, ← mul_assoc, List.sum_map_mul_right]
      split_ifs
      · simp [ℓ]
        ring
      · simp [ℓ]
    · obtain ⟨-, h1, h2, h3, -⟩ := h b b.2
      simp only [Sec.form_m]
      have h7 := sum_coef h1 fun b => ((S'.var b).a : ℝ) + (S'.var b).b * t
      rw [h7, h2, h3, Int.cast_add, Int.cast_add, cast_sum fun c => (S'.var c).a,
        cast_sum fun c => (S'.var c).b]
      simp only [mul_add, List.sum_map_add, ← mul_assoc, List.sum_map_mul_right]
      ring
    · simp only [hℓg, Ent.form, coef, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Int.cast_one]
      exact if_congr ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩ rfl rfl
    · simp [hℓg, Ent.form]
    · simp [hℓg, Ent.form]
  have hl : (S.form P.L t).Lines g (P.sq t) := hC.lines hF'.1 (S.form_symm P.L t) fun i => by
    obtain ⟨j, hj⟩ := (mem_range_lines (S := S) (b := g i)).2 (hgN i)
    rw [← hj]
    exact hF.1.line j
  have hr : range g ⊆ range S.lines := fun b ⟨i, hi⟩ => mem_range_lines.2 (hi ▸ hgN i)
  have hn : GaussForm.Off g (idx (S.N + S.M) κ) := by
    intro b hb
    obtain ⟨ℓ, hℓ⟩ := hoff b hb
    have h1 := (hf.get b (by rw [hlen]; exact b.2)).2 ℓ hℓ
    rw [zero_add] at h1
    simp only [idx]
    omega
  rw [Prob.val, (hF.2.val_sub hd hF.1 hl hr hn).1,
    hC.val_eq hd hF'.1 hF'.2 hn (n' := idx _ κ') (fun i => ?_) fun b hb => ?_,
    prodVal_eq hκ']
  · congr 1
    rw [powers_prod, hlen, Finset.prod_range]
    classical
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∉ range g)]
    rw [Finset.prod_congr (s₂ := Finset.univ.filter fun b => ¬ b ∉ range g) (g := fun _ => 1) rfl
      fun b hb => ?_, Finset.prod_const_one, mul_one]
    · refine Finset.prod_congr (by congr) fun b hb => ?_
      obtain ⟨ℓ', hℓ⟩ := hoff b (Finset.mem_filter.1 hb).2
      have h2 : ℓ b = ℓ' := by simp only [ℓ, hℓ, Ent.form]
      rw [zero_add, show r.es.getD b (.lin Lin.nil) = .lin ℓ' from hℓ, Ent.fac,
        ← h2, Lin.poly_eq _ _ _ (h b b.2).2.1]
      congr 1
      simp only [idx]
      omega
    · obtain ⟨i, rfl⟩ := not_not.1 (Finset.mem_filter.1 hb).2
      rw [show r.es.getD (g i) (.lin Lin.nil) = .kept i from hsrc' i, Ent.fac]
  · have h1 := (hf.get (g i) (by rw [hlen]; exact (g i).2)).1 i (hsrc' i)
    rw [zero_add] at h1
    simp only [idx, h1]
    rfl
  · rw [mem_range_lines, not_lt] at hb
    have h1 := h0 (b - S'.N) (by omega)
    rw [Nat.add_sub_cancel' hb] at h1
    simp only [idx, h1]
    norm_num

/-- **The change of routing** for packed labels. -/
theorem Route.relation {r : Route} (h : r.ok P = true) (hd : 0 < d) (hF : P.Fine d t r.k)
    (hF' : P.Fine d t r.k') {κ κ' : ℕ} (hκ : κ / 16 ^ 9 = r.k) (hκ' : κ' / 16 ^ 9 = r.k')
    (h0 : ∀ i < (P.sec r.k').M, dgt κ' ((P.sec r.k').N + i) = 6) (hf : Fits κ κ' r.es 0) :
    P.value d t κ = prodVal P d t (powers κ r.es 0) κ' := by
  rw [P.value_eq hκ, Route.relation_idx h hd hF hF' hκ' h0 hf]

/-! ### Vanishing labels -/

/-- **A set of labels which vanish**: labels of the sector `k` with powers at most `0` on the
variables `rest`. The momentum `w` occurs only in the line `i` among the lines `i :: J`. -/
structure Zer where
  /-- The sector. -/
  k : ℕ
  /-- The line with the momentum. -/
  i : ℕ
  /-- The other lines. -/
  J : List ℕ
  /-- The variables with powers at most `0`. -/
  rest : List ℕ
  /-- The loop momentum. -/
  w : List ℤ
  /-- The common denominator of the certificate that the lines span. -/
  D : ℤ
  /-- The certificate that the lines span. -/
  C : List (List ℤ)

/-- The finite check of vanishing labels. -/
def Zer.ok (z : Zer) (P : Prob) : Bool :=
  let S := P.sec z.k
  decide (z.k < P.secs.length) && (decide (z.i :: z.J).Nodup &&
  ((z.i :: z.J).all (fun j => decide (j < S.N) && (S.var j).isLine P.L) &&
  ((List.range P.L).any (fun a => decide (z.w.getD a 0 ≠ 0)) &&
  (z.J.all (fun j => decide
    (((List.range P.L).map fun a => (S.var j).u.getD a 0 * z.w.getD a 0).sum = 0)) &&
  (((decide ((S.var z.i).a = 0) && decide ((S.var z.i).b = 0)) || decide (z.i ∈ z.rest)) &&
  ((List.range (S.N + S.M)).all (fun h => decide (h ∈ z.i :: z.J) || decide (h ∈ z.rest)) &&
  spanOk P.L ((z.i :: z.J).map fun j => (S.var j).u) z.D z.C))))))

/-- **The labels vanish.** -/
theorem Zer.relation {z : Zer} (h : z.ok P = true) (hd : 0 < d) (hd' : Irr d) (ht : 0 ≤ t)
    (hF : P.Fine d t z.k) {κ : ℕ} (hκ : κ / 16 ^ 9 = z.k) (hr : ∀ h ∈ z.rest, dgt κ h ≤ 6) :
    P.value d t κ = 0 := by
  simp only [Zer.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_range] at h
  obtain ⟨-, hnd, hline, ⟨a, ha, hw⟩, hJ, hi, hrest, hs⟩ := h
  set S := P.sec z.k
  let g : Fin (z.J.length + 1) ↪ Fin (S.N + S.M) :=
    ⟨fun x => ⟨(z.i :: z.J).get x,
        (hline _ (List.get_mem (z.i :: z.J) x)).1.trans_le (Nat.le_add_right _ _)⟩,
      fun x y hxy => hnd.injective_get (congrArg Fin.val hxy)⟩
  have hg (x) : ((g x : Fin _) : ℕ) = (z.i :: z.J).get x := rfl
  have hl : (S.form P.L t).Lines g (P.sq t) := by
    refine Sec.lines_of_span hs (fun u hu => ?_) (fun x => ?_) ht hF.1.sq
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
      obtain ⟨x, rfl⟩ := List.get_of_mem hj
      exact ⟨x, rfl⟩
    · exact (hline _ (List.get_mem (z.i :: z.J) x)).2
  have hr' : range g ⊆ range S.lines := by
    rintro _ ⟨x, rfl⟩
    exact mem_range_lines.2 (hline _ (List.get_mem (z.i :: z.J) x)).1
  have hn : GaussForm.Off g (idx (S.N + S.M) κ) := by
    intro b hb
    have h1 : (b : ℕ) ∉ z.i :: z.J := fun h => hb (by
      obtain ⟨x, hx⟩ := List.get_of_mem h
      exact ⟨x, Fin.ext hx⟩)
    have h2 := hr b ((hrest b b.2).resolve_left h1)
    simp only [idx]
    omega
  have hv := (hF.2.val_sub hd hF.1 hl hr' hn).2
  rw [P.value_eq hκ]
  refine hv.eq_zero (i := 0) hd' hl (w := GaussForm.loopVec fun a => (z.w.getD a 0 : ℝ)) ?_ ?_
    (fun x hx => ?_) hn ?_
  · simp [GaussForm.loopVec]
  · intro h1
    have h2 := congrFun h1 (Fin.castSucc ⟨a, ha⟩)
    simp only [GaussForm.loopVec, Fin.snoc_castSucc, Pi.zero_apply] at h2
    exact hw (by exact_mod_cast h2)
  · have h1 : (S.var (g x)).isLine P.L = true := (hline _ (List.get_mem (z.i :: z.J) x)).2
    obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.2 hx
    have h2 := hJ (z.J.get y) (List.get_mem _ _)
    rw [list_sum_eq] at h2
    have h3 : (S.var (g y.succ)).vec P.L ⬝ᵥ
        GaussForm.loopVec (fun a : Fin P.L => (z.w.getD a 0 : ℝ)) = 0 := by
      have h4 := congrArg (Int.cast (R := ℝ)) h2
      push_cast at h4
      rw [GaussForm.dotProduct_loopVec]
      exact h4
    rw [Sec.form_line h1, vecMulVec_mulVec, h3]
    simp
  · rcases hi with hi | hi
    · left
      rw [Sec.form_m]
      have h1 : ((g 0 : Fin _) : ℕ) = z.i := rfl
      rw [h1, hi.1, hi.2]
      simp
    · right
      have h1 := hr _ hi
      have h2 : ((g 0 : Fin _) : ℕ) = z.i := rfl
      simp only [idx, h2]
      omega

end QED.DimReg.GaussCert
