/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Route
public import QED.DimReg.GaussCert.Target

/-!
# A change of the momenta for products of linear forms

`Route.relation` expresses one label with numerators by labels of another sector. Here a product of
linear forms, applied to a label without numerators, goes over into the product of the changed
forms (`Route.prodVal_pull`). So two lists of such products, in two sectors, can be compared by one
check in one sector (`Route.sum_eq`).
-/

@[expose] public section

open QED.Algebra.CompactCert Matrix Set QED.DimReg.ThreeLoop

namespace QED.DimReg

namespace GaussForm

variable {L K K' N : ℕ} {E : GaussForm L K} {E' : GaussForm L K'} {g : Fin N ↪ Fin K}
  {g' : Fin N ↪ Fin K'} {M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} {Λ : Fin K → Fin K' → ℝ}
  {e m : Fin K → ℝ} {d s : ℝ}

theorem polyVal_X_pow_mul (n : Fin K → ℤ) (b : Fin K) (k : ℕ) (q : MvPolynomial (Fin K) ℝ) :
    E.polyVal g d s n (MvPolynomial.X b ^ k * q) =
      E.polyVal g d s (n - Pi.single b (k : ℤ)) q := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, GaussCert.polyVal_X_mul, ih, sub_sub, ← Pi.single_add]
    push_cast
    rw [add_comm (1 : ℤ)]

theorem polyVal_prod_X_mul {ι : Type*} (S : Finset ι) (c : ι → Fin K) (k : ι → ℕ)
    (q : MvPolynomial (Fin K) ℝ) (n : Fin K → ℤ) :
    E.polyVal g d s n ((∏ i ∈ S, MvPolynomial.X (c i) ^ k i) * q) =
      E.polyVal g d s (n - ∑ i ∈ S, Pi.single (c i) (k i : ℤ)) q := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, mul_assoc, polyVal_X_pow_mul, ih, Finset.sum_insert ha, sub_sub]

theorem polyVal_monomial (n : Fin K → ℤ) (α : Fin K →₀ ℕ) (r : ℝ) :
    E.polyVal g d s n (MvPolynomial.monomial α r) = r * E.val g d s fun b => n b - α b := by
  classical
  by_cases hr : r = 0
  · simp [hr, GaussForm.polyVal]
  · rw [GaussForm.polyVal, MvPolynomial.support_monomial, ite_eq_right hr, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]

/-- **The change of the momenta for a polynomial in the operators**, applied to a label without
numerators. -/
theorem Change.polyVal_eq (C : Change E E' g g' M Λ e m) (hd : 0 < d) (hl : E'.Lines g' s)
    (hv : E'.Valued g' d s) {n : Fin K → ℤ} (hn : ∀ b ∉ range g, n b = 0) {n' : Fin K' → ℤ}
    (hf : ∀ i, n' (g' i) = n (g i)) (h0 : ∀ b ∉ range g', n' b = 0)
    (q : MvPolynomial (Fin K) ℝ) : E.polyVal g d s n q =
      E'.polyVal g' d s n' (MvPolynomial.aeval (changeForm Λ fun b => s * e b + m b) q) := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add q r hq hr => rw [map_add, GaussCert.polyVal_add, GaussCert.polyVal_add, hq, hr]
  | monomial α r =>
    have hF (i : Fin N) : changeForm Λ (fun b => s * e b + m b) (g i) = MvPolynomial.X (g' i) := by
      rw [changeForm, C.faceE, C.faceM, mul_zero, add_zero, map_zero, add_zero,
        Finset.sum_eq_single_of_mem (g' i) (Finset.mem_univ _) fun b _ hb => by
          rw [C.face, ite_eq_right hb, map_zero, zero_mul], C.face, ite_eq_left rfl, map_one,
        one_mul]
    rw [polyVal_monomial, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      GaussCert.polyVal_C_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ range g)]
    have h1 : ∏ b with b ∈ range g, changeForm Λ (fun b => s * e b + m b) b ^ α b =
        ∏ i, MvPolynomial.X (g' i) ^ α (g i) := by
      rw [show (Finset.univ.filter fun b => b ∈ range g) = Finset.univ.map g by ext b; simp,
        Finset.prod_map]
      exact Finset.prod_congr rfl fun i _ => by rw [hF]
    rw [h1, polyVal_prod_X_mul]
    congr 1
    have h2 (b : Fin K') (hb : b ∉ range g') :
        (∑ i, Pi.single (g' i) (α (g i) : ℤ) : Fin K' → ℤ) b = 0 := by
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (fun h => hb ⟨i, h.symm⟩) _
    have h3 (i : Fin N) :
        (∑ i, Pi.single (g' i) (α (g i) : ℤ) : Fin K' → ℤ) (g' i) = α (g i) := by
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hj =>
        Pi.single_eq_of_ne (fun h => hj (g'.injective h.symm)) _, Pi.single_eq_same]
    rw [C.val_eq hd hl hv (n' := n' - ∑ i, Pi.single (g' i) (α (g i) : ℤ)) (fun b hb => ?_)
      (fun i => ?_) fun b hb => ?_]
    · congr 1
      refine Finset.prod_congr rfl fun b hb => ?_
      rw [hn b (Finset.mem_filter.1 hb).2, zero_sub, neg_neg, Int.toNat_natCast]
    · rw [hn b hb]
      omega
    · rw [Pi.sub_apply, h3, hf]
    · rw [Pi.sub_apply, h2 b hb, h0 b hb, sub_zero]

end GaussForm

namespace GaussCert

variable {P : Prob} {d t : ℝ}

/-- **The change of the momenta** which belongs to a checked change of routing. -/
theorem Route.change {r : Route} (h : r.ok P = true) (t : ℝ) :
    ∃ g : Fin (P.sec r.k').N ↪ Fin ((P.sec r.k).N + (P.sec r.k).M),
      (∀ b, ((g b : Fin _) : ℕ) < (P.sec r.k).N) ∧ (∀ b, r.es' (g b) = .kept b) ∧
      (∀ b : Fin ((P.sec r.k).N + (P.sec r.k).M), b ∉ range g → ∃ ℓ, r.es' b = .lin ℓ) ∧
      (∀ b : Fin ((P.sec r.k).N + (P.sec r.k).M), ∀ u ∈ (r.es' b).form.cs,
        u.1 < (P.sec r.k').N + (P.sec r.k').M) ∧
      ∃ A : Matrix (Fin (P.L + 1)) (Fin (P.L + 1)) ℝ,
        GaussForm.Change ((P.sec r.k).form P.L t) ((P.sec r.k').form P.L t) g (P.sec r.k').lines A
          (fun b c => coef (r.es' b).form.cs c) (fun b => (r.es' b).form.e)
          fun b => (r.es' b).form.m₀ + (r.es' b).form.m₁ * t := by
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
  let A : Matrix (Fin (P.L + 1)) (Fin (P.L + 1)) ℝ := of fun i j => (ent r.A i j : ℝ)
  let ℓ (b : ℕ) : Lin := (r.es' b).form
  have hℓg (i : Fin S'.N) : ℓ (g i) = (Ent.kept i).form := congrArg Ent.form (hsrc' i)
  refine ⟨g, fun b => (hsrc b b.2).1, hsrc', fun b hb => ?_, fun b => (h b b.2).2.1, A, ?_⟩
  · have h1 := (h b b.2).1
    cases he : r.es' b with
    | lin ℓ => exact ⟨ℓ, rfl⟩
    | kept c =>
      rw [he, Route.back, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
      exact absurd ⟨⟨c, h1.1⟩, Fin.ext h1.2⟩ hb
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
    simp only [ℓ] at h3
    simp only [h3]
    have h4 := sum_coef h1 fun c => ((r.var c).mat i j : ℝ) / 2
    rw [h4, Sec.form_apply, h2 i i.2 j j.2, Matrix.smul_apply, extSq_apply, Int.cast_add,
      cast_sum fun c => (r.var c).mat i j]
    simp only [div_eq_mul_inv, ← mul_assoc, List.sum_map_mul_right]
    split_ifs
    · simp
      ring
    · simp
  · obtain ⟨-, h1, h2, h3, -⟩ := h b b.2
    simp only [Sec.form_m]
    have h7 := sum_coef h1 fun b => ((S'.var b).a : ℝ) + (S'.var b).b * t
    rw [h7, h2, h3, Int.cast_add, Int.cast_add, cast_sum fun c => (S'.var c).a,
      cast_sum fun c => (S'.var c).b]
    simp only [mul_add, List.sum_map_add, ← mul_assoc, List.sum_map_mul_right]
    ring
  · change coef (ℓ (g i)).cs b = _
    simp only [hℓg, Ent.form, coef, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Int.cast_one]
    exact if_congr ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩ rfl rfl
  · change ((ℓ (g i)).e : ℝ) = 0
    simp [hℓg, Ent.form]
  · change ((ℓ (g i)).m₀ : ℝ) + (ℓ (g i)).m₁ * t = 0
    simp [hℓg, Ent.form]

/-- A linear form after the change. -/
def Route.pull (r : Route) (ℓ : Lin) : Lin where
  cs := ℓ.cs.flatMap fun u => (r.es' u.1).form.cs.map fun v => (v.1, u.2 * v.2)
  e := ℓ.e + (ℓ.cs.map fun u => u.2 * (r.es' u.1).form.e).sum
  m₀ := ℓ.m₀ + (ℓ.cs.map fun u => u.2 * (r.es' u.1).form.m₀).sum
  m₁ := ℓ.m₁ + (ℓ.cs.map fun u => u.2 * (r.es' u.1).form.m₁).sum

/-- The terms of a form as a polynomial. -/
noncomputable def csPoly (cs : List (ℕ × ℤ)) (K : ℕ) : MvPolynomial (Fin K) ℝ :=
  (cs.map fun u => if h : u.1 < K then MvPolynomial.C (u.2 : ℝ) * MvPolynomial.X ⟨u.1, h⟩
    else 0).sum

theorem Lin.poly_def (ℓ : Lin) (K : ℕ) : ℓ.poly P t K =
    csPoly ℓ.cs K + MvPolynomial.C ((ℓ.c₀ P : ℝ) + ℓ.c₁ P * t) := rfl

theorem csPoly_smul (c : ℤ) (cs : List (ℕ × ℤ)) (K : ℕ) :
    csPoly (cs.map fun v => (v.1, c * v.2)) K = MvPolynomial.C (c : ℝ) * csPoly cs K := by
  induction cs with
  | nil => simp [csPoly]
  | cons u cs ih =>
    simp only [csPoly, List.map_cons, List.sum_cons, mul_add] at ih ⊢
    rw [ih]
    congr 1
    split_ifs
    · push_cast
      rw [map_mul, mul_assoc]
    · rw [mul_zero]

theorem Route.pull_poly (r : Route) (ℓ : Lin) {K K' : ℕ} (hℓ : ∀ u ∈ ℓ.cs, u.1 < K) :
    MvPolynomial.aeval (fun b : Fin K => (r.es' b).form.poly P t K') (ℓ.poly P t K) =
      (r.pull ℓ).poly P t K' := by
  obtain ⟨cs, e, m₀, m₁⟩ := ℓ
  induction cs with
  | nil => simp [Route.pull, Lin.poly, Lin.c₀, Lin.c₁]
  | cons u cs ih =>
    have h1 := ih fun u hu => hℓ u (List.mem_cons_of_mem _ hu)
    have hu : u.1 < K := hℓ u List.mem_cons_self
    rw [Lin.poly_def, Lin.poly_def, map_add] at h1
    rw [Lin.poly_def, Lin.poly_def]
    have h2 : csPoly (u :: cs) K =
        MvPolynomial.C (u.2 : ℝ) * MvPolynomial.X ⟨u.1, hu⟩ + csPoly cs K := by
      simp [csPoly, hu]
    have h3 : csPoly (r.pull ⟨u :: cs, e, m₀, m₁⟩).cs K' =
        MvPolynomial.C (u.2 : ℝ) * csPoly (r.es' u.1).form.cs K' +
          csPoly (r.pull ⟨cs, e, m₀, m₁⟩).cs K' := by
      rw [← csPoly_smul]
      simp only [Route.pull, List.flatMap_cons, csPoly, List.map_append, List.sum_append]
    rw [h2, h3, map_add, map_add, add_assoc, show (Lin.mk (u :: cs) e m₀ m₁).c₀ P =
      (Lin.mk cs e m₀ m₁).c₀ P from rfl, show (Lin.mk (u :: cs) e m₀ m₁).c₁ P =
      (Lin.mk cs e m₀ m₁).c₁ P from rfl, h1, map_mul, MvPolynomial.aeval_X, Lin.poly_def,
      MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
    have h4 : MvPolynomial.C (((r.pull ⟨u :: cs, e, m₀, m₁⟩).c₀ P : ℝ) +
        (r.pull ⟨u :: cs, e, m₀, m₁⟩).c₁ P * t) = (MvPolynomial.C (u.2 : ℝ) *
          MvPolynomial.C (((r.es' u.1).form.c₀ P : ℝ) + (r.es' u.1).form.c₁ P * t) +
          MvPolynomial.C (((r.pull ⟨cs, e, m₀, m₁⟩).c₀ P : ℝ) +
            (r.pull ⟨cs, e, m₀, m₁⟩).c₁ P * t) : MvPolynomial (Fin K') ℝ) := by
      rw [← map_mul, ← map_add]
      congr 1
      simp only [Route.pull, Lin.c₀, Lin.c₁, List.map_cons, List.sum_cons]
      push_cast
      ring
    rw [h4]
    ring

/-- The labels `κ` and `κ'` have no numerators, and equal powers on corresponding lines. -/
def Route.tops (r : Route) (P : Prob) (κ κ' : ℕ) : Bool :=
  ((List.range (P.sec r.k').N).all fun b => decide (dgt κ (r.src.getD b 0) = dgt κ' b)) &&
  (((List.range r.es.length).all fun h => match r.es' h with
    | .kept _ => true
    | .lin _ => decide (dgt κ h = 6)) &&
  (List.range (P.sec r.k').M).all fun i => decide (dgt κ' ((P.sec r.k').N + i) = 6))

/-- **The change of the momenta for a product of linear forms.** -/
theorem Route.prodVal_pull {r : Route} (h : r.ok P = true) (hd : 0 < d) (hF : P.Fine d t r.k)
    (hF' : P.Fine d t r.k') {κ κ' : ℕ} (hκ : κ / 16 ^ 9 = r.k) (hκ' : κ' / 16 ^ 9 = r.k')
    (ht : r.tops P κ κ' = true) {ls : List Lin} (hls : ∀ ℓ ∈ ls, ℓ.In P r.k) :
    prodVal P d t ls κ = prodVal P d t (ls.map r.pull) κ' := by
  obtain ⟨g, hg, hk, hoff, hin, A, C⟩ := r.change h t
  have h' := h
  simp only [Route.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h'
  have hlen := h'.2.2.1
  have hsrc := h'.2.2.2.2.2.2.2.2.1
  have hback := h'.2.2.2.2.2.2.2.2.2
  simp only [Route.tops, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at ht
  obtain ⟨h1, h2, h3⟩ := ht
  have hgs (b : Fin (P.sec r.k').N) : ((g b : Fin _) : ℕ) = r.src.getD b 0 := by
    have h4 := (hback (g b) (g b).2).1
    rw [hk b, Route.back, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h4
    exact h4.2.symm
  have hn (b : Fin ((P.sec r.k).N + (P.sec r.k).M)) (hb : b ∉ range g) : idx _ κ b = 0 := by
    obtain ⟨ℓ, hℓ⟩ := hoff b hb
    have h4 := h2 b (b.2.trans_eq hlen.symm)
    rw [hℓ, decide_eq_true_eq] at h4
    simp [idx, h4]
  have hl : ((P.sec r.k).form P.L t).Lines g (P.sq t) :=
    C.lines hF'.1 ((P.sec r.k).form_symm P.L t) fun i => by
      obtain ⟨j, hj⟩ := (mem_range_lines (S := P.sec r.k) (b := g i)).2 (hg i)
      rw [← hj]
      exact hF.1.line j
  have hr : range g ⊆ range (P.sec r.k).lines := fun b ⟨i, hi⟩ => mem_range_lines.2 (hi ▸ hg i)
  have h5 (q : MvPolynomial (Fin ((P.sec r.k).N + (P.sec r.k).M)) ℝ) :
      ((P.sec r.k).form P.L t).polyVal (P.sec r.k).lines d (P.sq t) (idx _ κ) q =
        ((P.sec r.k).form P.L t).polyVal g d (P.sq t) (idx _ κ) q := by
    refine Finset.sum_congr rfl fun α _ => congrArg _ (hF.2.val_sub hd hF.1 hl hr fun b hb => ?_).1
    rw [hn b hb]
    omega
  rw [prodVal_eq hκ, prodVal_eq hκ', h5, C.polyVal_eq hd hF'.1 hF'.2 hn (n' := idx _ κ')
    (fun i => ?_) fun b hb => ?_]
  · congr 1
    rw [map_list_prod, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun ℓ hℓ => ?_)
    rw [Function.comp_apply, Function.comp_apply, ← r.pull_poly ℓ (hls ℓ hℓ)]
    congr 2
    funext b
    rw [Lin.poly_eq _ _ _ (hin b), GaussForm.changeForm]
  · have h4 := h1 i i.2
    rw [← hgs] at h4
    simp only [idx, h4]
    rfl
  · rw [mem_range_lines, not_lt] at hb
    have h4 := h3 (b - (P.sec r.k').N) (by omega)
    rw [Nat.add_sub_cancel' hb] at h4
    simp [idx, h4]

/-- The terms of a density after the change. -/
def Route.pullT (r : Route) (l : List Tgt) : List Tgt := l.map fun u => (u.1, u.2.map r.pull)

/-- The terms with the opposite sign. -/
def negT (l : List Tgt) : List Tgt := l.map fun u => (u.1.map fun v => (v.1, v.2.1, -v.2.2), u.2)

theorem evL_neg (l : List (ℕ × ℕ × ℤ)) (x y : ℂ) :
    evL (l.map fun v => (v.1, v.2.1, -v.2.2)) x y = -evL l x y := by
  induction l with
  | nil => simp [evL_nil]
  | cons u l ih =>
    rw [List.map_cons, evL_cons, evL_cons, ih]
    push_cast
    ring

/-- **Two densities with the same labels after a change of the momenta have the same value.** The
check adds the changed terms of the first density and subtracts those of the second one. -/
theorem Route.sum_eq {r : Route} {W D : ℕ} (hP : P.Good d t) (h : r.ok P = true) {κ κ' : ℕ}
    (hκ : κ / 16 ^ 9 = r.k) (hκ' : κ' / 16 ^ 9 = r.k') (ht : r.tops P κ κ' = true)
    {l l' : List Tgt} {T : T} (hl : (l.all fun u => formsIn P r.k u.2) = true)
    (hc : checkT W D 1 T κ' [(0, 0, 1)] (r.pullT l ++ negT l') [] ([] : List (Stp P)) = true) :
    (l.map fun u => evL u.1 (d : ℂ) (t : ℂ) * prodVal P d t u.2 κ).sum =
      (l'.map fun u => evL u.1 (d : ℂ) (t : ℂ) * prodVal P d t u.2 κ').sum := by
  have hk : r.k < P.secs.length ∧ r.k' < P.secs.length := by
    simp only [Route.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.1⟩
  have h1 := checkT_sound hP hc
  rw [evL_cons, evL_nil, List.map_append, List.sum_append] at h1
  have h2 : ((r.pullT l).map fun u => evL u.1 (d : ℂ) (t : ℂ) * prodVal P d t u.2 κ').sum =
      (l.map fun u => evL u.1 (d : ℂ) (t : ℂ) * prodVal P d t u.2 κ).sum := by
    rw [Route.pullT, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    rw [Function.comp_apply, r.prodVal_pull h hP.pos (hP.fine _ hk.1) (hP.fine _ hk.2) hκ hκ' ht]
    intro ℓ hℓ v hv
    have h3 := List.all_eq_true.1 hl u hu
    simp only [formsIn, List.all_eq_true, decide_eq_true_eq] at h3
    exact h3 ℓ hℓ v hv
  have h3 : ((negT l').map fun u => evL u.1 (d : ℂ) (t : ℂ) * prodVal P d t u.2 κ').sum =
      -(l'.map fun u => evL u.1 (d : ℂ) (t : ℂ) * prodVal P d t u.2 κ').sum := by
    rw [negT, List.map_map, ← neg_one_mul, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
    rw [Function.comp_apply, evL_neg]
    ring
  rw [h2, h3] at h1
  simpa [add_neg_eq_zero] using h1

end GaussCert

end QED.DimReg
