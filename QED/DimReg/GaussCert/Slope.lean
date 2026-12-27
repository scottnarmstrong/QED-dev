/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Run
public import QED.DimReg.GaussCert.Exist
public import QED.DimReg.GaussDeriv

/-!
# Kernel checks of derivatives

The derivative of the value of a packed label in the parameter `t` of the problem.

* `Slp`: the data of the derivative in one sector, either in the external square `t` (with the
  changes of the variables when the external momentum is scaled) or in the constants of the
  variables; `Slp.hasDerivAt`: the derivative times `Slp.fac` is minus a sum of values;
* `checkD`: the check that the derivative, times `Slp.fac` and a polynomial `den`, is a given
  combination of values, with the steps of `check`; `checkD_sound`: what the
  check proves.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.LineCont QED.DimReg.Sector Matrix Set
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussCert

variable {P : Prob} {d t : ℝ} {k κ : ℕ}

/-! ### Families for all values of the parameter -/

/-- The conditions on the lines hold for all `t > 0`, and there are families with the same
exponents. -/
def Prob.Fams (P : Prob) (k : ℕ) : Prop :=
  (∀ t, 0 < t → ((P.sec k).form P.L t).Lines (P.sec k).lines (P.sq t)) ∧
  ∃ A : ∀ t, 0 < t → ((P.sec k).form P.L t).Family (P.sec k).lines (P.sq t),
    ∀ t ht t' ht', (A t ht).W.F = (A t' ht').W.F

theorem Prob.fams_of_check {τ : Tab} {U : List (List ℤ)} {w : List ℕ} {h : ℕ}
    {C : List (List ℤ × List (List ℤ))} {D : ℤ} {A : List (List ℤ)}
    (h₀ : (P.sec k).ok P.L D A = true)
    (h₁ : FacetFamily.Ok (P.sec k).N (τ.polyU ++ τ.polyΦ) U (wOf _ w) h (P.L + 1) C)
    (h₂ : τ.polyU ≠ [] ∧ (∀ t ∈ τ.polyU, ∑ i : Fin (P.sec k).N, t.1.getD i 0 = P.L) ∧
      (∀ t ∈ τ.polyΦ, ∑ i : Fin (P.sec k).N, t.1.getD i 0 = P.L + 1) ∧
      rowOf (P.sec k).N (fun j => bif Nat.beq j (P.sec k).N then ((P.L + 1 : ℕ) : ℤ) else -1) ∈ U)
    (h₃ : τ.ok P k = true) : P.Fams k := by
  have hl (t : ℝ) (ht : 0 < t) := Sec.lines_of_check (s := P.sq t) h₀ ht.le
  simp only [Sec.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h₀
  exact ⟨hl, fun t ht => Sec.family h₁ h₂ h₃ (hl t ht) h₀.1 ht, fun _ _ _ _ => rfl⟩

/-- The case of an external square that is not negative. -/
theorem Prob.fams_of_ok {τ : Tab} {U : List (List ℤ)} {w : List ℕ} {h : ℕ}
    {C : List (List ℤ × List (List ℤ))} {D : ℤ} {A : List (List ℤ)}
    (h₀ : (P.sec k).ok P.L D A = true)
    (h₁ : FacetFamily.Ok (P.sec k).N (τ.polyU ++ τ.polyΦ) U (wOf _ w) h (P.L + 1) C)
    (h₂ : τ.polyU ≠ [] ∧ (∀ t ∈ τ.polyU, ∑ i : Fin (P.sec k).N, t.1.getD i 0 = P.L) ∧
      (∀ t ∈ τ.polyΦ, ∑ i : Fin (P.sec k).N, t.1.getD i 0 = P.L + 1) ∧
      rowOf (P.sec k).N (fun j => bif Nat.beq j (P.sec k).N then ((P.L + 1 : ℕ) : ℤ) else -1) ∈ U)
    (h₃ : τ.ok P k = true) (_ : ∀ t, 0 < t → 0 ≤ P.sq t) : P.Fams k :=
  Prob.fams_of_check h₀ h₁ h₂ h₃

/-- Families for all `t > 0` give values for all labels. -/
theorem Prob.Fams.fine (h : P.Fams k) (hd : Irr d) (ht : 0 < t) : P.Fine d t k :=
  ⟨h.1 t ht, (h.2.choose t ht).valued (h.1 t ht) hd⟩

/-! ### The derivative -/

/-- **The data of a derivative** in the sector `k`. -/
structure Slp where
  /-- The sector. -/
  k : ℕ
  /-- The parameter is the external square, and not a parameter of the constants. -/
  ext : Bool
  /-- For each variable a form, which is applied to the label with the power raised by one. -/
  ls : List Lin

/-- The finite check: the changes of the variables when the external momentum is scaled, or the
coefficients of `t` in the constants. -/
def Slp.ok (q : Slp) (P : Prob) : Bool :=
  let S := P.sec q.k
  let K := S.N + S.M
  decide (K ≤ 9) && (decide (q.ls.length = K) && bif q.ext then
    decide (P.s₀ = 0) && (decide (P.s₁ = 1) && (List.range K).all fun h =>
      let ℓ := q.ls.getD h Lin.nil
      decide ((S.var h).b = 0) && ((ℓ.cs.all fun u => decide (u.1 < K)) &&
      (decide (0 = (ℓ.cs.map fun u => u.2 * (S.var u.1).a).sum + ℓ.m₀) &&
      (decide (ℓ.m₁ = 0) &&
      (List.range (P.L + 1)).all fun a => (List.range (P.L + 1)).all fun b =>
        decide ((if b = P.L then (S.var h).mat a P.L else 0) +
            (if a = P.L then (S.var h).mat P.L b else 0) =
          (ℓ.cs.map fun u => u.2 * (S.var u.1).mat a b).sum +
            if a = P.L ∧ b = P.L then 2 * ℓ.e else 0)))))
  else decide (P.s₁ = 0) && (List.range K).all fun h =>
      let ℓ := q.ls.getD h Lin.nil
      ℓ.cs.isEmpty && (decide (ℓ.e = 0) && (decide (ℓ.m₀ = (S.var h).b) && decide (ℓ.m₁ = 0))))

/-- The factor of the derivative. -/
noncomputable def Slp.fac (q : Slp) (t : ℝ) : ℝ := bif q.ext then 2 * t else 1

theorem Slp.fac_pos (q : Slp) (ht : 0 < t) : 0 < q.fac t := by
  unfold fac
  cases q.ext
  · exact one_pos
  · exact mul_pos two_pos ht

/-- The change of the variables when the external momentum is scaled. -/
theorem Slp.move {q : Slp} (h : q.ok P = true) (he : q.ext = true) (t : ℝ) :
    ((P.sec q.k).form P.L t).Move (extSq P.L) (fun h b => coef (q.ls.getD h Lin.nil).cs b)
      (fun h => (q.ls.getD h Lin.nil).e)
      fun h => (q.ls.getD h Lin.nil).m₀ + (q.ls.getD h Lin.nil).m₁ * t := by
  simp only [Slp.ok, he, Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨hK, hlen, hs₀, hs₁, h⟩ := h
  set S := P.sec q.k with hS
  let ℓ (h : ℕ) : Lin := q.ls.getD h Lin.nil
  let z : Fin (P.L + 1) := Fin.last P.L
  refine ⟨fun j => ?_, fun b => ?_, fun b => ?_⟩
  · simp [extSq, (Fin.castSucc_lt_last j).ne']
  · obtain ⟨-, h1, -, -, h2⟩ := h b b.2
    ext a c
    have h3 := h2 a a.2 c c.2
    have h4 : ((S.form P.L t).B b * extSq P.L) a c = if (c : ℕ) = P.L then
        ((S.var b).mat a P.L : ℝ) / 2 else 0 := by
      rw [extSq]
      split_ifs with hc
      · obtain rfl : c = z := Fin.ext hc
        rw [mul_single_apply_same, mul_one, Sec.form_apply]
        rfl
      · rw [mul_single_apply_of_ne _ _ _ _ _ fun h => hc (congrArg Fin.val h)]
    have h5 : ((extSq P.L)ᵀ * (S.form P.L t).B b) a c = if (a : ℕ) = P.L then
        ((S.var b).mat P.L c : ℝ) / 2 else 0 := by
      rw [show (extSq P.L)ᵀ = single z z 1 from transpose_single _ _ _]
      split_ifs with hc
      · obtain rfl : a = z := Fin.ext hc
        rw [single_mul_apply_same, one_mul, Sec.form_apply]
        rfl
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
        ((ℓ b).cs.map (Int.cast ∘ fun u => u.2 * (S.var u.1).mat a c)).sum / 2 := by
      rw [div_eq_mul_inv, ← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
      simp [div_eq_mul_inv, mul_assoc]
    rw [h9]
    split_ifs at h8 ⊢ <;> linarith
  · obtain ⟨-, h1, h2, h3, -⟩ := h b b.2
    simp only [Sec.form_m]
    have h7 := sum_coef h1 fun b => ((S.var b).a : ℝ) + (S.var b).b * t
    have h8 := congrArg (Int.cast (R := ℝ)) h2
    push_cast [Int.cast_list_sum] at h8
    rw [List.map_map] at h8
    have h10 : ((ℓ b).cs.map fun u => (u.2 : ℝ) * (((S.var u.1).a : ℝ) + (S.var u.1).b * t)).sum =
        ((ℓ b).cs.map (Int.cast ∘ fun u => u.2 * (S.var u.1).a)).sum := by
      refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
      rw [(h u.1 (h1 u hu)).1]
      simp
    rw [h7, h10, h3, Int.cast_zero, zero_mul, add_zero]
    exact h8

/-- **The derivative of the value of a label.** -/
theorem Slp.hasDerivAt {q : Slp} (h : q.ok P = true) (hF : P.Fams q.k) (hd : Irr d) (h0 : 0 < d)
    (ht : 0 < t) (hκ : P.Num q.k κ) (hr : RowDom q.ls 0 κ) :
    HasDerivAt (fun t => P.value d t κ) (-(rowV P d t q.ls 0 κ) / q.fac t) t := by
  obtain ⟨hl, A, hA⟩ := hF
  have hK : (P.sec q.k).N + (P.sec q.k).M ≤ 9 ∧
      q.ls.length = (P.sec q.k).N + (P.sec q.k).M := by
    simp only [Slp.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.1⟩
  have hv : (fun t => P.value d t κ) = fun t => P.val d t q.k (idx _ κ) :=
    funext fun t => P.value_eq hκ.1
  -- the sum of the row over the variables
  have hrow : rowV P d t q.ls 0 κ = ∑ b : Fin ((P.sec q.k).N + (P.sec q.k).M),
      ((dgt κ b : ℤ) - 6 : ℤ) * linV P d t (q.ls.getD b Lin.nil) (κ + 16 ^ (b : ℕ)) := by
    rw [rowV_eq, hK.2, Finset.sum_range]
    simp only [zero_add]
  have hget (b : Fin ((P.sec q.k).N + (P.sec q.k).M)) (h5 : dgt κ b ≠ 6) := by
    have := hr.get b (by rw [hK.2]; exact b.2) (by rwa [zero_add])
    rwa [zero_add] at this
  have hidx (b : Fin ((P.sec q.k).N + (P.sec q.k).M)) :
      idx ((P.sec q.k).N + (P.sec q.k).M) κ b = (dgt κ b : ℤ) - 6 := rfl
  rw [hv]
  cases he : q.ext with
  | true =>
    have hm := Slp.move h he t
    simp only [Slp.ok, he, Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at h
    obtain ⟨-, -, hs₀, hs₁, h⟩ := h
    have hsq (t : ℝ) : P.sq t = t := by simp [Prob.sq, hs₀, hs₁]
    have hform (t' : ℝ) : (P.sec q.k).form P.L t' = (P.sec q.k).form P.L t := by
      simp only [Sec.form]
      congr 1
      funext b
      simp [(h b b.2).1]
    have hA' (t' : ℝ) (ht' : 0 < t') := (A t' ht').exists_of_eq (hform t') (hsq t')
    have h1 := GaussForm.hasDerivAt_val_ext hd h0 ht
      (by have := hl t ht; rwa [hsq t] at this)
      (fun t' ht' => (hA' t' ht').choose) (fun a ha b hb =>
        (hA' a ha).choose_spec.trans ((hA a ha b hb).trans (hA' b hb).choose_spec.symm)) hm hκ.off
    simp only [Prob.val, hform, hsq]
    refine h1.congr_deriv ?_
    rw [Slp.fac, he, Bool.cond_true, hrow, GaussForm.moveSum]
    push_cast
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hidx]
    by_cases h5 : dgt κ b = 6
    · simp [h5]
    · obtain ⟨h6, h7⟩ := hget b h5
      have hb : (b : ℕ) < 9 := b.2.trans_le hK.1
      rw [linV_eq ((sec_add h6 hb).trans hκ.1) hK.1 (h b b.2).2.1 h7 fun _ => rfl,
        idx_add h6 b.2]
      simp only [Prob.val, hsq]
      push_cast
      rfl
  | false =>
    simp only [Slp.ok, he, Bool.cond_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, List.isEmpty_iff] at h
    obtain ⟨-, -, hs₁, h⟩ := h
    have hsq (t' : ℝ) : P.sq t' = P.sq t := by simp [Prob.sq, hs₁]
    have hA' (t' : ℝ) (ht' : 0 < t') := (A t' ht').exists_of_eq rfl (hsq t')
    have h1 := GaussForm.hasDerivAt_val_mass (E := fun t => (P.sec q.k).form P.L t)
      (r := fun b => ((P.sec q.k).var b).b) hd h0 ht
      (fun t' ht' => hsq t' ▸ hl t' ht') (fun _ => rfl)
      (fun t' b => by simp only [Sec.form_m]; ring) (fun t' ht' => (hA' t' ht').choose)
      (fun a ha b hb =>
        (hA' a ha).choose_spec.trans ((hA a ha b hb).trans (hA' b hb).choose_spec.symm)) hκ.off
    simp only [Prob.val, hsq]
    refine h1.congr_deriv ?_
    rw [Slp.fac, he, Bool.cond_false, hrow, Complex.ofReal_one, div_one]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hidx]
    by_cases h5 : dgt κ b = 6
    · simp [h5]
    · obtain ⟨h6, -⟩ := hget b h5
      have hb : (b : ℕ) < 9 := b.2.trans_le hK.1
      obtain ⟨h7, h8, h9, h10⟩ := h b b.2
      rw [linV, h7, Lin.c₀, Lin.c₁, h8, h9, h10, P.value_eq ((sec_add h6 hb).trans hκ.1),
        idx_add h6 b.2]
      simp only [Prob.val]
      push_cast
      simp
      ring

/-! ### The check -/

/-- **The check** that the derivative of the label `κ`, times `den` and the factor of `q`, is the
combination `E`. -/
noncomputable def checkD {P : Prob} (W D : ℕ) (T : T) (q : Slp) (κ : ℕ) (den : List (ℕ × ℕ × ℤ))
    (E : List (ℕ × List (ℕ × ℕ × ℤ))) (l : List (Stp P)) : Bool :=
  Bool.and (Nat.blt (nat_lit 0) D) (Bool.and T.empty (Bool.and (Nat.beq (secOf κ) q.k)
    (Bool.and (numLe κ (P.sec q.k).N (P.sec q.k).M) (Bool.and (polyD D den)
      (force (Nat.add (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1000003)) fun X =>
        force (Nat.pow X D) fun Y =>
          force (Nat.shiftLeft (nat_lit 1) (Nat.pred W)) fun B =>
            forceZ (polyZ W D den) fun v => force (polyN den) fun n =>
              rowK Y P q.ls (nat_lit 0) v n κ T fun T => acts (termK W D) E T fun T =>
                acts (Stp.run X Y D) l T fun T =>
                  Bool.and (Nat.blt (nat_lit 0) W) (T.zeros B))))))

variable {W D : ℕ}

theorem termK_ok {I : ℕ → ℂ} {y : ℂ} : ∀ (E : List (ℕ × List (ℕ × ℕ × ℤ))) (T : T)
    (c : GaussCert.T → Bool) (a : ℂ), acts (termK W D) E T c = true →
      T.Rep W D (D - 1) (d : ℂ) y I a → ∃ T', c T' = true ∧ T'.Rep W D (D - 1) (d : ℂ) y I
        (a + (E.map fun p => evL p.2 (d : ℂ) y * I p.1).sum)
  | [], T, _, _, H, hT => ⟨T, H, by simpa using hT⟩
  | p :: E, T, c, a, H, hT => by
    have H' : (polyD D p.2 && forceZ (polyZ W D p.2) fun v => force (polyN p.2) fun n =>
      T.add p.1 v n fun T => acts (termK W D) E T c) = true := H
    rw [Bool.and_eq_true, forceZ_eq, force_eq, polyZ_eq, polyN_eq] at H'
    obtain ⟨T₁, h3, h4⟩ := T.add_sound
      (Good.of_list (x := (d : ℂ)) (y := y) p.2 (polyD_iff H'.1)) H'.2 hT
    obtain ⟨T', h5, h6⟩ := termK_ok E _ _ _ h3 h4
    refine ⟨T', h5, ?_⟩
    rwa [List.map_cons, List.sum_cons, ← add_assoc]

/-- **A checked derivative.** -/
theorem checkD_sound (hP : P.Good d t) (ht : 0 < t) {T : T} {q : Slp} (hq : q.ok P = true)
    (hF : P.Fams q.k) {den : List (ℕ × ℕ × ℤ)} {E : List (ℕ × List (ℕ × ℕ × ℤ))}
    {l : List (Stp P)} (h : checkD W D T q κ den E l = true) :
    ∃ v, HasDerivAt (fun t => P.value d t κ) v t ∧ evL den (d : ℂ) (t : ℂ) * (q.fac t * v) =
      (E.map fun p => evL p.2 (d : ℂ) (t : ℂ) * P.value d t p.1).sum := by
  have h' : (Nat.blt 0 D && (T.empty && (Nat.beq (secOf κ) q.k &&
      (numLe κ (P.sec q.k).N (P.sec q.k).M && (polyD D den &&
      force (1 <<< W + 1000003) fun X => force (X ^ D) fun Y =>
      force (1 <<< (W - 1)) fun B =>
        forceZ (polyZ W D den) fun v => force (polyN den) fun n =>
          rowK Y P q.ls 0 v n κ T fun T => acts (termK W D) E T fun T =>
            acts (Stp.run X Y D) l T fun T => (Nat.blt 0 W && T.zeros B)))))) = true := h
  simp only [force_eq, forceZ_eq, Nat.one_shiftLeft, bs_eq, Bool.and_eq_true, Nat.beq_eq,
    secOf_eq] at h'
  obtain ⟨hD', h1, hk, hn, hden, h2⟩ := h'
  have hD : 0 < D := by simpa using hD'
  rw [polyZ_eq, polyN_eq] at h2
  obtain ⟨hr, T₀, h3, h4⟩ := rowK_ok _ _ _ _ _ _ _ _ _ h2
    (Good.of_list (x := (d : ℂ)) (y := (t : ℂ)) den (polyD_iff hden))
    (T.start_sound (T.start_of_empty h1))
  obtain ⟨T₁, h5, h6⟩ := termK_ok E _ _ _ h3 h4
  obtain ⟨T₂, h7, h8⟩ := acts_ok (Stp.run_ok hP) l _ _ _ h5 h6
  rw [Bool.and_eq_true] at h7
  have hW : 0 < W := by simpa using h7.1
  have h9 := T₂.zeros_sound (b := 2 ^ (W - 1)) (by rw [← pow_succ', Nat.sub_add_cancel hW])
    (by omega) h7.2 h8
  refine ⟨_, Slp.hasDerivAt hq hF hP.irr hP.pos ht ⟨hk, numLe_iff hn⟩ hr, ?_⟩
  have h10 : (q.fac t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (q.fac_pos ht).ne'
  rw [mul_div_cancel₀ _ h10]
  linear_combination -h9

end QED.DimReg.GaussCert
