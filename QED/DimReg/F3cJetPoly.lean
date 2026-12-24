/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.F3cJetIBP
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Kernel checks for families with numerators

The hypotheses of the layer `QED.DimReg.F3cJet` for a polynomial `P` given by its list of
monomials:

* `jetPoly P` is the complex polynomial; `jetPoly_deg` bounds its degree and `jetPoly_face`
  identifies its restriction to a face with a given list (`jetFacePoly`);
* `JetTerm.zpoly` computes `JetTerm.poly`, so that `jetPoly_ibp` proves the identity behind the
  integration-by-parts relations from a zero test on exponent lists;
* `JetFamily.jetVal_eq_zero` transfers the vanishing of a scaleless sector from the face, and
  `jetScaleless` is the check of the scaling relation there.
-/

@[expose] public section

open Complex Set MvPolynomial QED.DimReg QED.DimReg.Sector QED.Algebra.IBPCert
open QED.DimReg.ThreeLoop
open QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (Irr poch poch_eq_zero)

namespace QED.DimReg.F3cJet

variable {N K : ℕ}

/-! ### The polynomial of a list of monomials -/

/-- The real polynomial of a list of monomials with integer coefficients. -/
noncomputable def jetPolyR (K : ℕ) (P : ZPoly) : MvPolynomial (Fin K) ℝ :=
  (P.map fun t => C (t.2 : ℝ) * ∏ k : Fin K, X k ^ t.1.getD k 0).sum

theorem jetPolyR_eval (P : ZPoly) (y : Fin K → ℝ) : eval y (jetPolyR K P) = ZPoly.eval P y := by
  induction P with
  | nil => simp [jetPolyR]
  | cons t P ih =>
    rw [jetPolyR] at ih ⊢
    rw [List.map_cons, List.sum_cons, map_add, ih, ZPoly.eval_cons]
    simp [mono]

/-- The complex polynomial of a list of monomials. -/
noncomputable def jetPoly (K : ℕ) (P : ZPoly) : MvPolynomial (Fin K) ℂ :=
  map ofRealHom (jetPolyR K P)

theorem eval_map_ofReal (Q : MvPolynomial (Fin K) ℝ) (y : Fin K → ℝ) :
    eval (fun k => (y k : ℂ)) (map ofRealHom Q) = ((eval y Q : ℝ) : ℂ) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, ofReal_add]
  | mul_X p i hp => simp only [map_mul, map_X, hp, eval_X, ofReal_mul]

theorem sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ((List.range K).map f).sum = ∑ b : Fin K, f b := by
  rw [← Finset.sum_range]
  rfl

theorem jetPoly_eval (P : ZPoly) (y : Fin K → ℝ) :
    eval (fun k => (y k : ℂ)) (jetPoly K P) = ((ZPoly.eval P y : ℝ) : ℂ) := by
  rw [jetPoly, eval_map_ofReal, jetPolyR_eval]

theorem jetPoly_deg (P : ZPoly) (L : ℕ)
    (h : ∀ t ∈ P, ∑ k : Fin K, t.1.getD k 0 ≤ L) :
    ∀ α ∈ (jetPoly K P).support, ∑ b, α b ≤ L := by
  have hd : (jetPoly K P).totalDegree ≤ L := by
    rw [jetPoly, jetPolyR]
    induction P with
    | nil => simp
    | cons t P ih =>
      rw [List.map_cons, List.sum_cons, map_add]
      refine (totalDegree_add _ _).trans (max_le ?_
        (ih fun t ht => h t (List.mem_cons_of_mem _ ht)))
      rw [map_mul, map_C, map_prod]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans
        ((Finset.sum_le_sum fun k _ => ?_).trans (h t List.mem_cons_self))
      rw [map_pow, map_X, totalDegree_X_pow]
  intro α hα
  refine le_trans (le_of_eq ?_) ((le_totalDegree hα).trans hd)
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]

/-- The restriction of a list of monomials to the face with coordinates `g`. -/
def jetFacePoly (K : ℕ) (g : List ℕ) (P : ZPoly) : ZPoly :=
  (P.filter fun t => (List.range K).all fun b => g.contains b || t.1.getD b 0 == 0).map
    fun t => (g.map fun b => t.1.getD b 0, t.2)

theorem jetFacePoly_eval (g : Fin N ↪ Fin K) (P : ZPoly) (x : Fin N → ℝ) :
    ZPoly.eval P (mellinZeroExtend g x) =
      ZPoly.eval (jetFacePoly K (List.ofFn fun i => (g i : ℕ)) P) x := by
  have hm (t : List ℕ × ℤ) : mono t.1 (mellinZeroExtend g x) =
      if ∀ i ∉ Set.range g, t.1.getD i 0 = 0 then ∏ i, x i ^ t.1.getD (g i) 0 else 0 :=
    prod_pow_mellinZeroExtend g x fun i => t.1.getD i 0
  have hc (t : List ℕ × ℤ) : ((List.range K).all fun b =>
      (List.ofFn fun i => (g i : ℕ)).contains b || t.1.getD b 0 == 0) = true ↔
        ∀ i ∉ Set.range g, t.1.getD i 0 = 0 := by
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, List.contains_iff_mem,
      List.mem_ofFn, beq_iff_eq, Set.mem_range]
    refine ⟨fun h i hi => (h i i.isLt).resolve_left fun ⟨j, hj⟩ => hi ⟨j, Fin.ext hj⟩,
      fun h b hb => ?_⟩
    by_cases h' : ∃ i, (g i : ℕ) = b
    · exact Or.inl h'
    · exact Or.inr (h ⟨b, hb⟩ fun ⟨i, hi⟩ => h' ⟨i, congrArg Fin.val hi⟩)
  induction P with
  | nil => rfl
  | cons t P ih =>
    simp only [jetFacePoly, List.filter_cons, ZPoly.eval_cons] at ih ⊢
    rw [ih, hm t]
    by_cases h : ∀ i ∉ Set.range g, t.1.getD i 0 = 0
    · rw [ite_eq_left h, ite_eq_left ((hc t).2 h), List.map_cons, ZPoly.eval_cons]
      congr 2
      unfold mono
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      simp [List.getD_eq_getElem?_getD]
    · rw [ite_eq_right h, ite_eq_right (mt (hc t).1 h), mul_zero, zero_add]

/-- The restriction to a face, from a comparison of lists of monomials. -/
theorem jetPoly_face (g : Fin N ↪ Fin K) (P : ZPoly) (G : NPoly)
    (h : ZPoly.isZeroB ((jetFacePoly K (List.ofFn fun i => (g i : ℕ)) P) ++
      ZPoly.smul (-1) (ZPoly.ofN G)) = true) (x : Fin N → ℝ) :
    eval (fun k => (mellinZeroExtend g x k : ℂ)) (jetPoly K P) = ((G.eval x : ℝ) : ℂ) := by
  have := ZPoly.eval_eq_of_isZeroB h x
  rw [ZPoly.eval_ofN] at this
  rw [jetPoly_eval, jetFacePoly_eval, this]

/-! ### The derivatives -/

theorem mono_mul_diff (α : List ℕ) (y : Fin K → ℝ) (b : Fin K) :
    y b * ((α.getD b 0 : ℝ) * mono (subExp α (unitExp b)) y) = α.getD b 0 * mono α y := by
  rw [ZPoly.mono_diffExp, mono, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
  rcases Nat.eq_zero_or_pos (α.getD b 0) with h | h
  · rw [h]; simp
  · obtain ⟨k, hk⟩ : ∃ k, α.getD b 0 = k + 1 := ⟨α.getD b 0 - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]
    ring

/-- `x_b ∂_b P`, computed on exponents. -/
def jetRaise (b : ℕ) (P : ZPoly) : ZPoly :=
  (P.filter fun t => decide (1 ≤ t.1.getD b 0)).map fun t => (t.1, t.2 * (t.1.getD b 0 : ℤ))

theorem jetRaise_eval (P : ZPoly) (y : Fin K → ℝ) (b : Fin K) :
    y b * ZPoly.eval (ZPoly.diff b P) y = ZPoly.eval (jetRaise b P) y := by
  induction P with
  | nil => simp [ZPoly.diff, jetRaise]
  | cons t P ih =>
    have h := mono_mul_diff t.1 y b
    simp only [ZPoly.diff, List.map_cons, ZPoly.eval_cons, jetRaise,
      List.filter_cons] at ih ⊢
    rw [mul_add, ih]
    by_cases h1 : 1 ≤ t.1.getD b 0
    · rw [ite_eq_left (decide_eq_true h1), List.map_cons, ZPoly.eval_cons]
      push_cast
      linear_combination (t.2 : ℝ) * h
    · have h0 : t.1.getD b 0 = 0 := by omega
      rw [ite_eq_right (by simpa using h1), h0]
      simp

theorem jetRaise_spec (P : ZPoly) (L : ℕ) (hP : ∀ t ∈ P, ∑ k : Fin K, t.1.getD k 0 ≤ L)
    (b : Fin K) : ∀ t ∈ (ZPoly.toML (jetRaise b P) : MonoList K),
    1 ≤ t.2 b ∧ ∑ j, t.2 j ≤ L := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
  rw [List.mem_filter, decide_eq_true_eq] at hv
  exact ⟨hv.2, hP v hv.1⟩

/-- `L P - Σ_b x_b ∂_b P`, computed on exponents. -/
def jetEuler (K L : ℕ) (P : ZPoly) : ZPoly :=
  (P.map fun t => (t.1, t.2 * (L - ((List.range K).map fun k =>
    (t.1.getD k 0 : ℤ)).sum))).filter fun t => t.2 != 0

theorem zpoly_eval_filter (P : ZPoly) (y : Fin K → ℝ) :
    ZPoly.eval (P.filter fun t => t.2 != 0) y = ZPoly.eval P y := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    by_cases h : t.2 = 0
    · rw [List.filter_cons, ite_eq_right (by simp [h]), ih, ZPoly.eval_cons, h]; simp
    · rw [List.filter_cons, ite_eq_left (by simp [h]), ZPoly.eval_cons, ih, ZPoly.eval_cons]

theorem jetEuler_eval (L : ℕ) (P : ZPoly) (y : Fin K → ℝ) :
    ZPoly.eval (jetEuler K L P) y =
      L * ZPoly.eval P y - ∑ b, y b * ZPoly.eval (ZPoly.diff b P) y := by
  rw [jetEuler, zpoly_eval_filter]
  induction P with
  | nil => simp [ZPoly.diff]
  | cons t P ih =>
    have hs : ((List.range K).map fun k => (t.1.getD k 0 : ℤ)).sum =
        ∑ b : Fin K, (t.1.getD b 0 : ℤ) := sum_map_range fun k => (t.1.getD k 0 : ℤ)
    simp only [ZPoly.diff, List.map_cons, ZPoly.eval_cons, mul_add, Finset.sum_add_distrib] at ih ⊢
    rw [ih, hs]
    have h : ∑ b : Fin K, y b * ((t.2 * (t.1.getD b 0 : ℤ) : ℤ) *
        mono (subExp t.1 (unitExp b)) y) =
        (∑ b : Fin K, (t.1.getD b 0 : ℝ)) * (t.2 * mono t.1 y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      linear_combination (t.2 : ℝ) * mono_mul_diff t.1 y b
    rw [h]
    push_cast
    ring

theorem eval_pderiv_toMv (P : ZPoly) (y : Fin K → ℝ) (b : Fin K) :
    eval y (pderiv b (jetPolyR K P)) = ZPoly.eval (ZPoly.diff b P) y := by
  have h := QED.DimReg.hasDerivAt_eval_update (jetPolyR K P) y b (y b)
  simp only [jetPolyR_eval, Function.update_eq_self] at h
  exact h.unique (by simpa only using
    ZPoly.hasDerivAt_eval_update P y b)

/-! ### The identity behind the integration-by-parts relations -/

/-- The real form of `JetTerm.poly`. -/
noncomputable def JetTerm.polyR (D : ℤ) (L : ℕ) (P : MvPolynomial (Fin K) ℝ) :
    JetTerm K → MvPolynomial (Fin K) ℝ
  | none => C (2 * D : ℝ) * P
  | some (c, a, some b) => C (c : ℝ) * (X a * pderiv b P)
  | some (c, a, none) => -(C (c : ℝ) * (X a * (C (L : ℝ) * P - ∑ b, X b * pderiv b P)))

/-- `JetTerm.poly`, computed on exponents. -/
def JetTerm.zpoly (D : ℤ) (L : ℕ) (P : ZPoly) : JetTerm K → ZPoly
  | none => ZPoly.smul (2 * D) P
  | some (c, a, some b) =>
      if a = b then ZPoly.smul c (jetRaise b P)
      else ZPoly.mul [(unitExp a, c)] ((ZPoly.diff b P).filter fun t => t.2 != 0)
  | some (c, a, none) => ZPoly.mul [(unitExp a, -c)] (jetEuler K L P)

theorem JetTerm.poly_eq_map (D : ℤ) (L : ℕ) (P : MvPolynomial (Fin K) ℝ) (t : JetTerm K) :
    t.poly D L (map ofRealHom P) = map ofRealHom (t.polyR D L P) := by
  rcases t with _ | ⟨c, a, _ | b⟩ <;>
    simp [JetTerm.poly, JetTerm.polyR, pderiv_map]

theorem eval_unitExp_mul (a : Fin K) (c : ℤ) (Q : ZPoly) (y : Fin K → ℝ) :
    ZPoly.eval (ZPoly.mul [(unitExp a, c)] Q) y = c * (y a * ZPoly.eval Q y) := by
  rw [ZPoly.eval_mul, ZPoly.eval_cons, ZPoly.eval_nil, add_zero]
  have : mono (unitExp a) y = y a := by
    unfold mono
    simp only [ZPoly.getD_unitExp]
    rw [Finset.prod_eq_single a (fun b _ hb => by simp [Fin.val_ne_of_ne hb]) (by simp)]
    simp
  rw [this]
  ring

theorem JetTerm.eval_polyR (D : ℤ) (L : ℕ) (P : ZPoly) (t : JetTerm K) (y : Fin K → ℝ) :
    eval y (t.polyR D L (jetPolyR K P)) = ZPoly.eval (t.zpoly D L P) y := by
  rcases t with _ | ⟨c, a, _ | b⟩
  · simp only [JetTerm.polyR, JetTerm.zpoly, map_mul, eval_C, jetPolyR_eval, ZPoly.eval_smul]
    push_cast
    ring
  · simp only [JetTerm.polyR, JetTerm.zpoly, map_neg, map_mul, map_sub, map_sum, eval_C, eval_X,
      jetPolyR_eval, eval_pderiv_toMv, eval_unitExp_mul, jetEuler_eval]
    push_cast
    ring
  · simp only [JetTerm.polyR, JetTerm.zpoly, map_mul, eval_C, eval_X, eval_pderiv_toMv]
    split_ifs with h
    · subst h
      rw [ZPoly.eval_smul, ← jetRaise_eval]
    · rw [eval_unitExp_mul, zpoly_eval_filter]

/-- **The identity behind a relation**, from the zero test on exponent lists. -/
theorem jetPoly_ibp (D : ℤ) (L : ℕ) (P : ZPoly) (T : List (JetTerm K))
    (h : ZPoly.isZeroB (T.flatMap fun t => t.zpoly D L P) = true) :
    (T.map fun t => t.poly D L (jetPoly K P)).sum = 0 := by
  have h0 : (T.map fun t => t.polyR D L (jetPolyR K P)).sum = 0 := by
    refine MvPolynomial.funext fun y => ?_
    have h1 := ZPoly.eval_eq_zero_of_isZeroB (N := K) h y
    rw [map_zero, ← h1]
    clear h h1
    induction T with
    | nil => simp
    | cons t T ih =>
      rw [List.map_cons, List.sum_cons, map_add, ih, List.flatMap_cons, ZPoly.eval_append,
        JetTerm.eval_polyR]
  have h2 := congrArg (map ofRealHom) h0
  rw [map_zero, map_list_sum, List.map_map] at h2
  rw [← h2]
  exact congrArg List.sum (List.map_congr_left fun t _ => JetTerm.poly_eq_map D L _ t)

/-! ### Scaleless sectors -/

/-- A scaleless sector of the face family is one of the family with numerators. -/
theorem JetFamily.jetVal_eq_zero (A : JetFamily N K) (S : Finset (Fin N))
    (hS : ∀ (n : Fin N → ℤ) (d : ℂ), (∀ a ∈ S, n a ≤ 0) → Irr d → A.F.val n d = 0)
    {n : Fin K → ℤ} (hn : ∀ a ∈ S, n (A.g a) ≤ 0) {d : ℂ} (hd : Irr d) : A.jetVal n d = 0 := by
  classical
  rw [JetFamily.jetVal, jetLin_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun α _ => ?_)
  by_cases hα : A.OnFace α
  swap
  · rw [ite_eq_right hα, mul_zero]
  rw [ite_eq_left hα]
  by_cases h : ∀ a ∈ S, A.faceExp α a = 0
  · rw [hS _ _ (fun a ha => ?_) (irr_add_two_mul hd _), mul_zero, mul_zero]
    have := hn a ha
    simp only [Pi.add_apply, JetFamily.posFace, LineFamily.natZ, h a ha]
    omega
  · push Not at h
    obtain ⟨a, ha, h⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ a), mul_zero, zero_mul, mul_zero]
    have h1 : A.posFace n a = 0 := max_eq_right (hn a ha)
    rw [h1]
    exact poch_eq_zero le_rfl (by omega)

/-- The check that `x_c ∂_c G = G` modulo the variables of `S`. -/
def jetScaleless (N L : ℕ) (G : NPoly) (S : List ℕ) (c : ℕ) : Bool :=
  G.all fun t => (t.1.getD c 0 == 1 || S.any fun a => decide (1 ≤ t.1.getD a 0)) &&
    decide (((List.range N).map fun k => t.1.getD k 0).sum ≤ L)

/-- **A checked scaleless sector vanishes**, for a face family with computed derivatives. -/
theorem val_eq_zero_of_jetScaleless (F : LineFamily N) (G : NPoly) (hG : F.S.G = G)
    (hG' : ∀ i x, F.G' i x = ZPoly.eval (ZPoly.diff i (ZPoly.ofN G)) x)
    (S : Finset (Fin N)) (c : Fin N) (h : jetScaleless N F.Lp G (S.toList.map Fin.val) c = true)
    (n : Fin N → ℤ) (d : ℂ) (hn : ∀ a ∈ S, n a ≤ 0) (hd : Irr d) : F.val n d = 0 := by
  let r : ZPoly := (G.filter fun t => t.1.getD c 0 != 1).map fun t =>
    (t.1, (t.2 : ℤ) * ((t.1.getD c 0 : ℤ) - 1))
  refine F.val_eq_zero_of_sector S c (ZPoly.toML r) (fun x => ?_) (fun t ht => ?_) n hn hd
  · rw [hG', hG, ZPoly.polyEval_toML, jetRaise_eval]
    simp only [r]
    clear h r hG hG'
    induction G with
    | nil => simp [jetRaise, NPoly.eval, ZPoly.ofN]
    | cons t G ih =>
      simp only [jetRaise, NPoly.eval, ZPoly.ofN, List.filter_cons, List.map_cons,
        List.sum_cons] at ih ⊢
      rcases Nat.lt_trichotomy (t.1.getD c 0) 1 with h1 | h1 | h1
      · have h0 : t.1.getD c 0 = 0 := by omega
        rw [ite_eq_right (by rw [h0]; decide), ite_eq_left (by rw [h0]; decide), List.map_cons,
          ZPoly.eval_cons, ih, h0]
        push_cast
        ring
      · rw [ite_eq_left (by rw [h1]; decide), ite_eq_right (by rw [h1]; decide), List.map_cons,
          ZPoly.eval_cons, ih, h1]
        push_cast
        ring
      · rw [ite_eq_left (decide_eq_true h1.le), ite_eq_left (bne_iff_ne.2 h1.ne'),
          List.map_cons, List.map_cons, ZPoly.eval_cons, ZPoly.eval_cons, ih]
        push_cast
        ring
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    rw [List.mem_filter] at hv
    have h1 := List.all_eq_true.1 h v hv.1
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_map,
      Finset.mem_toList, decide_eq_true_eq] at h1
    refine ⟨?_, ?_⟩
    · refine le_trans (le_of_eq ?_) h1.2
      exact (sum_map_range fun k => v.1.getD k 0).symm
    · obtain ⟨_, ⟨a, ha, rfl⟩, h2⟩ := h1.1.resolve_left (by simpa using hv.2)
      exact ⟨a, ha, h2⟩

end QED.DimReg.F3cJet
