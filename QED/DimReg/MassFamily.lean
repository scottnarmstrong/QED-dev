/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.PoleLabel

/-!
# Families with coefficients linear in a mass parameter

`massParams` and `massJet` build the data for `isBigO_label` from the list of the exponents with
coefficients `a + b T`, for `a` and `b` integers. The parameters are the dimension and `T > 0`, and
the filter is the product of `d → 4` along dimensions that are not rational and `T → T₀`. So each
bound is locally uniform in `T`.
-/

@[expose] public section

open Filter Topology Asymptotics MvPolynomial
open QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont.JetBound
open QED.DimReg.ThreeLoop (mellinZeroExtend mellinZeroExtend_apply mellinZeroExtend_off)
open QED.DimReg.LineCont.FacetPole
open QED.DimReg.LineCont.FacetFamily (irr4 irr4_id eventually_irr)

namespace QED.DimReg.LineCont.Pack

variable {N K : ℕ}

/-- The coefficient `a + b T`. -/
def coefT (t : List ℕ × ℤ × ℤ) (T : ℝ) : ℝ := t.2.1 + t.2.2 * T

/-- The members of the list with exponents on the face, as exponents in the variables of the
face. -/
def faceD (K : ℕ) (gl : List ℕ) (D : List (List ℕ × ℤ × ℤ)) : List (List ℕ × ℤ × ℤ) :=
  (D.filter fun t => (offL K gl t.1).all (· == 0)).map fun t =>
    (gl.map fun c => t.1.getD c 0, t.2)

/-- The coefficient of an exponent. -/
noncomputable def coefAt (D : List (List ℕ × ℤ × ℤ)) (T : ℝ) (a : List ℕ) : ℝ :=
  coefT (a, (D.lookup a).getD (0, 0)) T

theorem lookup_of_nodup {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)},
    (l.map Prod.fst).Nodup → ∀ t ∈ l, l.lookup t.1 = some t.2
  | [], _, _, h => by simp at h
  | (a, b) :: l, hn, t, ht => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ht with rfl | ht
    · simp [List.lookup]
    · have hne : t.1 ≠ a := fun h => hn.1 (List.mem_map.2 ⟨t, ht, h⟩)
      rw [List.lookup, beq_eq_false_iff_ne.2 hne]
      exact lookup_of_nodup hn.2 t ht

/-- The finite conditions on the list `D` for the face `gl` of the family `F`. -/
def MassOk (K : ℕ) (F : FacetFamily N) (gl : List ℕ) (D : List (List ℕ × ℤ × ℤ)) : Prop :=
  F.G = (faceD K gl D).map (fun t => (t.1, 1)) ∧ ((faceD K gl D).map Prod.fst).Nodup ∧
    ∀ t ∈ faceD K gl D, 0 ≤ t.2.1 ∧ 0 ≤ t.2.2 ∧ 1 ≤ t.2.1 + t.2.2

/-- The dimension and the mass parameter. -/
abbrev DimMass : Type := ℂ × {T : ℝ // 0 < T}

/-- The dimension tends to `4` along dimensions that are not rational, and `T` to `T₀`. -/
noncomputable def dimMass (T₀ : {T : ℝ // 0 < T}) : Filter DimMass := irr4 ×ˢ 𝓝 T₀

variable {F : FacetFamily N} {gl : List ℕ} {D : List (List ℕ × ℤ × ℤ)}

theorem coefAt_eq (h : MassOk K F gl D) {t : List ℕ × ℤ × ℤ} (ht : t ∈ faceD K gl D) (T : ℝ) :
    coefAt (faceD K gl D) T t.1 = coefT t T := by
  rw [coefAt, lookup_of_nodup h.2.1 t ht]
  rfl

theorem exists_of_mem (h : MassOk K F gl D) {t : List ℕ × ℕ} (ht : t ∈ F.G) :
    t.2 = 1 ∧ ∃ s ∈ faceD K gl D, s.1 = t.1 := by
  rw [h.1] at ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
  exact ⟨rfl, s, hs, rfl⟩

/-- **The family with the coefficients `a + b T`.** -/
noncomputable def massParams (h : MassOk K F gl D) (T₀ : {T : ℝ // 0 < T}) :
    WeightFamily.Params F (dimMass T₀) where
  c x := coefAt (faceD K gl D) x.2
  pos x t ht := by
    obtain ⟨-, s, hs, hst⟩ := exists_of_mem h ht
    rw [← hst, coefAt_eq h hs, coefT]
    obtain ⟨h1, h2, h3⟩ := h.2.2 s hs
    have hT := x.2.2
    rcases h1.lt_or_eq with h1 | h1
    · have : (0 : ℝ) < s.2.1 := by exact_mod_cast h1
      have : (0 : ℝ) ≤ s.2.2 := by exact_mod_cast h2
      positivity
    · have : (0 : ℝ) < s.2.2 := by exact_mod_cast (by omega : 0 < s.2.2)
      rw [← h1, Int.cast_zero, zero_add]
      positivity
  y := Prod.fst
  tendsto := irr4_id.comp tendsto_fst
  irr := tendsto_fst.eventually eventually_irr
  δ := min (1 : ℝ) ((T₀ : ℝ) / 2)
  C := (((faceD K gl D).map fun t => ((t.2.1 + t.2.2 : ℤ) : ℝ)).sum + 1) * (1 + 2 * T₀)
  δ_pos := lt_min one_pos (half_pos T₀.2)
  C_pos := by
    have h1 : 0 ≤ ((faceD K gl D).map fun t => ((t.2.1 + t.2.2 : ℤ) : ℝ)).sum :=
      List.sum_nonneg fun z hz => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
        obtain ⟨h1, h2, -⟩ := h.2.2 t ht
        exact_mod_cast add_nonneg h1 h2
    have := T₀.2
    positivity
  lower := by
    have hT : ∀ᶠ x : DimMass in dimMass T₀, (T₀ : ℝ) / 2 < x.2 :=
      tendsto_snd.eventually (continuous_subtype_val.continuousAt.eventually
        (lt_mem_nhds (half_lt_self T₀.2)))
    filter_upwards [hT] with x hx t ht
    obtain ⟨h1, s, hs, hst⟩ := exists_of_mem h ht
    rw [← hst, coefAt_eq h hs, coefT, h1, Nat.cast_one, mul_one]
    obtain ⟨h1, h2, h3⟩ := h.2.2 s hs
    have h1' : (0 : ℝ) ≤ s.2.1 := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ s.2.2 := by exact_mod_cast h2
    have h3' : (1 : ℝ) ≤ s.2.1 + s.2.2 := by exact_mod_cast h3
    have m1 := min_le_left (1 : ℝ) ((T₀ : ℝ) / 2)
    have m2 := (min_le_right (1 : ℝ) ((T₀ : ℝ) / 2)).trans hx.le
    have m3 : (0 : ℝ) < min (1 : ℝ) ((T₀ : ℝ) / 2) := lt_min one_pos (half_pos T₀.2)
    nlinarith [mul_le_mul_of_nonneg_left m1 h1', mul_le_mul_of_nonneg_left m2 h2',
      mul_le_mul_of_nonneg_left h3' m3.le]
  upper := by
    have hT : ∀ᶠ x : DimMass in dimMass T₀, (x.2 : ℝ) < 2 * T₀ :=
      tendsto_snd.eventually (continuous_subtype_val.continuousAt.eventually
        (gt_mem_nhds (by have := T₀.2; linarith)))
    filter_upwards [hT] with x hx t ht
    obtain ⟨h1, s, hs, hst⟩ := exists_of_mem h ht
    rw [← hst, coefAt_eq h hs, coefT, h1, Nat.cast_one, mul_one]
    obtain ⟨h1, h2, h3⟩ := h.2.2 s hs
    have h1' : (0 : ℝ) ≤ s.2.1 := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ s.2.2 := by exact_mod_cast h2
    have hx0 := x.2.2
    have hS : ((s.2.1 + s.2.2 : ℤ) : ℝ) ≤
        ((faceD K gl D).map fun t => ((t.2.1 + t.2.2 : ℤ) : ℝ)).sum :=
      List.single_le_sum (fun z hz => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
        obtain ⟨h1, h2, -⟩ := h.2.2 t ht
        exact_mod_cast add_nonneg h1 h2) _ (List.mem_map.2 ⟨s, hs, rfl⟩)
    push_cast at hS ⊢
    set Q := ((faceD K gl D).map fun t => ((t.2.1 : ℝ) + t.2.2)).sum
    have hT₀ := T₀.2
    calc (s.2.1 : ℝ) + s.2.2 * x.2 ≤ s.2.1 * (1 + 2 * T₀) + s.2.2 * (1 + 2 * T₀) := by
          nlinarith [mul_nonneg h1' hT₀.le, mul_le_mul_of_nonneg_left hx.le h2']
      _ = (s.2.1 + s.2.2) * (1 + 2 * T₀) := by ring
      _ ≤ (Q + 1) * (1 + 2 * T₀) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The polynomial in all variables. -/
noncomputable def polyT (K : ℕ) (D : List (List ℕ × ℤ × ℤ)) (T : ℝ) : MvPolynomial (Fin K) ℂ :=
  (D.map fun t => monomial (Finsupp.equivFunOnFinite.symm (exF K t.1)) ((coefT t T : ℝ) : ℂ)).sum

theorem eval_monomial_face {g : Fin N ↪ Fin K} (hg : gl = List.ofFn fun i => (g i : ℕ))
    (e : List ℕ) (a : ℂ) (z : Fin N → ℝ) :
    eval (fun k => (mellinZeroExtend g z k : ℂ))
      (monomial (Finsupp.equivFunOnFinite.symm (exF K e)) a) =
    if (offL K gl e).all (· == 0) then
      a * ((mono (gl.map fun c => e.getD c 0) z : ℝ) : ℂ) else 0 := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  have hoff : (offL K gl e).all (· == 0) = true ↔ ∀ c, c ∉ Set.range g → exF K e c = 0 := by
    rw [offL_eq hg, List.all_eq_true]
    constructor
    · intro h c hc
      have := h _ (List.mem_ofFn.2 ⟨c, rfl⟩)
      have hc' : ¬ ∃ i, g i = c := hc
      simpa [offF, hc'] using this
    · intro h x hx
      obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hx
      by_cases hc : ∃ i, g i = c
      · simp [offF, hc]
      · simp [offF, hc, h c hc]
  split_ifs with h
  · rw [hoff] at h
    congr 1
    rw [mono, Complex.ofReal_prod]
    symm
    refine Fintype.prod_of_injective g g.injective _ _ (fun c hc => ?_) fun i => ?_
    · rw [h c hc, pow_zero]
    · rw [mellinZeroExtend_apply, Complex.ofReal_pow]
      congr 1
      rw [List.getD_eq_getElem _ _ (by simp [hg])]
      simp [hg, exF]
  · have h' : ¬ ∀ c, c ∉ Set.range g → exF K e c = 0 := fun h' => h (hoff.2 h')
    push Not at h'
    obtain ⟨c, hc, hc0⟩ := h'
    rw [Finset.prod_eq_zero (Finset.mem_univ c), mul_zero]
    rw [mellinZeroExtend_off g z hc, Complex.ofReal_zero, zero_pow hc0]

/-- **The data for numerators.** -/
noncomputable def massJet (h : MassOk K F gl D) (T₀ : {T : ℝ // 0 < T}) (g : Fin N ↪ Fin K)
    (hg : gl = List.ofFn fun i => (g i : ℕ)) : JetParams (massParams h T₀) K where
  g := g
  P x := polyT K D x.2
  face x z := by
    have h1 : (((massParams h T₀).fam x).g z : ℝ) =
        ((faceD K gl D).map fun t => coefT t x.2 * mono t.1 z).sum := by
      change (F.G.map fun t => coefAt (faceD K gl D) x.2 t.1 * mono t.1 z).sum = _
      rw [h.1, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
      change coefAt (faceD K gl D) x.2 t.1 * mono t.1 z = _
      rw [coefAt_eq h ht]
    rw [h1, polyT]
    clear h h1
    induction D with
    | nil => simp [faceD]
    | cons t D ih =>
      rw [List.map_cons, List.sum_cons, map_add, ih, eval_monomial_face hg]
      simp only [faceD, List.filter_cons]
      split_ifs <;> simp [coefT]
  bdd := by
    clear h
    unfold polyT
    induction D with
    | nil => simpa using bdd_const 0
    | cons t D ih =>
      simp only [List.map_cons, List.sum_cons]
      refine Bdd.add (fun α => ?_) ih
      classical
      simp only [coeff_monomial]
      split_ifs
      · have hc : Continuous fun T : {T : ℝ // 0 < T} => ((coefT t T : ℝ) : ℂ) := by
          unfold coefT
          fun_prop
        exact ((hc.tendsto T₀).comp (tendsto_snd (f := irr4))).isBigO_one ℂ
      · exact isBigO_zero _ _
  E := D.map Prod.fst
  exps x β hβ := by
    change β ∈ (polyT K D x.2).support at hβ
    clear h
    unfold polyT at hβ
    induction D with
    | nil => simp at hβ
    | cons t D ih =>
      classical
      rw [List.map_cons, List.sum_cons] at hβ
      rcases Finset.mem_union.1 (support_add hβ) with hβ | hβ
      · refine ⟨t.1, by simp, ?_⟩
        rw [Finset.mem_singleton.1 (support_monomial_subset hβ)]
        rfl
      · obtain ⟨e, he, h1⟩ := ih hβ
        exact ⟨e, by simpa using Or.inr he, h1⟩

end QED.DimReg.LineCont.Pack
