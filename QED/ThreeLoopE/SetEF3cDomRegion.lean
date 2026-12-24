/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDomCheck
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Domination on one region

`OvDom S F` says that `F (α, d)` is bounded on `S` by one integrable function of `α`. The theorems
`ov_region_shift` and `ov_region_direct` give this for a product of a class of monomials and of
factors from a checked table, times the exponential and a small change of the exponents of `V`, `W`
and `T`; the change is the dependence on the dimension.
-/

public section

open MeasureTheory

namespace QED.ThreeLoopE.SetEOv

/-- `F` is bounded on `S` by one integrable function of the parameters. -/
@[expose] def OvDom (S : Set ((Fin 8 → ℝ) × ℂ)) (F : (Fin 8 → ℝ) × ℂ → ℝ) : Prop :=
  ∃ g : (Fin 8 → ℝ) → ℝ, IntegrableOn g ovOrth ∧ ∀ i ∈ S, F i ≤ g i.1

section Dom

variable {S S' : Set ((Fin 8 → ℝ) × ℂ)} {F F' : (Fin 8 → ℝ) × ℂ → ℝ}

theorem OvDom.zero : OvDom S fun _ => 0 := ⟨fun _ => 0, integrableOn_zero, fun _ _ => le_rfl⟩

theorem OvDom.mono (h : OvDom S F) (hF : ∀ i ∈ S, F' i ≤ F i) : OvDom S F' := by
  obtain ⟨g, hg, b⟩ := h
  exact ⟨g, hg, fun i hi => (hF i hi).trans (b i hi)⟩

theorem OvDom.subset (h : OvDom S F) (hS : S' ⊆ S) : OvDom S' F := by
  obtain ⟨g, hg, b⟩ := h
  exact ⟨g, hg, fun i hi => b i (hS hi)⟩

theorem OvDom.const_mul (h : OvDom S F) {K : ℝ} (hK : 0 ≤ K) : OvDom S fun i => K * F i := by
  obtain ⟨g, hg, b⟩ := h
  exact ⟨fun α => K * g α, hg.const_mul K, fun i hi => mul_le_mul_of_nonneg_left (b i hi) hK⟩

theorem OvDom.add (h : OvDom S F) (h' : OvDom S F') : OvDom S fun i => F i + F' i := by
  obtain ⟨g, hg, b⟩ := h
  obtain ⟨g', hg', b'⟩ := h'
  exact ⟨fun α => g α + g' α, hg.add hg', fun i hi => add_le_add (b i hi) (b' i hi)⟩

theorem OvDom.union (h : OvDom S F) (h' : OvDom S' F) : OvDom (S ∪ S') F := by
  obtain ⟨g, hg, b⟩ := h
  obtain ⟨g', hg', b'⟩ := h'
  refine ⟨fun α => |g α| + |g' α|, hg.abs.add hg'.abs, fun i hi => ?_⟩
  have h1 := abs_nonneg (g i.1); have h2 := abs_nonneg (g' i.1)
  rcases hi with hi | hi
  · linarith [b i hi, le_abs_self (g i.1)]
  · linarith [b' i hi, le_abs_self (g' i.1)]

/-- A finite cover. -/
theorem OvDom.cover {κ : Type*} (s : Finset κ) {P : κ → Set ((Fin 8 → ℝ) × ℂ)}
    (h : ∀ k ∈ s, OvDom (P k) F) (hS : ∀ i ∈ S, ∃ k ∈ s, i ∈ P k) : OvDom S F := by
  classical
  have key : OvDom {i | ∃ k ∈ s, i ∈ P k} F := by
    clear hS
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, integrableOn_zero, fun i hi => by simp at hi⟩
    | insert a s ha ih =>
      refine ((h a (Finset.mem_insert_self _ _)).union
        (ih fun k hk => h k (Finset.mem_insert_of_mem hk))).subset ?_
      rintro i ⟨k, hk, hi⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      exacts [Or.inl hi, Or.inr ⟨k, hk, hi⟩]
  exact key.subset hS

theorem OvDom.list {κ : Type*} (l : List κ) {G : κ → (Fin 8 → ℝ) × ℂ → ℝ}
    (h : ∀ k ∈ l, OvDom S (G k)) : OvDom S fun i => (l.map fun k => G k i).sum := by
  induction l with
  | nil => simpa using OvDom.zero
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

end Dom

/-- The change of the exponent for the dimension `d`. -/
@[expose] noncomputable def ovEps (d : ℂ) : ℝ := -(d.re - 4) / 2

/-- The factor for the change of the dimension. -/
@[expose] noncomputable def ovDimFac (d : ℂ) (v w t : ℝ) : ℝ :=
  ovTilt (ovEps d, ovEps d, ovEps d) v w t

private theorem rpow_two_sided {x s : ℝ} (hx : 0 < x) (hs : |s| ≤ 1 / 96) :
    x ^ s ≤ x ^ (1 / 96 : ℝ) + x ^ (-(1 / 96) : ℝ) := by
  have h := abs_le.1 hs
  have h1 := Real.rpow_pos_of_pos hx (1 / 96)
  have h2 := Real.rpow_pos_of_pos hx (-(1 / 96))
  rcases le_total 1 x with hx1 | hx1
  · linarith [Real.rpow_le_rpow_of_exponent_le hx1 h.2]
  · linarith [Real.rpow_le_rpow_of_exponent_ge hx hx1 h.1]

/-- The eight sign choices. -/
@[expose] noncomputable def ovSigns : List (ℝ × ℝ × ℝ) :=
  [(1 / 96, 1 / 96, 1 / 96), (1 / 96, 1 / 96, -(1 / 96)), (1 / 96, -(1 / 96), 1 / 96),
    (1 / 96, -(1 / 96), -(1 / 96)), (-(1 / 96), 1 / 96, 1 / 96), (-(1 / 96), 1 / 96, -(1 / 96)),
    (-(1 / 96), -(1 / 96), 1 / 96), (-(1 / 96), -(1 / 96), -(1 / 96))]

private theorem signs_small : ∀ s ∈ ovSigns, OvSmall s := by
  have a : |(1 / 96 : ℝ)| ≤ 1 / 96 := by rw [abs_of_pos (by norm_num)]
  have b : |(-(1 / 96) : ℝ)| ≤ 1 / 96 := by rw [abs_neg]; exact a
  intro s hs
  simp only [ovSigns, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> first | exact a | exact b

/-- The factor for the dimension is bounded by eight fixed factors. -/
theorem ovDimFac_le {d : ℂ} (hd : |ovEps d| ≤ 1 / 96) {v w t : ℝ} (hv : 0 < v) (hw : 0 < w)
    (ht : 0 < t) : ovDimFac d v w t ≤ (ovSigns.map fun s => ovTilt s v w t).sum := by
  have a := rpow_two_sided hv hd; have b := rpow_two_sided hw hd; have c := rpow_two_sided ht hd
  have p := fun {x : ℝ} (hx : 0 < x) (s : ℝ) => (Real.rpow_pos_of_pos hx s).le
  have p1 := p hv (1 / 96); have p2 := p hv (-(1 / 96)); have p3 := p hw (1 / 96)
  have p4 := p hw (-(1 / 96))
  calc _ ≤ (v ^ (1 / 96 : ℝ) + v ^ (-(1 / 96) : ℝ)) * (w ^ (1 / 96 : ℝ) + w ^ (-(1 / 96) : ℝ)) *
        (t ^ (1 / 96 : ℝ) + t ^ (-(1 / 96) : ℝ)) :=
        mul_le_mul (mul_le_mul a b (p hw _) (add_nonneg p1 p2)) c (p ht _)
          (mul_nonneg (add_nonneg p1 p2) (add_nonneg p3 p4))
    _ = _ := by simp only [ovSigns, ovTilt, List.map_cons, List.map_nil, List.sum_cons,
                  List.sum_nil]; ring

section Region

variable {pt : (Fin 8 → ℝ) → OvPt} (H : OvShape pt) {S : Set ((Fin 8 → ℝ) × ℂ)}
include H

/-- A checked monomial, shifted form. -/
theorem ovMon_dom_shift {e : List ℤ} (he : ovOkS e = true) (hok : ∀ i ∈ S, (pt i.1).Ok)
    (hd : ∀ i ∈ S, |ovEps i.2| ≤ 1 / 96) :
    OvDom S fun i => ovMon e (pt i.1).log * (pt i.1).exp *
      ovDimFac i.2 (pt i.1).V (pt i.1).W (pt i.1).T := by
  refine (OvDom.list ovSigns (G := fun s i => ovMajS pt e s i.1) fun s hs =>
    ⟨_, ovMajS_integrable H he (signs_small s hs), fun _ _ => le_rfl⟩).mono fun i hi => ?_
  have h := hok i hi
  have p : 0 ≤ ovMon e (pt i.1).log * (pt i.1).exp :=
    mul_nonneg (ovMon_pos _ _).le (by unfold OvPt.exp; positivity)
  refine (mul_le_mul_of_nonneg_left (ovDimFac_le (hd i hi) h.V h.W h.T) p).trans (le_of_eq ?_)
  simp only [ovMajS, List.sum_map_mul_left]

/-- A checked monomial, direct form. -/
theorem ovMon_dom_direct {k κ : ℕ} {e : List ℤ} (he : ovOkD k κ e = true)
    (hok : ∀ i ∈ S, (pt i.1).Ok) (hd : ∀ i ∈ S, |ovEps i.2| ≤ 1 / 96) (h7 : ∀ i ∈ S, 0 < i.1 7)
    (hB : ∀ i ∈ S, i.1 2 + i.1 7 ≤ 8 * (pt i.1).pair k ∧ i.1 2 + i.1 7 ≤ (pt i.1).T) :
    OvDom S fun i => i.1 7 * (ovMon e (pt i.1).log * (pt i.1).exp₂ *
      ovDimFac i.2 (pt i.1).V ((pt i.1).pair k) (pt i.1).T) := by
  refine (OvDom.list ovSigns (G := fun s i => ovMajD pt k e s i.1) fun s hs =>
    ⟨_, ovMajD_integrable H he (signs_small s hs), fun _ _ => le_rfl⟩).mono fun i hi => ?_
  have h := hok i hi
  have p : 0 ≤ ovMon e (pt i.1).log * (pt i.1).exp₂ :=
    mul_nonneg (ovMon_pos _ _).le (by unfold OvPt.exp₂; positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ovDimFac_le (hd i hi) h.V
    (ov_pair_pos h k) h.T) p) (h7 i hi).le).trans (le_of_eq ?_)
  have e1 : ∀ s, ovMajD pt k e s i.1 = i.1 7 * (ovMon e (pt i.1).log * (pt i.1).exp₂ *
      ovTilt s (pt i.1).V ((pt i.1).pair k) (pt i.1).T) := fun s => by
    rw [ovMajD, ite_eq_left (hB i hi)]
  simp only [e1, List.sum_map_mul_left]

variable {c : OvChart} {X : List (List ℤ)} {b : List ℤ} {R Q : List (List ℤ)}
  {f q : (Fin 8 → ℝ) × ℂ → ℝ}

omit H in
/-- The products of the class and of the factors are bounded by the problems of the region. -/
theorem ovProbs_le (hok : ∀ i ∈ S, (pt i.1).Ok) (nn : ovClsNN R = true)
    (hf : OvLe S (fun i => (pt i.1).log₉ c.co) f R) (hq : OvLe S (fun i => (pt i.1).log) q Q)
    (q0 : ∀ i ∈ S, 0 ≤ q i) :
    OvLe S (fun i => (pt i.1).log) (fun i => ovMon b (pt i.1).log * (f i * q i))
      (ovProbs c.co b R Q) := by
  -- the letters
  have hf' : OvLe S (fun i => (pt i.1).log) f (R.flatMap (ovChoices c.co)) := by
    have key : OvLe S (fun i => (pt i.1).log) (fun i => ovSum R ((pt i.1).log₉ c.co))
        (R.flatMap (ovChoices c.co)) := by
      have aux : ∀ R' : List (List ℤ), (∀ e ∈ R', e ∈ R) → OvLe S (fun i => (pt i.1).log)
          (fun i => ovSum R' ((pt i.1).log₉ c.co)) (R.flatMap (ovChoices c.co)) := by
        intro R' hR'
        induction R' with
        | nil => simpa [ovSum] using OvLe.zero
        | cons e R' ih =>
          have ih := ih fun e he => hR' e (List.mem_cons_of_mem _ he)
          have he := hR' e List.mem_cons_self
          have nn' := List.all_eq_true.1 nn e he
          simp only [Bool.and_eq_true, decide_eq_true_eq] at nn'
          obtain ⟨n1, n2, n3, n4⟩ := nn'
          obtain ⟨C, hC, bd⟩ := ovChoices_le (co := c.co) (S := {p | p.Ok}) (fun _ h => h)
            (Nat.le_of_ble_eq_true n1) n2 n3 n4
          have h1 : OvLe S (fun i => (pt i.1).log) (fun i => ovMon e ((pt i.1).log₉ c.co))
              (R.flatMap (ovChoices c.co)) := by
            refine OvLe.trans (P := ovChoices c.co e) ⟨C, hC, fun i hi => bd _ (hok i hi)⟩
              fun e' he' => ⟨1, zero_le_one, fun i _ => ?_⟩
            rw [one_mul]
            exact ovMon_le_sum (List.mem_flatMap.2 ⟨e, he, he'⟩) _
          simp only [ovSum_cons]
          exact h1.add ih
      exact aux R fun _ h => h
    obtain ⟨C, hC, bd⟩ := hf
    exact key.const_mul hC bd
  refine OvLe.trans (P := ovProd [b] (ovProd (R.flatMap (ovChoices c.co)) Q)) ?_ ?_
  · obtain ⟨C, hC, bd⟩ := hf'.mul hq q0
    refine ⟨C, hC, fun i hi => ?_⟩
    rw [ovSum_prod]
    have := mul_le_mul_of_nonneg_left (bd i hi) (ovMon_pos b (pt i.1).log).le
    simp only [ovSum_cons, ovSum_nil, add_zero]
    linarith
  · intro e he
    refine ⟨1, zero_le_one, fun i _ => ?_⟩
    rw [one_mul]
    refine ovMon_le_sum ?_ _
    simp only [ovProd, ovProbs, List.mem_flatMap, List.mem_map, List.mem_singleton] at he ⊢
    obtain ⟨_, rfl, a, ⟨x, ⟨y, hy, hx⟩, z, hz, rfl⟩, rfl⟩ := he
    exact ⟨y, hy, x, hx, z, hz, rfl⟩

/-- **Domination on a region, shifted form.** -/
theorem ov_region_shift {T : List (List ℕ)}
    (chk : ovChkS (ovGates c X) T (ovProbs c.co b R Q) = true) (nn : ovClsNN R = true)
    (hok : ∀ i ∈ S, (pt i.1).Ok) (hd : ∀ i ∈ S, |ovEps i.2| ≤ 1 / 96)
    (hc : ∀ i ∈ S, c.Mem (pt i.1)) (hX : ∀ i ∈ S, ∀ g ∈ X, -ovK ≤ ovDot g (pt i.1).log)
    (hf : OvLe S (fun i => (pt i.1).log₉ c.co) f R) (hq : OvLe S (fun i => (pt i.1).log) q Q)
    (q0 : ∀ i ∈ S, 0 ≤ q i) :
    OvDom S fun i => ovMon b (pt i.1).log * (f i * q i) * (pt i.1).exp *
      ovDimFac i.2 (pt i.1).V (pt i.1).W (pt i.1).T := by
  have hG : ∀ i ∈ S, ∀ g ∈ ovGates c X, -ovK ≤ ovDot g (pt i.1).log := fun i hi g hg => by
    rcases List.mem_append.1 hg with hg | hg
    · exact ovGateC_ge (hok i hi) (hc i hi) g hg
    rcases List.mem_append.1 hg with hg | hg
    exacts [ovGateW_ge (hok i hi) g hg, hX i hi g hg]
  obtain ⟨C, hC, bd⟩ : OvLe S (fun i => (pt i.1).log) (fun i => ovMon b (pt i.1).log *
      (f i * q i)) (ovEndS (ovGates c X) T (ovProbs c.co b R Q)) := by
    refine (ovProbs_le hok nn hf hq q0).trans fun e he => ?_
    obtain ⟨C, hC, bd⟩ := ovChkS_sound (S := {p | ∃ i ∈ S, p = pt i.1}) chk
      (by rintro p ⟨i, hi, rfl⟩; exact hG i hi) he
    exact ⟨C, hC, fun i hi => bd _ ⟨i, hi, rfl⟩⟩
  have h1 := (OvDom.list (ovEndS (ovGates c X) T (ovProbs c.co b R Q)) fun e he =>
    ovMon_dom_shift H (ovEndS_ok he) hok hd).const_mul hC
  refine h1.mono fun i hi => ?_
  have h := hok i hi
  have p : 0 ≤ (pt i.1).exp * ovDimFac i.2 (pt i.1).V (pt i.1).W (pt i.1).T := by
    have hV := h.V; have hW := h.W; have hT := h.T
    unfold OvPt.exp ovDimFac ovTilt; positivity
  have h2 := mul_le_mul_of_nonneg_right (bd i hi) p
  simp only [mul_assoc, List.sum_map_mul_right] at h2 ⊢
  exact h2

/-- **Domination on a region, direct form.** -/
theorem ov_region_direct {k : ℕ} {hi' : Bool} {T : List (List ℕ × ℕ × ℕ)}
    (chk : ovChkD k hi' (ovGates c X) T (ovProbs c.co b R Q) = true) (nn : ovClsNN R = true)
    (hok : ∀ i ∈ S, (pt i.1).Ok) (hd : ∀ i ∈ S, |ovEps i.2| ≤ 1 / 96)
    (hc : ∀ i ∈ S, c.Mem (pt i.1)) (hX : ∀ i ∈ S, ∀ g ∈ X, -ovK ≤ ovDot g (pt i.1).log)
    (hy : hi' = true → ∀ i ∈ S, 1 / 8 ≤ (pt i.1).y) (h7 : ∀ i ∈ S, 0 < i.1 7)
    (hk : ∀ i ∈ S, (pt i.1).pair k ≤ (pt i.1).W ∧ (pt i.1).W ≤ 8 * (pt i.1).pair k)
    (hB : ∀ i ∈ S, i.1 2 + i.1 7 ≤ 8 * (pt i.1).pair k ∧ i.1 2 + i.1 7 ≤ (pt i.1).T)
    (hf : OvLe S (fun i => (pt i.1).log₉ c.co) f R) (hq : OvLe S (fun i => (pt i.1).log) q Q)
    (q0 : ∀ i ∈ S, 0 ≤ q i) :
    OvDom S fun i => i.1 7 * (ovMon b (pt i.1).log * (f i * q i) * (pt i.1).exp *
      ovDimFac i.2 (pt i.1).V (pt i.1).W (pt i.1).T) := by
  have hG : ∀ i ∈ S, ∀ g ∈ ovGates c X, -ovK ≤ ovDot g (pt i.1).log := fun i hi g hg => by
    rcases List.mem_append.1 hg with hg | hg
    · exact ovGateC_ge (hok i hi) (hc i hi) g hg
    rcases List.mem_append.1 hg with hg | hg
    exacts [ovGateW_ge (hok i hi) g hg, hX i hi g hg]
  set P := ovEndD k (ovGates c X) T (ovProbs c.co b R Q) with hP
  obtain ⟨C, hC, bd⟩ : OvLe S (fun i => (pt i.1).log) (fun i => ovMon b (pt i.1).log *
      (f i * q i) * Real.exp (-((pt i.1).W * (pt i.1).y ^ 2))) (P.map Prod.snd) := by
    obtain ⟨C, hC, bd⟩ := ovProbs_le (b := b) hok nn hf hq q0
    have key : ∀ L : List (List ℤ), (∀ e ∈ L, e ∈ ovProbs c.co b R Q) →
        OvLe S (fun i => (pt i.1).log) (fun i => ovSum L (pt i.1).log *
          Real.exp (-((pt i.1).W * (pt i.1).y ^ 2))) (P.map Prod.snd) := by
      intro L hL
      induction L with
      | nil => simpa [ovSum] using OvLe.zero
      | cons e L ih =>
        have ih := ih fun e he => hL e (List.mem_cons_of_mem _ he)
        obtain ⟨C, hC, bd⟩ := ovChkD_sound (S := {p | ∃ i ∈ S, p = pt i.1}) chk
          (by rintro p ⟨i, hi, rfl⟩; exact hok i hi) (by rintro p ⟨i, hi, rfl⟩; exact hG i hi)
          (by rintro h p ⟨i, hi, rfl⟩; exact hy h i hi) (by rintro p ⟨i, hi, rfl⟩; exact hk i hi)
          (hL e List.mem_cons_self)
        simp only [ovSum_cons, add_mul]
        exact OvLe.add ⟨C, hC, fun i hi => bd _ ⟨i, hi, rfl⟩⟩ ih
    refine (key _ fun _ h => h).const_mul hC fun i hi => ?_
    exact (mul_le_mul_of_nonneg_right (bd i hi) (Real.exp_pos _).le).trans (mul_assoc _ _ _).le
  have h1 := (OvDom.list P fun e he =>
    ovMon_dom_direct H (ovEndD_ok he) hok hd h7 hB).const_mul
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hC)
  refine h1.mono fun i hi => ?_
  have h := hok i hi
  have hV := h.V; have hW := h.W; have hT := h.T
  have hp := ov_pair_pos h k
  have h7 := h7 i hi
  -- the power of `W`
  have hw : (pt i.1).W ^ ovEps i.2 ≤ 8 * (pt i.1).pair k ^ ovEps i.2 := by
    have q := Real.rpow_pos_of_pos hp (ovEps i.2)
    rcases le_total 0 (ovEps i.2) with h0 | h0
    · refine (Real.rpow_le_rpow hW.le (hk i hi).2 h0).trans ?_
      rw [Real.mul_rpow (by norm_num) hp.le]
      refine mul_le_mul_of_nonneg_right ?_ q.le
      calc (8 : ℝ) ^ ovEps i.2 ≤ 8 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by linarith [(abs_le.1 (hd i hi)).2])
        _ = 8 := Real.rpow_one 8
    · linarith [Real.rpow_le_rpow_of_nonpos hp (hk i hi).1 h0]
  have hw' : ovDimFac i.2 (pt i.1).V (pt i.1).W (pt i.1).T ≤
      8 * ovDimFac i.2 (pt i.1).V ((pt i.1).pair k) (pt i.1).T := by
    have a := Real.rpow_nonneg hV.le (ovEps i.2)
    have c := Real.rpow_nonneg hT.le (ovEps i.2)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw a) c
    unfold ovDimFac ovTilt; simp only; linarith
  have e2 : 0 < (pt i.1).exp₂ := by unfold OvPt.exp₂; positivity
  have dp : 0 ≤ ovDimFac i.2 (pt i.1).V ((pt i.1).pair k) (pt i.1).T := by
    unfold ovDimFac ovTilt; positivity
  have dw : 0 ≤ ovDimFac i.2 (pt i.1).V (pt i.1).W (pt i.1).T := by
    unfold ovDimFac ovTilt; positivity
  have s0 : 0 ≤ C * ovSum (P.map Prod.snd) (pt i.1).log := mul_nonneg hC (ovSum_nonneg _ _)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bd i hi) e2.le) dw
  have h3 := mul_le_mul_of_nonneg_left hw' (mul_nonneg s0 e2.le)
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) h7.le
  have es : ovSum (P.map Prod.snd) (pt i.1).log = (P.map fun e => ovMon e.2 (pt i.1).log).sum := by
    rw [ovSum, List.map_map]; rfl
  have ef : (P.map fun e => i.1 7 * (ovMon e.2 (pt i.1).log * (pt i.1).exp₂ *
      ovDimFac i.2 (pt i.1).V ((pt i.1).pair k) (pt i.1).T)).sum =
      ovSum (P.map Prod.snd) (pt i.1).log * (i.1 7 * ((pt i.1).exp₂ *
        ovDimFac i.2 (pt i.1).V ((pt i.1).pair k) (pt i.1).T)) := by
    rw [es, ← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    ring
  rw [ef, OvPt.exp_eq]
  refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_)) <;> ring

end Region

end QED.ThreeLoopE.SetEOv
