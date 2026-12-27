/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.MajorantCInt
public import QED.ThreeLoopE.SetEF3cDom
public import QED.ThreeLoopE.SetEF3cSharp
public import QED.ThreeLoopE.SetEF3cSharpElem
import all QED.ThreeLoopE.SetEF3cDomRegion
import all QED.ThreeLoopE.SetEF3cDomKind
import all QED.ThreeLoopE.SetEF3cDom
import all QED.ThreeLoopE.SetEF3cSharp
import QED.ThreeLoopE.SetEF3cFacts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The density of f3c with logarithms of the photon parameters

The sectors, charts and tables are those of `QED.ThreeLoopE.SetEF3cDom` and the files before it.
`CDom S F` says that `F (α, d)` times the weight `cPh α` of the photon parameters is bounded on `S`
by one integrable function of `α`. The integrals of the majorants with this weight are finite by
`cMajS_integrable` and `cMajD_integrable`; the pointwise bounds are used without change.

* `cPhSub_dominated`: the subtracted density of f3c is dominated with the weight.
* `cSharp_logW_dom`: the density with sharp damping, multiplied by the product of the
  `1 + |log αᵢ|` over the photon parameters, has one integrable majorant.
-/

public section

open MeasureTheory MvPolynomial
open QED.DimReg QED.ChainProof

namespace QED.FourLoop.SetThree

open QED.ThreeLoopE.SetESep QED.ThreeLoopE.SetEOv QED.ThreeLoopE.SetEF3c
open QED.ThreeLoopE.SetEShp

/-! ### Domination with the weight -/

theorem cPh_nonneg (α : Fin 8 → ℝ) : 0 ≤ cPh α :=
  mul_nonneg (mul_nonneg (cLam_nonneg _) (cLam_nonneg _)) (cLam_nonneg _)

/-- The weight is invariant under the reflection of f3c. -/
theorem cPh_swap (α : Fin 8 → ℝ) : cPh (cSwap α) = cPh α := by
  change cLam (α 1) * cLam (α 0) * cLam (α 2) = _
  unfold cPh; ring

/-- `F` times the weight of the photon parameters is bounded on `S` by one integrable function of
the parameters. -/
@[expose] def CDom (S : Set ((Fin 8 → ℝ) × ℂ)) (F : (Fin 8 → ℝ) × ℂ → ℝ) : Prop :=
  OvDom S fun i => cPh i.1 * F i

section Dom

variable {S S' : Set ((Fin 8 → ℝ) × ℂ)} {F F' : (Fin 8 → ℝ) × ℂ → ℝ}

theorem CDom.mono (h : CDom S F) (hF : ∀ i ∈ S, F' i ≤ F i) : CDom S F' :=
  OvDom.mono h fun i hi => mul_le_mul_of_nonneg_left (hF i hi) (cPh_nonneg _)

theorem CDom.subset (h : CDom S F) (hS : S' ⊆ S) : CDom S' F := OvDom.subset h hS

theorem CDom.const_mul (h : CDom S F) {K : ℝ} (hK : 0 ≤ K) : CDom S fun i => K * F i :=
  (OvDom.const_mul h hK).mono fun _ _ => (mul_left_comm _ _ _).le

theorem CDom.add (h : CDom S F) (h' : CDom S F') : CDom S fun i => F i + F' i :=
  (OvDom.add h h').mono fun _ _ => (mul_add _ _ _).le

theorem CDom.union (h : CDom S F) (h' : CDom S' F) : CDom (S ∪ S') F := OvDom.union h h'

theorem CDom.cover {κ : Type*} (s : Finset κ) {P : κ → Set ((Fin 8 → ℝ) × ℂ)}
    (h : ∀ k ∈ s, CDom (P k) F) (hS : ∀ i ∈ S, ∃ k ∈ s, i ∈ P k) : CDom S F :=
  OvDom.cover s h hS

theorem CDom.list {κ : Type*} (l : List κ) {G : κ → (Fin 8 → ℝ) × ℂ → ℝ}
    (h : ∀ k ∈ l, CDom S (G k)) : CDom S fun i => (l.map fun k => G k i).sum :=
  (OvDom.list l (G := fun k i => cPh i.1 * G k i) h).mono fun i _ => by
    rw [List.sum_map_mul_left]

end Dom

/-! ### One region -/

section Region

variable {pt : (Fin 8 → ℝ) → OvPt} (H : OvShape pt) {S : Set ((Fin 8 → ℝ) × ℂ)}
include H

/-- A checked monomial, shifted form. -/
theorem cPh_dom_shift {e : List ℤ} (he : ovOkS e = true) (hok : ∀ i ∈ S, (pt i.1).Ok)
    (hd : ∀ i ∈ S, |ovEps i.2| ≤ 1 / 96) :
    CDom S fun i => ovMon e (pt i.1).log * (pt i.1).exp *
      ovDimFac i.2 (pt i.1).V (pt i.1).W (pt i.1).T := by
  refine (CDom.list ovSigns (G := fun s i => ovMajS pt e s i.1) fun s hs =>
    ⟨_, cMajS_integrable H he (signs_small s hs), fun _ _ => le_rfl⟩).mono fun i hi => ?_
  have h := hok i hi
  have p : 0 ≤ ovMon e (pt i.1).log * (pt i.1).exp :=
    mul_nonneg (ovMon_pos _ _).le (by unfold OvPt.exp; positivity)
  refine (mul_le_mul_of_nonneg_left (ovDimFac_le (hd i hi) h.V h.W h.T) p).trans (le_of_eq ?_)
  simp only [ovMajS, List.sum_map_mul_left]

/-- A checked monomial, direct form. -/
theorem cPh_dom_direct {k κ : ℕ} {e : List ℤ} (he : ovOkD k κ e = true)
    (hok : ∀ i ∈ S, (pt i.1).Ok) (hd : ∀ i ∈ S, |ovEps i.2| ≤ 1 / 96) (h7 : ∀ i ∈ S, 0 < i.1 7)
    (hB : ∀ i ∈ S, i.1 2 + i.1 7 ≤ 8 * (pt i.1).pair k ∧ i.1 2 + i.1 7 ≤ (pt i.1).T) :
    CDom S fun i => i.1 7 * (ovMon e (pt i.1).log * (pt i.1).exp₂ *
      ovDimFac i.2 (pt i.1).V ((pt i.1).pair k) (pt i.1).T) := by
  refine (CDom.list ovSigns (G := fun s i => ovMajD pt k e s i.1) fun s hs =>
    ⟨_, cMajD_integrable H he (signs_small s hs), fun _ _ => le_rfl⟩).mono fun i hi => ?_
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

/-- **Domination on a region, shifted form.** -/
theorem cPh_region_shift {T : List (List ℕ)}
    (chk : ovChkS (ovGates c X) T (ovProbs c.co b R Q) = true) (nn : ovClsNN R = true)
    (hok : ∀ i ∈ S, (pt i.1).Ok) (hd : ∀ i ∈ S, |ovEps i.2| ≤ 1 / 96)
    (hc : ∀ i ∈ S, c.Mem (pt i.1)) (hX : ∀ i ∈ S, ∀ g ∈ X, -ovK ≤ ovDot g (pt i.1).log)
    (hf : OvLe S (fun i => (pt i.1).log₉ c.co) f R) (hq : OvLe S (fun i => (pt i.1).log) q Q)
    (q0 : ∀ i ∈ S, 0 ≤ q i) :
    CDom S fun i => ovMon b (pt i.1).log * (f i * q i) * (pt i.1).exp *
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
  have h1 := (CDom.list (ovEndS (ovGates c X) T (ovProbs c.co b R Q)) fun e he =>
    cPh_dom_shift H (ovEndS_ok he) hok hd).const_mul hC
  refine h1.mono fun i hi => ?_
  have h := hok i hi
  have p : 0 ≤ (pt i.1).exp * ovDimFac i.2 (pt i.1).V (pt i.1).W (pt i.1).T := by
    have hV := h.V; have hW := h.W; have hT := h.T
    unfold OvPt.exp ovDimFac ovTilt; positivity
  have h2 := mul_le_mul_of_nonneg_right (bd i hi) p
  simp only [mul_assoc, List.sum_map_mul_right] at h2 ⊢
  exact h2

/-- **Domination on a region, direct form.** -/
theorem cPh_region_direct {k : ℕ} {hi' : Bool} {T : List (List ℕ × ℕ × ℕ)}
    (chk : ovChkD k hi' (ovGates c X) T (ovProbs c.co b R Q) = true) (nn : ovClsNN R = true)
    (hok : ∀ i ∈ S, (pt i.1).Ok) (hd : ∀ i ∈ S, |ovEps i.2| ≤ 1 / 96)
    (hc : ∀ i ∈ S, c.Mem (pt i.1)) (hX : ∀ i ∈ S, ∀ g ∈ X, -ovK ≤ ovDot g (pt i.1).log)
    (hy : hi' = true → ∀ i ∈ S, 1 / 8 ≤ (pt i.1).y) (h7 : ∀ i ∈ S, 0 < i.1 7)
    (hk : ∀ i ∈ S, (pt i.1).pair k ≤ (pt i.1).W ∧ (pt i.1).W ≤ 8 * (pt i.1).pair k)
    (hB : ∀ i ∈ S, i.1 2 + i.1 7 ≤ 8 * (pt i.1).pair k ∧ i.1 2 + i.1 7 ≤ (pt i.1).T)
    (hf : OvLe S (fun i => (pt i.1).log₉ c.co) f R) (hq : OvLe S (fun i => (pt i.1).log) q Q)
    (q0 : ∀ i ∈ S, 0 ≤ q i) :
    CDom S fun i => i.1 7 * (ovMon b (pt i.1).log * (f i * q i) * (pt i.1).exp *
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
  have h1 := (CDom.list P fun e he =>
    cPh_dom_direct H (ovEndD_ok he) hok hd h7 hB).const_mul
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

/-! ### The charts -/

section Charts

variable {pt : (Fin 8 → ℝ) → OvPt} (P : CPoint pt)
include P

/-- **One chart, shifted form.** -/
theorem cPhShift_dom {S : Set ((Fin 8 → ℝ) × ℂ)} (hS : S ⊆ cBase) {c : OvChart}
    (hc : ∀ i ∈ S, c.Mem (pt i.1)) {X R Q : List (List ℤ)} {TS : List (List ℕ)}
    (chkS : ovChkS (ovGates c X) TS (ovProbs c.co (ovAdd ovBase ovWy) R Q) = true)
    (nn : ovClsNN R = true) (hX : ∀ i ∈ S, ∀ g ∈ X, -ovK ≤ ovDot g (pt i.1).log)
    {f q : (Fin 8 → ℝ) × ℂ → ℝ} (hf : OvLe S (fun i => (pt i.1).log₉ c.co) f R)
    (f0 : ∀ i ∈ S, 0 ≤ f i) (hq : OvLe S (fun i => (pt i.1).log) q Q) (q0 : ∀ i ∈ S, 0 ≤ q i) :
    CDom S (cDens pt f q) := by
  have ok : ∀ i ∈ S, (pt i.1).Ok := fun i hi => P.ok _ (hS hi).1
  refine (cPh_region_shift P.shape chkS nn ok (fun i hi => cBase_eps (hS hi)) hc hX hf hq
    q0).mono fun i hi => ?_
  have pos := (hS hi).1
  have h1 := pref_le P pos i.2
  have h2 := wy_le P pos
  have d0 : 0 ≤ ovDimFac i.2 (pt i.1).V (pt i.1).W (pt i.1).T := by
    have := (ok i hi).V; have := (ok i hi).W; have := (ok i hi).T
    unfold ovDimFac ovTilt; positivity
  have h3 := mul_le_mul_of_nonneg_left h1 (pos 7).le
  have h4 := mul_le_mul_of_nonneg_right h2 d0
  have h5 := mul_le_mul_of_nonneg_right (h3.trans ((mul_assoc _ _ _).ge.trans h4))
    (dens_nonneg (pt := pt) f0 q0 i hi)
  unfold cDens
  refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_)) <;> ring

/-- **One chart.** -/
theorem cPhChart_dom {S : Set ((Fin 8 → ℝ) × ℂ)} (hS : S ⊆ cBase)
    (hB : ∀ i ∈ S, i.1 2 + i.1 7 ≤ i.1 0 + i.1 3) {co : ℕ} {yl zl : Bool}
    (hc : ∀ i ∈ S, (⟨co, yl, zl⟩ : OvChart).Mem (pt i.1)) {X R Q : List (List ℤ)}
    {TS : List (List ℕ)} {TD : ℕ → List (List ℕ × ℕ × ℕ)}
    (chkS : ovChkS (ovGates ⟨co, yl, zl⟩ (X ++ [ovGateTW])) TS
      (ovProbs co (ovAdd ovBase ovWy) R Q) = true)
    (chkD : ∀ s ∈ [0, 1, 2, 3], ovChkD s (Nat.blt s 2 || !yl) (ovGates ⟨co, yl, zl⟩ X) (TD s)
      (ovProbs co ovBase R Q) = true) (nn : ovClsNN R = true)
    (hX : ∀ i ∈ S, ∀ g ∈ X, -ovK ≤ ovDot g (pt i.1).log) {f q : (Fin 8 → ℝ) × ℂ → ℝ}
    (hf : OvLe S (fun i => (pt i.1).log₉ co) f R) (f0 : ∀ i ∈ S, 0 ≤ f i)
    (hq : OvLe S (fun i => (pt i.1).log) q Q) (q0 : ∀ i ∈ S, 0 ≤ q i) :
    CDom S (cDens pt f q) := by
  have ok : ∀ i ∈ S, (pt i.1).Ok := fun i hi => P.ok _ (hS hi).1
  have eps : ∀ i ∈ S, |ovEps i.2| ≤ 1 / 96 := fun i hi => cBase_eps (hS hi)
  have restr : ∀ {S' : Set ((Fin 8 → ℝ) × ℂ)}, S' ⊆ S → ∀ {L : (Fin 8 → ℝ) × ℂ → List ℝ}
      {g : (Fin 8 → ℝ) × ℂ → ℝ} {R' : List (List ℤ)}, OvLe S L g R' → OvLe S' L g R' :=
    fun hS' _ _ _ hg => by
      obtain ⟨C, hC, b⟩ := hg
      exact ⟨C, hC, fun i hi => b i (hS' hi)⟩
  have dp := dens_nonneg (pt := pt) f0 q0
  -- the shifted form
  set S₀ := {i ∈ S | (pt i.1).W ≤ 2 * (i.1 0 + i.1 3)} with hS₀
  have D₀ : CDom S₀ (cDens pt f q) := by
    have sub : S₀ ⊆ S := fun i hi => hi.1
    refine cPhShift_dom P (fun i hi => hS hi.1) (fun i hi => hc i hi.1) chkS nn
      (fun i hi g hg => ?_) (restr sub hf) (fun i hi => f0 i hi.1) (restr sub hq)
        fun i hi => q0 i hi.1
    rcases List.mem_append.1 hg with hg | hg
    · exact hX i hi.1 g hg
    · rw [List.mem_singleton.1 hg]
      exact ovGateTW_ge (ok i hi.1) (hi.2.trans (by linarith [P.T _ (hS hi.1).1]))
  -- the direct forms
  have Ds : ∀ s ∈ [0, 1, 2, 3], CDom {i ∈ S | (pt i.1).W ≤ 8 * (pt i.1).pair s}
      (cDens pt f q) := fun s hs => by
    set S₁ := {i ∈ S | (pt i.1).W ≤ 8 * (pt i.1).pair s} with hS₁
    have sub : S₁ ⊆ S := fun i hi => hi.1
    have pr : ∀ i ∈ S₁, (pt i.1).pair s ≤ (pt i.1).W := fun i hi => by
      have h2 := (hS hi.1).1 2; have h7 := (hS hi.1).1 7
      have p := fun k => ov_pair_pos (ok i hi.1) k
      have p0 := p 0; have p1 := p 1; have p2 := p 2; have p3 := p 3
      rw [w_eq P (hS hi.1).1]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> linarith
    refine (cPh_region_direct P.shape (chkD s hs) nn (fun i hi => ok i hi.1)
      (fun i hi => eps i hi.1) (fun i hi => hc i hi.1) (fun i hi => hX i hi.1) (fun hy i hi => ?_)
      (fun i hi => (hS hi.1).1 7) (fun i hi => ⟨pr i hi, hi.2⟩) (fun i hi => ⟨?_, ?_⟩)
      (restr sub hf) (restr sub hq) fun i hi => q0 i hi.1).mono fun i hi => ?_
    · have o := ok i hi.1
      rcases Bool.or_eq_true_iff.1 hy with h | h
      · have hs2 : s < 2 := by simpa [Nat.blt_eq] using h
        have hw := hi.2
        have k : (pt i.1).pair s ≤ (pt i.1).W * (pt i.1).y := by
          interval_cases s
          · exact o.w₁₅
          · exact o.w₁₆
        by_contra hcon
        have := mul_lt_mul_of_pos_left (not_le.1 hcon) o.W
        linarith
      · have hyl : yl = false := by simpa using h
        have := (hc i hi.1).2.1
        simp only [hyl] at this
        have : 1 / 2 ≤ (pt i.1).y := by simpa using this
        linarith
    · have p := fun k => ov_pair_pos (ok i hi.1) k
      have p0 := p 0; have p1 := p 1; have p2 := p 2; have p3 := p 3
      have := w_eq P (hS hi.1).1
      linarith [hi.2]
    · exact (hB i hi.1).trans (P.T _ (hS hi.1).1)
    · have pos := (hS hi.1).1
      have h3 := mul_le_mul_of_nonneg_left (pref_le P pos i.2) (pos 7).le
      have h5 := mul_le_mul_of_nonneg_right h3 (dp i hi.1)
      unfold cDens
      refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_)) <;> ring
  refine ((D₀.union (Ds 0 (by simp))).union ((Ds 1 (by simp)).union ((Ds 2 (by simp)).union
    (Ds 3 (by simp))))).subset fun i hi => ?_
  by_contra hcon
  simp only [Set.mem_union, hS₀, Set.mem_ofPred_eq, hi, true_and, not_or, not_le] at hcon
  obtain ⟨⟨c, c0⟩, c1, c2, c3⟩ := hcon
  have := w_eq P (hS hi).1
  linarith [hB i hi]

omit P in
/-- **The sixteen charts.** -/
theorem cPhCharts {S : Set ((Fin 8 → ℝ) × ℂ)} (ok : ∀ i ∈ S, (pt i.1).Ok)
    {F : (Fin 8 → ℝ) × ℂ → ℝ}
    (h : ∀ co ≤ 3, ∀ yl zl : Bool, CDom {i ∈ S | (⟨co, yl, zl⟩ : OvChart).Mem (pt i.1)} F) :
    CDom S F := by
  classical
  refine CDom.cover ((Finset.range 4) ×ˢ (Finset.univ : Finset (Bool × Bool)))
    (P := fun k => {i ∈ S | (⟨k.1, k.2.1, k.2.2⟩ : OvChart).Mem (pt i.1)})
    (fun k hk => h _ (by have := Finset.mem_range.1 (Finset.mem_product.1 hk).1; omega) _ _)
    fun i hi => ?_
  have o := ok i hi
  have hs := o.sum
  have hco : ∃ co < 4, 1 / 4 ≤ (pt i.1).frac co := by
    by_contra hcon
    have q := fun co hco => not_le.1 fun h' => hcon ⟨co, hco, h'⟩
    have q0 := q 0 (by norm_num); have q1 := q 1 (by norm_num); have q2 := q 2 (by norm_num)
    have q3 := q 3 (by norm_num)
    simp only [OvPt.frac] at q0 q1 q2 q3
    linarith
  obtain ⟨co, hco, h1⟩ := hco
  have half : ∀ x : ℝ, ∃ b : Bool, if b then x ≤ 1 / 2 else 1 / 2 ≤ x := fun x => by
    rcases le_total x (1 / 2) with h | h
    · exact ⟨true, by simpa using h⟩
    · exact ⟨false, by simpa using h⟩
  obtain ⟨yl, h2⟩ := half (pt i.1).y
  obtain ⟨zl, h3⟩ := half (pt i.1).z
  exact ⟨(co, yl, zl), by simpa using hco, hi, h1, h2, h3⟩

end Charts

/-! ### The three kinds of terms -/

variable {N : MvPolynomial (Fin 10) ℤ}

/-- **The numerator without its leading part.** -/
theorem cPhKindA (H : CNumFacts N) :
    CDom cSecP (cDens bPt (fun i => ‖aeval (cPt i.2 i.1) N - cLeadZ i.2 i.1 (bZ i.1)‖)
      fun _ => 1) := by
  refine cPhCharts (fun i hi => bPt_ok hi.1.1) fun co hco yl zl => ?_
  obtain ⟨TS, TD, hTS, hTD⟩ := tablesA hco yl zl
  exact cPhChart_dom bPt_point (fun i hi => hi.1.1) (fun i hi => hi.1.2) (fun i hi => hi.2) hTS hTD
    (cCls_nn hco yl zl) (fun i hi => ovGateT_ge (bPt_ok hi.1.1.1) (bPt_shift hi.1.1.1))
    (cNum_low_le H hco yl zl (fun i hi => hi.1.1.1) fun i hi => norm_dim hi.1.1.2)
    (fun _ _ => norm_nonneg _) (OvLe.of_const zero_le_one fun _ _ => le_rfl)
    fun _ _ => zero_le_one

/-- **The change of the last block**, at one of the two points. -/
private theorem cPhKindE (H : CNumFacts N) {pt : (Fin 8 → ℝ) → OvPt} (P : CPoint pt) :
    CDom cSecP (cDens pt nG
      fun i => ovGain (bS0 i.1 + bS3 i.1) (pt i.1).T (pt i.1).z) := by
  refine cPhCharts (fun i hi => P.ok _ hi.1.1) fun co hco yl zl => ?_
  obtain ⟨TS, TD, hTS, hTD⟩ := tablesE hco yl zl
  obtain ⟨C, hC, bC⟩ := ovGain_le
  refine cPhChart_dom P (fun i hi => hi.1.1) (fun i hi => hi.1.2) (fun i hi => hi.2) hTS hTD
    (cLead_nn hco) (fun i hi g hg => absurd hg List.not_mem_nil)
    (cG_le H hco (fun i hi => hi.1.1.1) (fun i hi => hi.1.1.2) (fun i hi => P.ok _ hi.1.1.1)
      fun i hi k => by rw [P.core i.1]; rcases co with _ | _ | _ | co <;> rfl)
    (fun _ _ => norm_nonneg _) ⟨C, hC, fun i hi => ?_⟩ fun i hi => ?_
  · have pos := hi.1.1.1
    refine bC _ (P.ok _ pos) _ (add_pos (bS0_pos pos) (bS3_pos pos))
      ((bS_le pos).trans (le_of_eq ?_))
    have hV := (bV_pos pos).ne'
    rw [P.core i.1]
    simp only [bPt]
    field_simp
  · have pos := hi.1.1.1
    have o := P.ok _ pos
    have := o.T; have := o.z₀; have := bS0_pos pos; have := bS3_pos pos
    unfold ovGain; positivity

/-- **The subtraction term of the smaller pair.** -/
private theorem cPhKindC (H : CNumFacts N) :
    CDom cSecQ (cDens bPt₀ nG fun i => (bPt₀ i.1).z) := by
  refine cPhCharts (fun i hi => bPt₀_ok hi.1.1) fun co hco yl zl => ?_
  obtain ⟨TS, hTS⟩ := tablesC hco yl zl
  refine cPhShift_dom bPt₀_point (fun i hi => hi.1.1) (fun i hi => hi.2) hTS (cLead_nn hco)
    (fun i hi g hg => ?_)
    (cG_le H hco (fun i hi => hi.1.1.1) (fun i hi => hi.1.1.2) (fun i hi => bPt₀_ok hi.1.1.1)
      fun i hi k => by rcases co with _ | _ | _ | co <;> rfl)
    (fun _ _ => norm_nonneg _) ⟨1, zero_le_one, fun i hi => ?_⟩
    fun i hi => (bPt₀_ok hi.1.1.1).z₀.le
  · have pos := hi.1.1.1
    rw [List.mem_singleton.1 hg]
    refine ovGateWT_ge (bPt₀_ok pos) ?_
    change i.1 0 + i.1 3 ≤ bW i.1
    refine hi.1.2.trans ?_
    have := bV_pos pos; have := pos 1; have := pos 4; have := pos 5; have := pos 6
    have a : 0 < i.1 4 * (i.1 5 + i.1 6) / bV i.1 := by positivity
    have b : 0 < i.1 1 * (i.1 5 + i.1 6) / bV i.1 := by positivity
    unfold bW bC2 bC7; linarith
  · have o := bPt₀_ok hi.1.1.1
    have e : ovMon ovZ (bPt₀ i.1).log = (bPt₀ i.1).z := by
      have : ovDot ovZ (bPt₀ i.1).log = Real.log (bPt₀ i.1).z := by
        simp only [ovZ, ovDot, OvPt.log]; push_cast; ring
      rw [ovMon, this, Real.exp_log o.z₀]
    simp only [ovSum_cons, ovSum_nil, add_zero, one_mul, e, le_refl]

/-- The first sector. -/
private theorem cPhSecP_dom (H : CNumFacts N) :
    CDom cSecP fun i => ‖cBareN N i.2 i.1 - cTermP i.2 i.1‖ :=
  ((cPhKindA H).add (((cPhKindE H bPt_point).add (cPhKindE H bPt₀_point)).const_mul
    (by norm_num : (0 : ℝ) ≤ 100000 * 30000))).mono fun _ hi => bareN_sub_le hi.1.1 N hi.1.2

/-- The subtraction term in the sector where its pair is smaller. -/
private theorem cPhSecQ_dom (H : CNumFacts N) : CDom cSecQ fun i => ‖cTermP i.2 i.1‖ :=
  ((cPhKindC H).const_mul (by norm_num : (0 : ℝ) ≤ 100000 * 5)).mono
    fun _ hi => termP_le hi.1.1 hi.1.2

/-- Domination is invariant under the reflection. -/
theorem CDom.swap {S : Set ((Fin 8 → ℝ) × ℂ)} {F : (Fin 8 → ℝ) × ℂ → ℝ} (h : CDom S F) :
    CDom {i | (cSwap i.1, i.2) ∈ S} fun i => F (cSwap i.1, i.2) := by
  obtain ⟨g, hg, b⟩ := h
  refine ⟨fun α => g (cSwap α), ?_, fun i hi => (le_of_eq ?_).trans (b _ hi)⟩
  swap
  · simp only; rw [cPh_swap]
  have e : cSwap ⁻¹' ovOrth = ovOrth := by
    ext α
    refine ⟨fun h' => ?_, fun h' => cSwap_pos h'⟩
    have := cSwap_pos h'
    rwa [cSwap_cSwap] at this
  have hm := swap_preserving.restrict_preimage measurableSet_ovOrth
  rw [e] at hm
  exact hm.integrable_comp_of_integrable hg

/-- **An integrable majorant of the subtracted density of f3c**, uniform for `‖d - 4‖ ≤ 1 / 48`,
under the facts about the numerator and its mirror image. -/
theorem cPhSub_dominated_of_facts (H : CNumFacts cNum) (H' : CNumFacts (cNumSwap cNum)) :
    SepDom volume ovOrth (Metric.closedBall 4 (1 / 48)) fun d α => (cPh α : ℂ) * cSub d α := by
  have swP : ∀ i ∈ cSecQ, (cSwap i.1, i.2) ∈ cSecP := fun i hi =>
    ⟨⟨cSwap_pos hi.1.1, hi.1.2⟩, hi.2⟩
  have swQ : ∀ i ∈ cSecP, (cSwap i.1, i.2) ∈ cSecQ := fun i hi =>
    ⟨⟨cSwap_pos hi.1.1, hi.1.2⟩, hi.2⟩
  have d1 : CDom cSecP fun i => ‖cSub i.2 i.1‖ :=
    ((cPhSecP_dom H).add ((CDom.swap (cPhSecQ_dom H)).subset swQ)).mono fun i _ => norm_sub_le _ _
  have d2 : CDom cSecQ fun i => ‖cSub i.2 i.1‖ :=
    (((CDom.swap (cPhSecP_dom H')).subset swP).add (cPhSecQ_dom H)).mono fun i _ => by
      have e : cSub i.2 i.1 = (cBareN (cNumSwap cNum) i.2 (cSwap i.1) -
          cTermP i.2 (cSwap i.1)) - cTermP i.2 i.1 := by
        rw [cBareN_cSwap]
        change cBareN cNum i.2 i.1 - cTermP i.2 i.1 - cTermP i.2 (cSwap i.1) = _
        ring
      rw [e]; exact norm_sub_le _ _
  obtain ⟨g, hg, b⟩ := d1.union d2
  refine ⟨g, hg, fun d hd α hα => (le_of_eq ?_).trans (b (α, d) ?_)⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cPh_nonneg α)]
  have hb : (α, d) ∈ cBase := ⟨hα, by simpa [dist_eq_norm] using hd⟩
  exact (le_total (α 2 + α 7) (α 0 + α 3)).imp (fun h => ⟨hb, h⟩) fun h => ⟨hb, h⟩

/-- **The subtracted density of f3c is dominated with the weight of the photon parameters.** -/
theorem cPhSub_dominated : SepDom volume ovOrth (Metric.closedBall 4 (1 / 48))
    fun d α => (cPh α : ℂ) * cSub d α :=
  cPhSub_dominated_of_facts cNum_facts cNumSwap_facts

/-! ### The change to the sharp damping -/

/-- The small powers of one parameter against the two-sided decay. -/
theorem cLam_mul_shpPhi_le {c t : ℝ} (ht : 0 < t) :
    cLam t * shpPhi c t ≤ 2 * shpPhi (c - 1 / 1000) t := by
  have m0 : 0 < min t t⁻¹ := shp_min_pos ht
  have k : ∀ s : ℝ, |s| ≤ 1 / 1000 → t ^ s ≤ (min t t⁻¹) ^ (-(1 / 1000) : ℝ) := by
    intro s hs
    have hs := abs_le.1 hs
    rcases le_total t 1 with h | h
    · rw [min_eq_left (h.trans ((one_le_inv₀ ht).2 h))]
      exact Real.rpow_le_rpow_of_exponent_ge ht h hs.1
    · rw [min_eq_right ((inv_le_one_of_one_le₀ h).trans h), Real.inv_rpow ht.le,
        Real.rpow_neg ht.le, inv_inv]
      exact Real.rpow_le_rpow_of_exponent_le h hs.2
  have h1 := k (1 / 1000) (by rw [abs_of_pos (by norm_num)])
  have h2 := k (-(1 / 1000)) (by rw [abs_neg, abs_of_pos (by norm_num)])
  have p := Real.rpow_nonneg m0.le c
  have q := inv_pos.2 ht
  have hl : cLam t ≤ 2 * (min t t⁻¹) ^ (-(1 / 1000) : ℝ) := by unfold cLam; linarith
  simp only [shpPhi]
  rw [sub_eq_neg_add, Real.rpow_add m0]
  calc _ ≤ 2 * (min t t⁻¹) ^ (-(1 / 1000) : ℝ) * (t⁻¹ * (min t t⁻¹) ^ c) := by gcongr
    _ = _ := by ring

theorem shpPhi_mono {c c' t : ℝ} (ht : 0 < t) (h : c' ≤ c) : shpPhi c t ≤ shpPhi c' t :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (shp_min_pos ht)
    (shp_min_le_one t) h) (inv_pos.2 ht).le

theorem shpPhi_nonneg {c t : ℝ} (ht : 0 < t) : 0 ≤ shpPhi c t :=
  mul_nonneg (inv_pos.2 ht).le (Real.rpow_nonneg (shp_min_pos ht).le _)

theorem cPh_mul_shpPhi_le {α : Fin 8 → ℝ} (h : ∀ i, 0 < α i) :
    cPh α * ∏ i, shpPhi (1 / 288) (α i) ≤ 8 * ∏ i, shpPhi (1 / 288 - 1 / 1000) (α i) := by
  have a (i : Fin 8) := cLam_mul_shpPhi_le (c := 1 / 288) (h i)
  have b (i : Fin 8) := shpPhi_mono (h i) (show (1 / 288 - 1 / 1000 : ℝ) ≤ 1 / 288 by norm_num)
  have n (i : Fin 8) := shpPhi_nonneg (c := 1 / 288) (h i)
  have n' (i : Fin 8) := shpPhi_nonneg (c := 1 / 288 - 1 / 1000) (h i)
  have l (i : Fin 8) := (cLam_pos (h i)).le
  simp only [Fin.prod_univ_eight, cPh]
  have m0 := n' 0; have m1 := n' 1; have m2 := n' 2; have m3 := n' 3
  have m4 := n' 4; have m5 := n' 5; have m6 := n' 6; have m7 := n' 7
  have n3 := n 3; have n4 := n 4; have n5 := n 5; have n6 := n 6; have n7 := n 7
  have l0 := l 0; have l1 := l 1; have l2 := l 2
  have n0 := n 0; have n1 := n 1; have n2 := n 2
  have q0 := mul_nonneg (l 0) (n 0); have q1 := mul_nonneg (l 1) (n 1)
  have q2 := mul_nonneg (l 2) (n 2)
  calc _ = (cLam (α 0) * shpPhi (1 / 288) (α 0)) * (cLam (α 1) * shpPhi (1 / 288) (α 1)) *
        (cLam (α 2) * shpPhi (1 / 288) (α 2)) * shpPhi (1 / 288) (α 3) * shpPhi (1 / 288) (α 4) *
        shpPhi (1 / 288) (α 5) * shpPhi (1 / 288) (α 6) * shpPhi (1 / 288) (α 7) := by ring
    _ ≤ (2 * shpPhi (1 / 288 - 1 / 1000) (α 0)) * (2 * shpPhi (1 / 288 - 1 / 1000) (α 1)) *
        (2 * shpPhi (1 / 288 - 1 / 1000) (α 2)) * shpPhi (1 / 288 - 1 / 1000) (α 3) *
        shpPhi (1 / 288 - 1 / 1000) (α 4) * shpPhi (1 / 288 - 1 / 1000) (α 5) *
        shpPhi (1 / 288 - 1 / 1000) (α 6) * shpPhi (1 / 288 - 1 / 1000) (α 7) := by
        gcongr ?_ * ?_ * ?_ * ?_ * ?_ * ?_ * ?_ * ?_ <;> first | exact a _ | exact b _
    _ = _ := by ring

/-- **The density of f3c with sharp damping is dominated with the weight.** -/
theorem cPhSharp_dominated : SepDom volume ovOrth (Metric.closedBall 4 (1 / 48))
    fun d α => (cPh α : ℂ) * cSharp d α := by
  obtain ⟨C, hC, b⟩ := cShp_change_le
  have change : SepDom volume ovOrth (Metric.closedBall 4 (1 / 48))
      fun d α => (cPh α : ℂ) * (cSharp d α - cSub d α) := by
    refine ⟨fun α => 16 * C * ∏ i, shpPhi (1 / 288 - 1 / 1000) (α i),
      (integrableOn_shpPhi_prod (by norm_num)).const_mul _, fun d hd α h => ?_⟩
    have hd' : ‖d - 4‖ ≤ 1 / 48 := by simpa [dist_eq_norm] using hd
    have b1 := b d hd' α h
    have b2 := b d hd' (cSwap α) (cSwap_pos h)
    rw [prod_cSwap] at b2
    beta_reduce
    rw [cSharp_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (cPh_nonneg α)]
    have b3 := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add b1 b2))
      (cPh_nonneg α)
    refine b3.trans ?_
    have b4 := mul_le_mul_of_nonneg_left (cPh_mul_shpPhi_le h) (mul_nonneg two_pos.le hC)
    calc _ = 2 * C * (cPh α * ∏ i, shpPhi (1 / 288) (α i)) := by ring
      _ ≤ _ := b4
      _ = _ := by ring
  exact (cPhSub_dominated.add change).mono fun d _ α _ => by rw [← mul_add, add_sub_cancel]

/-! ### The logarithms -/

/-- The logarithm of one parameter against its small powers. -/
theorem one_add_log_le_cLam {t : ℝ} (ht : 0 < t) : 1 + |Real.log t| ≤ 1000 * cLam t := by
  have h : Real.exp (|Real.log t| / 1000) ≤ cLam t := by
    have p1 := Real.rpow_nonneg ht.le (1 / 1000)
    have p2 := Real.rpow_nonneg ht.le (-(1 / 1000))
    rw [cLam, Real.rpow_def_of_pos ht, Real.rpow_def_of_pos ht] at *
    rcases abs_cases (Real.log t) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right p2)
      congr 1; ring
    · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left p1)
      congr 1; ring
  have := Real.add_one_le_exp (|Real.log t| / 1000)
  linarith

theorem photonLog_le_cPh {α : Fin (3 + 5) → ℝ} (h : ∀ i, 0 < α i) :
    photonLog (α ∘ Fin.castAdd 5) ≤ 1000000000 * cPh α := by
  have p (i : Fin 8) := (cLam_pos (h i)).le
  have l (i : Fin 8) := one_add_log_le_cLam (h i)
  have n (i : Fin 8) : 0 ≤ 1 + |Real.log (α i)| := by positivity
  rw [photonLog, Fin.prod_univ_three]
  change (1 + |Real.log (α 0)|) * (1 + |Real.log (α 1)|) * (1 + |Real.log (α 2)|) ≤ _
  calc _ ≤ 1000 * cLam (α 0) * (1000 * cLam (α 1)) * (1000 * cLam (α 2)) :=
        mul_le_mul (mul_le_mul (l 0) (l 1) (n 1) (by have := p 0; positivity)) (l 2) (n 2)
          (by have := p 0; have := p 1; positivity)
    _ = _ := by unfold cPh; ring

/-- **The density of f3c with sharp damping is dominated with the logarithms of the photon
parameters.** -/
theorem cSharp_logW_dom {c : ℂ → ℂ} (hc : ContinuousAt c 4) :
    (logW (⟨5, c, cSharp⟩ : SetECrossMaj.ETerm 3)).Dom := by
  obtain ⟨g, hg, b⟩ := cPhSharp_dominated
  refine SetECrossMaj.ETerm.dom_of_pos hc
    (Metric.closedBall_mem_nhds _ (show (0 : ℝ) < 1 / 48 by norm_num))
    ⟨fun α => 1000000000 * g α, hg.const_mul _, fun d hd α hα => ?_⟩
  refine (norm_logF cSharp d α).trans_le ?_
  have b1 := b d hd α hα
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cPh_nonneg α)] at b1
  calc _ ≤ 1000000000 * cPh α * ‖cSharp d α‖ :=
        mul_le_mul_of_nonneg_right (photonLog_le_cPh hα) (norm_nonneg _)
    _ = 1000000000 * (cPh α * ‖cSharp d α‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left b1 (by norm_num)

end QED.FourLoop.SetThree
