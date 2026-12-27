/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.MajorantJ
public import QED.ThreeLoopE.SetEF3jSharpDom
import all QED.ThreeLoopE.SetEF3jDom
import all QED.ThreeLoopE.SetEF3jSharpDom
import QED.ThreeLoopE.SetEF3jDomCheckY1
import QED.ThreeLoopE.SetEF3jDomCheckY2
import QED.ThreeLoopE.SetEF3jDomCheckY3
import QED.ThreeLoopE.SetEF3jDomCheckY4
import QED.ThreeLoopE.SetEF3jSharpPoint
import QED.ThreeLoopE.SetEF3jSharpChkA
import QED.ThreeLoopE.SetEF3jSharpChkB
import QED.ThreeLoopE.SetEF3jSharpChkQ
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The density of f3j with logarithms of the photon parameters

The decomposition of the density of f3j into finite differences and products of blocks is that of
`QED.ThreeLoopE.SetEF3jDom` and `QED.ThreeLoopE.SetEF3jSharpDom`; the pointwise bounds are taken
from there. Here the integrals are taken with the measure `phMeas`, which contains small powers of
the three photon parameters.

* `phSub_dominated`: the forest sum of f3j has one integrable majorant for `phMeas`.
* `phSharp_dominated`: the same for the density with sharp damping.
* `jSharp_logW_dom`: the density with sharp damping, multiplied by the product of the
  `1 + |log αᵢ|` over the photon parameters, has one integrable majorant.
-/

public section

open MeasureTheory Set Metric
open QED.Algebra.IBPCert QED.DimReg QED.ChainProof

namespace QED.FourLoop.SetThree

open QED.ThreeLoopE.SetESep QED.ThreeLoopE.SetEF3j

variable {α : Fin 6 → ℝ} {d : ℂ}

/-! ### The forest sum -/

/-- Domination of a nonnegative family by one integrable function near dimension four. -/
private def PhD (J : ℂ → (Fin 6 → ℝ) → ℝ) : Prop :=
  ∃ g : (Fin 6 → ℝ) → ℝ, IntegrableOn g jdOrth phMeas ∧
    ∀ d : ℂ, ‖d - 4‖ ≤ 1 / 50 → ∀ α ∈ jdOrth, J d α ≤ g α

private theorem PhD.mono {J J' : ℂ → (Fin 6 → ℝ) → ℝ} (h : PhD J)
    (e : ∀ d : ℂ, ∀ α ∈ jdOrth, J' d α ≤ J d α) : PhD J' := by
  obtain ⟨g, hg, b⟩ := h
  exact ⟨g, hg, fun d hd α hα => (e d α hα).trans (b d hd α hα)⟩

private theorem PhD.list {ι : Type*} (L : List ι) (f : ι → ℂ → (Fin 6 → ℝ) → ℝ)
    (h : ∀ i ∈ L, PhD (f i)) : PhD fun d α => (L.map fun i => f i d α).sum := by
  induction L with
  | nil => exact ⟨fun _ => 0, integrableOn_zero, fun _ _ _ _ => by simp⟩
  | cons i L ih =>
    obtain ⟨g, hg, b⟩ := h i List.mem_cons_self
    obtain ⟨g', hg', b'⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ⟨fun α => g α + g' α, hg.add hg', fun d hd α hα => by
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (b d hd α hα) (b' d hd α hα)⟩

private theorem PhD.coeff {J : ℂ → (Fin 6 → ℝ) → ℝ} (h : PhD J)
    (h0 : ∀ d, ∀ α ∈ jdOrth, 0 ≤ J d α) {c : ℂ → ℂ} (hc : Continuous c) :
    PhD fun d α => ‖c d‖ * J d α := by
  obtain ⟨g, hg, b⟩ := h
  obtain ⟨C, hC⟩ := (isCompact_closedBall (4 : ℂ) (1 / 50)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨fun α => C * g α, hg.const_mul C, fun d hd α hα => ?_⟩
  have h1 := hC d (by rwa [Metric.mem_closedBall, dist_eq_norm])
  exact mul_le_mul h1 (b d hd α hα) (h0 d α hα) ((norm_nonneg _).trans h1)

/-- Domination of a weighted list, given domination on the monomials that occur. -/
private theorem PhD.terms {L : List ((ℂ → ℂ) × JMon)} {S : List JMon}
    {f : JMon → ℂ → (Fin 6 → ℝ) → ℝ} (h0 : ∀ m d, ∀ α ∈ jdOrth, 0 ≤ f m d α)
    (hL : ∀ q ∈ L, Continuous q.1 ∧ ((∀ d, q.1 d = 0) ∨ q.2 ∈ S)) (hS : ∀ m ∈ S, PhD (f m)) :
    PhD fun d α => (L.map fun q => ‖q.1 d‖ * f q.2 d α).sum := by
  refine PhD.list L (fun q d α => ‖q.1 d‖ * f q.2 d α) fun q hq => ?_
  obtain ⟨hc, hz | hm⟩ := hL q hq
  · exact ⟨fun _ => 0, integrableOn_zero, fun d _ α _ => by simp [hz d]⟩
  · exact (hS _ hm).coeff (h0 _) hc

private theorem ph_dom_Ds {m : JMon} {ti : Bool} (h : (jpDs m).all (jpOk true ti) = true) :
    PhD fun d α => jdQ d (jdDs d m) true ti α := by
  obtain ⟨L, e, hL⟩ := jdDs_fun m
  simp only [jdQ, e, List.map_map, Function.comp_def]
  exact PhD.terms (f := fun m d α => jdP d m true ti α)
    (fun m d α hα => jdP_nonneg d m _ _ (mem_jdOrth.1 hα)) hL
    fun m' hm' => phP_dom (jdOk_of_jpOk (List.all_eq_true.1 h m' hm'))

private theorem ph_dom_Dt {m : JMon} (h : (jpDt m).all (jpOk false true) = true) :
    PhD fun d α => jdQ d (jdDt d m) false true α := by
  obtain ⟨L, e, hL⟩ := jdDt_fun m
  simp only [jdQ, e, List.map_map, Function.comp_def]
  exact PhD.terms (f := fun m d α => jdP d m false true α)
    (fun m d α hα => jdP_nonneg d m _ _ (mem_jdOrth.1 hα)) hL
    fun m' hm' => phP_dom (jdOk_of_jpOk (List.all_eq_true.1 h m' hm'))

private theorem ph_dom_DsDt {m : JMon}
    (h : ((jpDt m).all fun m' => (jpDs m').all (jpOk true true)) = true) :
    PhD fun d α => ((jdDt d m).map fun q => ‖q.1‖ * jdQ d (jdDs d q.2) true true α).sum := by
  obtain ⟨L, e, hL⟩ := jdDt_fun m
  simp only [e, List.map_map, Function.comp_def]
  exact PhD.terms (f := fun m d α => jdQ d (jdDs d m) true true α)
    (fun m d α hα => jdQ_nonneg d _ _ _ (mem_jdOrth.1 hα)) hL
    fun m' hm' => ph_dom_Ds (List.all_eq_true.1 h m' hm')

/-- Domination of a linear operation on the kernel times a split numerator. -/
private theorem ph_dom_split {L : List (Poly × JMon)} (Δ : ℂ → JMon → (Fin 6 → ℝ) → ℂ)
    {B : JMon → ℂ → (Fin 6 → ℝ) → ℝ}
    (hB : ∀ p ∈ L, PhD (B p.2))
    (hb : ∀ p ∈ L, ∀ d, ∀ α ∈ jdOrth, jdPre α * ‖Δ d p.2 α‖ ≤ B p.2 d α) :
    PhD fun d α => jdPre α * ‖(L.map fun p => Poly.eval d p.1 * Δ d p.2 α).sum‖ := by
  have key : PhD fun d α => (L.map fun p => ‖Poly.eval d p.1‖ * (jdPre α * ‖Δ d p.2 α‖)).sum :=
    PhD.list L (fun p d α => ‖Poly.eval d p.1‖ * (jdPre α * ‖Δ d p.2 α‖)) fun p hp =>
      ((hB p hp).mono (hb p hp)).coeff (fun d α hα =>
        mul_nonneg (jdPre_pos (mem_jdOrth.1 hα)).le (norm_nonneg _)) (continuous_polyEval p.1)
  refine key.mono fun d α hα => ?_
  have pre := (jdPre_pos (mem_jdOrth.1 hα)).le
  clear hB hb key
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    calc _ ≤ jdPre α * (‖Poly.eval d p.1‖ * ‖Δ d p.2 α‖ +
          ‖(L.map fun p => Poly.eval d p.1 * Δ d p.2 α).sum‖) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
            (add_le_add (norm_mul _ _).le le_rfl)) pre
      _ ≤ _ := by rw [mul_add]; exact add_le_add (by ring_nf; exact le_rfl) ih

private theorem ph_dom_Y1 : PhD fun d α => jdPre α * ‖jpF d 1 1 α jpY1 - jpF d 0 1 α jpY1 -
    (jpF d 1 0 α jpY1 - jpF d 0 0 α jpY1)‖ := by
  have hm := (jpChk_sound (d := 4) (s := 1) (t := 1) jpChk_Y1 one_pos_orth zero_le_one).2
  refine (ph_dom_split (L := jpSplit jpY1) (fun d m α => jdK d m 1 1 α - jdK d m 0 1 α -
    (jdK d m 1 0 α - jdK d m 0 0 α))
    (B := fun m d α => ((jdDt d m).map fun q => ‖q.1‖ * jdQ d (jdDs d q.2) true true α).sum)
    (fun p hp => ph_dom_DsDt (hm p hp).2)
    fun p hp d α hα => jdK_diff_st d p.2 (hm p hp).1 (mem_jdOrth.1 hα)).mono fun d α hα => ?_
  have e (s t : ℝ) (hs : 0 ≤ s) :=
    (jpChk_sound (d := d) (s := s) (t := t) jpChk_Y1 (mem_jdOrth.1 hα) hs).1
  rw [e 1 1 zero_le_one, e 0 1 le_rfl, e 1 0 zero_le_one, e 0 0 le_rfl, jpG_sub₂]

private theorem ph_dom_Y2 : PhD fun d α => jdPre α * ‖jpF d 1 1 α jpY2 - jpF d 0 1 α jpY2‖ := by
  have hm := (jpChk_sound (d := 4) (s := 1) (t := 1) jpChk_Y2 one_pos_orth zero_le_one).2
  refine (ph_dom_split (L := jpSplit jpY2) (fun d m α => jdK d m 1 1 α - jdK d m 0 1 α)
    (B := fun m d α => jdQ d (jdDs d m) true false α) (fun p hp => ph_dom_Ds (hm p hp).2)
    fun p hp d α hα => jdK_diff_s d p.2 (mem_jdOrth.1 hα)).mono fun d α hα => ?_
  have e (s t : ℝ) (hs : 0 ≤ s) :=
    (jpChk_sound (d := d) (s := s) (t := t) jpChk_Y2 (mem_jdOrth.1 hα) hs).1
  rw [e 1 1 zero_le_one, e 0 1 le_rfl, jpG_sub]

private theorem ph_dom_Y3 : PhD fun d α => jdPre α * ‖jpF d 1 1 α jpY3 - jpF d 1 0 α jpY3‖ := by
  have hm := (jpChk_sound (d := 4) (s := 1) (t := 1) jpChk_Y3 one_pos_orth zero_le_one).2
  refine (ph_dom_split (L := jpSplit jpY3) (fun d m α => jdK d m 1 1 α - jdK d m 1 0 α)
    (B := fun m d α => jdQ d (jdDt d m) false true α) (fun p hp => ph_dom_Dt (hm p hp).2)
    fun p hp d α hα => jdK_diff_t d p.2 (hm p hp).1 (mem_jdOrth.1 hα)).mono fun d α hα => ?_
  have e (s t : ℝ) (hs : 0 ≤ s) :=
    (jpChk_sound (d := d) (s := s) (t := t) jpChk_Y3 (mem_jdOrth.1 hα) hs).1
  rw [e 1 1 zero_le_one, e 1 0 zero_le_one, jpG_sub]

private theorem ph_dom_Y4 : PhD fun d α => jdPre α * ‖jpF d 1 1 α jpY4‖ := by
  have hm := (jpChk_sound (d := 4) (s := 1) (t := 1) jpChk_Y4 one_pos_orth zero_le_one).2
  refine (ph_dom_split (L := jpSplit jpY4) (fun d m α => jdK d m 1 1 α)
    (B := fun m d α => jdP d m false false α) (fun p hp => phP_dom (jdOk_of_jpOk (hm p hp).2))
    fun p hp d α hα => (jdK_le d p.2).le).mono fun d α hα => ?_
  rw [(jpChk_sound (d := d) (s := 1) (t := 1) jpChk_Y4 (mem_jdOrth.1 hα) zero_le_one).1]
  exact le_rfl

/-- **The forest sum of f3j is dominated near dimension four**: one integrable function bounds
the signed sum of the twelve terms for every complex `d` close to `4`. -/
theorem phSub_dominated : ∃ δ > (0 : ℝ), ∃ g : (Fin 6 → ℝ) → ℝ,
    IntegrableOn g jdOrth phMeas ∧
      ∀ d : ℂ, ‖d - 4‖ < δ → ∀ α, (∀ i, 0 < α i) → ‖jSub d α‖ ≤ g α := by
  obtain ⟨g₁, i₁, b₁⟩ := ph_dom_Y1
  obtain ⟨g₂, i₂, b₂⟩ := ph_dom_Y2
  obtain ⟨g₃, i₃, b₃⟩ := ph_dom_Y3
  obtain ⟨g₄, i₄, b₄⟩ := ph_dom_Y4
  have hc : ContinuousOn (fun d : ℂ => -(d - 1) * (d - 2) / (8 * ((d + 2) * (d - 1))))
      (Metric.closedBall 4 (1 / 50)) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun d hd => ?_
    exact mul_ne_zero (by norm_num) (den_ne (by rwa [← dist_eq_norm]))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (4 : ℂ) (1 / 50)).exists_bound_of_continuousOn hc
  refine ⟨1 / 50, by norm_num, fun α => C * (g₁ α + g₂ α + g₃ α + g₄ α), ?_, ?_⟩
  · exact (((i₁.add i₂).add i₃).add i₄).const_mul C
  intro d hd α h
  have hα := mem_jdOrth.2 h
  have hd' := hd.le
  have h1 := hC d (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hd')
  rw [jSub_eq d (den_ne hd') h, norm_mul]
  refine mul_le_mul h1 ?_ (norm_nonneg _) ((norm_nonneg _).trans h1)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (jdPre_pos h).le]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) (jdPre_pos h).le).trans ?_
  rw [mul_add, mul_add, mul_add]
  exact add_le_add (add_le_add (add_le_add (b₁ d hd' α hα) (b₂ d hd' α hα)) (b₃ d hd' α hα))
    (b₄ d hd' α hα)

/-! ### The change to the sharp damping -/

/-- Domination over the orthant for `‖d - 4‖ ≤ 1 / 50`. -/
private abbrev PhDm (J : ℂ → (Fin 6 → ℝ) → ℂ) : Prop :=
  SepDom phMeas jdOrth (closedBall (4 : ℂ) (1 / 50)) J

private theorem PhDm.cont {J : ℂ → (Fin 6 → ℝ) → ℂ} (h : PhDm J) {c : ℂ → ℂ}
    (hc : ContinuousOn c (closedBall 4 (1 / 50))) : PhDm fun d α => c d * J d α := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (4 : ℂ) (1 / 50)).exists_bound_of_continuousOn hc
  exact h.coeff hC

private theorem PhDm.of_le {J : ℂ → (Fin 6 → ℝ) → ℂ} {g : (Fin 6 → ℝ) → ℝ}
    (hg : IntegrableOn g jdOrth phMeas) (C : ℝ) (h : ∀ d : ℂ, ‖d - 4‖ ≤ 1 / 50 → ∀ α : Fin 6 → ℝ,
      (∀ i, 0 < α i) → ‖J d α‖ ≤ C * g α) : PhDm J :=
  ⟨fun α => C * g α, hg.const_mul C, fun d hd α hα => h d (mem4 hd) α (mem_jdOrth.1 hα)⟩

/-- Domination of a numerator from that of its labels. -/
private theorem PhDm.eval {l : LinComb} {p : List ℤ × Poly → Bool} (hl : l.all p = true)
    (J : List ℤ → ℂ → (Fin 6 → ℝ) → ℂ) (h : ∀ x, p x = true → PhDm (J x.1)) :
    PhDm fun d α => LinComb.eval (fun ν => J ν d α) d l := by
  induction l with
  | nil => simpa only [LinComb.eval_nil] using SepDom.zero
  | cons x l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hl
    simp only [LinComb.eval_cons]
    exact ((h x hl.1).cont (continuous_polyEval x.2).continuousOn).add (ih hl.2)

private theorem ph_dom_prod (i : Bool) {l : LinComb}
    (hl : l.all (jsLab (i.toNat : ℤ) 2 (bif i then 0 else 1)) = true) : PhDm (jsProdT i l) := by
  refine (PhDm.eval hl (fun ν d α => jsKer d 0 0 (jsEA i α * (Real.exp (-α 1) - jsEW 0 α) *
    jsET 0 0 α * 1) α * jpJ 0 0 α ν - 0 * jpJ 0 0 α ν) fun x hx => ?_).mono fun d _ α _ => by
      rw [← eval_lin, jsProdT, jsKL, mul_one, zero_mul, sub_zero]; rfl
  obtain ⟨k, a, c, b, e, ha, hk⟩ := lab_nat (by cases i <;> simp) hx
  refine PhDm.of_le (phProd_integrable le_rfl) 1 fun d hd α h => ?_
  have v := jsV_blk h i (a := a) fun e => by subst e; simpa using ha
  have w := jsOne_w (h 1) (h 4)
  obtain ⟨y0, y1⟩ := yb h le_rfl b
  obtain ⟨eW, eE, -⟩ := low_s α
  have t2 := jdTwo_nonneg (jdW_pos h (le_refl (0 : ℝ))); have h4 := h 4
  rw [e, zero_mul, sub_zero, one_mul, jdB_zero]
  refine lab_le (i := i.toNat) (j := 2) h hd le_rfl hk ?_
  rw [← eE, ← eW] at w
  refine le_trans (le_of_eq ?_) (mul_le_mul v (le_trans (mul_le_of_le_one_right
    (by have := jdW_pos h (le_refl (0 : ℝ)); positivity) y1) w)
    (by have := jdW_pos h (le_refl (0 : ℝ)); positivity) (jsB_nonneg (h 2) (h 5)))
  rw [mul_one, abs_mul]; ring

private theorem ph_dom_Pv : PhDm (jsPv jsQ0) := by
  have hl := jsLab_Q
  simp only [Bool.and_eq_true] at hl
  refine (PhDm.eval hl.1.2.1 (fun ν d α => jsKer d 1 0 ((Real.exp (-α 2) * Real.exp (-α 1) -
    jsEA false α * jsEW 1 α) * jsET 0 0 α * (α 2 / jV α) ^ 2) α * jpJ 1 0 α ν - 0 * jpJ 0 0 α ν)
    fun x hx => ?_).mono fun d _ α _ => by
      rw [← eval_lin, jsPv, jsKL, (low_s α).2.2.1, zero_mul, sub_zero]; rfl
  obtain ⟨k, a, c, b, e, -, hk⟩ := lab_nat le_rfl hx
  refine PhDm.of_le (phProd_integrable zero_le_one) 2 fun d hd α h => ?_
  have v := jsTwo_v (h 2) (h 5) (h 1) (h 4)
  obtain ⟨-, -, -, eB, eW⟩ := low_s α
  have hV := jdV_pos h; have hW := jdW_pos h zero_le_one
  have t1 := jdTwo_nonneg hV; have t2 := jdTwo_nonneg hW
  have h4 := h 4; have h5 := h 5
  rw [e, zero_mul, sub_zero]
  refine (lab_le (i := 0) (j := 3) h hd zero_le_one hk (B := 2 * (jsB (α 2) (α 5) *
    jsB (α 1) (jdB 1 α))) ?_).trans_eq (by ring)
  rw [← eB] at v
  refine le_trans ?_ v
  change _ ≤ α 5 * ((jV α)⁻¹ ^ 2 * jdTwo (jV α)) * (α 2 / jV α) ^ 2 * (α 4 ^ 2 *
    ((jdW 1 α)⁻¹ ^ 5 * jdTwo (jdW 1 α) *
      |Real.exp (-α 2) * Real.exp (-α 1) - jsEA false α * jsEW 1 α|))
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (α 2 / jV α) ^ 2)]
  have G0 := abs_nonneg (Real.exp (-α 2) * Real.exp (-α 1) - jsEA false α * jsEW 1 α)
  generalize |Real.exp (-α 2) * Real.exp (-α 1) - jsEA false α * jsEW 1 α| = G at G0 ⊢
  exact (drop (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (xa h a) (yb h zero_le_one b)).trans_eq (by ring)

private theorem ph_dom_Pu : PhDm (jsPu jsQ1) := by
  have hl := jsLab_Q
  simp only [Bool.and_eq_true] at hl
  refine (PhDm.eval hl.1.1 (fun ν d α => jsKer d 1 0
    (jsEA true α * Real.exp (-α 1) * jsET 0 0 α * 1) α *
    jpJ 1 0 α ν + (jsKer d 1 0 (jsEA false α * (Real.exp (-α 1) - jsEW 1 α) * jsET 0 0 α * 1)
      α * jpJ 1 0 α ν - jsKer d 0 0 (jsEA false α * (Real.exp (-α 1) - jsEW 0 α) * jsET 0 0 α * 1)
      α * jpJ 0 0 α ν)) fun x hx => ?_).mono fun d _ α _ => le_of_eq ?_
  swap
  · have := eval_lin (jpJ 1 0 α) (jpJ 0 0 α) d (jsKer d 1 0 ((Real.exp (-α 2) * Real.exp (-α 1) -
      jsEA false α * jsEW 1 α) * jsET 1 0 α) α) (jsKer d 0 0 (jsEA false α * (Real.exp (-α 1) -
        jsEW 0 α) * jsET 0 0 α) α) jsQ1
    rw [jsPu, jsProdT, jsKL, jsKL, jpEv, jpEv, this]
    congr 2
    funext ν
    rw [(low_s α).2.2.1]
    simp only [jsKer, jsEA, Bool.cond_true, Bool.cond_false]
    push_cast; ring
  obtain ⟨k, a, c, b, e, -, hk⟩ := lab_nat le_rfl hx
  rw [e]
  refine SepDom.add (PhDm.of_le (phProd_integrable zero_le_one) 1 fun d hd α h => ?_)
    (PhDm.of_le (phProd_integrable le_rfl) (2 * (5 + b)) fun d hd α h => ?_)
  · have v := jsTwo_u (h 2) (h 5) (h 1) (h 4)
    obtain ⟨-, -, -, eB, eW⟩ := low_s α
    have hV := jdV_pos h; have hW := jdW_pos h zero_le_one
    have t1 := jdTwo_nonneg hV; have t2 := jdTwo_nonneg hW
    have h4 := h 4; have h5 := h 5
    rw [one_mul]
    refine lab_le (i := 1) (j := 2) h hd zero_le_one hk ?_
    rw [← eB] at v
    refine le_trans ?_ v
    change _ ≤ α 5 * ((jV α)⁻¹ ^ 2 * jdTwo (jV α)) * (jV α)⁻¹ * |jsEA true α| * (α 4 ^ 2 *
      ((jdW 1 α)⁻¹ ^ 4 * jdTwo (jdW 1 α) * Real.exp (-α 1)))
    rw [mul_one, abs_mul, Real.abs_exp]
    exact (drop (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (xa h a) (yb h zero_le_one b)).trans_eq (by ring)
  · have v := jsTwo_d hd b (h 2) (h 5) (h 1) (h 4)
    obtain ⟨eW0, eE0, -, eB, eW⟩ := low_s α
    have hV := jdV_pos h; have h4 := h 4; have h5 := h 5; have h0 := h 0; have h3 := h 3
    have t1 := jdTwo_nonneg hV
    obtain ⟨x0, x1⟩ := xa h a
    have T0 : 0 < jsET 0 0 α := Real.exp_pos _
    have A0 : 0 < jsEA false α := Real.exp_pos _
    have k1 := ker_lab (d := d) h zero_le_one (jsEA false α * (Real.exp (-α 1) - jsEW 1 α)) 1
      1 2 k a c b
    have k0 := ker_lab (d := d) h le_rfl (jsEA false α * (Real.exp (-α 1) - jsEW 0 α)) 1 1 2 k a c b
    simp only [Nat.cast_one, Nat.cast_ofNat] at k1 k0
    rw [k1, k0]
    have m1 : jsMu d b (α 1) (jdB 1 α) = (jdW 1 α : ℂ) ^ (-d / 2) * (((jdW 1 α)⁻¹ ^ 2 *
      (jdB 1 α / jdW 1 α) ^ b * (Real.exp (-α 1) - jsEW 1 α) : ℝ) : ℂ) := rfl
    have m0 : jsMu d b (α 1) (jdB 0 α) = (jdW 0 α : ℂ) ^ (-d / 2) * (((jdW 0 α)⁻¹ ^ 2 *
      (jdB 0 α / jdW 0 α) ^ b * (Real.exp (-α 1) - jsEW 0 α) : ℝ) : ℂ) := rfl
    rw [← eB] at v
    have o := outer h hd hk
    have split : ∀ T V : ℂ, ∀ r₁ r₂ : ℝ, (r₁ : ℂ) * T * ((r₂ : ℂ) * V * (((α 4 ^ 2 *
        ((jdW 1 α)⁻¹ ^ 2 * (jdB 1 α / jdW 1 α) ^ b) * (jsEA false α * (Real.exp (-α 1) - jsEW 1 α) *
          1) : ℝ) : ℂ) * (jdW 1 α : ℂ) ^ (-d / 2))) - (r₁ : ℂ) * T * ((r₂ : ℂ) * V *
        (((α 4 ^ 2 * ((jdW 0 α)⁻¹ ^ 2 * (jdB 0 α / jdW 0 α) ^ b) * (jsEA false α *
          (Real.exp (-α 1) - jsEW 0 α) * 1) : ℝ) : ℂ) * (jdW 0 α : ℂ) ^ (-d / 2))) =
        (((r₂ * jsEA false α : ℝ) : ℂ) * V * ((α 4 ^ 2 : ℝ) : ℂ) *
          (jsMu d b (α 1) (jdB 1 α) - jsMu d b (α 1) (jdB 0 α))) * ((r₁ : ℂ) * T) := by
      intro T V r₁ r₂
      rw [m1, m0]; push_cast; ring
    rw [split]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← mul_assoc (2 * (5 + (b : ℝ)))]
    refine mul_le_mul ?_ (le_trans (le_of_eq ?_) o) (by positivity) (by
      have := jsB_nonneg (h 2) (h 5); have := jsB_nonneg (h 1) (jdB_pos h (le_refl (0 : ℝ)))
      positivity)
    · rw [jdB_zero]
      refine le_trans ?_ v
      change _ ≤ α 5 * ((jV α)⁻¹ ^ 2 * jdTwo (jV α)) * (jV α)⁻¹ * jsEA false α * _
      rw [abs_of_pos h5, abs_of_pos A0, abs_of_nonneg (by positivity : 0 ≤ (jV α)⁻¹ ^ 1),
        abs_of_nonneg x0, abs_of_nonneg (by positivity : 0 ≤ α 4 ^ 2)]
      refine (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul x1
        (jsPow_le hV hd) (norm_nonneg _) zero_le_one) (by positivity : 0 ≤ α 5 * (jV α)⁻¹ *
          jsEA false α * α 4 ^ 2 * ‖jsMu d b (α 1) (jdB 1 α) - jsMu d b (α 1) (α 4)‖)).trans
            (le_of_eq (by ring)))
    · rw [abs_of_pos T0, abs_of_nonneg (by positivity : 0 ≤ (α 0 + α 3)⁻¹ ^ k),
        abs_of_nonneg (by positivity : 0 ≤ (α 3 / (α 0 + α 3)) ^ c),
        abs_of_nonneg (by positivity : 0 ≤ α 3 ^ 2)]
      ring

/-- One monomial of the reduced graph at `t = 1`. -/
private theorem ph_dom_at {i : Bool} {m : JMon} (hm : jsV i m = true) (hj : jsOk false m = true) :
    PhDm fun d α => blk i m d α * ((jdPre (jsFr α) : ℂ) * jdK d m 0 1 (jsFr α)) := by
  obtain ⟨g, hg, b⟩ := phLow_dom measurable_jsB (fun _ _ => jsB_nonneg) phI_jsB hj
  refine PhDm.of_le hg (8 * (2 ^ m.i * 2 ^ m.a * Real.exp (1 / 2))) fun d hd α h => ?_
  have hf := jsFr_pos h
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (jdPre_pos hf).le, jdK_le_zero]
  refine (mul_le_mul_of_nonneg_right (blk_le h hd i hm) (jsLowP_nonneg d m false hf)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (b d hd α (mem_jdOrth.2 h)) (by positivity)

/-- One monomial of the difference between `t = 1` and `t = 0`. -/
private theorem ph_dom_dt {i : Bool} {m : JMon} (hn : m.n = 0) (hm : jsV i m = true)
    (hj : (jpDt m).all (jsOk true) = true) : PhDm fun d α => blk i m d α *
      ((jdPre (jsFr α) : ℂ) * (jdK d m 0 1 (jsFr α) - jdK d m 0 0 (jsFr α))) := by
  rw [List.all_eq_true] at hj
  have D (m' : JMon) (h : m' ∈ jpDt m) : PhDm fun d α =>
      ((jsB (α 2) (α 5) * jsLowP d m' true (jsFr α) : ℝ) : ℂ) := by
    obtain ⟨g, hg, b⟩ := phLow_dom measurable_jsB (fun _ _ => jsB_nonneg) phI_jsB (hj m' h)
    refine ⟨g, hg, fun d hd α hα => ?_⟩
    have h := mem_jdOrth.1 hα
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (jsB_nonneg (h 2) (h 5))
      (jsLowP_nonneg _ _ _ (jsFr_pos h)))]
    exact b d (mem4 hd) α hα
  have D4 : PhDm fun d α => ((‖(m.c : ℂ)‖ : ℝ) : ℂ) * ((jsB (α 2) (α 5) *
      jsLowP d (m.mul ⟨0, -1, 1, 0, 0, 1, 1, -1, 0⟩) true (jsFr α) : ℝ) : ℂ) := by
    cases hc : intIsZero m.c
    · exact (D _ (by simp [jpDt, hc])).cont continuousOn_const
    · simpa [eq_zero_of_intIsZero hc] using SepDom.zero
  have D1 := (D (m.mul ⟨0, -1, 1, 0, 0, 1, 1, 0, 0⟩) (by simp [jpDt])).cont
    (c := fun d => ((‖-(d / 2) - m.k - m.c‖ : ℝ) : ℂ)) (by fun_prop)
  have D2 := (D (m.mul ⟨0, -1, 0, 0, 0, 1, 1, 1, 0⟩) (by simp [jpDt])).cont (c := fun _ => 2)
    continuousOn_const
  have D3 := D (m.mul ⟨0, -1, 0, 0, 0, 1, 1, 2, 0⟩) (by simp [jpDt])
  refine (PhDm.cont (((D1.add D4).add D2).add D3) (c := fun _ =>
    ((8 * (2 ^ m.i * 2 ^ m.a * Real.exp (1 / 2)) : ℝ) : ℂ)) continuousOn_const).mono
      fun d hd α hα => ?_
  have h := mem_jdOrth.1 hα; have hf := jsFr_pos h
  have k := jdK_diff_t_zero d m hn hf
  simp only [jdDt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, norm_neg,
    Complex.norm_ofNat, norm_one, one_mul, add_zero] at k
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (jdPre_pos hf).le]
  refine (mul_le_mul (blk_le h (mem4 hd) i hm) k (by have := (jdPre_pos hf).le; positivity)
    (mul_nonneg (by positivity) (jsB_nonneg (h 2) (h 5)))).trans ?_
  refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
  simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  ring

private theorem ph_dom_lowDiff (i : Bool) {X : JForest → LinComb}
    (ha : jpChk (fun m => jsV i m && jsOk false m) (jsSd X) = true)
    (hb : jpChk (fun m => jsV i m && (jpDt m).all (jsOk true)) (jsSb X) = true) :
    PhDm (jsLowDiff i X) := by
  have o : ∀ j : Fin 6, 0 < (fun _ : Fin 6 => (1 : ℝ)) j := fun _ => one_pos
  have pa := (jpChk_sound (d := 4) (s := 1) (t := 1) ha o zero_le_one).2
  have pb := (jpChk_sound (d := 4) (s := 1) (t := 1) hb o zero_le_one).2
  simp only [Bool.and_eq_true] at pa pb
  refine ((SepDom.list (jpSplit (jsSd X)) _ fun p hp => (ph_dom_at (pa p hp).2.1 (pa p hp).2.2).cont
    (continuous_polyEval p.1).continuousOn).add (SepDom.list (jpSplit (jsSb X)) _ fun p hp =>
      (ph_dom_dt (pb p hp).1 (pb p hp).2.1 (pb p hp).2.2).cont
        (continuous_polyEval p.1).continuousOn)).mono fun d _ α hα => le_of_eq (congrArg _ ?_)
  have h := mem_jdOrth.1 hα
  have k1 := kl_split ha (d := d) zero_le_one h i fun m hm => (Bool.and_eq_true _ _ ▸ hm).1
  have k2 := kl_split hb (d := d) zero_le_one h i fun m hm => (Bool.and_eq_true _ _ ▸ hm).1
  have k3 := kl_split hb (d := d) le_rfl h i fun m hm => (Bool.and_eq_true _ _ ▸ hm).1
  have S (L : List (Poly × JMon)) (f g : Poly × JMon → ℂ) :
      (L.map fun p => f p - g p).sum = (L.map f).sum - (L.map g).sum := by
    induction L with
    | nil => simp
    | cons p L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  simp only [mul_sub, S]
  rw [← k1, ← k2, ← k3, jsLowDiff, jsKL, jsKL, jsKL, jsKL, jsSd, jsEv_sum]
  simp
  ring

/-- **The change from the pilot damping to the sharp damping is dominated**, for all complex `d`
with `‖d - 4‖ ≤ 1 / 50`. -/
theorem phSharp_sub_dominated : SepDom phMeas jdOrth (closedBall (4 : ℂ) (1 / 50))
    fun d α => jSharp d α - jSub d α := by
  have hl := jsLab_Q
  simp only [Bool.and_eq_true] at hl
  have den : ∀ d ∈ closedBall (4 : ℂ) (1 / 50), (d + 2) * (d - 1) ≠ 0 := by
    intro d hd h0
    have h1 := (Complex.abs_re_le_norm (d - 4)).trans (mem4 hd)
    rw [Complex.sub_re, Complex.re_ofNat] at h1
    have := (abs_le.1 h1).1
    rcases mul_eq_zero.1 h0 with h | h <;> · have := congrArg Complex.re h; simp at this; linarith
  have c1 : ContinuousOn (fun d : ℂ => -(d - 1) * (d - 2) / (8 * ((d + 2) * (d - 1))))
      (closedBall 4 (1 / 50)) := ContinuousOn.div (by fun_prop) (by fun_prop) fun d hd =>
    mul_ne_zero (by norm_num) (den d hd)
  have c2 : ContinuousOn (fun d : ℂ => -(d - 1) * (d - 2) / 8) (closedBall 4 (1 / 50)) := by
    fun_prop
  have c3 : ContinuousOn (fun d : ℂ => -(-(d - 1) * (d - 2) / 4)) (closedBall 4 (1 / 50)) := by
    fun_prop
  have m1 : ContinuousOn (fun _ : ℂ => (-1 : ℂ)) (closedBall 4 (1 / 50)) := continuousOn_const
  have t1 := ((ph_dom_prod false hl.2.1).add (ph_dom_prod false hl.1.2.2)).add
    ((ph_dom_lowDiff false jsChk_a1 jsChk_b1).cont m1)
  have t2 := (ph_dom_prod true hl.2.2).add ((ph_dom_lowDiff true jsChk_a2 jsChk_b2).cont m1)
  refine (((PhDm.cont t1 c1).add (PhDm.cont t2 c2)).add
    (PhDm.cont (ph_dom_Pv.add ph_dom_Pu) c3)).mono fun d hd α hα =>
    le_of_eq ?_
  rw [jSharp_sub_eq (den d hd) (mem_jdOrth.1 hα)]
  congr 1; ring

/-- **The density of f3j with sharp damping is dominated near dimension four.** -/
theorem phSharp_dominated : ∃ δ > (0 : ℝ), ∃ g : (Fin 6 → ℝ) → ℝ,
    IntegrableOn g jdOrth phMeas ∧
      ∀ d : ℂ, ‖d - 4‖ < δ → ∀ α, (∀ i, 0 < α i) → ‖jSharp d α‖ ≤ g α := by
  obtain ⟨δ, hδ, g, hg, b⟩ := phSub_dominated
  obtain ⟨g', hg', b'⟩ := phSharp_sub_dominated
  have eO : jdOrth = {α : Fin 6 → ℝ | ∀ i, 0 < α i} := by ext; exact mem_jdOrth
  refine ⟨min δ (1 / 50), by positivity, fun α => g α + g' α, hg.add (eO ▸ hg'),
    fun d hd α h => ?_⟩
  rw [← add_sub_cancel (jSub d α) (jSharp d α)]
  refine (norm_add_le _ _).trans (add_le_add (b d (hd.trans_le (min_le_left _ _)) α h) (b' d ?_ α
    (mem_jdOrth.2 h)))
  rw [mem_closedBall, dist_eq_norm]
  exact hd.le.trans (min_le_right _ _)

/-! ### The logarithms -/

/-- The logarithm of one parameter against its small powers. -/
theorem one_add_log_le_jdTwo {t : ℝ} (ht : 0 < t) : 1 + |Real.log t| ≤ 100 * jdTwo t := by
  have h : Real.exp (|Real.log t| / 100) ≤ jdTwo t := by
    have p1 := Real.rpow_nonneg ht.le (1 / 100)
    have p2 := Real.rpow_nonneg ht.le (-(1 / 100))
    rw [jdTwo, Real.rpow_def_of_pos ht, Real.rpow_def_of_pos ht] at *
    rcases abs_cases (Real.log t) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right p2)
      congr 1; ring
    · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left p1)
      congr 1; ring
  have := Real.add_one_le_exp (|Real.log t| / 100)
  linarith

theorem phW_toReal (h : ∀ i, 0 < α i) :
    (phW α).toReal = jdTwo (α 2) * jdTwo (α 1) * jdTwo (α 0) := by
  have p (i : Fin 6) := jdTwo_nonneg (h i)
  rw [phW, ← ENNReal.ofReal_mul (p 2), ← ENNReal.ofReal_mul (mul_nonneg (p 2) (p 1)),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (p 2) (p 1)) (p 0))]

/-- The product of the logarithms of the photon parameters of f3j against the density of
`phMeas`. -/
theorem photonLog_le_phW {α : Fin (3 + 3) → ℝ} (h : ∀ i, 0 < α i) :
    photonLog (α ∘ Fin.castAdd 3) ≤ 1000000 * (phW α).toReal := by
  have p (i : Fin 6) := jdTwo_nonneg (h i)
  have l (i : Fin 6) := one_add_log_le_jdTwo (h i)
  have n (i : Fin 6) : 0 ≤ 1 + |Real.log (α i)| := by positivity
  rw [phW_toReal h, photonLog, Fin.prod_univ_three]
  change (1 + |Real.log (α 0)|) * (1 + |Real.log (α 1)|) * (1 + |Real.log (α 2)|) ≤ _
  calc _ ≤ 100 * jdTwo (α 0) * (100 * jdTwo (α 1)) * (100 * jdTwo (α 2)) :=
        mul_le_mul (mul_le_mul (l 0) (l 1) (n 1) (by have := p 0; positivity)) (l 2) (n 2)
          (by have := p 0; have := p 1; positivity)
    _ = _ := by ring

/-- **The density of f3j with sharp damping is dominated with the logarithms of the photon
parameters.** -/
theorem jSharp_logW_dom {c : ℂ → ℂ} (hc : ContinuousAt c 4) :
    (logW (⟨3, c, jSharp⟩ : SetECrossMaj.ETerm 3)).Dom := by
  obtain ⟨δ, hδ, g, hg, b⟩ := phSharp_dominated
  refine ⟨hc, ball 4 δ, ball_mem_nhds _ hδ, fun α => 1000000 * ((phW α).toReal * g α), ?_, ?_⟩
  · have e : DilVal.orth (Fin 6) = jdOrth := by ext; rw [DilVal.mem_orth, mem_jdOrth]
    change IntegrableOn _ (DilVal.orth (Fin 6)) volume
    rw [e]
    refine Integrable.const_mul ?_ _
    rw [IntegrableOn, phMeas, restrict_withDensity measurableSet_jdOrth] at hg
    exact (integrable_withDensity_iff_integrable_smul' measurable_phW
      (Filter.Eventually.of_forall fun α => ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        ENNReal.ofReal_lt_top)).1 hg
  · intro d hd α hα
    have h : ∀ i, 0 < α i := DilVal.mem_orth.1 hα
    refine (norm_logF jSharp d α).trans_le ?_
    refine (mul_le_mul (photonLog_le_phW h) (b d (mem_ball_iff_norm.1 hd) α h) (norm_nonneg _)
      (by positivity)).trans_eq (mul_assoc _ _ _)

end QED.FourLoop.SetThree
