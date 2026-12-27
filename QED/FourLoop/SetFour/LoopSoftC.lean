/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopFourC
public import QED.FourLoop.SetFour.LoopSums
public import QED.TotalProof.LblEuclidParts
import QED.FourLoop.SetFour.InnerTriangle
import QED.TotalProof.LblEuclidLoopSum
import QED.TotalProof.LblLoop
import Mathlib.Tactic.FinCases

/-!
# Group IV(c): the loop momentum integral of the derivative is `loopTensor`

The derivative of the loop in the momentum transfer doubles one of the lines which carry the
transfer. The tensor `loopTensor` of set (d) has the transfer on the other lines of the loop. The
sum of the terms of all four lines is a total derivative in the loop momentum. So the two sums have
opposite integrals.

* `val_raw`: the term of a line is a term `loopRaw` of set (d), up to a sign and up to a shift and a
  reflection of the loop momentum;
* `sum_lines_eq_zero`: the sum over all four lines has the integral zero;
* `integral_fourSoft`: for every mass `M > 0` the integral of the derivative is
  `π² M⁻¹ loopTensor (k₁ / M) (k₃ / M)`.
-/

public section

open Complex Matrix MeasureTheory
open QED.ThreeLoopD.SetDTrace
open QED.TotalProof.Lbl
open QED.ChainPilot.Mixed (realize basis)
open QED.FourLoop.InnerLight (turnSign turnSign_mul trace_turnSign turnSign_gammaE turnSign_num)

namespace QED.FourLoop.LoopC

open QED.FourLoop.Ring hiding loopWord
open QED.FourLoop.LoopB

/-! ### The terms of the four lines -/

/-- The three photons in the order `i` as a word. -/
def wordF (i : Fin 6) : List Letter := List.ofFn fun j => (source i j).castLE (by norm_num)

/-- The vertices of the loop. -/
noncomputable def vertF (a : Fin 3 → Fin 4) (ρ : Fin 4) : Letter → Mat :=
  ![gammaE (a 0), gammaE (a 1), gammaE (a 2), 1, 1, gammaE ρ, 1]

/-- The loop with the line `s` doubled. -/
noncomputable def lineTerm (i : Fin 6) (s : Fin 4) (k₁ k₃ L : E4) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) : ℂ :=
  val (gammaE u) (vertF a ρ) k₁ k₃ ((wordF i).insertIdx s 5) (L, 0)

/-- The orders of set (d). -/
def orderD : Fin 6 → Fin 6 := ![5, 3, 4, 2, 1, 0]

/-- The orientation of the loop momentum. -/
def turnD : Fin 6 → ℤ := ![1, -1, -1, 1, 1, -1]

private theorem trace_word (N : Fin 5 → Mat) (p : Fin 5 → E4) :
    trace (N 0 * (propE (p 0) * N 1 * (propE (p 1) * N 2 * (propE (p 2) * N 3 *
      (propE (p 3) * N 4 * propE (p 4)))))) =
      loopWord N (fun j => numE 1 (castE (p j))) * ((∏ j, (1 + sqE (p j)) : ℝ) : ℂ)⁻¹ := by
  simp only [propE, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, loopWord,
    Fin.prod_univ_five, Matrix.mul_assoc, ofReal_mul, mul_inv, add_comm (1 : ℝ)]
  ring

private theorem sqE_neg (p : E4) : sqE (-p) = sqE p := by simp [sqE]

private theorem word_neg (v : Fin 5 → Fin 4) (p : Fin 5 → E4) :
    loopWord (fun j => gammaE (v j)) (fun j => numE 1 (castE (-p j))) =
      -loopWord (fun j => gammaE (v j)) (fun j => numE 1 (castE (p j))) := by
  have h (j : Fin 5) : turnSign (numE 1 (castE (p j))) = numE 1 (castE (-p j)) := by
    rw [turnSign_num]
    have : castE (-p j) = -castE (p j) := by funext μ; simp [castE]
    simp only [numE, slashE, this, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    push_cast
    module
  conv_rhs => rw [loopWord, ← trace_turnSign]
  simp only [turnSign_mul, turnSign_gammaE, h, loopWord]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, trace_neg]

/-- The momenta of the five propagators. -/
private noncomputable def moms (i : Fin 6) (s : Fin 4) (k₁ k₃ L : E4) (j : Fin 5) : E4 :=
  L + turnD i • (loopBase k₁ k₃ (loopLine (orderD i) s j) -
    loopBase k₁ k₃ (sdTraceLoopOrder (orderD i) 0))

/-- The indices of the five vertices. -/
private def inds (i : Fin 6) (s : Fin 4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : Fin 5 → Fin 4 :=
  Fin.insertNth (α := fun _ => Fin 4) s.succ ρ ![u, a (sdTracePhotonOrder (orderD i) 0),
    a (sdTracePhotonOrder (orderD i) 1), a (sdTracePhotonOrder (orderD i) 2)]

private theorem word_table : ∀ (i : Fin 6) (s : Fin 4), (wordF i).insertIdx s 5 =
    List.ofFn fun j : Fin 4 => Fin.insertNth (α := fun _ => Letter) s 5
      (fun t : Fin 3 => (sdTracePhotonOrder (orderD i) t).castLE (by norm_num)) j := by decide

private theorem last_table : ∀ (i : Fin 6) (s : Fin 4),
    loopLine (orderD i) s 4 = sdTraceLoopOrder (orderD i) 0 := by decide

/-- The coefficients of `k₁`, `k₃` in the momenta of the lines and in those of the letters. -/
private def baseCo : Fin 3 → ℤ × ℤ := ![(0, 0), (1, 0), (0, 1)]

private def flowCo : Letter → ℤ × ℤ :=
  ![(-1, 0), (1, -1), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0)]

private theorem base_co (k₁ k₃ : E4) (q : Fin 3) :
    loopBase k₁ k₃ q = (baseCo q).1 • k₁ + (baseCo q).2 • k₃ := by
  fin_cases q <;> simp [loopBase, baseCo]

private theorem flow_co (k₁ k₃ : E4) (c : Letter) :
    flow k₁ k₃ 0 c = (flowCo c).1 • k₁ + (flowCo c).2 • k₃ := by
  fin_cases c <;> simp [flow, flowCo, sub_eq_add_neg]

private theorem flow_table : ∀ (i : Fin 6) (s j : Fin 4),
    flowCo (Fin.insertNth (α := fun _ => Letter) s 5
      (fun t : Fin 3 => (sdTracePhotonOrder (orderD i) t).castLE (by norm_num)) j) =
        (turnD i * ((baseCo (loopLine (orderD i) s j.castSucc)).1 -
          (baseCo (loopLine (orderD i) s j.succ)).1),
        turnD i * ((baseCo (loopLine (orderD i) s j.castSucc)).2 -
          (baseCo (loopLine (orderD i) s j.succ)).2)) := by decide

private theorem site_table (i : Fin 6) (s : Fin 4) (k₁ k₃ L : E4) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) (j : Fin 4) : site (vertF a ρ) k₁ k₃ 0 (Fin.insertNth (α := fun _ => Letter) s 5
      (fun t : Fin 3 => (sdTracePhotonOrder (orderD i) t).castLE (by norm_num)) j) =
        (gammaE (inds i s a u ρ j.succ), moms i s k₁ k₃ L j.castSucc - moms i s k₁ k₃ L j.succ) := by
  refine Prod.ext ?_ ?_
  · fin_cases i <;> fin_cases s <;> fin_cases j <;> rfl
  · simp only [moms, site]
    rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right, flow_co, flow_table,
      base_co, base_co]
    module

private theorem run_four (N : Fin 5 → Mat) (p : Fin 5 → E4) :
    N 0 * run (p 4) (List.ofFn fun j : Fin 4 => (N j.succ, p j.castSucc - p j.succ)) =
      N 0 * (propE (p 0) * N 1 * (propE (p 1) * N 2 * (propE (p 2) * N 3 *
        (propE (p 3) * N 4 * propE (p 4))))) := by
  have e1 : p 4 + (p 0 - p 1 + (p 1 - p 2 + (p 2 - p 3 + (p 3 - p 4)))) = p 0 := by abel
  have e2 : p 4 + (p 1 - p 2 + (p 2 - p 3 + (p 3 - p 4))) = p 1 := by abel
  have e3 : p 4 + (p 2 - p 3 + (p 3 - p 4)) = p 2 := by abel
  have e4 : p 4 + (p 3 - p 4) = p 3 := by abel
  have h : (List.ofFn fun j : Fin 4 => (N j.succ, p j.castSucc - p j.succ)) =
      [(N 1, p 0 - p 1), (N 2, p 1 - p 2), (N 3, p 2 - p 3), (N 4, p 3 - p 4)] := by
    simp [List.ofFn_succ]
  rw [h]
  simp only [run, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, e1,
    e2, e3, e4]

private theorem vertex_table (i : Fin 6) (s : Fin 4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    loopVertex (orderD i) s a u ρ = fun j => gammaE (inds i s a u ρ j) := by
  funext j
  unfold loopVertex inds
  refine Fin.succAboveCases s.succ ?_ (fun t => ?_) j
  · simp
  · simp only [Fin.insertNth_apply_succAbove]
    fin_cases t <;> rfl

private theorem turn_sq : ∀ i, turnD i * turnD i = 1 := by decide

private theorem turn_cases : ∀ i, turnD i = 1 ∨ turnD i = -1 := by decide

/-- **The term of a line is a term of set (d).** -/
theorem val_raw (i : Fin 6) (s : Fin 4) (k₁ k₃ L : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    lineTerm i s k₁ k₃ L a u ρ = (turnD i : ℂ) * loopRaw (orderD i) s k₁ k₃
      (turnD i • L - loopBase k₁ k₃ (sdTraceLoopOrder (orderD i) 0)) a u ρ := by
  have hl : L = moms i s k₁ k₃ L 4 := by simp [moms, last_table]
  have h1 : lineTerm i s k₁ k₃ L a u ρ = loopWord (fun j => gammaE (inds i s a u ρ j))
      (fun j => numE 1 (castE (moms i s k₁ k₃ L j))) *
        ((∏ j, (1 + sqE (moms i s k₁ k₃ L j)) : ℝ) : ℂ)⁻¹ := by
    have h := run_four (fun j => gammaE (inds i s a u ρ j)) (moms i s k₁ k₃ L)
    have h0 : inds i s a u ρ 0 = u := by fin_cases s <;> rfl
    rw [← trace_word, ← h, ← hl, h0, lineTerm, val, word_table, List.map_ofFn]
    refine congrArg (fun w => trace (gammaE u * run L (List.ofFn w))) (funext fun j => ?_)
    exact site_table i s k₁ k₃ L a u ρ j
  rw [h1, loopRaw, vertex_table]
  have hm (j : Fin 5) : turnD i • L - loopBase k₁ k₃ (sdTraceLoopOrder (orderD i) 0) +
      loopBase k₁ k₃ (loopLine (orderD i) s j) = turnD i • moms i s k₁ k₃ L j := by
    rw [moms, smul_add, smul_smul, turn_sq, one_smul]
    abel
  simp only [hm]
  rcases turn_cases i with ht | ht
  · simp [ht]
  · simp only [ht, neg_smul, one_smul, word_neg, sqE_neg]
    push_cast
    ring

/-- **The integral of the term of a line** converges absolutely and is that of set (d). -/
theorem integral_lineTerm (i : Fin 6) (s : Fin 4) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Integrable (fun L => lineTerm i s k₁ k₃ L a u ρ) ∧ ∫ L, lineTerm i s k₁ k₃ L a u ρ =
      (turnD i : ℂ) * ∫ L, loopRaw (orderD i) s k₁ k₃ L a u ρ := by
  have h := (partLoop (orderD i) s k₁ k₃ a u ρ).1
  set c := loopBase k₁ k₃ (sdTraceLoopOrder (orderD i) 0) with hc
  have h1 := h.comp_sub_right c
  have e1 := integral_sub_right_eq_self (μ := volume)
    (fun L => loopRaw (orderD i) s k₁ k₃ L a u ρ) c
  simp only [val_raw, ← hc]
  rcases turn_cases i with ht | ht
  · simp only [ht, one_smul]
    exact ⟨h1.const_mul _, by rw [integral_const_mul, e1]⟩
  · simp only [ht, neg_smul, one_smul]
    exact ⟨h1.comp_neg.const_mul _, by
      rw [integral_const_mul,
        integral_neg_eq_self (fun L => loopRaw (orderD i) s k₁ k₃ (L - c) a u ρ), e1]⟩

/-! ### The sum over all lines is a total derivative -/

private theorem sum_lines (i : Fin 6) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4)
    (x : E4 × E4) : trace (gammaE u * ((ins (gammaE ρ, (0 : E4))
      ((wordF i).map (site (vertF a ρ) k₁ k₃ x.2))).map (run x.1)).sum) =
        ∑ s : Fin 4, val (gammaE u) (vertF a ρ) k₁ k₃ ((wordF i).insertIdx s 5) x := by
  have h5 : (gammaE ρ, (0 : E4)) = site (vertF a ρ) k₁ k₃ x.2 5 := rfl
  rw [h5, map_ins]
  simp [wordF, List.ofFn_succ, ins, val, Fin.sum_univ_four, Matrix.mul_add, trace_add, add_assoc]

/-- **The sum over the four lines** has the integral zero. -/
theorem sum_lines_eq_zero (i : Fin 6) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ∑ s, ∫ L, lineTerm i s k₁ k₃ L a u ρ = 0 := by
  let F : E4 × E4 → ℂ := fun x =>
    ∑ s : Fin 4, val (gammaE u) (vertF a ρ) k₁ k₃ ((wordF i).insertIdx s 5) x
  have hF : Continuous F := continuous_finsetSum _ fun s _ =>
    continuous_val continuous_const continuous_const continuous_id _ _ _
  have hi : Integrable fun L : E4 => F (L, 0) :=
    integrable_finsetSum _ fun s _ => (integral_lineTerm i s k₁ k₃ a u ρ).1
  have hm : AEMeasurable (fun L : E4 => (L, (0 : E4))) volume := by fun_prop
  have hI : Integrable F ((volume : Measure E4).prod (Measure.dirac (0 : E4))) := by
    rw [mass_measure]
    exact (integrable_map_measure hF.aestronglyMeasurable hm).2 hi
  have h := integral_deriv_eq_zero (ν := Measure.dirac (0 : E4)) (ψ := fun _ => 1) (gammaE u)
    (vertF a ρ) k₁ k₃ ρ (wordF i) (by simpa only [sum_lines, one_mul] using hI)
  simp only [sum_lines, one_mul] at h
  change ∫ x, F x ∂_ = 0 at h
  rw [mass_measure, integral_map hm hF.aestronglyMeasurable] at h
  rw [← integral_finsetSum _ fun s _ => (integral_lineTerm i s k₁ k₃ a u ρ).1]
  exact h

/-! ### The derivative of the loop -/

private theorem trace_four (N : Fin 4 → Mat) (v : Fin 4 → E4) (q : E4) (G : Mat) (s : Fin 4) :
    (ringProd N fun j => if j = s then
      propE (q + ∑ t, if j < t then v t else 0) * G * propE (q + ∑ t, if j < t then v t else 0)
        else propE (q + ∑ t, if j < t then v t else 0)).trace =
      trace (N 0 * run q ((List.ofFn fun t : Fin 3 => (N t.succ, v t.succ)).insertIdx s
        (G, (0 : E4)))) := by
  congr 1
  fin_cases s <;>
    simp [ringProd, Fin.sum_univ_four, run, total, mul_assoc, add_assoc]

private theorem line_eq {n l w : ℕ} (loop : Fin (n + 1) → QED.ChainPilot.Marked.Rule (w + w))
    (k : Fin w → QED.ChainPilot.Mixed.Linear l) (q : Fin l) (ℓ : Fin l → E4) (j : Fin (n + 1)) :
    realize 0 0 ℓ (basis (.inl q) + ∑ s, if j < s then ruleFlow k (loop s) else 0) =
      ℓ q + ∑ s, if j < s then realize 0 0 ℓ (ruleFlow k (loop s)) else 0 := by
  rw [map_add, map_sum]
  congr 1
  · simp [realize, basis]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rfl
  · exact map_zero _

private theorem site_four (i : Fin 6) (k₁ k₃ L : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4)
    (t : Fin 3) : (siteE u (Fin.append a a) (loopFour id i t.succ), realize 0 0 ![k₁, k₃ - k₁, L]
      (ruleFlow threeMomenta (loopFour id i t.succ))) =
        site (vertF a ρ) k₁ k₃ 0 ((source i t).castLE (by norm_num)) := by
  have h : loopFour id i t.succ = .gauge (away (source i t)) := by fin_cases t <;> rfl
  rw [h]
  generalize source i t = x
  fin_cases x <;>
    simp [siteE, site, vertF, flow, ruleFlow, inflow, threeMomenta, map_neg, map_sub, realize,
      basis, Fin.addCases, Fin.castAdd, Fin.append]

private theorem coeff_four : ∀ (i : Fin 6) (s : Fin 4), -((currentC i 0).ring s (.inr true)) =
    if s ∈ sdTraceActiveSlots (orderD i) then 0 else 1 := by decide +kernel

/-- The derivative is the sum over the lines which carry the momentum transfer. -/
theorem softRing_currentC (i : Fin 6) (k₁ k₃ L : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    softRing (currentC i 0) ![k₁, k₃ - k₁, L] (Fin.append a a) u ρ =
      ∑ s, if s ∈ sdTraceActiveSlots (orderD i) then 0 else lineTerm i s k₁ k₃ L a u ρ := by
  refine Finset.sum_congr rfl fun s _ => ?_
  have hr := trace_four (fun j => siteE u (Fin.append a a) (loopFour id i j))
    (fun j => realize 0 0 ![k₁, k₃ - k₁, L] (ruleFlow threeMomenta (loopFour id i j))) L
      (gammaE ρ) s
  simp only [site_four i k₁ k₃ L a u ρ] at hr
  have hl (j : Fin 4) : lineE (currentC i 0) ![k₁, k₃ - k₁, L] j = _ :=
    line_eq (loopFour id i) threeMomenta 2 ![k₁, k₃ - k₁, L] j
  have hv : lineTerm i s k₁ k₃ L a u ρ = trace (gammaE u * run L ((List.ofFn fun t : Fin 3 =>
      site (vertF a ρ) k₁ k₃ 0 ((source i t).castLE (by norm_num))).insertIdx s
        (gammaE ρ, (0 : E4)))) := by
    rw [lineTerm, val, List.map_insertIdx, wordF, List.map_ofFn]
    rfl
  refine (congrArg₂ (fun (a : ℤ) (b : ℂ) => (a : ℂ) * b) (coeff_four i s) ?_).trans
    (b := ((if s ∈ sdTraceActiveSlots (orderD i) then 0 else 1 : ℤ) : ℂ) *
      lineTerm i s k₁ k₃ L a u ρ) ?_
  · rw [hv]
    refine Eq.trans ?_ hr
    simp only [hl]
    rfl
  · split_ifs <;> simp

/-! ### The loop momentum integral -/

private theorem sum_active : ∀ (σ : Fin 6) (J : Fin 4 → ℂ),
    ∑ s, (if s ∈ sdTraceActiveSlots σ then 0 else J s) =
      ∑ s, J s - ((sdTraceActiveSlots σ).map J).sum := by
  intro σ J
  fin_cases σ <;> simp [sdTraceActiveSlots, Fin.sum_univ_four] <;> ring

private theorem sign_table (i : Fin 6) : sdTraceRouteSign (orderD i) = -(turnD i : ℂ) := by
  fin_cases i <;> simp [sdTraceRouteSign, orderD, turnD]

private theorem orderD_bijective : Function.Bijective orderD := by decide

/-- The integral of the derivative for the loop of mass `1`. -/
theorem integral_softRing_currentC (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    (∀ i, Integrable fun L : E4 =>
        softRing (currentC i 0) ![k₁, k₃ - k₁, L] (Fin.append a a) u ρ) ∧
      ∫ L : E4, ∑ i, softRing (currentC i 0) ![k₁, k₃ - k₁, L] (Fin.append a a) u ρ =
        (Real.pi : ℂ) ^ 2 * loopTensor k₁ k₃ a u ρ := by
  have h1 (i : Fin 6) (s : Fin 4) : Integrable fun L : E4 =>
      if s ∈ sdTraceActiveSlots (orderD i) then 0 else lineTerm i s k₁ k₃ L a u ρ := by
    split_ifs
    · exact integrable_zero _ _ _
    · exact (integral_lineTerm i s k₁ k₃ a u ρ).1
  simp only [softRing_currentC]
  have h2 (i : Fin 6) := integrable_finsetSum Finset.univ fun s _ => h1 i s
  refine ⟨h2, ?_⟩
  rw [integral_finsetSum _ fun i _ => h2 i, lbl_loopTensor_eq,
    ← orderD_bijective.sum_comp (fun σ => sdTraceRouteSign σ *
      ((sdTraceActiveSlots σ).map fun j =>
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), loopTerm σ j k₁ k₃ x y a u ρ).sum),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 (s : Fin 4) : ∫ L : E4, (if s ∈ sdTraceActiveSlots (orderD i) then 0 else
      lineTerm i s k₁ k₃ L a u ρ) = if s ∈ sdTraceActiveSlots (orderD i) then 0 else
        ∫ L : E4, lineTerm i s k₁ k₃ L a u ρ := by
    split_ifs
    · exact integral_zero _ _
    · rfl
  rw [integral_finsetSum _ fun s _ => h1 i s]
  simp only [h3]
  rw [sum_active, sum_lines_eq_zero, zero_sub, sign_table]
  simp only [(integral_lineTerm i _ k₁ k₃ a u ρ).2, (partLoop (orderD i) _ k₁ k₃ a u ρ).2,
    List.sum_map_mul_left]
  ring

/-- **The loop momentum integral of the derivative of the loop**, for one mass `M > 0`: it converges
absolutely and is `π² M⁻¹` times the tensor `loopTensor` of set (d) in units of `M`. -/
theorem integral_fourSoft {M : ℝ} (hM : 0 < M) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    (∀ i, Integrable fun L : E4 => fourSoft i M k₁ k₃ L a u ρ) ∧
      ∫ L : E4, ∑ i, fourSoft i M k₁ k₃ L a u ρ =
        (Real.pi : ℂ) ^ 2 * ((M : ℂ)⁻¹ * loopTensor (M⁻¹ • k₁) (M⁻¹ • k₃) a u ρ) := by
  obtain ⟨h1, h2⟩ := integral_softRing_currentC (M⁻¹ • k₁) (M⁻¹ • k₃) a u ρ
  have hM' : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  refine ⟨fun i => ((h1 i).comp_smul (inv_ne_zero hM.ne')).const_mul _, ?_⟩
  simp only [fourSoft, ← Finset.mul_sum]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (fun L : E4 =>
    ∑ i, softRing (currentC i 0) ![M⁻¹ • k₁, M⁻¹ • k₃ - M⁻¹ • k₁, L] (Fin.append a a) u ρ) hM.le,
    h2, Module.finrank_fin_fun, Complex.real_smul]
  push_cast
  field_simp

/-- **The loop momentum integral of the derivative**, summed over the masses `M f` with any
weights. -/
theorem integral_sum_fourSoft {ι : Type*} [Fintype ι] (c : ι → ℂ) {M : ι → ℝ}
    (hM : ∀ f, 0 < M f) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Integrable (fun L : E4 => ∑ f, c f * ∑ i, fourSoft i (M f) k₁ k₃ L a u ρ) ∧
      ∫ L : E4, ∑ f, c f * ∑ i, fourSoft i (M f) k₁ k₃ L a u ρ = (Real.pi : ℂ) ^ 2 *
        ∑ f, c f * ((M f : ℂ)⁻¹ * loopTensor ((M f)⁻¹ • k₁) ((M f)⁻¹ • k₃) a u ρ) := by
  have h (f : ι) := integral_fourSoft (hM f) k₁ k₃ a u ρ
  have h1 (f : ι) : Integrable fun L : E4 => c f * ∑ i, fourSoft i (M f) k₁ k₃ L a u ρ :=
    (integrable_finsetSum _ fun i _ => (h f).1 i).const_mul _
  refine ⟨integrable_finsetSum _ fun f _ => h1 f, ?_⟩
  rw [integral_finsetSum _ fun f _ => h1 f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [integral_const_mul, (h f).2]
  ring

end QED.FourLoop.LoopC

end
