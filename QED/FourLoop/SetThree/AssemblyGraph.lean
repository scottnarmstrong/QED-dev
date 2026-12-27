/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.AssemblyRows
public import QED.FourLoop.SetThree.RotateValue

/-!
# The 50 graphs without counterterm in the two notations

`graphThree_bare` identifies the first 50 graphs of `graphThree` with the graphs `seDiag f j`: the
word is given by the order of the photons of the family `f` and the external photon on the segment
`j`. `value_bare`: the value of such a graph is `openK` times `openAmp`, if each photon line is
`1/i` times the tensor of a function of the square of its momentum. In `LineGraph` the photon
momenta are added to the external momentum, in `openKer` they are subtracted, so the loop momenta
are reflected.
-/

@[expose] public section

open Complex MeasureTheory
open QED.WickModel (Params)
open QED.OrderNine QED.Dirac QED.TwoLoop
open QED.ThreeLoopE.SetETrace
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.ChainProof.SetEThree
open QED.ChainProof.SetECtLine (lineProd)
open QED.FourLoop.Link QED.FourLoop.Rows

namespace QED.FourLoop.SetThree

/-- The word of the graph `seDiag f j`. -/
def bareStep (f : Fin 10) (j : Fin 5) (i : Fin 7) : Rows.Step 3 :=
  if i.val = j.val + 1 then .ext else
    let v := j.succ.predAbove i
    if v = (ends f (seTracePhotonOrder f v)).1 then .out (seTracePhotonOrder f v)
    else .back (seTracePhotonOrder f v)

/-- The graph `seDiag f j` as a word. -/
abbrev bareGraph (f : Fin 10) (j : Fin 5) : LineGraph := ⟨6, 3, bareStep f j⟩

/-- The number of the graph `seDiag f j`. -/
def bareIndex (f : Fin 10) (j : Fin 5) : Fin 121 := ⟨5 * f.val + j.val, by omega⟩

theorem graphThree_bare (f : Fin 10) (j : Fin 5) :
    graphThree (bareIndex f j) = bareGraph f j := by
  fin_cases f <;> fin_cases j <;>
    exact congrArg (LineGraph.mk 6 3) (funext fun i => by fin_cases i <;> rfl)

theorem bareGraph_ctSites : ∀ f j, (bareGraph f j).ctSites = ∅ := by decide +kernel

private theorem passed_ext : ∀ f j i, (bareGraph f j).passed i none = decide (j.val < i.val) := by
  decide +kernel

private theorem under_row : ∀ f j (i : Fin 6) (c : Fin 3),
    openRow f j i c = if (bareGraph f j).under i c then -1 else 0 := by decide +kernel

/-- Reflection of all loop momenta. -/
theorem jointEnergyFirstIntegral_neg (L : ℕ) (F : (Fin L → Fin 4 → ℝ) → ℂ) :
    jointEnergyFirstIntegral L (fun ℓ => F (-ℓ)) = jointEnergyFirstIntegral L F := by
  have e (v : Fin L → Fin 3 → ℝ) (t : Fin L → ℝ) :
      (-(fun s => (Fin.cons (t s) (v s) : Fin 4 → ℝ))) =
        fun s => (Fin.cons ((-t) s) ((-v) s) : Fin 4 → ℝ) := by
    funext s μ
    refine Fin.cases ?_ (fun i => ?_) μ <;> simp
  unfold jointEnergyFirstIntegral
  simp only [e]
  rw [integral_neg_eq_self (fun v : Fin L → Fin 3 → ℝ => ∫ t : Fin L → ℝ,
    F fun s => (Fin.cons ((-t) s) (v s) : Fin 4 → ℝ))]
  exact integral_congr_ae (.of_forall fun v =>
    integral_neg_eq_self (fun t : Fin L → ℝ => F fun s => (Fin.cons (t s) (v s) : Fin 4 → ℝ)) _)

/-- The momentum of an electron line. -/
theorem momentum_bare (f : Fin 10) (j : Fin 5) (p' p : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ)
    (i : Fin 6) : cv ((bareGraph f j).momentum p' p (-ℓ) i) =
      lc (openRow f j i) (openExt j i p' p) fun s => cv (ℓ s) := by
  funext μ
  have h : (bareGraph f j).momentum p' p (-ℓ) i =
      (if decide (j.val < i.val) then p' else p) +
        ∑ k : Fin 3, if (bareGraph f j).under i k then (-ℓ) k else 0 := by
    rw [← passed_ext f j i]; rfl
  have h1 (c : Fin 3) := under_row f j i c
  rw [h]
  simp only [lc, cv, h1, openExt, Pi.add_apply, Finset.sum_apply, ofReal_add, ofReal_sum]
  have h2 : (if decide (j.val < i.val) = true then p' else p) μ =
      (if i.val ≤ j.val then p else p') μ := by
    by_cases h : i.val ≤ j.val
    · simp [h, not_lt.2 h]
    · simp [h, not_le.1 h]
  rw [h2, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp [cv]

/-- The indices of the six photon ends from the pairs of indices of the three photons. -/
def endIndex (f : Fin 10) (d : Fin 3 → Duo) (v : Fin 6) : Id :=
  if v = (ends f (seTracePhotonOrder f v)).1 then (d (seTracePhotonOrder f v)).1
  else (d (seTracePhotonOrder f v)).2

private theorem order_ends : ∀ f c, seTracePhotonOrder f (ends f c).1 = c ∧
    seTracePhotonOrder f (ends f c).2 = c ∧ (ends f c).1 ≠ (ends f c).2 := by decide

/-- The six indices correspond to three pairs. -/
def endEquiv (f : Fin 10) : (Fin 3 → Duo) ≃ (Fin 6 → Id) where
  toFun := endIndex f
  invFun u c := (u (ends f c).1, u (ends f c).2)
  left_inv d := by
    funext c
    obtain ⟨h1, h2, h3⟩ := order_ends f c
    simp only [endIndex, h1, h2, ite_true, h3.symm, ite_false]
  right_inv u := by
    funext v
    have h := (ends_iff f v (seTracePhotonOrder f v)).1 rfl
    simp only [endIndex]
    split_ifs with h1
    · rw [← h1]
    · rw [← h.resolve_left h1]

/-- The vertices of the word. -/
theorem vertex_bare (f : Fin 10) (j : Fin 5) (P : Params) (D : Ct) (μ : Id) (d : Fin 3 → Duo)
    (k : Momentum) (i : Fin 7) :
    LineGraph.vertex P D ((bareGraph f j).index μ d) k (bareStep f j i) =
      (I * P.e) • openVertex j (endIndex f d) μ i := by
  unfold bareStep openVertex
  by_cases h : i.val = j.val + 1
  · simp only [h, ite_true]; rfl
  · simp only [h, ite_false]
    unfold endIndex
    split_ifs with h1 <;> rfl

private theorem lineProd_six (V : Fin 7 → Matrix Id Id ℂ) (N : Fin 6 → Matrix Id Id ℂ) (x y : ℂ) :
    lineProd 6 (fun i => x • V i) (fun i => y • N i) = (x ^ 7 * y ^ 6) • line13 V N := by
  change line13 (fun i => x • V i) (fun i => y • N i) = _
  simp only [line13, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

/-- **The integrand of a graph without counterterm** in the notation of `openKer`. -/
theorem integrand_bare (f : Fin 10) (j : Fin 5) (P : Params) (D : Ct) (A : Fin 3 → PhotonFun)
    {G : Fin 3 → Momentum → Id → Id → ℂ}
    (hG : ∀ c k a b, G c (-k) a b = 1 / I * (A c).tensor P.ε (cv k) a b)
    (p' p : Momentum) (μ : Id) (ℓ : Fin 3 → Momentum) :
    (bareGraph f j).integrand P D G p' p μ (-ℓ) =
      openK P • openKer f j P.m A P.ε (fun s => cv (ℓ s)) p' p μ := by
  have hw (d : Fin 3 → Duo) : (bareGraph f j).word P D p' p (-ℓ) μ d =
      ((I * (P.e : ℂ)) ^ 7 * (1 / I) ^ 6) •
        openLine f j P.m P.ε (endIndex f d) (fun s => cv (ℓ s)) p' p μ := by
    rw [openLine, ← lineProd_six]
    unfold LineGraph.word
    change lineProd 6 _ _ = _
    congr 1
    · funext i
      exact vertex_bare f j P D μ d _ i
    · funext i
      exact congrArg _ ((epC_cv _ _ _).symm.trans (congrArg _ (momentum_bare f j p' p ℓ i)))
  have hg (d : Fin 3 → Duo) : ∏ c, G c ((-ℓ) c) (d c).1 (d c).2 =
      (1 / I) ^ 3 * openPhotons f A P.ε (endIndex f d) fun s => cv (ℓ s) := by
    simp only [Pi.neg_apply, hG, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, openPhotons]
    congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    obtain ⟨h1, h2, h3⟩ := order_ends f c
    simp only [endIndex, h1, h2, ite_true, h3.symm, ite_false]
  unfold LineGraph.integrand openKer
  change Mixed.norm 3 • ∑ d : Fin 3 → Duo, (∏ c, G c ((-ℓ) c) (d c).1 (d c).2) • _ = _
  simp only [hg, hw]
  rw [← Equiv.sum_comp (endEquiv f)]
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun d _ => ?_
  change _ = (openK P * openPhotons f A P.ε (endIndex f d) _) • openLine f j P.m P.ε (endIndex f d)
    _ p' p μ
  congr 1
  simp only [Mixed.norm, openK]
  ring

/-- **The value of a graph without counterterm.** -/
theorem value_bare (f : Fin 10) (j : Fin 5) (P : Params) (D : Ct) (A : Fin 3 → PhotonFun)
    {G : Fin 3 → Momentum → Id → Id → ℂ}
    (hG : ∀ c k a b, G c (-k) a b = 1 / I * (A c).tensor P.ε (cv k) a b)
    (p' p : Momentum) (α β μ : Id) :
    (bareGraph f j).value P D G p' p (α, β, μ) =
      openK P * openAmp f j P.m A P.ε p' p μ α β := by
  unfold LineGraph.value openAmp
  rw [← jointEnergyFirstIntegral_neg, Matrix.of_apply]
  simp only [integrand_bare f j P D A hG, Matrix.smul_apply, smul_eq_mul]
  unfold jointEnergyFirstIntegral
  simp only [integral_const_mul]

end QED.FourLoop.SetThree

end
