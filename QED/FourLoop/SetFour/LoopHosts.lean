/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopSums
import QED.TotalProof.LblLoopMoment
import Mathlib.Tactic.FinCases

/-!
# Group IV(b): the graphs of the closed loop as words

* `damped_exp`, `damped_photonE`: the two propagators of the inner photon in use are damped;
* `softRing_chord`, `softRing_mass`: the loop of a graph with one derivative is the sum of the words
  of the graph with a vertex `γ_ρ` at zero momentum in front of the photon `2`, one word for each
  line which carries the external momentum;
* `restRing_chord`, `restRing_mass`: the loop without derivative is one word;
* `isChord_soft`, `isChord_rest`: these words satisfy the condition of `integrable_chord_word`.
-/

@[expose] public section

open Filter Topology Matrix MeasureTheory
open QED.TotalProof.Lbl
open QED.ChainPilot.Mixed (realize basis)
open QED.ChainPilot.Marked (Rule)

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-! ### The propagators of the inner photon -/

theorem damped_exp {s : ℝ} (hs : 0 < s) : Damped fun q => Real.exp (-s * q) := by
  refine ⟨by fun_prop, 2 * Real.exp s / s ^ 2, fun q hq => ?_⟩
  have h1 : (s * (1 + q)) ^ 2 / 2 ≤ Real.exp (s * (1 + q)) := by
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ s * (1 + q) by positivity)
    nlinarith [show 0 ≤ s * (1 + q) by positivity]
  have h2 : Real.exp (-s * q) = Real.exp s / Real.exp (s * (1 + q)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [abs_of_pos (Real.exp_pos _), h2, div_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have := Real.exp_pos s
  nlinarith [mul_le_mul_of_nonneg_left h1 this.le]

theorem damped_photonE {μ Λ : ℝ} (hμ : 0 < μ) (h : μ ≤ Λ) : Damped (photonE μ Λ) := by
  refine ⟨by unfold photonE; fun_prop, (Λ ^ 2 - μ ^ 2) / (min 1 (μ ^ 2)) ^ 2, fun q hq => ?_⟩
  have hΛ : μ ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hμ.le h 2
  have hm : 0 < min 1 (μ ^ 2) := lt_min one_pos (by positivity)
  set m := min 1 (μ ^ 2)
  have h1 : m * (1 + q) ≤ q + μ ^ 2 := by
    nlinarith [min_le_left 1 (μ ^ 2), min_le_right 1 (μ ^ 2)]
  have h2 : m * (1 + q) ≤ q + Λ ^ 2 := by linarith
  have h0 : 0 < m * (1 + q) := by positivity
  have h3 := h0.trans_le h1
  have h4 := h0.trans_le h2
  have e : photonE μ Λ q = (Λ ^ 2 - μ ^ 2) / ((q + μ ^ 2) * (q + Λ ^ 2)) := by
    unfold photonE
    field_simp
    ring
  rw [e, abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_div, ← mul_pow, sq (m * _)]
  exact div_le_div_of_nonneg_left (by linarith) (by positivity) (mul_le_mul h1 h2 h0.le h3.le)

theorem chordTensor_eq (s : ℝ) : chordTensor s = innerTensor fun q => Real.exp (-s * q) := rfl

theorem regTensor_eq (μ Λ δ : ℝ) (k₁ k₃ : E4) :
    regTensor μ Λ δ k₁ k₃ = innerTensor (photonE μ Λ) k₁ k₃ + (δ : ℂ) • massTensor k₁ k₃ := rfl

/-! ### The words of the graphs -/

/-- The letter of a site of the graphs `chordB`. -/
def letterC : Rule (4 + 4) → Letter
  | .gauge (some a) => (![0, 1, 2, 3, 5, 5, 5, 4] : Fin 8 → Letter) a
  | _ => 5

/-- The letter of a site of the graphs `massB`. -/
def letterM : Rule (3 + 3) → Letter
  | .gauge (some a) => (![0, 1, 2, 5, 5, 5] : Fin 6 → Letter) a
  | .kinetic => 6
  | _ => 5

/-- The word of a graph `chordB`. -/
def wordC (i : Fin 6) (c : Fin 10) : List Letter :=
  List.ofFn fun t : Fin 5 => letterC ((chordB i c).ringRule t.succ)

/-- The word of a graph `massB`. -/
def wordM (i : Fin 6) (v : Fin 4) : List Letter :=
  List.ofFn fun t : Fin 4 => letterM ((massB i v).ringRule t.succ)

/-- All words with one more letter `5` before the letter `2`. -/
def softWords (w : List Letter) : List (List Letter) :=
  ((List.range (w.length + 1)).filter fun s => 2 ∈ w.drop s).map fun s => w.insertIdx s 5

/-- The vertices for given indices of the photon ends. -/
noncomputable def vertC (d : Fin 8 → Fin 4) (ρ : Fin 4) : Letter → Mat :=
  ![gammaE (d 0), gammaE (d 1), gammaE (d 2), gammaE (d 3), gammaE (d 7), gammaE ρ, 1]

/-- The vertices of the graphs with a mass insertion. -/
noncomputable def vertM (d : Fin 6 → Fin 4) (ρ : Fin 4) : Letter → Mat :=
  ![gammaE (d 0), gammaE (d 1), gammaE (d 2), 1, 1, gammaE ρ, 1]

private theorem sum_filter {α : Type*} (p : α → Bool) (g : α → ℂ) (l : List α) :
    ((l.filter p).map g).sum = (l.map fun s => if p s then g s else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

private theorem sum_soft (n : ℕ) (w : List Letter) (hw : w.length = n) (f : List Letter → ℂ) :
    ((softWords w).map f).sum =
      ∑ s : Fin (n + 1), if 2 ∈ w.drop s then f (w.insertIdx s 5) else 0 := by
  subst hw
  rw [softWords, List.map_map, sum_filter, Fin.sum_univ_def, ← List.map_coe_finRange_eq_range,
    List.map_map]
  simp [Function.comp_def]

/-! ### The trace of a loop as a word -/

private theorem trace_six (N : Fin 6 → Mat) (v : Fin 6 → E4) (q : E4) (G : Mat) (s : Fin 6) :
    (ringProd N fun j => if j = s then
      propE (q + ∑ t, if j < t then v t else 0) * G * propE (q + ∑ t, if j < t then v t else 0)
        else propE (q + ∑ t, if j < t then v t else 0)).trace =
      trace (N 0 * run q ((List.ofFn fun t : Fin 5 => (N t.succ, v t.succ)).insertIdx s
        (G, (0 : E4)))) := by
  congr 1
  fin_cases s <;>
    simp [ringProd, Fin.sum_univ_six, run, total, mul_assoc, add_assoc]

private theorem trace_six_rest (N : Fin 6 → Mat) (v : Fin 6 → E4) (q : E4) :
    (ringProd N fun j => propE (q + ∑ t, if j < t then v t else 0)).trace =
      trace (N 0 * run q (List.ofFn fun t : Fin 5 => (N t.succ, v t.succ))) := by
  congr 1
  simp [ringProd, Fin.sum_univ_six, run, total, mul_assoc, add_assoc]

private theorem trace_five (N : Fin 5 → Mat) (v : Fin 5 → E4) (q : E4) (G : Mat) (s : Fin 5) :
    (ringProd N fun j => if j = s then
      propE (q + ∑ t, if j < t then v t else 0) * G * propE (q + ∑ t, if j < t then v t else 0)
        else propE (q + ∑ t, if j < t then v t else 0)).trace =
      trace (N 0 * run q ((List.ofFn fun t : Fin 4 => (N t.succ, v t.succ)).insertIdx s
        (G, (0 : E4)))) := by
  congr 1
  fin_cases s <;>
    simp [ringProd, Fin.sum_univ_five, run, total, mul_assoc, add_assoc]

private theorem trace_five_rest (N : Fin 5 → Mat) (v : Fin 5 → E4) (q : E4) :
    (ringProd N fun j => propE (q + ∑ t, if j < t then v t else 0)).trace =
      trace (N 0 * run q (List.ofFn fun t : Fin 4 => (N t.succ, v t.succ))) := by
  congr 1
  simp [ringProd, Fin.sum_univ_five, run, total, mul_assoc, add_assoc]

private theorem realize_loop {l : ℕ} (ℓ : Fin l → E4) (j : Fin l) :
    realize 0 0 ℓ (basis (.inl j)) = ℓ j := by simp [realize, basis]

private theorem realize_in {l : ℕ} (ℓ : Fin l → E4) (b : Bool) :
    realize 0 0 ℓ (basis (.inr b)) = 0 := by simp [realize, basis]

/-- The rule of a letter of the graphs `chordB`. -/
private def ruleC : Letter → Rule (4 + 4) :=
  ![.gauge (away 0), .gauge (away 1), .gauge (away 2), .gauge (away 3), .gauge (into 3),
    .gauge none, .kinetic]

private def ruleM : Letter → Rule (3 + 3) :=
  ![.gauge (away 0), .gauge (away 1), .gauge (away 2), .gauge none, .gauge none, .gauge none,
    .kinetic]

private theorem rule_chord : ∀ (i : Fin 6) (c : Fin 10) (t : Fin 5),
    (chordB i c).ringRule t.succ = ruleC (letterC ((chordB i c).ringRule t.succ)) ∧
      letterC ((chordB i c).ringRule t.succ) ∈ ([0, 1, 2, 3, 4] : List Letter) := by decide +kernel

private theorem rule_mass : ∀ (i : Fin 6) (v : Fin 4) (t : Fin 4),
    (massB i v).ringRule t.succ = ruleM (letterM ((massB i v).ringRule t.succ)) ∧
      letterM ((massB i v).ringRule t.succ) ∈ ([0, 1, 2, 6] : List Letter) := by decide +kernel

private theorem first_chord :
    ∀ (i : Fin 6) (c : Fin 10), (chordB i c).ringRule 0 = .gauge none := by
  decide +kernel

private theorem first_mass : ∀ (i : Fin 6) (v : Fin 4), (massB i v).ringRule 0 = .gauge none := by
  decide +kernel

private theorem coeff_chord : ∀ (i : Fin 6) (c : Fin 10) (s : Fin 6),
    -((chordB i c).ring s (.inr true)) = if 2 ∈ (wordC i c).drop s then 1 else 0 := by
  decide +kernel

private theorem coeff_mass : ∀ (i : Fin 6) (v : Fin 4) (s : Fin 5),
    -((massB i v).ring s (.inr true)) = if 2 ∈ (wordM i v).drop s then 1 else 0 := by
  decide +kernel

private theorem site_chord (i : Fin 6) (c : Fin 10) (k₁ k₃ : E4) (x : E4 × E4) (d : Fin 8 → Fin 4)
    (u ρ : Fin 4) (t : Fin 5) :
    (siteE u d ((chordB i c).ringRule t.succ), realize 0 0 ![k₁, k₃ - k₁, x.1, x.2]
      (ruleFlow threeAndOne ((chordB i c).ringRule t.succ))) =
        site (vertC d ρ) k₁ k₃ x.2 (letterC ((chordB i c).ringRule t.succ)) := by
  obtain ⟨h1, h2⟩ := rule_chord i c t
  generalize letterC ((chordB i c).ringRule t.succ) = s at h1 h2 ⊢
  rw [h1]
  have b (j : Fin 4) := realize_loop ![k₁, k₃ - k₁, x.1, x.2] j
  have b' (e : Bool) := realize_in ![k₁, k₃ - k₁, x.1, x.2] e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
  rcases h2 with rfl | rfl | rfl | rfl | rfl <;>
    simp [ruleC, siteE, site, vertC, flow, ruleFlow, inflow, threeAndOne, map_neg, map_sub, b, b',
      Fin.addCases, Fin.castAdd, Fin.natAdd]

private theorem site_mass (i : Fin 6) (v : Fin 4) (k₁ k₃ L : E4) (d : Fin 6 → Fin 4)
    (u ρ : Fin 4) (t : Fin 4) :
    (siteE u d ((massB i v).ringRule t.succ), realize 0 0 ![k₁, k₃ - k₁, L]
      (ruleFlow threeMomenta ((massB i v).ringRule t.succ))) =
        site (vertM d ρ) k₁ k₃ 0 (letterM ((massB i v).ringRule t.succ)) := by
  obtain ⟨h1, h2⟩ := rule_mass i v t
  generalize letterM ((massB i v).ringRule t.succ) = s at h1 h2 ⊢
  rw [h1]
  have b (j : Fin 3) := realize_loop ![k₁, k₃ - k₁, L] j
  have b' (e : Bool) := realize_in ![k₁, k₃ - k₁, L] e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
  rcases h2 with rfl | rfl | rfl | rfl <;>
    simp [ruleM, siteE, site, vertM, flow, ruleFlow, inflow, threeMomenta, map_neg, map_sub, b, b',
      Fin.addCases, Fin.castAdd]

private theorem line_eq {n l w : ℕ} (loop : Fin (n + 1) → Rule (w + w))
    (k : Fin w → QED.ChainPilot.Mixed.Linear l) (q : Fin l) (ℓ : Fin l → E4) (j : Fin (n + 1)) :
    realize 0 0 ℓ (basis (.inl q) + ∑ s, if j < s then ruleFlow k (loop s) else 0) =
      ℓ q + ∑ s, if j < s then realize 0 0 ℓ (ruleFlow k (loop s)) else 0 := by
  rw [map_add, map_sum, realize_loop]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rfl
  · exact map_zero _

private theorem words_chord (i : Fin 6) (c : Fin 10) (k₁ k₃ : E4) (x : E4 × E4) (d : Fin 8 → Fin 4)
    (u ρ : Fin 4) : (List.ofFn fun t : Fin 5 => (siteE u d ((chordB i c).ringRule t.succ),
      realize 0 0 ![k₁, k₃ - k₁, x.1, x.2] (ruleFlow threeAndOne ((chordB i c).ringRule t.succ)))) =
        (wordC i c).map (site (vertC d ρ) k₁ k₃ x.2) := by
  rw [wordC, List.map_ofFn]
  exact congrArg List.ofFn (funext fun t => site_chord i c k₁ k₃ x d u ρ t)

private theorem words_mass (i : Fin 6) (v : Fin 4) (k₁ k₃ L : E4) (d : Fin 6 → Fin 4)
    (u ρ : Fin 4) : (List.ofFn fun t : Fin 4 => (siteE u d ((massB i v).ringRule t.succ),
      realize 0 0 ![k₁, k₃ - k₁, L] (ruleFlow threeMomenta ((massB i v).ringRule t.succ)))) =
        (wordM i v).map (site (vertM d ρ) k₁ k₃ 0) := by
  rw [wordM, List.map_ofFn]
  exact congrArg List.ofFn (funext fun t => site_mass i v k₁ k₃ L d u ρ t)

/-- **A graph `chordB` as a sum of words.** -/
theorem softRing_chord (i : Fin 6) (c : Fin 10) (k₁ k₃ : E4) (x : E4 × E4) (d : Fin 8 → Fin 4)
    (u ρ : Fin 4) : softRing (chordB i c) ![k₁, k₃ - k₁, x.1, x.2] d u ρ =
      ((softWords (wordC i c)).map fun w => val (gammaE u) (vertC d ρ) k₁ k₃ w x).sum := by
  rw [sum_soft 5 (wordC i c) (List.length_ofFn ..)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc := coeff_chord i c s
  have hN : siteE u d ((chordB i c).ringRule 0) = gammaE u := by rw [first_chord]; rfl
  have hr := trace_six (fun j => siteE u d ((chordB i c).ringRule j))
    (fun j => realize 0 0 ![k₁, k₃ - k₁, x.1, x.2]
      (ruleFlow threeAndOne ((chordB i c).ringRule j))) x.1 (gammaE ρ) s
  rw [words_chord i c k₁ k₃ x d u ρ, hN] at hr
  have hl (j : Fin 6) : lineE (chordB i c) ![k₁, k₃ - k₁, x.1, x.2] j = _ :=
    line_eq (chordB i c).ringRule threeAndOne 2 ![k₁, k₃ - k₁, x.1, x.2] j
  have hv : val (gammaE u) (vertC d ρ) k₁ k₃ ((wordC i c).insertIdx s 5) x = trace (gammaE u *
      run x.1 (((wordC i c).map (site (vertC d ρ) k₁ k₃ x.2)).insertIdx s
        (gammaE ρ, (0 : E4)))) := by
    rw [val, List.map_insertIdx]
    rfl
  refine (congrArg₂ (fun (a : ℤ) (b : ℂ) => (a : ℂ) * b) hc ?_).trans (b := ((if 2 ∈
    (wordC i c).drop s then 1 else 0 : ℤ) : ℂ) *
      val (gammaE u) (vertC d ρ) k₁ k₃ ((wordC i c).insertIdx s 5) x) ?_
  · rw [hv, ← hr]
    simp only [hl]
    rfl
  · split_ifs <;> simp

/-- **A graph `massB` as a sum of words.** -/
theorem softRing_mass (i : Fin 6) (v : Fin 4) (k₁ k₃ L : E4) (d : Fin 6 → Fin 4)
    (u ρ : Fin 4) : softRing (massB i v) ![k₁, k₃ - k₁, L] d u ρ =
      ((softWords (wordM i v)).map fun w => val (gammaE u) (vertM d ρ) k₁ k₃ w (L, 0)).sum := by
  rw [sum_soft 4 (wordM i v) (List.length_ofFn ..)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc := coeff_mass i v s
  have hN : siteE u d ((massB i v).ringRule 0) = gammaE u := by rw [first_mass]; rfl
  have hr := trace_five (fun j => siteE u d ((massB i v).ringRule j))
    (fun j => realize 0 0 ![k₁, k₃ - k₁, L]
      (ruleFlow threeMomenta ((massB i v).ringRule j))) L (gammaE ρ) s
  rw [words_mass i v k₁ k₃ L d u ρ, hN] at hr
  have hl (j : Fin 5) : lineE (massB i v) ![k₁, k₃ - k₁, L] j = _ :=
    line_eq (massB i v).ringRule threeMomenta 2 ![k₁, k₃ - k₁, L] j
  have hv : val (gammaE u) (vertM d ρ) k₁ k₃ ((wordM i v).insertIdx s 5) (L, 0) = trace (gammaE u *
      run L (((wordM i v).map (site (vertM d ρ) k₁ k₃ 0)).insertIdx s (gammaE ρ, (0 : E4)))) := by
    rw [val, List.map_insertIdx]
    rfl
  refine (congrArg₂ (fun (a : ℤ) (b : ℂ) => (a : ℂ) * b) hc ?_).trans (b := ((if 2 ∈
    (wordM i v).drop s then 1 else 0 : ℤ) : ℂ) *
      val (gammaE u) (vertM d ρ) k₁ k₃ ((wordM i v).insertIdx s 5) (L, 0)) ?_
  · rw [hv, ← hr]
    simp only [hl]
    rfl
  · split_ifs <;> simp

/-- A graph `chordB` without derivative. -/
theorem restRing_chord (i : Fin 6) (c : Fin 10) (k₁ k₃ : E4) (x : E4 × E4) (d : Fin 8 → Fin 4)
    (u ρ : Fin 4) : restRing (chordB i c) ![k₁, k₃ - k₁, x.1, x.2] d u =
      val (gammaE u) (vertC d ρ) k₁ k₃ (wordC i c) x := by
  have hN : siteE u d ((chordB i c).ringRule 0) = gammaE u := by rw [first_chord]; rfl
  have hr := trace_six_rest (fun j => siteE u d ((chordB i c).ringRule j))
    (fun j => realize 0 0 ![k₁, k₃ - k₁, x.1, x.2]
      (ruleFlow threeAndOne ((chordB i c).ringRule j))) x.1
  rw [words_chord i c k₁ k₃ x d u ρ, hN] at hr
  have hl (j : Fin 6) : lineE (chordB i c) ![k₁, k₃ - k₁, x.1, x.2] j = _ :=
    line_eq (chordB i c).ringRule threeAndOne 2 ![k₁, k₃ - k₁, x.1, x.2] j
  rw [val, ← hr]
  unfold restRing
  simp only [hl]
  rfl

/-- A graph `massB` without derivative. -/
theorem restRing_mass (i : Fin 6) (v : Fin 4) (k₁ k₃ L : E4) (d : Fin 6 → Fin 4) (u ρ : Fin 4) :
    restRing (massB i v) ![k₁, k₃ - k₁, L] d u =
      val (gammaE u) (vertM d ρ) k₁ k₃ (wordM i v) (L, 0) := by
  have hN : siteE u d ((massB i v).ringRule 0) = gammaE u := by rw [first_mass]; rfl
  have hr := trace_five_rest (fun j => siteE u d ((massB i v).ringRule j))
    (fun j => realize 0 0 ![k₁, k₃ - k₁, L] (ruleFlow threeMomenta ((massB i v).ringRule j))) L
  rw [words_mass i v k₁ k₃ L d u ρ, hN] at hr
  have hl (j : Fin 5) : lineE (massB i v) ![k₁, k₃ - k₁, L] j = _ :=
    line_eq (massB i v).ringRule threeMomenta 2 ![k₁, k₃ - k₁, L] j
  rw [val, ← hr]
  unfold restRing
  simp only [hl]
  rfl

/-! ### The words of the two-loop integral converge -/

theorem isChord_soft : ∀ (i : Fin 6) (c : Fin 10), ∀ w ∈ softWords (wordC i c), IsChord w := by
  decide +kernel

theorem isChord_rest : ∀ (i : Fin 6) (c : Fin 10), IsChord (wordC i c) := by decide +kernel

theorem length_soft_mass : ∀ (i : Fin 6) (v : Fin 4), ∀ w ∈ softWords (wordM i v),
    4 ≤ w.length := by decide +kernel

end QED.FourLoop.LoopB

end
