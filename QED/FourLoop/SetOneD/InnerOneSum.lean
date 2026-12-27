/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.CopyOne
public import QED.FourLoop.SetOneD.ElectronMassTables
public import QED.FourLoop.SetOneD.InnerFubini
public import QED.FourLoop.SetOneD.InnerOneTerms
import QED.FourLoop.SetOneD.CopyNone
import QED.FourLoop.SetOneD.InnerLineDeriv
import QED.FourLoop.SetOneD.TraceMassBare
import QED.FourLoop.SetOneD.TraceMassRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The subtraction terms with one photon add up to the singular part

The terms 1 of the 12 tables are integrated over the electron parameters. The integral over the
inner lines is that of the weights: `1 / a` for a vertex, `4 / a` for an inner loop that contains
the mass insertion, and `-3 / a` in front of the word with an insertion in place of a self-energy.
The derivative in the parameter of a line gives `-1 / a` times the word without that insertion, by
an integration by parts. The sum is the singular part: `subtractOne` is `Copies.SubtractOne` for
the tables `oneTable`.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT measurableSet_posT)
open QED.FourLoop.QuenchedLoop.Copies

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### Merged lines -/

theorem merged_total (j : Fin 3) (β : Fin 4 → ℝ) : total (merged j.succ j β) = total β := by
  fin_cases j <;> simp [total, merged, Fin.sum_univ_succ, Fin.succAbove] <;> ring

/-- A word `v` with one more mass insertion, in the lines of the word `u`. -/
theorem merged_loop {u v : List (Letter 0)} {j : Fin 3}
    (hc : ∀ i : Fin 9, (i : ℕ) < 6 →
      massExt v i = massExt u (joinLine (Fin.castLE (by norm_num) j) i))
    {T : Pairs} (hT : ∀ r ∈ T, r.2.length ≤ 2 ∧ ∀ p ∈ r.2, (p.1 : ℕ) < 4 ∧ (p.2 : ℕ) < 4)
    (s : ℝ) (β : Fin 4 → ℝ) :
    loopPart u (mapTable (joinLine (Fin.castLE (by norm_num) j)) T) ![] s (merged j.succ j β) =
      loopPart v T ![] s β := by
  have h3 : 3 ≤ 6 := by norm_num
  have h4 : 4 ≤ 6 := by norm_num
  set f := joinLine (Fin.castLE (by norm_num) j) with hf
  have ht := merged_total j β
  have hcar (i : Fin 9) (hi : (i : ℕ) < 6) : carry v i = carry u (f i) := by
    rw [carry, carry, hc i hi]
  have hE : carried u (merged j.succ j β) h3 = carried v β h4 := by
    have c0 := hcar 0 (by norm_num)
    have c1 := hcar 1 (by norm_num)
    have c2 := hcar 2 (by norm_num)
    have c3 := hcar 3 (by norm_num)
    have k0 : (Fin.castLE (by norm_num) (0 : Fin 4) : Fin 9) = 0 := rfl
    have k1 : (Fin.castLE (by norm_num) (1 : Fin 4) : Fin 9) = 1 := rfl
    have k2 : (Fin.castLE (by norm_num) (2 : Fin 4) : Fin 9) = 2 := rfl
    have k3 : (Fin.castLE (by norm_num) (3 : Fin 4) : Fin 9) = 3 := rfl
    have m0 : (Fin.castLE (by norm_num) (0 : Fin 3) : Fin 9) = 0 := rfl
    have m1 : (Fin.castLE (by norm_num) (1 : Fin 3) : Fin 9) = 1 := rfl
    have m2 : (Fin.castLE (by norm_num) (2 : Fin 3) : Fin 9) = 2 := rfl
    simp only [carried, Fin.sum_univ_four, Fin.sum_univ_three, k0, k1, k2, k3, m0, m1, m2, c0, c1,
      c2, c3]
    rw [hf]
    fin_cases j <;> simp [merged, joinLine, Fin.succAbove] <;> ring
  have hR : massRate u ![] (merged j.succ j β) = massRate v ![] β := by
    rw [rate_bare u _ h3, rate_bare v _ h4, hE, ht]
  have hlt (i : Fin 9) (hi : (i : ℕ) < 4) : (f i : ℕ) < 6 := by
    rw [hf]
    fin_cases j <;> fin_cases i <;> simp [joinLine] at hi ⊢
  have hC : pairsCoeff u (mapTable f T) ![] (merged j.succ j β) = pairsCoeff v T ![] β := by
    funext k
    simp only [pairsCoeff, gU_bare u _ h3, gU_bare v _ h4, ht, mapTable, List.map_map]
    refine congrArg _ (congrArg List.sum (List.map_congr_left fun r hr => ?_))
    obtain ⟨h1, h2⟩ := hT r hr
    refine congrArg _ (congrFun ?_ k)
    have e1 (P : List (Fin 9 × Fin 9)) (hP : P.length ≤ 2)
        (hP' : ∀ p ∈ P, (p.1 : ℕ) < 4 ∧ (p.2 : ℕ) < 4) (c : ℝ) (μ : Fin 9 → ℝ) :
        pairCoeff (fun _ _ => c) μ (P.map fun p => (f p.1, f p.2)) =
          pairCoeff (fun _ _ => c) (μ ∘ f) P := by
      match P with
      | [] => rfl
      | [p] => rfl
      | [p, q] => rfl
      | _ :: _ :: _ :: _ => simp at hP
    have e2 : pairCoeff (cov (massRow u) (massParam ![] (merged j.succ j β)))
        (mean (massRow u) (massExt u) (massParam ![] (merged j.succ j β)))
          (r.2.map fun p => (f p.1, f p.2)) =
        pairCoeff (fun _ _ => (total (merged j.succ j β))⁻¹ * (1 / 2))
          (fun i => carry u i - carried u (merged j.succ j β) h3 / total (merged j.succ j β))
          (r.2.map fun p => (f p.1, f p.2)) :=
      pairCoeff_congr (by simpa using h1) (fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact ⟨hlt _ (h2 q hq).1, hlt _ (h2 q hq).2⟩)
        (fun _ _ hi hj => cov_bare u _ h3 hi hj) fun _ hi => mean_bare u _ h3 hi
    change pairCoeff _ _ (r.2.map fun p => (f p.1, f p.2)) = _
    rw [e2, e1 r.2 h1 h2, ht, hE]
    refine (pairCoeff_congr h1 (fun p hp => ⟨(h2 p hp).1.trans (by norm_num),
      (h2 p hp).2.trans (by norm_num)⟩) ?_ ?_).symm
    · exact fun _ _ hi hj => cov_bare v β h4 hi hj
    · intro i hi
      rw [mean_bare v β h4 hi, hcar i hi]
      rfl
  have hsum : ∑ i, merged j.succ j β i = ∑ i, β i := ht
  rw [loopPart, loopPart, hR, hC, hsum]

/-! ### One term -/

/-- The six quantities of a weight. -/
theorem val_two (D : InnerData) (a : ℝ) (α : Fin 5 → ℝ) (g : Sparse) (c : ℝ)
    (h : Sparse.val (D.six a α 0) g = c) (W : ℝ) (hW : (D.top a α)⁻¹ ^ 2 * c = W) :
    (D.top a α)⁻¹ ^ 2 * Sparse.val (D.six a α 0) g = W := by rw [h, hW]

/-- The piece of term 1. -/
theorem piece_inner {D : InnerData} {S : Data} (h : InnerTerm D S) {a : ℝ} {α : Fin 5 → ℝ}
    (hT : D.top a α ≠ 0) (hS : total (D.rest α) ≠ 0) {s : ℝ} (hs : 0 < s) :
    pieceOne (only S 1) s (a, α) = Real.exp (-a) / s * (D.parts.map fun g =>
      (D.top a α)⁻¹ ^ 2 * Sparse.val (D.six a α 0) g.1 *
        loopPart D.word g.2 ![] s (D.rest α)).sum := by
  have e : pieceOne (only S 1) s (a, α) =
      expRest (massRate D.word ![] (D.rest α)) (D.coeff a α) s / s := by
    refine rest_of_second (F := fun y => ((only S 1).dens 4 (Fan.point (six (a, α)) y)).re) hs
      fun y _ => ?_
    rw [six_point]
    exact (h a α hT hS y).symm
  have e2 (r A : ℝ) (L : List (Sparse × Pairs)) (w : Sparse × Pairs → ℝ)
      (C : Sparse × Pairs → Fin 4 → ℝ) :
      expRest r (fun k => A * (L.map fun g => w g * C g k).sum) s =
        A * (L.map fun g => w g * expRest r (C g) s).sum := by
    rw [expRest_mul]
    refine congrArg _ ?_
    induction L with
    | nil => simp [expRest]
    | cons g L ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      simp only [List.map_cons, List.sum_cons, expRest]
      ring
  have e3 : D.coeff a α = fun k => Real.exp (-a) * Real.exp (-∑ j, D.rest α j) *
      (D.parts.map fun g => (D.top a α)⁻¹ ^ 2 * Sparse.val (D.six a α 0) g.1 *
        pairsCoeff D.word g.2 ![] (D.rest α) k).sum := by
    funext k
    rw [InnerData.coeff, mul_assoc]
  rw [e, e3, e2 _ _ _ (fun g => (D.top a α)⁻¹ ^ 2 * Sparse.val (D.six a α 0) g.1)
    fun g => pairsCoeff D.word g.2 ![] (D.rest α)]
  simp only [loopPart]
  rw [mul_assoc, ← List.sum_map_mul_left, mul_div_right_comm]
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun g _ => ?_))
  ring

/-- The word `u` without photons, integrated over its lines. -/
def bare {m : ℕ} (u : List (Letter 0)) (s : ℝ) : ℝ :=
  ∫ β in posT m, expRest (massRate u ![] β) (massCoeff u ![] β) s

theorem total_pos_of {m : ℕ} [NeZero m] {β : Fin m → ℝ} (h : β ∈ posT m) : total β ≠ 0 :=
  (Finset.sum_pos (fun i _ => h i) ⟨0, Finset.mem_univ _⟩).ne'

/-- **An inner loop with two lines**: the weight is `c` times the vertex weight. -/
theorem vertex_integral {D : InnerData} {S : Data} (h : InnerTerm D S)
    (σ : Fin 2 ⊕ Fin 3 ≃ Fin 5) {c : ℤ}
    (hb : D.block = [σ (.inl 0), σ (.inl 1)]) (ho : D.outer = fun i => [σ (.inr i)])
    (hp : D.parts = [([(2 * c, [1])], massTable D.word)]) (hu : D.word ∈ loopWords 0 1)
    {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫ α in posT 5, pieceOne (only S 1) s (a, α) =
      Real.exp (-a) / a / s * (c * bare (m := 3) D.word s) := by
  obtain ⟨-, e1⟩ := block_product σ (verBlock_integral ha).1
    (noneRest_integrable 1 (.inl rfl) D.word hu s hs.le)
  have e : ∀ α ∈ posT 5, pieceOne (only S 1) s (a, α) = Real.exp (-a) / s * c *
      (verBlock a (fun i => α (σ (.inl i))) *
        expRest (massRate D.word ![] fun i => α (σ (.inr i)))
          (massCoeff D.word ![] fun i => α (σ (.inr i))) s) := by
    intro α hα
    have ht : D.top a α = a + (α (σ (.inl 0)) + α (σ (.inl 1))) := by
      simp [InnerData.top, hb]
    have hT : 0 < D.top a α := by
      rw [ht]
      have := hα (σ (.inl 0))
      have := hα (σ (.inl 1))
      linarith
    have hr : D.rest α = fun i => α (σ (.inr i)) := by
      funext i
      simp [InnerData.rest, ho]
    have hS : total (D.rest α) ≠ 0 := by
      rw [hr]
      exact total_pos_of fun i => hα _
    rw [piece_inner h hT.ne' hS hs, hp, hr, mass_loopPart]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Sparse.val_cons,
      Sparse.val_nil, InnerData.six, List.prod_cons, List.prod_nil, verBlock, ← ht]
    push_cast
    field_simp
    ring
  rw [setIntegral_congr_fun (measurableSet_posT 5) e, integral_const_mul, e1,
    (verBlock_integral ha).2, bare]
  ring

/-- **An inner loop with one line**: a self-energy without the insertion. -/
theorem self_integral {D : InnerData} {S : Data} (h : InnerTerm D S)
    (σ : Fin 1 ⊕ Fin 4 ≃ Fin 5) (j : Fin 3) {v : List (Letter 0)}
    (hb : D.block = [σ (.inl 0)])
    (ho : ∀ α : Fin 5 → ℝ, D.rest α = merged j.succ j fun i => α (σ (.inr i)))
    (hp : D.parts = [([(-4, []), (2, [0, 1])],
      mapTable (joinLine (Fin.castLE (by norm_num) j)) (massTable v)),
      ([(2, [0, 1])], cutTable (Fin.castLE (by norm_num) j) (massTable D.word))])
    (hc : ∀ i : Fin 9, (i : ℕ) < 6 →
      massExt v i = massExt D.word (joinLine (Fin.castLE (by norm_num) j) i))
    (hv : v ∈ loopWords 0 2)
    {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hd : LineDeriv j (loopPart D.word (massTable D.word) ![] s)
      (loopPart D.word (cutTable (Fin.castLE (by norm_num) j) (massTable D.word)) ![] s)) :
    ∫ α in posT 5, pieceOne (only S 1) s (a, α) =
      Real.exp (-a) / a / s * (-3 * bare (m := 4) v s - bare (m := 3) D.word s) := by
  obtain ⟨-, e1⟩ := self_term σ (markBlock_integral ha).1 (waveBlock_integral ha).1
    (noneRest_integrable 2 (.inr rfl) v hv s hs.le) hd j.succ
  have hrows : ∀ r ∈ massTable v, r.2.length ≤ 2 ∧ ∀ p ∈ r.2, (p.1 : ℕ) < 4 ∧ (p.2 : ℕ) < 4 :=
    fun r hr => ⟨((massTable_double v hv).2.2 r hr).1, ((massTable_double v hv).2.2 r hr).2.2⟩
  have e : ∀ α ∈ posT 5, pieceOne (only S 1) s (a, α) = Real.exp (-a) / s *
      (markBlock a (fun i => α (σ (.inl i))) *
        expRest (massRate v ![] fun i => α (σ (.inr i)))
          (massCoeff v ![] fun i => α (σ (.inr i))) s +
        waveBlock a (fun i => α (σ (.inl i))) *
          loopPart D.word (cutTable (Fin.castLE (by norm_num) j) (massTable D.word)) ![] s
            (merged j.succ j fun i => α (σ (.inr i)))) := by
    intro α hα
    have ht : D.top a α = a + α (σ (.inl 0)) := by simp [InnerData.top, hb]
    have hT : 0 < D.top a α := by
      rw [ht]
      have := hα (σ (.inl 0))
      linarith
    have hS : total (D.rest α) ≠ 0 := by
      rw [ho]
      exact total_pos_of (merged_mem fun i => hα _)
    rw [piece_inner h hT.ne' hS hs, hp, ho]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [merged_loop hc hrows, ← mass_loopPart]
    simp only [Sparse.val_cons, List.map_cons, List.map_nil,
      Sparse.val_nil, InnerData.six, List.prod_cons, List.prod_nil, markBlock, waveBlock, ← ht]
    push_cast
    field_simp
    ring
  rw [setIntegral_congr_fun (measurableSet_posT 5) e, integral_const_mul, e1,
    (markBlock_integral ha).2, (waveBlock_integral ha).2]
  simp only [bare, mass_loopPart]
  ring

/-- The two words with one insertion have derivatives in the parameters of their lines. -/
theorem line_deriv {u : List (Letter 0)} (hu : u ∈ loopWords 0 1) (j : Fin 3) {s : ℝ}
    (hs : 0 < s) : LineDeriv j (loopPart u (massTable u) ![] s)
      (loopPart u (cutTable (Fin.castLE (by norm_num) j) (massTable u)) ![] s) :=
  loopPart_lineDeriv u (by norm_num) (by norm_num) (by norm_num) (fits_mass_none u hu)
    (fun i => i.elim0) hs j

/-! ### The twelve terms -/

/-- The lines of term 1 of the table `00113`: first the inner lines. -/
def lines00113 : Fin 1 ⊕ Fin 4 ≃ Fin 5 where
  toFun := Sum.elim ![2] ![0, 1, 3, 4]
  invFun := ![.inr 0, .inr 1, .inl 0, .inr 2, .inr 3]
  left_inv := by decide
  right_inv := by decide

theorem sum00113 {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫ α in posT 5, pieceOne (only M00113.data 1) s (a, α) = Real.exp (-a) / a / s *
      (-3 * bare (m := 4) [.leg, .mass, .mass] s - bare (m := 3) [.leg, .mass] s) :=
  self_integral term00113 lines00113 1 rfl
    (fun α => by
      funext i
      fin_cases i <;> simp [inner00113, InnerData.rest, merged, lines00113, Fin.succAbove])
    rfl (by decide +kernel) (by decide +kernel) ha hs
    (line_deriv (by decide +kernel) _ hs)

/-- The lines of term 1 of the table `00131`: first the inner lines. -/
def lines00131 : Fin 2 ⊕ Fin 3 ≃ Fin 5 where
  toFun := Sum.elim ![2, 3] ![0, 1, 4]
  invFun := ![.inr 0, .inr 1, .inl 0, .inl 1, .inr 2]
  left_inv := by decide
  right_inv := by decide

theorem sum00131 {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫ α in posT 5, pieceOne (only M00131.data 1) s (a, α) =
      Real.exp (-a) / a / s * (4 * bare (m := 3) [.leg, .mass] s) := by
  have h := vertex_integral term00131 lines00131 (c := 4) rfl
    (by funext i; fin_cases i <;> rfl) rfl (by decide +kernel) ha hs
  exact_mod_cast h

/-- The lines of term 1 of the table `00311`: first the inner lines. -/
def lines00311 : Fin 1 ⊕ Fin 4 ≃ Fin 5 where
  toFun := Sum.elim ![3] ![0, 1, 2, 4]
  invFun := ![.inr 0, .inr 1, .inr 2, .inl 0, .inr 3]
  left_inv := by decide
  right_inv := by decide

theorem sum00311 {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫ α in posT 5, pieceOne (only M00311.data 1) s (a, α) = Real.exp (-a) / a / s *
      (-3 * bare (m := 4) [.leg, .mass, .mass] s - bare (m := 3) [.leg, .mass] s) :=
  self_integral term00311 lines00311 2 rfl
    (fun α => by
      funext i
      fin_cases i <;> simp [inner00311, InnerData.rest, merged, lines00311, Fin.succAbove])
    rfl (by decide +kernel) (by decide +kernel) ha hs
    (line_deriv (by decide +kernel) _ hs)

/-- The lines of term 1 of the table `01013`: first the inner lines. -/
def lines01013 : Fin 2 ⊕ Fin 3 ≃ Fin 5 where
  toFun := Sum.elim ![1, 2] ![0, 3, 4]
  invFun := ![.inr 0, .inl 0, .inl 1, .inr 1, .inr 2]
  left_inv := by decide
  right_inv := by decide

theorem sum01013 {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫ α in posT 5, pieceOne (only M01013.data 1) s (a, α) =
      Real.exp (-a) / a / s * (1 * bare (m := 3) [.leg, .mass] s) := by
  have h := vertex_integral term01013 lines01013 (c := 1) rfl
    (by funext i; fin_cases i <;> rfl) rfl (by decide +kernel) ha hs
  exact_mod_cast h

/-- The lines of term 1 of the table `01031`: first the inner lines. -/
def lines01031 : Fin 2 ⊕ Fin 3 ≃ Fin 5 where
  toFun := Sum.elim ![4, 0] ![1, 2, 3]
  invFun := ![.inl 1, .inr 0, .inr 1, .inr 2, .inl 0]
  left_inv := by decide
  right_inv := by decide

theorem sum01031 {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫ α in posT 5, pieceOne (only M01031.data 1) s (a, α) =
      Real.exp (-a) / a / s * (1 * bare (m := 3) [.leg, .mass] s) := by
  have h := vertex_integral term01031 lines01031 (c := 1) rfl
    (by funext i; fin_cases i <;> rfl) rfl (by decide +kernel) ha hs
  exact_mod_cast h

/-- The lines of term 1 of the table `01103`: first the inner lines. -/
def lines01103 : Fin 1 ⊕ Fin 4 ≃ Fin 5 where
  toFun := Sum.elim ![1] ![0, 2, 3, 4]
  invFun := ![.inr 0, .inl 0, .inr 1, .inr 2, .inr 3]
  left_inv := by decide
  right_inv := by decide

theorem sum01103 {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫ α in posT 5, pieceOne (only M01103.data 1) s (a, α) = Real.exp (-a) / a / s *
      (-3 * bare (m := 4) [.mass, .leg, .mass] s - bare (m := 3) [.leg, .mass] s) :=
  self_integral term01103 lines01103 0 rfl
    (fun α => by
      funext i
      fin_cases i <;> simp [inner01103, InnerData.rest, merged, lines01103, Fin.succAbove])
    rfl (by decide +kernel) (by decide +kernel) ha hs
    (line_deriv (by decide +kernel) _ hs)

/-- The lines of term 1 of the table `01130`: first the inner lines. -/
def lines01130 : Fin 1 ⊕ Fin 4 ≃ Fin 5 where
  toFun := Sum.elim ![1] ![0, 2, 3, 4]
  invFun := ![.inr 0, .inl 0, .inr 1, .inr 2, .inr 3]
  left_inv := by decide
  right_inv := by decide

theorem sum01130 {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫ α in posT 5, pieceOne (only M01130.data 1) s (a, α) = Real.exp (-a) / a / s *
      (-3 * bare (m := 4) [.mass, .mass, .leg] s - bare (m := 3) [.mass, .leg] s) :=
  self_integral term01130 lines01130 0 rfl
    (fun α => by
      funext i
      fin_cases i <;> simp [inner01130, InnerData.rest, merged, lines01130, Fin.succAbove])
    rfl (by decide +kernel) (by decide +kernel) ha hs
    (line_deriv (by decide +kernel) _ hs)

/-- The lines of term 1 of the table `01301`: first the inner lines. -/
def lines01301 : Fin 2 ⊕ Fin 3 ≃ Fin 5 where
  toFun := Sum.elim ![4, 0] ![1, 2, 3]
  invFun := ![.inl 1, .inr 0, .inr 1, .inr 2, .inl 0]
  left_inv := by decide
  right_inv := by decide

theorem sum01301 {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫ α in posT 5, pieceOne (only M01301.data 1) s (a, α) =
      Real.exp (-a) / a / s * (1 * bare (m := 3) [.mass, .leg] s) := by
  have h := vertex_integral term01301 lines01301 (c := 1) rfl
    (by funext i; fin_cases i <;> rfl) rfl (by decide +kernel) ha hs
  exact_mod_cast h

/-- The lines of term 1 of the table `01310`: first the inner lines. -/
def lines01310 : Fin 2 ⊕ Fin 3 ≃ Fin 5 where
  toFun := Sum.elim ![1, 2] ![0, 3, 4]
  invFun := ![.inr 0, .inl 0, .inl 1, .inr 1, .inr 2]
  left_inv := by decide
  right_inv := by decide

theorem sum01310 {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫ α in posT 5, pieceOne (only M01310.data 1) s (a, α) =
      Real.exp (-a) / a / s * (4 * bare (m := 3) [.mass, .leg] s) := by
  have h := vertex_integral term01310 lines01310 (c := 4) rfl
    (by funext i; fin_cases i <;> rfl) rfl (by decide +kernel) ha hs
  exact_mod_cast h

/-- The lines of term 1 of the table `03011`: first the inner lines. -/
def lines03011 : Fin 1 ⊕ Fin 4 ≃ Fin 5 where
  toFun := Sum.elim ![3] ![0, 1, 2, 4]
  invFun := ![.inr 0, .inr 1, .inr 2, .inl 0, .inr 3]
  left_inv := by decide
  right_inv := by decide

theorem sum03011 {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫ α in posT 5, pieceOne (only M03011.data 1) s (a, α) = Real.exp (-a) / a / s *
      (-3 * bare (m := 4) [.mass, .leg, .mass] s - bare (m := 3) [.mass, .leg] s) :=
  self_integral term03011 lines03011 2 rfl
    (fun α => by
      funext i
      fin_cases i <;> simp [inner03011, InnerData.rest, merged, lines03011, Fin.succAbove])
    rfl (by decide +kernel) (by decide +kernel) ha hs
    (line_deriv (by decide +kernel) _ hs)

/-- The lines of term 1 of the table `03101`: first the inner lines. -/
def lines03101 : Fin 2 ⊕ Fin 3 ≃ Fin 5 where
  toFun := Sum.elim ![2, 3] ![0, 1, 4]
  invFun := ![.inr 0, .inr 1, .inl 0, .inl 1, .inr 2]
  left_inv := by decide
  right_inv := by decide

theorem sum03101 {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫ α in posT 5, pieceOne (only M03101.data 1) s (a, α) =
      Real.exp (-a) / a / s * (1 * bare (m := 3) [.mass, .leg] s) := by
  have h := vertex_integral term03101 lines03101 (c := 1) rfl
    (by funext i; fin_cases i <;> rfl) rfl (by decide +kernel) ha hs
  exact_mod_cast h

/-- The lines of term 1 of the table `03110`: first the inner lines. -/
def lines03110 : Fin 1 ⊕ Fin 4 ≃ Fin 5 where
  toFun := Sum.elim ![2] ![0, 1, 3, 4]
  invFun := ![.inr 0, .inr 1, .inl 0, .inr 2, .inr 3]
  left_inv := by decide
  right_inv := by decide

theorem sum03110 {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫ α in posT 5, pieceOne (only M03110.data 1) s (a, α) = Real.exp (-a) / a / s *
      (-3 * bare (m := 4) [.mass, .mass, .leg] s - bare (m := 3) [.mass, .leg] s) :=
  self_integral term03110 lines03110 1 rfl
    (fun α => by
      funext i
      fin_cases i <;> simp [inner03110, InnerData.rest, merged, lines03110, Fin.succAbove])
    rfl (by decide +kernel) (by decide +kernel) ha hs
    (line_deriv (by decide +kernel) _ hs)

/-! ### The sum -/

theorem words_single : loopWords 0 1 = ([[.mass, .leg], [.leg, .mass]] : List _).toFinset := by
  decide +kernel

theorem words_double : loopWords 0 2 =
    ([[.mass, .mass, .leg], [.mass, .leg, .mass], [.leg, .mass, .mass]] : List _).toFinset := by
  decide +kernel

theorem words_one : loopWords 1 1 = ([
    M00113.word, M00131.word, M00311.word, M01013.word, M01031.word, M01103.word,
    M01130.word, M01301.word, M01310.word, M03011.word, M03101.word, M03110.word] :
    List _).toFinset := by
  decide +kernel

theorem nonePart_bare {r : ℕ} (hr : r = 1 ∨ r = 2) {s : ℝ} (hs : 0 < s) :
    nonePart r s = (-1) ^ r / 3 * (∑ l ∈ loopWords 0 r, bare (m := r + 2) l s) / s := by
  rw [nonePart, integral_const_mul, integral_finsetSum _ fun l hl =>
    noneRest_integrable r hr l hl s hs.le]
  rfl

/-- **The subtraction terms with one photon add up to the singular part.** -/
theorem subtractOne : SubtractOne oneTable := by
  intro a ha s hs
  have n1 := nonePart_bare (.inl rfl) hs
  have n2 := nonePart_bare (.inr rfl) hs
  rw [words_single, List.sum_toFinset _ (by decide +kernel)] at n1
  rw [words_double, List.sum_toFinset _ (by decide +kernel)] at n2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at n1 n2
  rw [words_one, List.sum_toFinset _ (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show oneTable M00113.word = M00113.data from rfl, sum00113 ha hs]
  rw [show oneTable M00131.word = M00131.data from rfl, sum00131 ha hs]
  rw [show oneTable M00311.word = M00311.data from rfl, sum00311 ha hs]
  rw [show oneTable M01013.word = M01013.data from rfl, sum01013 ha hs]
  rw [show oneTable M01031.word = M01031.data from rfl, sum01031 ha hs]
  rw [show oneTable M01103.word = M01103.data from rfl, sum01103 ha hs]
  rw [show oneTable M01130.word = M01130.data from rfl, sum01130 ha hs]
  rw [show oneTable M01301.word = M01301.data from rfl, sum01301 ha hs]
  rw [show oneTable M01310.word = M01310.data from rfl, sum01310 ha hs]
  rw [show oneTable M03011.word = M03011.data from rfl, sum03011 ha hs]
  rw [show oneTable M03101.word = M03101.data from rfl, sum03101 ha hs]
  rw [show oneTable M03110.word = M03110.data from rfl, sum03110 ha hs]
  rw [n1, n2, singular]
  field_simp
  ring

end

end QED.FourLoop.QuenchedLoop.Electron
end
