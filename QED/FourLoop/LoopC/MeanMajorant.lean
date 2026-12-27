/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LinkTerms
public import QED.FourLoop.LoopC.MeanLoop
public import QED.FourLoop.LoopC.MeanModelSum
public import QED.FourLoop.LoopC.MeanOuter

/-!
# Group IV(c): the bound of the mean of each product

* `frac_eq`: a product is the quotient of the closed loop times the inverse lines of the open line;
* `growth`: the powers of the momenta and of `t` that the bound has to spare;
* `plain_le`: the bound of a product if `k₁` or `k₃` is not small;
* `gain_le`: the bound of the mean over `l` and `-l` if both are small;
* `meanBound`: **the mean of each product has an integrable bound**, uniform near `d = 4` and near
  the loop mass `M > 1/2`.
-/

@[expose] public section

open MeasureTheory Filter Topology QED.DimReg QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopC

open QED.FourLoop.LoopB.Link (lenAt lenAt_nonneg pathElec loopFac slack loopFac_nonneg)

variable {τ : List (Factor Mom) × Term}

/-! ### The lines of a product -/

/-- The product of the lines of the closed loop and of the open line. -/
theorem prod_lines_eq (h : IsTerm τ) (M : ℝ) (x : Point) :
    ∏ a, (formU M).lineAt (gramAt path 2 x) a ^ powers τ a =
      (∏ i, lineS M x 1 (loopLine i) ^ loopPow τ i) *
        ∏ i, lineS M x 1 (outLine i) ^ τ.2.den.count (outLine i).val := by
  have e1 : ∏ a, (formU M).lineAt (gramAt path 2 x) a ^ powers τ a =
      ∏ i : Fin 13, lineS M x 1 i ^ τ.2.den.count i.val := by
    have h1 := Finset.prod_subset (Finset.subset_univ (Finset.univ.map linesU))
      (f := fun a => (formU M).lineAt (gramAt path 2 x) a ^ powers τ a) fun a _ ha => by
        rw [powers_off h a fun ⟨i, hi⟩ => ha (Finset.mem_map.2 ⟨i, Finset.mem_univ i, hi⟩),
          pow_zero]
    rw [← h1, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [lineS_one]
    rfl
  rw [e1]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, loopLine, outLine, loopPow]
  simp
  ring

theorem frac_eq (h : IsTerm τ) (d M : ℝ) (x : Point) : frac d M (gramAt path 2 x) τ =
    τ.2.coef * loopQ d M (loopPow τ) τ.1 τ.2.word x 1 /
      ∏ i, lineS M x 1 (outLine i) ^ τ.2.den.count (outLine i).val := by
  rw [frac, prod_lines_eq h, numer, loopQ, dotS_one, mul_div_assoc', div_div]

theorem lineS_out_reflect (M : ℝ) (x : Point) (i : Fin 10) :
    lineS M (reflect 2 x) 1 (outLine i) = lineS M x 1 (outLine i) := by
  have h0 : coefC (outLine i) 2 = 0 := by revert i; decide
  simp only [lineS, compS_one, compAt_reflect x h0]

theorem outInv_reflect (M : ℝ) (x : Point) : outInv M (reflect 2 x) τ = outInv M x τ := by
  simp only [outInv, lineS_out_reflect]

theorem outInv_nonneg (M : ℝ) (x : Point) : 0 ≤ outInv M x τ :=
  Finset.prod_nonneg fun i _ => by positivity

/-- The mean from the closed loop and the inverse lines of the open line. -/
theorem norm_mean_eq (h : IsTerm τ) (d M : ℝ) (x : Point) : ‖mean d M τ x‖ =
    |(τ.2.coef : ℝ)| / 2 * (‖loopQ d M (loopPow τ) τ.1 τ.2.word x 1 +
      loopQ d M (loopPow τ) τ.1 τ.2.word (reflect 2 x) 1‖ * outInv M x τ) := by
  have e : mean d M τ x = τ.2.coef / 2 * ((loopQ d M (loopPow τ) τ.1 τ.2.word x 1 +
      loopQ d M (loopPow τ) τ.1 τ.2.word (reflect 2 x) 1) *
        (∏ i, lineS M x 1 (outLine i) ^ τ.2.den.count (outLine i).val)⁻¹) := by
    rw [mean, frac_eq h, frac_eq h]
    simp only [lineS_out_reflect]
    ring
  rw [e, norm_mul, norm_mul, norm_div, norm_inv, norm_prod, Complex.norm_two,
    Complex.norm_intCast, outInv, ← Finset.prod_inv_distrib]
  simp only [norm_pow, inv_pow]

/-! ### The bounds -/

/-- The growth that is left over. -/
noncomputable def growth (k : Fin 4 → Fin 4 → ℝ) (t : ℝ) : ℝ :=
  (∏ i, (1 + ‖k i‖) ^ spare) * (1 + t) ^ spare

/-- The sum of the products over all lists of choices. -/
noncomputable def total (τ : List (Factor Mom) × Term) (k : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ((families (rawOf τ) (loopPow τ)).map (prodSum k 0)).sum

theorem prodSum_le_total {f : List (List Size)} (hf : f ∈ families (rawOf τ) (loopPow τ))
    (k : Fin 4 → Fin 4 → ℝ) : prodSum k 0 f ≤ total τ k :=
  List.single_le_sum (fun x hx => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
    exact prodSum_nonneg k g 0) _ (List.mem_map_of_mem hf)

theorem total_nonneg (k : Fin 4 → Fin 4 → ℝ) : 0 ≤ total τ k :=
  List.sum_nonneg fun x hx => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
    exact prodSum_nonneg k g 0

theorem integrable_total (h : IsTerm τ) : Integrable (total τ) := by
  have key : ∀ L : List (List (List Size)), (∀ f ∈ L, f ∈ families (rawOf τ) (loopPow τ)) →
      Integrable fun k => (L.map (prodSum k 0)).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      simp only [List.map_cons, List.sum_cons]
      exact (integrable_prodSum h (hL f (by simp))).add (ih fun g hg => hL g (by simp [hg]))
  exact key _ fun _ hf => hf

/-- The product of the sums of factors of a list of choices as in `families`. -/
theorem prodSum_nine (k : Fin 4 → Fin 4 → ℝ) (R : Fin 6 → Raw) (A B : List Size) (a b c : ℕ) :
    prodSum k 0 (A :: B :: ([(R 2).sizes, (R 3).sizes, (R 4).sizes, (R 5).sizes] ++
      [[.large a], [.large b], [.large c]])) =
      (sumFac A (k 0) * (sumFac B (k 1) * (sumFac (R 2).sizes (outMom 2 k) *
        (sumFac (R 3).sizes (outMom 3 k) * (sumFac (R 4).sizes (outMom 4 k) *
          sumFac (R 5).sizes (outMom 5 k)))))) *
        (loopFac a (k 2) * (loopFac b (k 0 + k 2) * loopFac c (k 1 + k 2))) := by
  have e (h : Fin 9) (v : Fin 4 → ℝ) (hv : (![k 0, k 1, k 1 - k 0, k 3, k 0 + k 3, k 1 + k 3, k 2,
      k 0 + k 2, k 1 + k 2] : Fin 9 → Fin 4 → ℝ) h = v) : momC h k = v := (momC_eq h k).trans hv
  have s (u : ℕ) (v : Fin 4 → ℝ) : sumFac [.large u] v = loopFac u v := by
    simp [sumFac, Size.fac]
  simp only [List.cons_append, List.nil_append, prodSum]
  rw [e (Fin.ofNat 9 0) (k 0) rfl, e (Fin.ofNat 9 (0 + 1)) (k 1) rfl,
    e (Fin.ofNat 9 (0 + 1 + 1)) (outMom 2 k) rfl, e (Fin.ofNat 9 (0 + 1 + 1 + 1)) (outMom 3 k) rfl,
    e (Fin.ofNat 9 (0 + 1 + 1 + 1 + 1)) (outMom 4 k) rfl,
    e (Fin.ofNat 9 (0 + 1 + 1 + 1 + 1 + 1)) (outMom 5 k) rfl,
    e (Fin.ofNat 9 (0 + 1 + 1 + 1 + 1 + 1 + 1)) (k 2) rfl,
    e (Fin.ofNat 9 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) (k 0 + k 2) rfl,
    e (Fin.ofNat 9 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) (k 1 + k 2) rfl, s, s, s]
  ring

/-- The growth of `k₁`, `k₃` and `r`. -/
theorem growth_split (k : Fin 4 → Fin 4 → ℝ) (t : ℝ) : growth k t =
    ((1 + ‖k 0‖) ^ spare * (1 + ‖k 1‖) ^ spare * (1 + ‖k 3‖) ^ spare) *
      ((1 + ‖k 2‖) ^ spare * (1 + t) ^ spare) := by
  rw [growth, Fin.prod_univ_four]
  ring

theorem spare_le (v : Fin 4 → ℝ) : (1 + ‖v‖) ^ spare ≤ (1 + ‖v‖) ^ slack :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg v]) (by norm_num [spare, slack])

/-- The factors of the open line, for all choices at `k₁` and `k₃`. -/
theorem exists_open (F : Facts τ) : ∃ C, 0 ≤ C ∧ ∀ (k : Fin 4 → Fin 4 → ℝ),
    (∀ h, outMom h k ≠ 0) → ∀ (θ θ' : ℝ) (A A' : List Size), 0 ≤ θ → 0 ≤ θ' →
      (θ = 1 ∧ A = (rawOf τ 0).sizes ∨ θ = 1 ∧ 1 ≤ ‖k 0‖ ∧ A = [.large (rawOf τ 0).u] ∨
        θ = 1 ∧ ‖k 0‖ < 1 ∧ A = [.small (rawOf τ 0).s (rawOf τ 0).a] ∨
        θ = ‖k 0‖ ∧ ‖k 0‖ < 1 ∧ A = [.small ((rawOf τ 0).s - 1) (rawOf τ 0).a]) →
      (θ' = 1 ∧ A' = (rawOf τ 1).sizes ∨ θ' = 1 ∧ 1 ≤ ‖k 1‖ ∧ A' = [.large (rawOf τ 1).u] ∨
        θ' = 1 ∧ ‖k 1‖ < 1 ∧ A' = [.small (rawOf τ 1).s (rawOf τ 1).a] ∨
        θ' = ‖k 1‖ ∧ ‖k 1‖ < 1 ∧ A' = [.small ((rawOf τ 1).s - 1) (rawOf τ 1).a]) →
      θ * θ' * ((∏ h, slotVal (rawOf τ h) (outMom h k)) *
        ((1 + ‖k 0‖) ^ spare * (1 + ‖k 1‖) ^ spare * (1 + ‖k 3‖) ^ spare)) ≤
      C * (sumFac A (k 0) * (sumFac A' (k 1) * (sumFac (rawOf τ 2).sizes (outMom 2 k) *
        (sumFac (rawOf τ 3).sizes (outMom 3 k) * (sumFac (rawOf τ 4).sizes (outMom 4 k) *
          sumFac (rawOf τ 5).sizes (outMom 5 k)))))) := by
  choose C hC1 hC hC' using fun h => exists_slotVal_le (rawOf τ h)
  have hC0 (h) : 0 ≤ C h := zero_le_one.trans (hC1 h)
  refine ⟨∏ h, C h, Finset.prod_nonneg fun h _ => hC0 h, fun k hk θ θ' A A' hθ hθ' hA hA' => ?_⟩
  have s0 := hC 0 F.pos.1 (k 0) (hk 0)
  have s1 := hC 1 F.pos.2.1 (k 1) (hk 1)
  have s3 := (hC 3 F.pos.2.2 (k 3) (hk 3)).1
  refine outer_assemble (S := fun h => slotVal (rawOf τ h) (outMom h k)) (C := C)
    (B := fun h => sumFac (rawOf τ h).sizes (outMom h k)) (x := (1 + ‖k 0‖) ^ slack)
    (y := (1 + ‖k 1‖) ^ slack) (z := (1 + ‖k 3‖) ^ slack) (fun h => slotVal_nonneg _ _) hC0
    (fun h => sumFac_nonneg _ _) hθ hθ' (sumFac_nonneg _ _) (by positivity) (by positivity)
    ?_ ?_ (hC' 2 (F.pos_or 2) _ (hk 2)) s3 (hC' 4 (F.pos_or 4) _ (hk 4))
    (hC' 5 (F.pos_or 5) _ (hk 5)) ?_
  · rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, h1, rfl⟩ | ⟨rfl, h1, rfl⟩ | ⟨rfl, h1, rfl⟩
    · rw [one_mul]; exact s0.1
    · rw [one_mul]; exact s0.2.2.2 h1
    · rw [one_mul]; exact s0.2.1 h1
    · exact s0.2.2.1 h1 F.one_le.1
  · rcases hA' with ⟨rfl, rfl⟩ | ⟨rfl, h1, rfl⟩ | ⟨rfl, h1, rfl⟩ | ⟨rfl, h1, rfl⟩
    · rw [one_mul]; exact s1.1
    · rw [one_mul]; exact s1.2.2.2 h1
    · rw [one_mul]; exact s1.2.1 h1
    · exact s1.2.2.1 h1 F.one_le.2
  · have h0 := spare_le (k 0)
    have h1 := spare_le (k 1)
    have h3 := spare_le (k 3)
    gcongr

/-- **A product without the mean**, if `k₁` or `k₃` is not small. -/
theorem plain_le (h : IsTerm τ) {m₀ m : ℝ} (hm₀ : 1 / 2 < m₀) (hm : m₀ ≤ m) : ∃ C, 0 ≤ C ∧
    ∀ (d M : ℝ) (k : Fin 4 → Fin 4 → ℝ) (t : ℝ), |d| ≤ 5 → m₀ ≤ M → M ≤ m → 0 ≤ t →
      (∀ h, outMom h k ≠ 0) → 1 ≤ ‖k 0‖ ∨ 1 ≤ ‖k 1‖ →
        ‖loopQ d M (loopPow τ) τ.1 τ.2.word (k, t) 1‖ * outInv M (k, t) τ * growth k t ≤
          C * total τ k := by
  have F := facts_of_isTerm h
  obtain ⟨hl, -, hq⟩ := words_of_isTerm h
  obtain ⟨C₁, hC₁, h1⟩ := norm_loopQ_one_le hl hq F.loop hm₀ hm
  obtain ⟨C₂, hC₂, h2⟩ := outer_le F
  obtain ⟨C₃, hC₃, h3⟩ := exists_open F
  refine ⟨C₁ * C₂ * C₃, by positivity, fun d M k t hd hM hM' ht hk hk1 => ?_⟩
  have g1 := h1 d M (k, t) hd hM hM'
  have g2 := h2 M (k, t) hk
  set W := weightF 1 (lenAt path (k, t)) τ.2.word with hW
  have hW0 : 0 ≤ W := weightF_nonneg zero_le_one (lenAt_nonneg path _) _
  have hI := outInv_nonneg (τ := τ) M (k, t)
  set S := ∏ h, slotVal (rawOf τ h) (outMom h k) with hS
  have hS0 : 0 ≤ S := Finset.prod_nonneg fun _ _ => slotVal_nonneg _ _
  set P := ∏ i, ((1 + ‖momOf (coefC (loopLine i)) k‖ + |t|) ^ loopPow τ i)⁻¹ with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun _ _ => by positivity
  have g3 : P * ((1 + ‖k 2‖) ^ spare * (1 + t) ^ spare) ≤ loopFac (loopPow τ 0) (k 2) *
      (loopFac (loopPow τ 1) (k 0 + k 2) * loopFac (loopPow τ 2) (k 1 + k 2)) := by
    have := loop_plain_le (loopPow τ) F.five.2 (k 2) (k 0 + k 2) (k 1 + k 2) t ht
    refine le_of_eq_of_le ?_ this
    rw [hP, Fin.prod_univ_three, abs_of_nonneg ht, momOf_coefC, momOf_coefC, momOf_coefC]
    rfl
  set g := (1 + ‖k 0‖) ^ spare * (1 + ‖k 1‖) ^ spare * (1 + ‖k 3‖) ^ spare with hg
  have hg0 : 0 ≤ g := by positivity
  set g' := (1 + ‖k 2‖) ^ spare * (1 + t) ^ spare with hg'
  have hg0' : 0 ≤ g' := by positivity
  set L := loopFac (loopPow τ 0) (k 2) * (loopFac (loopPow τ 1) (k 0 + k 2) *
    loopFac (loopPow τ 2) (k 1 + k 2)) with hL
  have hL0 : 0 ≤ L := mul_nonneg (loopFac_nonneg _ _)
    (mul_nonneg (loopFac_nonneg _ _) (loopFac_nonneg _ _))
  -- the open line for one of the two choices
  have g4 : ∃ f ∈ families (rawOf τ) (loopPow τ), S * g * L ≤ C₃ * prodSum k 0 f := by
    rcases hk1 with hk1 | hk1
    · refine ⟨_, List.mem_cons_self, ?_⟩
      have := h3 k hk 1 1 [.large (rawOf τ 0).u] (rawOf τ 1).sizes zero_le_one zero_le_one
        (.inr (.inl ⟨rfl, hk1, rfl⟩)) (.inl ⟨rfl, rfl⟩)
      rw [one_mul, one_mul] at this
      refine (mul_le_mul_of_nonneg_right this hL0).trans_eq ?_
      rw [prodSum_nine, mul_assoc C₃]
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      have := h3 k hk 1 1 (rawOf τ 0).sizes [.large (rawOf τ 1).u] zero_le_one zero_le_one
        (.inl ⟨rfl, rfl⟩) (.inr (.inl ⟨rfl, hk1, rfl⟩))
      rw [one_mul, one_mul] at this
      refine (mul_le_mul_of_nonneg_right this hL0).trans_eq ?_
      rw [prodSum_nine, mul_assoc C₃]
  obtain ⟨f, hf, g4⟩ := g4
  rw [growth_split]
  calc _ ≤ C₁ * W * P * outInv M (k, t) τ * (g * g') := by gcongr
    _ = C₁ * (W * outInv M (k, t) τ) * g * (P * g') := by ring
    _ ≤ C₁ * (C₂ * S) * g * L := by gcongr
    _ = C₁ * C₂ * (S * g * L) := by ring
    _ ≤ C₁ * C₂ * (C₃ * total τ k) := by
      have := g4.trans (mul_le_mul_of_nonneg_left (prodSum_le_total hf k) hC₃)
      gcongr
    _ = _ := by ring

/-- **The mean of a product**, if `k₁` and `k₃` are small. -/
theorem gain_le (h : IsTerm τ) {m₀ m : ℝ} (hm₀ : 1 / 2 < m₀) (hm : m₀ ≤ m) : ∃ C, 0 ≤ C ∧
    ∀ (d M : ℝ) (k : Fin 4 → Fin 4 → ℝ) (t : ℝ), |d| ≤ 5 → m₀ ≤ M → M ≤ m → 0 ≤ t →
      (∀ h, outMom h k ≠ 0) → ‖k 0‖ < 1 → ‖k 1‖ < 1 →
        ‖loopQ d M (loopPow τ) τ.1 τ.2.word (k, t) 1 + loopQ d M (loopPow τ) τ.1 τ.2.word
          (reflect 2 (k, t)) 1‖ * outInv M (k, t) τ * growth k t ≤ C * total τ k := by
  have F := facts_of_isTerm h
  obtain ⟨hl, hw, hq⟩ := words_of_isTerm h
  obtain ⟨C₁, hC₁, h1⟩ := norm_loopQ_mean_le hl hw hq F.five.1 hm₀ hm
  obtain ⟨C₂, hC₂, h2⟩ := outer_le F
  obtain ⟨C₃, hC₃, h3⟩ := exists_open F
  refine ⟨6 * C₁ * C₂ * C₃, by positivity, fun d M k t hd hM hM' ht hk hk0 hk1 => ?_⟩
  have p0 : 0 < ‖k 0‖ := norm_pos_iff.2 (hk 0)
  have p1 : 0 < ‖k 1‖ := norm_pos_iff.2 (hk 1)
  obtain ⟨⟨a0, a1, -⟩, -⟩ := lens (k, t)
  have a0' : lenAt path (k, t) k₁ ≤ 3 * max ‖k 0‖ ‖k 1‖ :=
    a0.trans (by gcongr; exact le_max_left _ _)
  have a1' : lenAt path (k, t) k₃ ≤ 3 * max ‖k 0‖ ‖k 1‖ :=
    a1.trans (by gcongr; exact le_max_right _ _)
  have m0 : 0 < max ‖k 0‖ ‖k 1‖ := lt_max_of_lt_left p0
  have m1 : max ‖k 0‖ ‖k 1‖ < 1 := max_lt hk0 hk1
  have m2 : max ‖k 0‖ ‖k 1‖ ≤ ‖k 0‖ + ‖k 1‖ := max_le (by linarith) (by linarith)
  have g1 := h1 d M (k, t) (3 * max ‖k 0‖ ‖k 1‖) hd hM hM'
    (by positivity) (by linarith) a0' a1'
  have g2 := h2 M (k, t) hk
  set W := weightF 1 (lenAt path (k, t)) τ.2.word with hW
  have hW0 : 0 ≤ W := weightF_nonneg zero_le_one (lenAt_nonneg path _) _
  have hI := outInv_nonneg (τ := τ) M (k, t)
  set S := ∏ h, slotVal (rawOf τ h) (outMom h k) with hS
  have hS0 : 0 ≤ S := Finset.prod_nonneg fun _ _ => slotVal_nonneg _ _
  set Λ := lenAt path (k, t) lU with hΛ
  have hΛ0 : 0 ≤ Λ := lenAt_nonneg _ _ _
  have hΛ2 : Λ ^ 2 = ∑ μ, k 2 μ ^ 2 + t ^ 2 := lenAt_lU (k, t)
  have b1 : ‖k 2‖ ≤ Λ := by
    refine abs_le_of_sq_le_sq' ?_ hΛ0 |>.2
    rw [hΛ2]
    linarith [LoopB.Link.sq_norm_le_sum (k 2), sq_nonneg t]
  have b2 : t ≤ Λ := by
    refine abs_le_of_sq_le_sq' ?_ hΛ0 |>.2
    rw [hΛ2]
    linarith [Finset.sum_nonneg fun (μ : Fin 4) (_ : μ ∈ Finset.univ) => sq_nonneg (k 2 μ)]
  have g3 := loop_gain_le (a := k 2) ht b1 b2
  set g := (1 + ‖k 0‖) ^ spare * (1 + ‖k 1‖) ^ spare * (1 + ‖k 3‖) ^ spare with hg
  have hg0 : 0 ≤ g := by positivity
  set g' := (1 + ‖k 2‖) ^ spare * (1 + t) ^ spare with hg'
  have hg0' : 0 ≤ g' := by positivity
  set L := loopFac 5 (k 2) with hL
  have hL0 : 0 ≤ L := loopFac_nonneg _ _
  have one (v : Fin 4 → ℝ) : loopFac 0 v = 1 := by simp [loopFac]
  have g4 : ‖k 0‖ * (S * g) * L ≤ C₃ * total τ k := by
    have := h3 k hk ‖k 0‖ 1 [.small ((rawOf τ 0).s - 1) (rawOf τ 0).a]
      [.small (rawOf τ 1).s (rawOf τ 1).a] p0.le zero_le_one
      (.inr (.inr (.inr ⟨rfl, hk0, rfl⟩))) (.inr (.inr (.inl ⟨rfl, hk1, rfl⟩)))
    rw [mul_one] at this
    refine (mul_le_mul_of_nonneg_right this hL0).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (prodSum_le_total
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) k) hC₃)
    rw [prodSum_nine, one, one, mul_one, mul_one, mul_assoc]
  have g5 : ‖k 1‖ * (S * g) * L ≤ C₃ * total τ k := by
    have := h3 k hk 1 ‖k 1‖ [.small (rawOf τ 0).s (rawOf τ 0).a]
      [.small ((rawOf τ 1).s - 1) (rawOf τ 1).a] zero_le_one p1.le
      (.inr (.inr (.inl ⟨rfl, hk0, rfl⟩))) (.inr (.inr (.inr ⟨rfl, hk1, rfl⟩)))
    rw [one_mul] at this
    refine (mul_le_mul_of_nonneg_right this hL0).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (prodSum_le_total
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))) k) hC₃)
    rw [prodSum_nine, one, one, mul_one, mul_one, mul_assoc]
  rw [growth_split]
  calc _ ≤ C₁ * (3 * max ‖k 0‖ ‖k 1‖) * W / (1 + Λ) ^ 6 * outInv M (k, t) τ * (g * g') := by
        gcongr
    _ ≤ C₁ * (3 * (‖k 0‖ + ‖k 1‖)) * W / (1 + Λ) ^ 6 * outInv M (k, t) τ * (g * g') := by
        gcongr
    _ = 3 * C₁ * (‖k 0‖ + ‖k 1‖) * (W * outInv M (k, t) τ) * g * (((1 + Λ) ^ 6)⁻¹ * g') := by
        ring
    _ ≤ 3 * C₁ * (‖k 0‖ + ‖k 1‖) * (C₂ * S) * g * L := by gcongr
    _ = 3 * C₁ * C₂ * (‖k 0‖ * (S * g) * L + ‖k 1‖ * (S * g) * L) := by ring
    _ ≤ 3 * C₁ * C₂ * (C₃ * total τ k + C₃ * total τ k) := by gcongr
    _ = _ := by ring

/-! ### The result -/

theorem ae_outMom_ne_zero : ∀ᵐ k, ∀ h, outMom h k ≠ 0 := by
  filter_upwards [ae_all_iff.2 ae_momOf_ne_zero] with k hk h
  simp only [momOf_coefC] at hk
  fin_cases h
  exacts [hk 0, hk 2, hk 1, hk 3, hk 7, hk 8]

/-- **The mean of each product has an integrable bound**, uniform near `d = 4` and near the loop
mass `M > 1/2`. -/
theorem meanBound {M : ℝ} (hM : 1 / 2 < M) (h : IsTerm τ) : MeanBound M τ := by
  obtain ⟨C₁, hC₁, h1⟩ := plain_le h (m₀ := (1 / 2 + M) / 2) (m := M + 1) (by linarith)
    (by linarith)
  obtain ⟨C₂, hC₂, h2⟩ := gain_le h (m₀ := (1 / 2 + M) / 2) (m := M + 1) (by linarith)
    (by linarith)
  set c := |(τ.2.coef : ℝ)| / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set T : (Fin 4 → Fin 4 → ℝ) → ℝ := fun k =>
    total τ k + total τ (Function.update k 2 (-k 2)) with hT
  have hT0 (k) : 0 ≤ T k := add_nonneg (total_nonneg k) (total_nonneg _)
  have hTi : Integrable T := (integrable_total h).add (integrable_reflect (integrable_total h))
  have hp (k : Fin 4 → Fin 4 → ℝ) : 0 < ∏ i, (1 + ‖k i‖) ^ spare :=
    Finset.prod_pos fun i _ => by positivity
  refine ⟨fun k => c * (C₁ + C₂) * T k / ∏ i, (1 + ‖k i‖) ^ spare, spare, by norm_num [spare],
    (hTi.const_mul (c * (C₁ + C₂))).congr (.of_forall fun k => ?_), ?_⟩
  · exact (div_mul_cancel₀ _ (hp k).ne').symm
  have hz : ∀ᶠ z : ℝ × ℝ in 𝓝 (4, M), |z.1| ≤ 5 ∧ (1 / 2 + M) / 2 ≤ z.2 ∧ z.2 ≤ M + 1 := by
    have e1 : ∀ᶠ d : ℝ in 𝓝 4, |d| ≤ 5 := by
      filter_upwards [Icc_mem_nhds (show (3 : ℝ) < 4 by norm_num) (show (4 : ℝ) < 5 by norm_num)]
        with d hd
      rw [abs_le]
      constructor <;> linarith [hd.1, hd.2]
    have e2 : ∀ᶠ m : ℝ in 𝓝 M, (1 / 2 + M) / 2 ≤ m ∧ m ≤ M + 1 :=
      Icc_mem_nhds (by linarith) (by linarith)
    exact (e1.prod_inl_nhds M).and (e2.prod_inr_nhds 4)
  filter_upwards [hz] with z ⟨hd, hz1, hz2⟩
  filter_upwards [ae_outMom_ne_zero] with k hk t ht
  have hg : 0 < growth k t := mul_pos (hp k) (by positivity)
  have key : ‖loopQ z.1 z.2 (loopPow τ) τ.1 τ.2.word (k, t) 1 + loopQ z.1 z.2 (loopPow τ) τ.1
      τ.2.word (reflect 2 (k, t)) 1‖ * outInv z.2 (k, t) τ * growth k t ≤ (C₁ + C₂) * T k := by
    have t1 := total_nonneg (τ := τ) k
    have t2 := total_nonneg (τ := τ) (Function.update k 2 (-k 2))
    by_cases hs : ‖k 0‖ < 1 ∧ ‖k 1‖ < 1
    · refine (h2 z.1 z.2 k t hd hz1 hz2 ht hk hs.1 hs.2).trans ?_
      simp only [hT]
      nlinarith [mul_nonneg hC₁ t1, mul_nonneg hC₁ t2, mul_nonneg hC₂ t2]
    · have hs' : 1 ≤ ‖k 0‖ ∨ 1 ≤ ‖k 1‖ := by
        by_contra hn
        push Not at hn
        exact hs hn
      set k' := Function.update k 2 (-k 2) with hk'
      have e (i : Fin 4) (hi : i ≠ 2) : k' i = k i := Function.update_of_ne hi _ _
      have e2 : k' 2 = -k 2 := Function.update_self _ _ _
      have o (h : Fin 6) : outMom h k' = outMom h k := by
        simp only [outMom, e 0 (by decide), e 1 (by decide), e 3 (by decide)]
      have eg : growth k' t = growth k t := by
        rw [growth_split, growth_split, e 0 (by decide), e 1 (by decide), e 3 (by decide), e2,
          norm_neg]
      have r1 := h1 z.1 z.2 k t hd hz1 hz2 ht hk hs'
      have r2 := h1 z.1 z.2 k' t hd hz1 hz2 ht (fun h => by rw [o]; exact hk h)
        (by rwa [e 0 (by decide), e 1 (by decide)])
      have ei : outInv z.2 (k', t) τ = outInv z.2 (k, t) τ := outInv_reflect z.2 (k, t)
      rw [ei, eg] at r2
      have hI := outInv_nonneg (τ := τ) z.2 (k, t)
      calc _ ≤ (‖loopQ z.1 z.2 (loopPow τ) τ.1 τ.2.word (k, t) 1‖ +
            ‖loopQ z.1 z.2 (loopPow τ) τ.1 τ.2.word (k', t) 1‖) * outInv z.2 (k, t) τ *
              growth k t := by
            gcongr
            exact norm_add_le _ _
        _ ≤ C₁ * total τ k + C₁ * total τ k' := by linarith
        _ ≤ _ := by
          simp only [hT]
          nlinarith [mul_nonneg hC₂ t1, mul_nonneg hC₂ t2]
  have e3 : c * (C₁ + C₂) * T k / (∏ i, (1 + ‖k i‖) ^ spare) * (1 + t) ^ (-spare) =
      c * ((C₁ + C₂) * T k) / growth k t := by
    rw [growth, Real.rpow_neg (by linarith)]
    field_simp
  change _ ≤ c * (C₁ + C₂) * T k / (∏ i, (1 + ‖k i‖) ^ spare) * (1 + t) ^ (-spare)
  rw [e3, norm_mean_eq h, le_div_iff₀ hg, mul_assoc]
  exact mul_le_mul_of_nonneg_left key hc0

end QED.FourLoop.LoopC

end
