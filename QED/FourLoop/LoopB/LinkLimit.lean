/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DimValue
public import QED.FourLoop.LoopB.LinkTerms
public import QED.FourLoop.SetFour.LoopFactsB
public import QED.FourLoop.SetFour.LoopGroupB
public import QED.FourLoop.SetThree.Num.SectorSlope

/-!
# Group IV(b): the limit of the subtracted combination of values

* `exists_base`: the lines of a product contain a base;
* `wordValueX_eq_integral`: the value of a product is its integral, for `d` near `4`;
* `tendsto_wordValueX`: the value of each product tends to its integral at `d = 4`, jointly in the
  dimension and in the loop mass;
* `tendsto_subAt_integral`: **the subtracted combination of values tends to the integral** of the
  integrand over sixteen dimensions;
* `loopValue_one`: the function of the loop mass at `M = 1` is the coefficient of the group;
* `exists_abs_loopValue_le`: it is at most a constant over the mass for a heavy loop.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.SetThree.Num (Dims toFour toFour_dims irr_of_dims)
open QED.OrderNine QED.OrderNine.Campaign

namespace QED.FourLoop.LoopB.Link

variable {E : Fin 3} {w : Fin 27} {n : Fin 15 → ℕ} {s : List (Factor Mom)} {M : ℝ}

/-- The lines `0`, `2`, one of `3`, `11` and one of `6, …, 10` are a base. -/
theorem isBase_lines (E : Fin 3) (q : Fin 2) (i : Fin 6) (hi : i ≠ 5) :
    IsBase (loopPart (vecX E)) ![0, 2, ![3, 11] q, Fin.natAdd 6 i] := by
  have key : ∀ (E : Fin 3) (q : Fin 2) (i : Fin 6), i ≠ 5 → (of fun a j : Fin 4 =>
      lineCoef E ((![0, 2, ![3, 11] q, Fin.natAdd 6 i] : Fin 4 → Fin 12) a) j.castSucc).det ≠ 0 :=
    by
    decide +kernel
  have h1 := Int.cast_ne_zero (α := ℝ).2 (key E q i hi)
  have h2 := RingHom.map_det (Int.castRingHom ℝ) (of fun a j : Fin 4 =>
      lineCoef E ((![0, 2, ![3, 11] q, Fin.natAdd 6 i] : Fin 4 → Fin 12) a) j.castSucc)
  exact fun h3 => h1 (h2.trans h3)

/-- The lines of a product contain a base. -/
theorem exists_base (h : IsTerm E w n s) : ∃ b : Fin 4 → Fin 12,
    IsBase (loopPart (vecX E)) b ∧ ∀ a, 0 < n (linesX (b a)) := by
  obtain ⟨ph, hf⟩ := fit_of_isTerm h
  obtain ⟨h0, -, h2, h3, -, -⟩ := hf.outer
  have hleft : (∃ i, i ≠ 5 ∧ leftPow E n s i ≠ 0) ∧ (ph = false → leftPow E n s 5 ≠ 0) := by
    have k1 : ∀ E, ∀ u ∈ loopPows E, ∃ i, i ≠ 5 ∧ u i ≠ 0 := by decide +kernel
    have k2 : ∀ u ∈ massPows, (∃ i, i ≠ 5 ∧ u i ≠ 0) ∧ u 5 ≠ 0 := by decide +kernel
    have h4 := hf.left
    split_ifs at h4 with h5 h6
    · exact ⟨k1 E _ h4, fun h6 => absurd h5 (by simp [h6])⟩
    · exact ⟨(k2 _ h4).1, fun _ => (k2 _ h4).2⟩
    · simp at h4
  have hpos (i : Fin 6) (hi : leftPow E n s i ≠ 0) : 0 < n (linesX (Fin.natAdd 6 i)) := by
    unfold leftPow at hi
    omega
  obtain ⟨⟨i, hi, hi0⟩, hp⟩ := hleft
  have e0 : linesX 0 = 0 := by decide
  have e2 : linesX 2 = 2 := by decide
  have e3 : linesX 3 = 3 := by decide
  have e11 : linesX 11 = linesX (Fin.natAdd 6 (5 : Fin 6)) := by decide
  cases ph
  · refine ⟨_, isBase_lines E 1 i hi, fun a => ?_⟩
    fin_cases a
    · exact (e0 ▸ h0 ▸ one_pos : 0 < n (linesX 0))
    · exact (e2 ▸ h2 ▸ one_pos : 0 < n (linesX 2))
    · exact (e11 ▸ hpos 5 (hp rfl) : 0 < n (linesX 11))
    · exact hpos i hi0
  · refine ⟨_, isBase_lines E 0 i hi, fun a => ?_⟩
    simp only [ite_true] at h3
    fin_cases a
    · exact (e0 ▸ h0 ▸ one_pos : 0 < n (linesX 0))
    · exact (e2 ▸ h2 ▸ one_pos : 0 < n (linesX 2))
    · exact (e3 ▸ h3 ▸ one_pos : 0 < n (linesX 3))
    · exact hpos i hi0

/-- The value of a product is its integral. -/
theorem wordValueX_eq_integral (hM : 1 / 2 < M) (h : IsTerm E w n s) {d : ℝ} (hd : d ∈ Dims)
    (h1 : Integrable (fun x => wordFrac E w d M n (gramAt 0 2 x) s) (dimMeasure d 2))
    (h2 : Integrable (fun x => ‖numer E w (d : ℂ) (M : ℂ) (gramAt pathShift 2 x) s‖ /
        ∏ h, ((formX E M).lineAt (gramAt pathShift 2 x) h).re ^ n h) (dimMeasure d 2)) :
    wordValueX E w d M n s = ∫ x, wordFrac E w d M n (gramAt 0 2 x) s ∂dimMeasure d 2 := by
  have e (σ) (x : Point) := aeval_numer E w d M (gramAt_symm σ 2 x) (gramAt_ext σ 2 x) s
  have h3 := integral_eq_polyVal (E := formX E M) (g := linesX) (u := vecX E) hd.1
    (onShellX E M) (lineX E M) (symmX E M) (valuedX (irr_of_dims hd) (by linarith) E) 2
    (powers_off h) (exists_base h)
    (numer E w (.C d) (.C M) (gramOf E M fun h => MvPolynomial.X (skip h)) s)
    (σ₀ := 0) measurable_const ⟨0, by simp⟩ (measurable_pathShiftOn {0, 1})
    ⟨1, fun q i => (abs_pathShiftOn_le {0, 1} q i).trans (by norm_num)⟩
  simp only [e] at h3
  refine h3 ?_ h1 ?_ h2
  · exact .of_forall fun x a ha => by
      by_cases h5 : a ∈ range linesX
      · obtain ⟨i, rfl⟩ := h5; exact real_nonneg E M x i
      · exact absurd (powers_off h a h5) ha.ne'
  filter_upwards [path_pos hM E] with x hx a ha
  by_cases h5 : a ∈ range linesX
  · obtain ⟨i, rfl⟩ := h5; exact hx i
  · exact absurd (powers_off h a h5) ha.ne'

/-- The integral of a product at `d = 4`. -/
noncomputable def four (E : Fin 3) (w : Fin 27) (M : ℝ) (n : Fin 15 → ℕ) (s : List (Factor Mom)) :
    ℂ := (Real.pi ^ 8)⁻¹ * ∫ k : Fin 4 → Fin 4 → ℝ, wordFrac E w 4 M n (gramAt 0 2 (k, 0)) s

/-- One product. -/
theorem tendsto_wordValueX (hM : 1 / 2 < M) (h : IsTerm E w n s) :
    Tendsto (fun z : ℝ × ℝ => wordValueX E w z.1 z.2 n s) (toFour ×ˢ 𝓝 M)
      (𝓝 (four E w M n s)) := by
  obtain ⟨G, δ, hG⟩ := exists_majorant hM h
  have hd : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (toFour ×ˢ 𝓝 M) toFour := tendsto_fst
  refine (hG.tendsto hd 2 (tendsto_wordFrac hM h)).congr' ?_
  filter_upwards [hG.integrable hd 2, path_integrable hM h, hd.eventually toFour_dims,
    tendsto_snd.eventually (lt_mem_nhds hM)] with z h1 h2 h3 h4
  exact (wordValueX_eq_integral h4 h h3 h1 h2).symm

/-- The limit of the subtracted combination. -/
noncomputable def limitSum (M : ℝ) : ℂ := factor *
  (∑ E : Fin 3, ∑ w : Fin 27, ∑ p ∈ places, ((subWords E w p).map fun s =>
      (s.1 : ℂ) * four E w M (powersX E s.2) s.2).sum +
    massCoef 4 M * ∑ w : Fin 27, ∑ p ∈ massPlaces,
      p.sign * four 0 w M (powersMassX (massWord w p)) (massWord w p))

/-- The subtracted combination tends to the sum of the integrals. -/
theorem tendsto_subAt (hM : 1 / 2 < M) :
    Tendsto (fun z : ℝ × ℝ => subAt z.1 z.2) (toFour ×ˢ 𝓝 M) (𝓝 (limitSum M)) := by
  have hc : Tendsto (fun z : ℝ × ℝ => (massCoef z.1 z.2 : ℂ)) (toFour ×ˢ 𝓝 M)
      (𝓝 (massCoef 4 M)) := by
    have h1 : ContinuousAt (fun z : ℝ × ℝ => massCoef z.1 z.2) (4, M) := by
      unfold massCoef
      refine ((ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)).mul
        (by fun_prop)).mul (by fun_prop)
    refine (Complex.continuous_ofReal.tendsto _).comp (h1.tendsto.mono_left ?_)
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
  unfold subAt limitSum
  refine ((tendsto_finsetSum _ fun E _ => tendsto_finsetSum _ fun w _ =>
    tendsto_finsetSum _ fun p hp => tendsto_sum_list _ fun t ht =>
      (tendsto_wordValueX hM (isTerm_sub hp ht)).const_mul _).add
    (hc.mul (tendsto_finsetSum _ fun w _ => tendsto_finsetSum _ fun p hp =>
      (tendsto_wordValueX hM (isTerm_mass hp)).const_mul _))).const_mul _

/-- The sum of the integrals is the integral of the integrand. -/
theorem limitSum_eq (hM : 1 / 2 < M) : limitSum M =
    (Real.pi ^ 8)⁻¹ * ∫ k : Fin 4 → Fin 4 → ℝ, integrand 4 M (gramAt 0 2 (k, 0)) := by
  have a1 (E : Fin 3) (w : Fin 27) (p) (hp : p ∈ places) := integral_sum_list
    (μ := (volume : Measure (Fin 4 → Fin 4 → ℝ))) (subWords E w p)
    (f := fun t k => (t.1 : ℂ) * wordFrac E w 4 M (powersX E t.2) (gramAt 0 2 (k, 0)) t.2)
    fun t ht => (integrable_four hM (isTerm_sub hp ht)).const_mul _
  have a2 (w : Fin 27) (p) (hp : p ∈ massPlaces) : Integrable (fun k : Fin 4 → Fin 4 → ℝ =>
      (p.sign : ℂ) * wordFrac 0 w 4 M (powersMassX (massWord w p)) (gramAt 0 2 (k, 0))
        (massWord w p)) := (integrable_four hM (isTerm_mass hp)).const_mul _
  have b1 := integrable_finsetSum Finset.univ fun E _ => integrable_finsetSum Finset.univ
    fun w _ => integrable_finsetSum places fun p hp => (a1 E w p hp).1
  have b2 := integrable_finsetSum Finset.univ fun w _ => integrable_finsetSum massPlaces
    fun p hp => a2 w p hp
  have c1 : ∫ k : Fin 4 → Fin 4 → ℝ, integrand 4 M (gramAt 0 2 (k, 0)) = factor *
      (∑ E : Fin 3, ∑ w : Fin 27, ∑ p ∈ places, ((subWords E w p).map fun s => (s.1 : ℂ) *
        ∫ k : Fin 4 → Fin 4 → ℝ, wordFrac E w 4 M (powersX E s.2) (gramAt 0 2 (k, 0)) s.2).sum +
      massCoef 4 M * ∑ w : Fin 27, ∑ p ∈ massPlaces, p.sign * ∫ k : Fin 4 → Fin 4 → ℝ,
        wordFrac 0 w 4 M (powersMassX (massWord w p)) (gramAt 0 2 (k, 0)) (massWord w p)) := by
    simp only [integrand]
    rw [integral_const_mul, integral_add b1 (b2.const_mul _), integral_const_mul,
      integral_finsetSum _ fun E _ => integrable_finsetSum Finset.univ
        fun w _ => integrable_finsetSum places fun p hp => (a1 E w p hp).1,
      integral_finsetSum _ fun w _ => integrable_finsetSum massPlaces fun p hp => a2 w p hp]
    refine congrArg (_ * ·) (congrArg₂ (· + ·) ?_ (congrArg (_ * ·) ?_))
    · refine Finset.sum_congr rfl fun E _ => ?_
      rw [integral_finsetSum _ fun w _ => integrable_finsetSum places
        fun p hp => (a1 E w p hp).1]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [integral_finsetSum _ fun p hp => (a1 E w p hp).1]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(a1 E w p hp).2]
      simp only [integral_const_mul]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [integral_finsetSum _ fun p hp => a2 w p hp]
      simp only [integral_const_mul]
  rw [c1, limitSum, mul_left_comm]
  congr 1
  simp only [four, mul_add, Finset.mul_sum, ← List.sum_map_mul_left, mul_left_comm]

/-- **The subtracted combination of values tends to the integral of the integrand**, jointly in the
dimension and in the loop mass. -/
theorem tendsto_subAt_integral (hM : 1 / 2 < M) :
    Tendsto (fun z : ℝ × ℝ => subAt z.1 z.2) (toFour ×ˢ 𝓝 M) (𝓝 ((Real.pi ^ 8)⁻¹ *
      ∫ k : Fin 4 → Fin 4 → ℝ, integrand 4 M (gramAt 0 2 (k, 0)))) :=
  limitSum_eq hM ▸ tendsto_subAt hM

/-- The function of the loop mass at `M = 1` is the coefficient of the group. -/
theorem loopValue_one : loopValue 1 = a1EightSetIVb := by
  have h1 := TensorFacts.setIVbLimit_eq tensorFacts one_pos one_pos
  rw [setIVbLimit_self one_pos] at h1
  simp only [div_one, Real.log_one, mul_zero, zero_mul, add_zero, one_mul] at h1
  rw [h1, loopValue]
  simp

/-- The function of the loop mass is at most `C / M` for a heavy loop. -/
theorem exists_abs_loopValue_le : ∃ C, ∀ M, 1 ≤ M → |loopValue M| ≤ C / M := by
  obtain ⟨C, δ, hC, hδ, hR, -⟩ := tensorFacts.common
  refine ⟨1 / (3072 * Real.pi ^ 4) * (C * ∫ k, outerMajorant δ k), fun M hM => ?_⟩
  have h0 : 0 < M := one_pos.trans_le hM
  have h := abs_outerValue_le hC hδ (TensorFacts.ren_bound hR) (inv_pos.2 h0)
    (inv_le_one_of_one_le₀ hM)
  have hp : 0 < 3072 * Real.pi ^ 4 := by positivity
  rw [loopValue, abs_mul, abs_neg, abs_of_pos (by positivity)]
  calc _ ≤ M⁻¹ / (3072 * Real.pi ^ 4) * (C * ∫ k, outerMajorant δ k) := by gcongr
    _ = _ := by ring

end QED.FourLoop.LoopB.Link

end
