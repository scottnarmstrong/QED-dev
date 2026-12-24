/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Pair3
public import QED.ThreeLoopE.SetEI1Poles

/-!
# The two shapes of terms without the pole `δ`

`n_value`: the `t` integral of a weight-one term `d_row N(P;i)`, from its two prefactors and its two
logarithms. `r_value`: the `t` integral of `y₂ (α + β) T(P,Q;i) / (2 (α β)²)`; its prefactor
`rPf` has the poles `0`, `1`, `lkTb` and is the same for all `P`, `Q`, `i`. `dilog_prod`: the
dilogarithm of `1 - C ∏ (t / x + 1) ^ m` as a sum of words, for `C` of either sign.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The product `∏ (t / x + 1) ^ m` over a list of pairs `(m, x)`. -/
noncomputable def linProd (L : List (ℤ × ℝ)) (t : ℝ) : ℝ :=
  (L.map fun p => (t / p.2 + 1) ^ p.1).prod

theorem linProd_facts {L : List (ℤ × ℝ)} (hL : ∀ p ∈ L, 0 < p.2) {t : ℝ} (ht : 0 ≤ t) :
    0 < linProd L t ∧ HasDerivAt (linProd L) (linProd L t * (L.map fun p =>
      (p.1 : ℝ) * (t + p.2)⁻¹).sum) t ∧
        (0 < t → log (linProd L t) = (L.map fun p => (p.1 : ℝ) * mword [p.2] t).sum) := by
  induction L with
  | nil =>
    have e : linProd [] = fun _ => 1 := by ext t; simp [linProd]
    rw [e]; exact ⟨one_pos, (hasDerivAt_const t (1 : ℝ)).congr_deriv (by simp), by simp⟩
  | cons p L ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun q hq => hL q (by simp [hq])
    have hp : 0 < p.2 := hL p (by simp)
    have h0 : 0 < t / p.2 + 1 := by positivity
    have e : linProd (p :: L) = fun t => (t / p.2 + 1) ^ p.1 * linProd L t := by
      ext t; simp [linProd]
    rw [e]
    have h4 : HasDerivAt (fun t => (t / p.2 + 1) ^ p.1)
        ((t / p.2 + 1) ^ p.1 * (p.1 * (t + p.2)⁻¹)) t := by
      refine ((hasDerivAt_zpow p.1 _ (.inl h0.ne')).comp (h₂ := fun x => x ^ p.1) t
        (lk_lin hp ht)).congr_deriv ?_
      rw [zpow_sub_one₀ h0.ne']; field_simp
    refine ⟨by positivity, (h4.mul h2).congr_deriv ?_, fun ht => ?_⟩
    · simp; ring
    · beta_reduce
      rw [log_mul (by positivity) h1.ne', log_zpow, lk_log hp ht, h3 ht]; simp

theorem mword_zero_log (t : ℝ) : mword [0] t = log t := by
  rw [mword, mwordK_of_zeros (by simp [MwordZeros])]; simp

theorem log_linProd {C : ℝ} (hC : C ≠ 0) (L : List (ℤ × ℝ)) (hL : ∀ p ∈ L, 0 < p.2) {t : ℝ}
    (ht : 0 < t) :
    log (C * linProd L t) = log C + (L.map fun p => (p.1 : ℝ) * mword [p.2] t).sum := by
  obtain ⟨h1, -, h2⟩ := linProd_facts hL ht.le
  rw [log_mul hC h1.ne', h2 ht]

/-- **A dilogarithm of a product of linear factors** as a sum of words. -/
theorem dilog_prod {C : ℝ} (h0 : C ≠ 0) (h1 : C ≠ 1) (D L : List (ℤ × ℝ)) (hD : ∀ p ∈ D, 0 < p.2)
    (hL : ∀ p ∈ L, 0 < p.2) (e : ∀ t, 0 ≤ t → 1 - C * linProd L t = (1 - C) * linProd D t)
    {t : ℝ} (ht : 0 < t) : dilogI (1 - C * linProd L t) = dilogI (1 - C) - (D.map fun p =>
      (p.1 : ℝ) * (log C * mword [p.2] t + (L.map fun q => (q.1 : ℝ) * mword [p.2, q.2] t).sum)
        ).sum := by
  have hd (t : ℝ) (ht : 0 ≤ t) := ((linProd_facts hL ht).2.1.const_mul C).const_sub 1
  have hd' (t : ℝ) (ht : 0 ≤ t) := (linProd_facts hD ht).2.1.const_mul (1 - C)
  have hz : linProd L 0 = 1 := by simp [linProd]
  have key := dilog_words (X := fun t => 1 - C * linProd L t) (l := log C) (v := dilogI (1 - C))
    (D.map fun p => ((p.1 : ℝ), p.2)) (L.map fun p => ((p.1 : ℝ), p.2))
    (by simpa using fun a b x y h _ e => e ▸ (hD (x, y) h).le)
    (by simpa using fun a b x y h _ e => e ▸ (hL (x, y) h).le)
    (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) ?_ ht
  · simpa [List.map_map, Function.comp_def] using key
  · refine ((hd' t ht.le).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds ht] with s hs using e s hs.le
    · rw [e t ht.le]; simp [List.map_map, Function.comp_def, mul_assoc]
  · have h2 := (linProd_facts hD ht.le).1.ne'
    have h3 := (linProd_facts hL ht.le).1.ne'
    exact ⟨e t ht.le ▸ mul_ne_zero (sub_ne_zero.2 h1.symm) h2,
      fun h => mul_ne_zero h0 h3 (by linarith)⟩
  · obtain ⟨h2, -, h3⟩ := linProd_facts hL ht.le
    rw [sub_sub_cancel, log_mul h0 h2.ne', h3 ht]; simp [List.map_map, Function.comp_def]
  · simpa [Function.comp_def, hz] using mwordReg_of_hasDerivAt ((i1J3_hasDerivAt_dilogI
      (x := 1 - C * linProd L 0) (by simpa [hz] using h0)).comp 0 (hd 0 le_rfl))

/-- **`T(P,Q;i)` as a product of logarithms and two dilogarithms of products.** The logarithm of
`a_i = t ^ z A ∏` and the ratios `r_P / r_i = C ∏`, `r_Q / r_i = C' ∏` have constants `A`, `C`, `C'`
of either sign. -/
theorem t_split {y : Fin 8 → ℝ} {P Q i : Fin 14} {A C C' t : ℝ} (z : ℕ) (ht : 0 < t) (hA : A ≠ 0)
    (h0 : C ≠ 0 ∧ C' ≠ 0) (h1 : C ≠ 1 ∧ C' ≠ 1) (La L L' M M' : List (ℤ × ℝ))
    (hLa : ∀ p ∈ La, 0 < p.2) (hL : ∀ p ∈ L, 0 < p.2) (hL' : ∀ p ∈ L', 0 < p.2)
    (hM : ∀ p ∈ M, 0 < p.2) (hM' : ∀ p ∈ M', 0 < p.2)
    (ea : (i1LastAffine y i).1 = t ^ z * (A * linProd La t))
    (eP : i1J3Ratio y P / i1J3Ratio y i = C * linProd L t)
    (eQ : i1J3Ratio y Q / i1J3Ratio y i = C' * linProd L' t) (hi : i1J3Ratio y i ≠ 0)
    (e : ∀ t, 0 ≤ t → 1 - C * linProd L t = (1 - C) * linProd M t)
    (e' : ∀ t, 0 ≤ t → 1 - C' * linProd L' t = (1 - C') * linProd M' t) :
    i1J3T y P Q i = (z * mword [0] t + (log A + (La.map fun p => (p.1 : ℝ) * mword [p.2] t).sum)) *
        ((log C' + (L'.map fun p => (p.1 : ℝ) * mword [p.2] t).sum) -
          (log C + (L.map fun p => (p.1 : ℝ) * mword [p.2] t).sum)) +
      (dilogI (1 - C) - (M.map fun p => (p.1 : ℝ) *
        (log C * mword [p.2] t + (L.map fun q => (q.1 : ℝ) * mword [p.2, q.2] t).sum)).sum) -
      (dilogI (1 - C') - (M'.map fun p => (p.1 : ℝ) *
        (log C' * mword [p.2] t + (L'.map fun q => (q.1 : ℝ) * mword [p.2, q.2] t).sum)).sum) := by
  have n {C : ℝ} {L} (h : C ≠ 0) (hL : ∀ p ∈ L, 0 < p.2) : C * linProd L t ≠ 0 :=
    mul_ne_zero h (linProd_facts hL ht.le).1.ne'
  have eR : i1J3Ratio y Q / i1J3Ratio y P = C' * linProd L' t / (C * linProd L t) := by
    rw [← eP, ← eQ, div_div_div_cancel_right₀ hi]
  rw [i1J3T, ea, eP, eQ, eR, log_mul (by positivity) (n hA hLa), log_pow, ← mword_zero_log,
    log_linProd hA _ hLa ht, log_div (n h0.2 hL') (n h0.1 hL), log_linProd h0.2 _ hL' ht,
    log_linProd h0.1 _ hL ht, dilog_prod h0.1 h1.1 M L hM hL e ht,
    dilog_prod h0.2 h1.2 M' L' hM' hL' e' ht]

/-- A product of two one-letter words. -/
theorem mword_mul_one {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    mword [x] t * mword [y] t = mword [x, y] t + mword [y, x] t := by
  simpa [HPL.shuffle, HPL.shuffleAux] using mword_mul [x] [y] (by simp [hx]) (by simp [hy]) ht

variable {T : MwordTable} {c : ℕ → ℝ → ℝ} {d m : ℕ} {u a : ℝ} {V : List ℕ → ℝ} {h D k : ℝ}

theorem hasPVFP_neg {φ : ℝ → ℝ} {v : ℝ} (H : HasPVFP φ a v) : HasPVFP (fun t => -φ t) a (-v) := by
  simpa using H.const_mul (-1)

/-- **The weight-one terms.** The words `W₁` are those of `log a_i`, the words `W₂` those of
`log (r_P / r_i)`; `P₁` and `P₂` are the poles of the two prefactors. -/
theorem n_value (hV : ∀ w, PvOk T d w → pvWords c d w u = V w) (ha : 0 < a)
    (h0 : ∀ i < T.lead.length, i ≠ d → 0 ≤ c i u) {Y : ℝ → Fin 8 → ℝ} {row : Fin 4} {P i : Fin 14}
    (P₁ P₂ : List (ℝ × ℕ)) (κ₁ κ₂ : List ℕ → ℝ) (W₁ W₂ : List (List ℕ))
    (hW₁ : ∀ w ∈ W₁, d ∉ w ∧ ∀ p ∈ P₁, PvOk T d (p.2 :: w))
    (hW₂ : ∀ w ∈ W₂, d ∉ w ∧ ∀ p ∈ P₂, PvOk T d (p.2 :: w))
    (hd₁ : ∀ p ∈ P₁, p.2 ≠ d) (hd₂ : ∀ p ∈ P₂, p.2 ≠ d)
    (h1 : ∀ t > 0, t * (1 + t) ^ 2 * i1J3D (Y t) row / i1J3Ratio (Y t) P =
      (P₁.map fun p => p.1 * (t + c p.2 u)⁻¹).sum)
    (h2 : ∀ t > 0, t * (1 + t) ^ 2 * i1J3D (Y t) row / (i1J3Ratio (Y t) P - i1J3Ratio (Y t) i) =
      (P₂.map fun p => p.1 * (t + c p.2 u)⁻¹).sum)
    (h3 : ∀ t > 0, log (i1LastAffine (Y t) i).1 =
      (W₁.map fun w => κ₁ w * mword (w.map (c · u)) t).sum)
    (h4 : ∀ t > 0, log (i1J3Ratio (Y t) P / i1J3Ratio (Y t) i) =
      (W₂.map fun w => κ₂ w * mword (w.map (c · u)) t).sum) :
    HasPVFP (fun t => t * (t * (1 + t) ^ 2 * (i1J3D (Y t) row * i1J3N (Y t) P i))) a
      ((W₁.map fun w => κ₁ w * (P₁.map fun p => p.1 * V (p.2 :: w)).sum).sum +
        (W₂.map fun w => κ₂ w * (P₂.map fun p => p.1 * V (p.2 :: w)).sum).sum) := by
  have H (P) (κ : List ℕ → ℝ) (W) (hW : ∀ w ∈ W, d ∉ w ∧ ∀ p ∈ P, PvOk T d (p.2 :: w))
      (hd : ∀ p ∈ P, p.2 ≠ d) :=
    poles_value (m := 0) hV ha P 0 κ W hW h0 (fun ⟨p, hp, e⟩ => absurd e (hd p hp)) (absurd rfl)
  have := (H P₁ κ₁ W₁ hW₁ hd₁).add (H P₂ κ₂ W₂ hW₂ hd₂)
  simp only [zero_mul, add_zero] at this
  refine this.congr (b := 0) ha fun t ht _ _ => ?_
  rw [← h1 t ht, ← h2 t ht, ← h3 t ht, ← h4 t ht, i1J3N]
  ring

/-- The partial fractions of the common prefactor: poles `0`, `1`, `lkTb`, double pole `lkTb`. -/
noncomputable def rPf (u h D k : ℝ) : ℕ → ℝ
  | 0 => (D + k) ^ 3 * k / (2 * (h + D) * (h + (D + k)) * (h + u * (D + k)) ^ 2)
  | 1 => (D + k) ^ 3 * k * (u * ((D + k) * k) - (h * D - h * k + D ^ 2 + D * k)) /
      (2 * D ^ 2 * (h + (D + k)) ^ 2 * (h + u * (D + k)) ^ 2)
  | 2 => -((D + k) ^ 3 * k * (u * ((h + D) * (D + k) * k) - h * (h * D - h * k + D ^ 2)) /
      (2 * D ^ 2 * (h + D) * (h + (D + k)) ^ 2 * (h + u * (D + k)) ^ 2))
  | _ => -((D + k) ^ 3 * k ^ 2 / (2 * D * h * (h + (D + k)) ^ 2 * (h + u * (D + k))))

theorem chart_alpha (hG : 0 < D + k) (t : ℝ) :
    i1J3Alpha (i1UChart (h / (D + k)) ((h + D) / k) t u) =
    t * (t + 1) * (h + u * (D + k)) / (D + k) := by
  simp [i1J3Alpha, i1UChart]; field_simp; ring

theorem chart_beta (hG : 0 < D + k) (hk : 0 < k) (t : ℝ) :
    i1J3Beta (i1UChart (h / (D + k)) ((h + D) / k) t u) =
      (t + 1) * (h + (D + k)) * (t * h + (h + D)) / (k * (D + k)) := by
  simp [i1J3Beta, i1UChart]; field_simp; ring

/-- The coefficient of the weight-one terms of row `0` in the chart. -/
theorem chart_d0 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u) {t : ℝ}
    (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (i1UChart (h / (D + k)) ((h + D) / k) t u) 0 =
      (t * (h + (D + k)) + (h + D)) * (t * (h + u * (D + k)) + (h + (D + k) + u * (D + k))) *
        (D + k) ^ 2 / (2 * t * (t * h + (h + D)) * (t * (h + u * (D + k)) + (h + (D + k))) *
          (h + (D + k)) * (h + u * (D + k))) := by
  let y := i1UChart (h / (D + k)) ((h + D) / k) t u
  rw [show i1J3D y 0 = (y 3 + y 4) * (i1J3Alpha y + y 2 * y 3) /
    (2 * y 3 ^ 2 * (y 0 + y 1 + y 2) * i1J3Alpha y * i1J3Beta y) from rfl, chart_alpha hG,
    chart_beta hG hk]
  have e : y 0 + y 1 + y 2 = (t * (h + u * (D + k)) + (h + (D + k))) / (D + k) := by
    simp [y, i1UChart]; field_simp; ring
  rw [e]
  simp only [y, i1UChart, Matrix.cons_val]
  field_simp
  ring

/-- The coefficient of the weight-one terms of row `3` in the chart. -/
theorem chart_d3 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u) {t : ℝ}
    (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (i1UChart (h / (D + k)) ((h + D) / k) t u) 3 =
      t * (D + k) ^ 4 / (2 * (t * h + (h + D)) * (t * (h + u * (D + k)) + (h + (D + k))) *
        (h + (D + k)) ^ 2) := by
  let y := i1UChart (h / (D + k)) ((h + D) / k) t u
  rw [show i1J3D y 3 = (y 2 + y 3 + y 4) / (2 * (y 0 + y 1 + y 2) * (y 1 + y 2 + y 3) ^ 2 *
    i1J3Beta y) from rfl, chart_beta hG hk]
  have e : y 0 + y 1 + y 2 = (t * (h + u * (D + k)) + (h + (D + k))) / (D + k) := by
    simp [y, i1UChart]; field_simp; ring
  rw [e]
  simp only [y, i1UChart, Matrix.cons_val]
  field_simp
  ring

theorem rPf_eq (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0) (hu : 0 < u)
    {t : ℝ} (ht : 0 < t) : let y := i1UChart (h / (D + k)) ((h + D) / k) t u
    t * (1 + t) ^ 2 * (y 2 * (i1J3Alpha y + i1J3Beta y) / (2 * (i1J3Alpha y * i1J3Beta y) ^ 2)) =
      rPf u h D k 0 * t⁻¹ + rPf u h D k 1 * (t + 1)⁻¹ + rPf u h D k 2 * (t + lkTb h D)⁻¹ +
        rPf u h D k 3 * ((t + lkTb h D) ^ 2)⁻¹ := by
  obtain ⟨B, hB⟩ : ∃ B, B = t * h + (h + D) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  have eT : t + lkTb h D = B / h := by rw [lkTb, hB]; field_simp
  simp only [chart_alpha hG, chart_beta hG hk, eT, ← hB, rPf,
    show i1UChart (h / (D + k)) ((h + D) / k) t u 2 = 1 from rfl]
  field_simp
  rw [hB]
  ring

/-- **The terms without the pole `δ`.** The letter `0`, `1`, `m` have the values `0`, `1`,
`lkTb`. -/
theorem r_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u)
    (hV : ∀ w, PvOk T d w → pvWords c d w u = V w) (ha : 0 < a)
    (h0 : ∀ i < T.lead.length, i ≠ d → 0 ≤ c i u) (c0 : c 0 u = 0) (c1 : c 1 u = 1)
    (cm : c m u = lkTb h D) (hd : 0 ≠ d ∧ 1 ≠ d ∧ m ≠ d) (κ : List ℕ → ℝ) (W : List (List ℕ))
    (hW : ∀ w ∈ W, d ∉ w ∧ PvOk T d (0 :: w) ∧ PvOk T d (1 :: w) ∧ PvOk T d (m :: w))
    (hm : ∀ w ∈ W, ∀ x ∈ w.head?, c x u ≠ lkTb h D) {P Q i : Fin 14}
    (hT : ∀ t > 0, i1J3T (i1UChart (h / (D + k)) ((h + D) / k) t u) P Q i =
      (W.map fun w => κ w * mword (w.map (c · u)) t).sum) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u
      t * (t * (1 + t) ^ 2 * (y 2 * (i1J3Alpha y + i1J3Beta y) /
        (2 * (i1J3Alpha y * i1J3Beta y) ^ 2) * i1J3T y P Q i))) a
      (W.map fun w => κ w * (rPf u h D k 0 * V (0 :: w) + rPf u h D k 1 * V (1 :: w) +
        rPf u h D k 2 * V (m :: w) + rPf u h D k 3 * if w = [] then (lkTb h D)⁻¹ else
          (V w - V (m :: w.tail)) / (lkTb h D - c (w.headD 0) u))).sum := by
  have p : 0 < lkTb h D := by unfold lkTb; positivity
  have H := poles_value (m := m) hV ha [(rPf u h D k 0, 0), (rPf u h D k 1, 1), (rPf u h D k 2, m)]
    (rPf u h D k 3) κ W (fun w hw => ⟨(hW w hw).1, by simpa using (hW w hw).2⟩) h0
    (fun h => by simp [hd] at h) fun _ =>
      ⟨cm ▸ p, hd.2.2, fun w hw => ⟨(hW w hw).2.2.2, cm ▸ hm w hw⟩⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, c0, c1, cm,
    ← add_assoc] at H
  refine H.congr (b := 0) ha fun t ht _ _ => ?_
  rw [← hT t ht, ← rPf_eq hh hH hG hk hD hu ht]
  ring

end QED.ThreeLoopE
