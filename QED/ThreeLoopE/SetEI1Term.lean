/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordRoots
public import QED.ThreeLoopE.SetEI1Link

/-!
# One term of the `t` step

`rat_roots`: words at infinity in rational letters of `u` are words in `u` glued at the roots `Z`,
with one letter that may change its sign at `b ∈ Z`. `term_value`: the integral over `t` of a
prefactor with simple poles and one double pole against a sum of words. `dilog_words`: a
dilogarithm as a sum of words.
The letters, the table and the prefactor are data.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI dilogKer dilogI_zero)

namespace QED.ThreeLoopE

/-- **Fibration for rational letters**, on every interval between the roots `Z` of the
kernels, in any order and with coinciding roots. The letter `d` has the denominator
`κ * (b - u)`, and all other nonzero letters are positive. -/
theorem rat_roots {T : MwordTable} {r : ℕ → RatLetter} {R Λ : ℕ → ℝ} {d : ℕ} {b κ : ℝ}
    {Z : Finset ℝ} (hZ : ∀ z ∈ Z, 0 < z) (hbZ : b ∈ Z)
    (hR0 : R 0 = 0) (hR : ∀ k, 0 < k → 0 < R k ∨ -R k ∈ Z) (hT : T.ok = true) (hd0 : 0 < d)
    (hdT : d < T.lead.length) (h0 : (r 0).P = []) (hκ : 0 < κ)
    (hden : ∀ y, (r d).den y = κ * (b - y)) (hnum : ∀ y > 0, 0 < (r d).num y)
    (hpos : ∀ i, 0 < i → i < T.lead.length → i ≠ d → ∀ y > 0, 0 < (r i).num y ∧ 0 < (r i).den y)
    (hq : (r 0).Q = [1] ∧ (r 0).n = 0)
    (gap : ∀ y > 0, y ∉ Z → ∀ p ∈ T.gaps, SlGap (fun k y => (y + R k)⁻¹) r y p)
    (lim_zero : Λ 0 = 0) (lim_pos : ∀ i < T.lead.length, 0 < i → 0 < Λ (T.leadOf i).2)
    (lead : ∀ i < T.lead.length, 0 < i → (r i).Q.headD 0 ≠ 0 ∧ (T.leadOf i).1 = (r i).m - (r i).n ∧
      (r i).P.headD 0 / (r i).Q.headD 0 = Λ (T.leadOf i).2) (atom : T.atoms = [])
    {y : ℝ} (hy : 0 < y) (hyZ : y ∉ Z) {w : List ℕ} (hw : PvOk T d w) :
    pvWords (fun i => (r i).val) d w y =
      (fib T w.length w).value 0 Λ fun v => mwordGlues 0 (Z.sort (· ≤ ·)) (v.map R) y := by
  have hb := hZ b hbZ
  obtain ⟨B, hB, hm⟩ : ∃ B ∈ Z, ∀ z ∈ Z, B ≤ z := Z.exists_min_image id ⟨b, hbZ⟩
  have hdn (i : ℕ) (hi : i < T.lead.length) (y : ℝ) (hy : 0 < y) (hyb : i = d → y ≠ b) :
      (r i).den y ≠ 0 := by
    rcases i.eq_zero_or_pos with rfl | h
    · simp [RatLetter.den, hq, listPoly]
    by_cases e : i = d
    · rw [e, hden]; exact mul_ne_zero hκ.ne' (sub_ne_zero.2 (hyb e).symm)
    · exact (hpos i h hi e y hy).2.ne'
  have hdpos (y : ℝ) (hy : y ∈ Ioo 0 b) : 0 < (r d).val y :=
    div_pos (hnum y hy.1) (hden y ▸ mul_pos hκ (sub_pos.2 hy.2))
  have h₀ : MwordFamily T B 0 (fun i => (r i).val) (fun i => (r i).val')
      (fun k y => (y + R k)⁻¹) Λ :=
    { zero := fun y => by simp [RatLetter.val, RatLetter.num, h0, listPoly]
      zero' := fun y => by
        simp [RatLetter.val', RatLetter.num, RatLetter.num', h0, listPoly, listPoly']
      pos := fun i hi hl y hy => by
        by_cases e : i = d
        · exact e ▸ hdpos y ⟨hy.1, hy.2.trans_le (hm b hbZ)⟩
        · exact (hpos i hi hl e y hy.1).elim div_pos
      deriv := fun i _ hl y hy => RatLetter.val_hasDerivAt (hdn i hl y hy.1 fun _ =>
        (hy.2.trans_le (hm b hbZ)).ne)
      cont := fun i _ hl => RatLetter.val'_continuousOn fun y hy =>
        hdn i hl y hy.1 fun _ => (hy.2.trans_le (hm b hbZ)).ne
      good := fun k => by
        have hR' (h : 0 < k) : 0 < R k ∨ R k ≤ -B := (hR k h).imp_right fun h => by
          linarith [hm _ h]
        have hG := mwordGood_real (B := B) (r := R k)
          (k.eq_zero_or_pos.elim (fun h => .inl (h ▸ hR0.ge)) fun h => (hR' h).imp_left le_of_lt)
        exact ⟨fun hk t => by simp [hk, hR0], hG.cont, fun hk x hx => hG.bdd ((hR'
          (Nat.pos_of_ne_zero hk)).elim ne_of_gt fun h => by linarith [hZ B hB]) x hx⟩
      gap := fun p hp y hy => gap y hy.1 (fun h => (hm y h).not_gt hy.2) p hp
      lim_zero := lim_zero
      lim_pos := fun i hi hl => lim_pos i hl hi
      lead := fun i hi hl => RatLetter.lead (lead i hl hi).1 (lead i hl hi).2.1 (lead i hl hi).2.2
      atom := by simp [atom] }
  have hv (i) (hi : i < T.lead.length) (y) (hy : 0 < y) (h : i = d → y ≠ b) :=
    RatLetter.val_hasDerivAt (hdn i hi y hy h)
  have hP (i) (h0 : 0 < i) (hi : i < T.lead.length) (e : i ≠ d) (y) (hy : 0 < y) :
    0 < (r i).val y := (hpos i h0 hi e y hy).elim div_pos
  have hneg (y : ℝ) (hy : b < y) : (r d).val y < 0 := div_neg_of_pos_of_neg (hnum y (hb.trans hy))
    (hden y ▸ mul_neg_of_pos_of_neg hκ (sub_neg.2 hy))
  have left (w : List ℕ) (y : ℝ) (hy : y ∈ Ioo 0 b) : pvWords (fun i => (r i).val) d w y =
    mwordInf (w.map fun i => (r i).val y) := ite_eq_right fun h => h.2.not_gt (hdpos y hy)
  refine fib_roots hm hB (hZ B hB) hR0 hR hT h₀ (fun p hp y hy h => gap y hy h p hp)
    (P := PvOk T d) (fun w hw => ⟨hw.1, fun u hu => hw.sublist hu⟩) (fun y _ => by simp [pvWords])
    (fun w hw z hz => ?_) (fun w hw y hy hyZ => ?_) (fun n w hn hw y hy => (left w y ⟨hy.1,
      hy.2.trans_le (hm b hbZ)⟩).trans (h₀.fib_eq (hZ B hB) hT n w hn hw.1 hw.2.1 y hy))
    hy hyZ le_rfl hw
  · have hi := hw.mem hd0 hdT
    have hp (i) (h : i ∈ _) (h0 : i ≠ 0) := hP i (Nat.pos_of_ne_zero h0) (hi i h).2.2 (hi i h).2.1 z
      (hZ z hz)
    have hD (i) (h : i ∈ _) := (hv i (hi i h).2.2 z (hZ z hz) fun e =>
      absurd e (hi i h).2.1).differentiableAt
    rcases lt_trichotomy z b with h | rfl | h
    · refine (mwordInf_match_of (o := 0) (e := fun i => (r i).val) h₀.zero fun i hiw h0 => ⟨?_,
        (hv i (hw.1 i hiw) z (hZ z hz) fun _ => h.ne).differentiableAt⟩).congr
        (mem_of_superset (Ioo_mem_nhds (hZ z hz) h) fun y hy => (left w y hy).symm)
      by_cases e : i = d
      exacts [e ▸ hdpos z ⟨hZ z hz, h⟩, hP i (Nat.pos_of_ne_zero h0) (hw.1 i hiw) e z (hZ z hz)]
    · exact PvPole.pvWords_match ⟨h₀.zero, fun y => by rw [RatLetter.val, hden, ← div_div],
        (RatLetter.num_hasDerivAt z).differentiableAt.div_const κ, div_pos (hnum z hb) hκ, hp, hD,
        fun h => (hi d h).2.1 rfl⟩ (by simp) hw.shape
    · exact pvWords_match_of h₀.zero (hneg z h) (hv d hdT z (hZ z hz) fun _ =>
        h.ne').differentiableAt (fun h => (hi d h).2.1 rfl) hp hD hw.shape
  · obtain ⟨U, hU, hyU, hUV, hs⟩ : ∃ U : Set ℝ, IsOpen U ∧ y ∈ U ∧ (∀ y ∈ U, 0 < y ∧ y ∉ Z) ∧
        ((∀ y ∈ U, 0 < (r d).val y) ∨ ∀ y ∈ U, (r d).val y < 0) := by
      have hc := Z.finite_toSet.isClosed.isOpen_compl
      rcases lt_or_gt_of_ne fun e : y = b => hyZ (e ▸ hbZ) with h | h
      exacts [⟨_, isOpen_Ioo.inter hc, ⟨⟨hy, h⟩, hyZ⟩, fun y h => ⟨h.1.1, h.2⟩,
        .inl fun y h => hdpos y h.1⟩, ⟨_, isOpen_Ioi.inter hc, ⟨h, hyZ⟩,
        fun y h => ⟨hb.trans h.1, h.2⟩, .inr fun y h => hneg y h.1⟩]
    have hne (y) (hy : y ∈ U) : y ≠ b := fun e => (hUV y hy).2 (e ▸ hbZ)
    refine hw.hasDerivAt hd0 hdT hU h₀.zero h₀.zero' hs (fun i h0 h e y hy => hP i h0 h e y
      (hUV y hy).1) (fun i h y hy => hv i h y (hUV y hy).1 fun _ => hne y hy) (fun i h =>
      RatLetter.val'_continuousOn fun y hy => hdn i h y (hUV y hy).1 fun _ => hne y hy)
      (fun k => ContinuousOn.inv₀ (by fun_prop) fun y hy h => ?_)
      (fun y hy => gap y (hUV y hy).1 (hUV y hy).2) hyU
    obtain ⟨h1, h2⟩ := hUV y hy
    rcases k.eq_zero_or_pos with rfl | hk
    exacts [by linarith, (hR k hk).elim (fun _ => by linarith) fun _ =>
      h2 (by rwa [eq_neg_of_add_eq_zero_left h])]

/-- **Fibration for rational letters**, on both sides of the root `b`. The letter `d` has the
denominator `κ * (b - u)`, and all other nonzero letters are positive. -/
theorem rat_fib {T : MwordTable} {r : ℕ → RatLetter} {R Λ : ℕ → ℝ} {d : ℕ} {b κ : ℝ} (hb : 0 < b)
    (hR0 : R 0 = 0) (hR : ∀ k, 0 < k → 0 < R k ∨ R k = -b) (hT : T.ok = true) (hd0 : 0 < d)
    (hdT : d < T.lead.length) (h0 : (r 0).P = []) (hκ : 0 < κ)
    (hden : ∀ y, (r d).den y = κ * (b - y)) (hnum : ∀ y > 0, 0 < (r d).num y)
    (hpos : ∀ i, 0 < i → i < T.lead.length → i ≠ d → ∀ y > 0, 0 < (r i).num y ∧ 0 < (r i).den y)
    (hq : (r 0).Q = [1] ∧ (r 0).n = 0)
    (gap : ∀ y > 0, y ≠ b → ∀ p ∈ T.gaps, SlGap (fun k y => (y + R k)⁻¹) r y p)
    (lim_zero : Λ 0 = 0) (lim_pos : ∀ i < T.lead.length, 0 < i → 0 < Λ (T.leadOf i).2)
    (lead : ∀ i < T.lead.length, 0 < i → (r i).Q.headD 0 ≠ 0 ∧ (T.leadOf i).1 = (r i).m - (r i).n ∧
      (r i).P.headD 0 / (r i).Q.headD 0 = Λ (T.leadOf i).2) (atom : T.atoms = [])
    {y : ℝ} (hy : 0 < y) (hyb : y ≠ b) {w : List ℕ} (hw : PvOk T d w) :
    pvWords (fun i => (r i).val) d w y =
      (fib T w.length w).value 0 Λ fun w => mwordGlue b mword (w.map R) y := by
  rw [show (fun v : List ℕ => mwordGlue b mword (v.map R) y) = fun v =>
    mwordGlues 0 (({b} : Finset ℝ).sort (· ≤ ·)) (v.map R) y by simp [mwordGlues]]
  exact rat_roots (Z := {b}) (by simpa using hb) (by simp) hR0 (by simpa [neg_eq_iff_eq_neg]
    using hR) hT hd0 hdT h0 hκ hden hnum hpos hq (fun y hy h => gap y hy (by simpa using h))
    lim_zero lim_pos lead atom hy (by simpa using hyb) hw

/-- **The integral over `t` of a term.** The prefactor has simple poles at the letters `e = 1`, `d`
and `m` and a double pole at `m`; the coefficients of the words `W` are `κ`, and `V` is the value of
a word at infinity. The `π ^ 2` terms of the pole `d` have to cancel in the sum (`hA`). -/
theorem term_value {T : MwordTable} {c : ℕ → ℝ → ℝ} {d e m : ℕ} {y : ℝ} {V : List ℕ → ℝ}
    (hV : ∀ w, PvOk T d w → pvWords c d w y = V w) (A₁ A₂ B₁ B₂ : ℝ) (κ : List ℕ → ℝ)
    (W : List (List ℕ)) (hW : ∀ w ∈ W, PvOk T d (e :: w) ∧ PvOk T d (d :: w) ∧ PvOk T d (m :: w))
    (h0 : ∀ i < T.lead.length, i ≠ d → 0 ≤ c i y) (hd : c d y ≠ 0) (he : c e y = 1)
    (hed : e ≠ d) (hm : 0 < c m y) (hmd : m ≠ d) (hmW : ∀ w ∈ W, ∀ x ∈ w.head?, c x y ≠ c m y)
    (hA : c d y < 0 → (W.map fun w => κ w * pvCorr (-c d y) (w.map (c · y))).sum = 0) :
    HasPVFP (fun t => t * (A₁ * (t + 1)⁻¹ + A₂ * (t + c d y)⁻¹ + B₁ * (t + c m y)⁻¹ +
      B₂ * ((t + c m y) ^ 2)⁻¹) * (W.map fun w => κ w * mword (w.map (c · y)) t).sum) |c d y|
        (W.map fun w => κ w * (A₁ * V (e :: w) + A₂ * V (d :: w) + B₁ * V (m :: w) +
          B₂ * if w = [] then (c m y)⁻¹ else
            (V w - V (m :: w.tail)) / (c m y - c (w.headD 0) y))).sum := by
  have hn (w : List ℕ) (hw : w ∈ W) : d ∉ w := (hW w hw).2.1.2.2.1
  have hJ (w : List ℕ) (hw : PvOk T d w) (h : d ∉ w) : mwordInf (w.map (c · y)) = V w :=
    (ite_eq_right fun h1 => h (List.mem_of_mem_head? h1.1)).symm.trans (hV w hw)
  have H := hasPVFP_words hd hm A₁ A₂ B₁ B₂ (W.map fun w => (κ w, w.map (c · y))) (by
    simp only [List.forall_mem_map]
    exact fun w hw i hi => h0 i ((hW w hw).1.1 i (by simp [hi])) fun e => hn w hw (e ▸ hi))
  simp only [List.map_map, Function.comp_def] at H
  have hsum (f g : List ℕ → ℝ) (h : ∀ w ∈ W, f w = g w + A₂ * (if c d y < 0 then π ^ 2 / 2 else 0) *
      (κ w * pvCorr (-c d y) (w.map (c · y)))) : (W.map f).sum = (W.map g).sum := by
    rw [List.map_congr_left h, List.sum_map_add, List.sum_map_mul_left]
    split_ifs with h
    · rw [hA h, mul_zero, add_zero]
    · rw [mul_zero, zero_mul, add_zero]
  refine Eq.mp (congrArg _ (hsum _ _ fun w hw => ?_)) H
  have h2 : mwordInfPV (c d y) (w.map (c · y)) = V (d :: w) +
      (if c d y < 0 then π ^ 2 / 2 else 0) * pvCorr (-c d y) (w.map (c · y)) := by
    rw [← hV _ (hW w hw).2.1, pvWords]
    split_ifs with h3 h4 h4
    · simp
    · exact absurd h3.2 h4
    · exact absurd ⟨rfl, h4⟩ h3
    · simp [mwordInfPV, not_lt.1 h4]
  have h3 : mwordPole 1 (c m y) (w.map (c · y)) = if w = [] then (c m y)⁻¹ else
      (V w - V (m :: w.tail)) / (c m y - c (w.headD 0) y) := by
    match w, hW w hw, hn w hw, hmW w hw with
    | [], _, _, _ => simp [mwordPole, mwordPoles]
    | x :: v, h, h4, h5 =>
      have h6 := hJ _ (h.2.2.sublist (.cons_cons m (List.sublist_cons_self x v)))
        (by simpa [hmd.symm] using fun h => h4 (by simp [h]))
      have h7 := hJ _ (h.2.2.sublist (List.sublist_cons_self m _)) h4
      have h8 : mwordPoles (c m y) (v.map (c · y)) 0 = mwordInf (c m y :: v.map (c · y)) := by
        cases v <;> rfl
      simp only [List.map_cons] at h6 h7
      simp [mwordPole, mwordPoles, mwordPoleStep, h5 x (by simp), h8, h6, h7]
  have h4 := hJ _ (hW w hw).1 (by simpa [hed.symm] using hn w hw)
  have h5 := hJ _ (hW w hw).2.2 (by simpa [hmd.symm] using hn w hw)
  simp only [List.map_cons, he] at h4 h5
  rw [h2, h3, h4, h5]; ring

/-- **A dilogarithm as a sum of words.** -/
theorem dilog_words {X : ℝ → ℝ} {l v : ℝ} (D L : List (ℝ × ℝ)) (hD : ∀ p ∈ D, 0 ≤ p.2)
    (hL : ∀ p ∈ L, 0 ≤ p.2) (hX : ∀ t > 0, HasDerivAt X (X t * (D.map fun p =>
      p.1 * (t + p.2)⁻¹).sum) t) (h1 : ∀ t > 0, X t ≠ 0 ∧ X t ≠ 1)
    (hl : ∀ t > 0, log (1 - X t) = l + (L.map fun p => p.1 * mword [p.2] t).sum)
    (h0 : MwordReg (𝓝[>] 0) (fun t => dilogI (X t)) v) {t : ℝ} (ht : 0 < t) :
    dilogI (X t) = v - (D.map fun p => p.1 * (l * mword [p.2] t +
      (L.map fun q => q.1 * mword [p.2, q.2] t).sum)).sum := by
  have hs {t : ℝ} (D : List (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (f' : ℝ → ℝ)
      (hf : ∀ p ∈ D, HasDerivAt (f p.2) (f' p.2) t) : HasDerivAt
        (fun t => (D.map fun p => p.1 * f p.2 t).sum) (D.map fun p => p.1 * f' p.2).sum t := by
    induction D with
    | nil => simpa using hasDerivAt_const t (0 : ℝ)
    | cons p D ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((hf p (by simp)).const_mul _).add (ih fun q hq => hf q (by simp [hq]))
  have hw (x : ℝ) (hx : 0 ≤ x) (w : List ℝ) (hw : ∀ r ∈ w, 0 ≤ r) {t : ℝ} (ht : 0 < t) :=
    mword_hasDerivAt (List.forall_mem_cons.2 ⟨hx, hw⟩) ht
  have z (w : List ℝ) (hw : ∀ r ∈ w, 0 ≤ r) (h : w ≠ []) : MwordReg (𝓝[>] 0) (mword w) 0 := by
    simpa [h] using mword_reg_zero hw
  refine mword_eq_of_deriv (B := t + 1) (f := fun t => dilogI (X t)) (g := fun t => v - (D.map
    fun p => p.1 * (l * mword [p.2] t + (L.map fun q => q.1 * mword [p.2, q.2] t).sum)).sum)
    (d := fun t => -(D.map fun p => p.1 * ((t + p.2)⁻¹ * log (1 - X t))).sum)
    (fun t ht => ?_) (fun t ht => ?_) h0 ?_ ⟨ht, by linarith⟩
  · refine ((i1J3_hasDerivAt_dilogI (h1 t ht.1).2).comp t (hX t ht.1)).congr_deriv ?_
    rw [dilogKer, ite_eq_right (h1 t ht.1).1, neg_mul, ← mul_assoc, div_mul_cancel₀ _ (h1 t ht.1).1,
      ← List.sum_map_mul_left]
    exact congrArg _ (congrArg _ (List.map_congr_left fun p _ => by ring))
  · refine (hs D (fun x t => l * mword [x] t + (L.map fun q => q.1 * mword [x, q.2] t).sum)
      (fun x => (t + x)⁻¹ * log (1 - X t)) fun p hp => ?_).const_sub v
    refine (((hw _ (hD p hp) [] (by simp) ht.1).const_mul l).add (hs L (fun y => mword [p.2, y])
      (fun y => (t + p.2)⁻¹ * mword [y] t) fun q hq =>
        hw _ (hD p hp) _ (by simpa using hL q hq) ht.1)).congr_deriv ?_
    rw [hl t ht.1, mul_add, ← List.sum_map_mul_left]
    simp only [mword_nil, mul_left_comm]; ring
  · have h2 := (mwordReg_const (𝓝[>] 0) v).sub (mwordReg_sum D fun p hp =>
      (((z [p.2] (by simpa using hD p hp) (by simp)).const_mul l).add (mwordReg_sum L fun q hq =>
        (z [p.2, q.2] (by simp [hD p hp, hL q hq]) (by simp)).const_mul q.1)).const_mul p.1)
    simpa using h2

/-- A dilogarithm as a word at infinity. -/
theorem dilog_inf {c : ℝ} (hc : 0 < c) : dilogI (1 - c) = -mwordInf [1, c] := by
  rcases eq_or_ne c 1 with rfl | h
  · rw [sub_self, dilogI_zero, mwordInf_c11, neg_zero]
  have hX {t : ℝ} (ht : 0 < t) : 1 - (1 - c) * (t + 1)⁻¹ = c * (t / c + 1) / (t + 1) := by
    field_simp; ring
  have key {t : ℝ} (ht : 0 < t) := dilog_words (X := fun t => (1 - c) * (t + 1)⁻¹) (l := log c)
    (v := dilogI (1 - c)) [(-1, 1)] [(1, c), (-1, 1)] (by simp) (by simp [hc.le]) (fun t ht =>
      ((((hasDerivAt_id t).add_const 1).inv (by simp; positivity)).const_mul _).congr_deriv
        (by simp; field_simp)) (fun t ht => ⟨mul_ne_zero (sub_ne_zero.2 h.symm) (by positivity),
          fun h => by have := hX ht; rw [h, sub_self] at this; exact absurd this (by positivity)⟩)
    (fun t ht => by
      rw [hX ht, log_div (by positivity) (by positivity), log_mul hc.ne' (by positivity),
        lk_log hc ht, show t + 1 = t / 1 + 1 by simp, lk_log one_pos ht]; simp; ring)
    (by simpa [Function.comp_def] using mwordReg_of_hasDerivAt (((
          i1J3_hasDerivAt_dilogI (x := (1 - c) * (0 + 1)⁻¹)
      (by simpa using hc.ne')).comp 0 ((((hasDerivAt_id (0 : ℝ)).add_const 1).inv
        (by simp)).const_mul (1 - c))))) ht
  have r (w : List ℝ) (hw : ∀ x ∈ w, 0 ≤ x) := mword_reg_atTop hw
  have h1 := ((((r [1] (by simp)).const_mul (log c)).add (r [1, c] (by simp [hc.le]))).sub
    (r [1, 1] (by simp))).add (mwordReg_const atTop (dilogI (1 - c)))
  have h2 : Tendsto (fun t : ℝ => dilogI ((1 - c) * (t + 1)⁻¹)) atTop (𝓝 0) := by
    simpa [dilogI_zero, Function.comp_def] using (i1J3_continuous_dilogI.tendsto _).comp
      ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).const_mul
        (1 - c))
  have h3 := (h1.congr ((eventually_gt_atTop 0).mono fun t ht => ?_)).eq_of_tendsto_atTop h2
  · rw [mwordInf_c1, mwordInf_c11] at h3; linarith
  · rw [key ht]; simp; ring

/-- The dilogarithm of `1 - (t / a + 1) / (t / b + 1)` as a sum of words. -/
theorem dilog_ratio {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (ht : 0 < t) :
    dilogI (1 - (t / a + 1) / (t / b + 1)) =
      mword [0, b] t - mword [0, a] t + mword [b, a] t - mword [b, b] t := by
  have hX {t : ℝ} (ht : 0 ≤ t) : 1 - (t / a + 1) / (t / b + 1) = (1 - b / a) * (t / (t + b)) := by
    field_simp; ring
  have hd {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => 1 - (t / a + 1) / (t / b + 1))
      (-((t / a + 1) * (t + a)⁻¹ * (t / b + 1) - (t / a + 1) * ((t / b + 1) * (t + b)⁻¹)) /
        (t / b + 1) ^ 2) t :=
    (((lk_lin ha ht).div (lk_lin hb ht) (by positivity)).const_sub 1).congr_deriv (by ring)
  have := dilog_words (X := fun t => 1 - (t / a + 1) / (t / b + 1)) (l := 0) (v := 0)
    [(1, 0), (-1, b)] [(1, a), (-1, b)] (by simp [hb.le]) (by simp [ha.le, hb.le])
    (fun t ht => (hd ht.le).congr_deriv (by simp; field_simp; ring))
    (fun t ht => ⟨?_, fun h => by
      have : 0 < (t / a + 1) / (t / b + 1) := by positivity
      linarith⟩)
    (fun t ht => by
      rw [sub_sub_cancel, log_div (by positivity) (by positivity), lk_log ha ht, lk_log hb ht]
      simp; ring)
    (by simpa [Function.comp_def, dilogI_zero] using mwordReg_of_hasDerivAt (
          (i1J3_hasDerivAt_dilogI (x := 1 - (0 / a + 1) / (0 / b + 1)) (by simp)).comp 0
            (hd le_rfl))) ht
  · rw [this]; simp; ring
  · rw [hX ht.le]
    exact mul_ne_zero (sub_ne_zero.2 fun h => hab ((eq_div_iff ha.ne').1 h |>.symm ▸ by simp))
      (by positivity)

end QED.ThreeLoopE
