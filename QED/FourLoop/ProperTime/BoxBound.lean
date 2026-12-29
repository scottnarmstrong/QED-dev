/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.ProperTime.Chart
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Powers of the ratios from vanishing at the faces

`Chart.HasJets.norm_le`: a function on the cube with the derivatives of `Chart.HasJets` that
vanishes at the faces is bounded by the product of the powers `r i ^ maxOrder i`. The proof takes
differences in the four variables one after the other.
-/

@[expose] public section

open QED.DimReg.DilVal Set Filter Topology

namespace QED.FourLoop.ProperTime

noncomputable section

/-- A succession of differences at scaled arguments, with powers (k) through (k+n-1). -/
private def dilation (q : ℝ) : ℕ → ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, _, f, x => f x
  | n + 1, k, f, x =>
    dilation q n (k + 1) f x - ((q : ℂ) ^ k)⁻¹ * dilation q n (k + 1) f (q * x)

/-- Scaling by a positive ratio at most one preserves the two slice intervals. -/
private theorem dilation_maps (q : ℝ) (hq : q ∈ Ioc 0 1) :
    MapsTo (fun x => q * x) (Icc 0 1) (Icc 0 1) ∧
    MapsTo (fun x => q * x) (Ioc 0 1) (Ioc 0 1) := by
  refine ⟨fun x hx => ⟨mul_nonneg hq.1.le hx.1, ?_⟩,
    fun x hx => ⟨mul_pos hq.1 hx.1, ?_⟩⟩ <;>
    exact (mul_le_of_le_one_left (by linarith [hx.1]) hq.2).trans hx.2

/-- Differentiating a scaled difference lowers its exponent by one. -/
private theorem dilation_deriv (q : ℝ) (hq : q ∈ Ioc 0 1) (n k : ℕ)
    {f g : ℝ → ℂ}
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g x) (Icc 0 1) x)
    (x : ℝ) (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (dilation q n (k + 1) f) (dilation q n k g x) (Icc 0 1) x := by
  induction n generalizing k x with
  | zero => exact hd x hx
  | succ n ih =>
    have hm := (dilation_maps q hq).1
    have hlin : HasDerivWithinAt (fun y : ℝ => q * y) q (Icc 0 1) x :=
      (by simpa using (hasDerivAt_id x).const_mul q :
        HasDerivAt (fun y : ℝ => q * y) q x).hasDerivWithinAt
    have hscaled := (ih (k + 1) (q * x) (hm hx)).scomp x hlin hm
    have h := (ih (k + 1) x hx).sub (hscaled.const_mul (((q : ℂ) ^ (k + 1))⁻¹))
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.1.ne'
    have he : (((q : ℂ) ^ (k + 1))⁻¹) * (q : ℂ) = (((q : ℂ) ^ k)⁻¹) := by
      rw [pow_succ, mul_inv_rev]
      rw [mul_right_comm, inv_mul_cancel₀ hq0, one_mul]
    simpa only [dilation, Function.comp_def, Pi.sub_def, Complex.real_smul, ← mul_assoc, he] using h

/-- Repeated mean value inequalities bound the differences by the highest jet. -/
private theorem dilation_bound (q : ℝ) (hq : q ∈ Ioc 0 1) (n : ℕ) (F : ℕ → ℝ → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (hd : ∀ k < n, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (F k) (F (k + 1) x) (Icc 0 1) x)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖F n x‖ ≤ B)
    (x : ℝ) (hx : x ∈ Icc 0 1) : ‖dilation q n 0 (F 0) x‖ ≤ B * x ^ n := by
  induction n generalizing F x with
  | zero => simpa [dilation] using hb x hx
  | succ n ih =>
    have hqx := (dilation_maps q hq).1 hx
    have hle : q * x ≤ x := mul_le_of_le_one_left hx.1 hq.2
    have hs : Icc (q * x) x ⊆ Icc 0 1 :=
      Icc_subset_Icc hqx.1 hx.2
    have hd' := dilation_deriv q hq n 0 (fun y hy => hd 0 (by omega) y hy)
    have hb' (y : ℝ) (hy : y ∈ Icc (q * x) x) : ‖dilation q n 0 (F 1) y‖ ≤ B * x ^ n := by
      have h := ih (fun k => F (k + 1)) (fun k hk => hd (k + 1) (by omega))
        hb y (hs hy)
      exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hs hy).1 hy.2 _) hB)
    have h := (convex_Icc (q * x) x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hd' y (hs hy)).mono hs) hb' (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
    simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at h
    simp only [dilation, pow_zero, inv_one, one_mul, pow_succ]
    rw [← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hqx.1)
      (mul_nonneg hB (pow_nonneg hx.1 n)))

/-- Scaled differences commute with differentiation in a separate parameter. -/
private theorem dilation_param_deriv (q : ℝ) (hq : q ∈ Ioc 0 1) (n k : ℕ)
    {f : ℝ → ℝ → ℂ} {g : ℝ → ℂ} {x : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun y => f y t) (g t) (Icc 0 1) x)
    (t : ℝ) (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (fun y => dilation q n k (f y) t) (dilation q n k g t) (Icc 0 1) x := by
  induction n generalizing k t with
  | zero => exact h t ht
  | succ n ih =>
    exact (ih (k + 1) t ht).sub
      ((ih (k + 1) (q * t) ((dilation_maps q hq).1 ht)).const_mul _)

/-- Scaled differences preserve pointwise limits taken in a separate parameter. -/
private theorem dilation_param_limit (q : ℝ) (hq : q ∈ Ioc 0 1) (n k : ℕ)
    {f : ℝ → ℝ → ℂ} {g : ℝ → ℂ} {L : Filter ℝ}
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, Tendsto (fun y => f y t) L (𝓝 (g t)))
    (t : ℝ) (ht : t ∈ Ioc 0 1) :
    Tendsto (fun y => dilation q n k (f y) t) L (𝓝 (dilation q n k g t)) := by
  induction n generalizing k t with
  | zero => exact h t ht
  | succ n ih =>
    exact (ih (k + 1) t ht).sub
      (tendsto_const_nhds.mul (ih (k + 1) (q * t) ((dilation_maps q hq).2 ht)))

/-- Normalization by the face-vanishing power commutes with each difference. -/
private theorem dilation_div (q : ℝ) (n k : ℕ) (f : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    dilation q n k (fun t => f t / c) x = dilation q n k f x / c := by
  induction n generalizing k x with
  | zero => rfl
  | succ n ih => simp [dilation, ih, sub_div, mul_div_assoc]

/-- A normalized scaled argument tends to the same leading value when its face ratio vanishes. -/
private theorem dilation_normalized_limit (n k p : ℕ) (hp : k + n ≤ p + 1) {f : ℝ → ℂ}
    (hf : Tendsto (fun x : ℝ => f x / (x : ℂ)^p) (𝓝[>] 0) (𝓝 0))
    {φ : ℝ → ℝ} {a : ℝ} {b : ℂ}
    (hφ : Tendsto φ (𝓝[>] 0) (𝓝 a)) (hpos : ∀ᶠ q in 𝓝[>] (0 : ℝ), 0 < φ q)
    (hb : Tendsto (fun q : ℝ => f (φ q) / (φ q : ℂ)^p) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun q : ℝ => dilation q n k f (φ q) / (φ q : ℂ)^p) (𝓝[>] 0) (𝓝 b) := by
  induction n generalizing k φ a b with
  | zero => exact hb
  | succ n ih =>
    have hq : ∀ᶠ q in 𝓝[>] (0 : ℝ), 0 < q := eventually_mem_nhdsWithin
    have hid : Tendsto (fun q : ℝ => q) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have hmul : Tendsto (fun q => q * φ q) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using hid.mul hφ
    have hmulpos : ∀ᶠ q in 𝓝[>] (0 : ℝ), 0 < q * φ q :=
      hq.mp (hpos.mono fun q hφq hq' => mul_pos hq' hφq)
    have hright : Tendsto (fun q => q * φ q) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hmul, hmulpos⟩
    have h₁ := ih (k + 1) (by omega) hφ hpos hb
    have h₂ := ih (k + 1) (by omega) hmul hmulpos (hf.comp hright)
    have hpow := ((Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp hid).pow (p - k)
    have h := h₁.sub (hpow.mul h₂)
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hq, hpos] with q hq hφq
    simp only [dilation, sub_div, Complex.ofReal_mul, mul_pow]
    have hc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hφc : (φ q : ℂ) ≠ 0 := by exact_mod_cast hφq.ne'
    have he : (q : ℂ)^p = (q : ℂ)^k * (q : ℂ)^(p-k) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    congr 1
    rw [he]
    field_simp
    exact mul_comm _ _

/-- In the limit of a vanishing ratio the differences recover the function value. -/
private theorem dilation_limit (n : ℕ) {f : ℝ → ℂ}
    (hf : Tendsto (fun x : ℝ => f x / (x : ℂ)^(n - 1)) (𝓝[>] 0) (𝓝 0))
    (x : ℝ) (hx : 0 < x) :
    Tendsto (fun q : ℝ => dilation q n 0 f x) (𝓝[>] 0) (𝓝 (f x)) := by
  have h := dilation_normalized_limit n 0 (n - 1) (by omega) hf
    (φ := fun _ => x) tendsto_const_nhds (Eventually.of_forall fun _ => hx) tendsto_const_nhds
  have hx' : (x : ℂ)^(n - 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hx.ne')
  simpa only [div_mul_cancel₀ _ hx'] using h.mul_const ((x : ℂ)^(n - 1))

/-- Apply the scaled differences in the listed chart coordinates. -/
private def boxDifferences (C : Chart) (q : Times) : List Photon → (Times → ℂ) → Times → ℂ
  | [], f, r => f r
  | i :: s, f, r => dilation (q i) (C.maxOrder i) 0
      (fun x => boxDifferences C q s f (Function.update r i x)) (r i)

/-- Only the ratios in the selected coordinates enter these differences. -/
private theorem boxDifferences_congr (C : Chart) {q q' : Times} {s : List Photon}
    (h : ∀ i ∈ s, q i = q' i) (f : Times → ℂ) (r : Times) :
    boxDifferences C q s f r = boxDifferences C q' s f r := by
  induction s generalizing r with
  | nil => rfl
  | cons i s ih =>
    simp only [boxDifferences, h i (by simp)]
    congr 1
    exact funext fun x => ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _

/-- A derivative outside the selected coordinates passes through their differences. -/
private theorem boxDifferences_deriv (C : Chart) (q : Times) (hq : ∀ i, q i ∈ Ioc 0 1)
    {s : List Photon} {i : Photon} (hi : i ∉ s) {f g : Times → ℂ}
    (h : ∀ r ∈ cube, HasDerivWithinAt (fun y => f (Function.update r i y)) (g r)
      (Icc 0 1) (r i))
    {r : Times} (hr : r ∈ cube) :
    HasDerivWithinAt (fun y => boxDifferences C q s f (Function.update r i y))
      (boxDifferences C q s g r) (Icc 0 1) (r i) := by
  induction s generalizing r with
  | nil => exact h r hr
  | cons j s ih =>
    have hij : i ≠ j := fun he => hi (he ▸ List.mem_cons_self)
    have his : i ∉ s := fun hm => hi (List.mem_cons_of_mem _ hm)
    have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt
          (fun y => boxDifferences C q s f (Function.update (Function.update r i y) j t))
          (boxDifferences C q s g (Function.update r j t)) (Icc 0 1) (r i) := by
      simpa only [Function.update_of_ne hij, Function.update_comm hij] using
        ih his (update_mem_cube hr j ht)
    simpa only [boxDifferences, Function.update_of_ne hij.symm] using
      dilation_param_deriv (q j) (hq j) (C.maxOrder j) 0 hd (r j) ⟨hr.1 j, hr.2 j⟩

/-- A vanishing face limit outside the selected coordinates passes through their differences. -/
private theorem boxDifferences_vanish (C : Chart) (q : Times) (hq : ∀ i, q i ∈ Ioc 0 1)
    {s : List Photon} {i : Photon} (hi : i ∉ s) {f : Times → ℂ} (hv : C.VanishesAtFaces f)
    {r : Times} (hr : r ∈ positiveCube) :
    Tendsto (fun y : ℝ => boxDifferences C q s f (Function.update r i y) /
      (y : ℂ) ^ (C.maxOrder i - 1)) (𝓝[>] 0) (𝓝 0) := by
  induction s generalizing r with
  | nil => exact hv r hr i
  | cons j s ih =>
    have hij : i ≠ j := fun he => hi (he ▸ List.mem_cons_self)
    have his : i ∉ s := fun hm => hi (List.mem_cons_of_mem _ hm)
    have ht (t : ℝ) (ht' : t ∈ Ioc (0 : ℝ) 1) :
        Tendsto (fun y : ℝ => boxDifferences C q s f
          (Function.update (Function.update r i y) j t) /
          (y : ℂ) ^ (C.maxOrder i - 1)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
      simpa only [Function.update_comm hij] using ih his (update_mem_positiveCube hr j ht')
    have hz (n k : ℕ) (x : ℝ) : dilation (q j) n k (fun _ => 0) x = 0 := by
      induction n generalizing k x with
      | zero => rfl
      | succ n ih => simp [dilation, ih]
    simpa only [boxDifferences, Function.update_of_ne hij.symm, dilation_div, hz] using
      dilation_param_limit (q j) (hq j) (C.maxOrder j) 0 ht
        (r j) ⟨mem_orth.mp hr.2 j, hr.1.2 j⟩

/-- A direction absent from a jet can be prepended up to its full order. -/
private theorem allowed_replicate (C : Chart) {l : List Photon} (hl : C.IsAllowed l)
    {i : Photon} (hi : i ∉ l) {k : ℕ} (hk : k ≤ C.maxOrder i) :
    C.IsAllowed (List.replicate k i ++ l) := by
  intro j
  rw [List.count_append]
  by_cases h : j = i
  · subst j
    simpa [List.count_eq_zero.mpr hi] using hk
  · simpa [List.count_replicate, h, Ne.symm h] using hl j

/-- The difference bound accumulates one factor for each new direction. -/
private theorem boxDifferences_bound (C : Chart) (q : Times) (hq : ∀ i, q i ∈ Ioc 0 1)
    {U : List Photon → Times → ℂ} {M : ℝ} (hM : 0 ≤ M) (hU : C.HasJets U M)
    {s : List Photon} (hs : s.Nodup) {l : List Photon} (hl : C.IsAllowed l)
    (hd : ∀ i ∈ s, i ∉ l) {r : Times} (hr : r ∈ cube) :
    ‖boxDifferences C q s (U l) r‖ ≤ M * (s.map fun i => r i ^ C.maxOrder i).prod := by
  induction s generalizing l r with
  | nil => simpa [boxDifferences] using (hU l hl).2 r hr |>.1
  | cons i s ih =>
    obtain ⟨his, hs⟩ := List.nodup_cons.mp hs
    have hil := hd i (by simp)
    let F (k : ℕ) (x : ℝ) :=
      boxDifferences C q s (U (List.replicate k i ++ l)) (Function.update r i x)
    let B := M * (s.map fun j => r j ^ C.maxOrder j).prod
    have hB : 0 ≤ B := mul_nonneg hM (List.prod_nonneg fun x hx => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact pow_nonneg (hr.1 j) _)
    have hF (k : ℕ) (hk : k < C.maxOrder i) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (F k) (F (k + 1) x) (Icc 0 1) x := by
      have h₀ := allowed_replicate C hl hil hk.le
      have h₁ := allowed_replicate C hl hil (Nat.succ_le_of_lt hk)
      have hder (v : Times) (hv : v ∈ cube) :=
        (hU _ h₀).2 v hv |>.2 i (by simpa only [List.replicate_succ, List.cons_append] using h₁)
      simpa only [F, Function.update_idem, Function.update_self, List.replicate_succ,
        List.cons_append] using boxDifferences_deriv C q hq his hder (update_mem_cube hr i hx)
    have htop (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ‖F (C.maxOrder i) x‖ ≤ B := by
      have hdisj (j : Photon) (hj : j ∈ s) : j ∉ List.replicate (C.maxOrder i) i ++ l := by
        have hji : j ≠ i := fun he => his (he ▸ hj)
        simp [List.mem_replicate, hji, hd j (List.mem_cons_of_mem _ hj)]
      have hp : (s.map fun j => (Function.update r i x) j ^ C.maxOrder j) =
          s.map fun j => r j ^ C.maxOrder j := by
        apply List.map_congr_left
        intro j hj
        have hji : j ≠ i := fun he => his (he ▸ hj)
        rw [Function.update_of_ne hji]
      simpa only [F, B,
          hp] using ih hs (allowed_replicate C hl hil le_rfl) hdisj (update_mem_cube hr i hx)
    have h := dilation_bound (q i) (hq i) _ F B hB hF htop (r i) ⟨hr.1 i, hr.2 i⟩
    simpa only [F, B, boxDifferences, List.replicate_zero, List.nil_append, List.map_cons,
      List.prod_cons, mul_left_comm (r i ^ C.maxOrder i), mul_comm _ (r i ^ C.maxOrder i),
      mul_assoc] using h

/-- Remove the scaled differences by taking one ratio to zero at a time. -/
private theorem boxDifferences_unlimit (C : Chart) {f : Times → ℂ} (hv : C.VanishesAtFaces f)
    {s : List Photon} (hs : s.Nodup) {r : Times} (hr : r ∈ positiveCube) {B : ℝ}
    (h : ∀ q : Times, (∀ i, q i ∈ Ioc 0 1) → ‖boxDifferences C q s f r‖ ≤ B) :
    ‖f r‖ ≤ B := by
  induction s with
  | nil => exact h 1 (fun _ => ⟨zero_lt_one, le_rfl⟩)
  | cons i s ih =>
    obtain ⟨his, hs⟩ := List.nodup_cons.mp hs
    apply ih hs
    intro q hq
    have hv' := boxDifferences_vanish C q hq his hv hr
    have hlim := dilation_limit (C.maxOrder i) hv' (r i) (mem_orth.mp hr.2 i)
    rw [Function.update_eq_self] at hlim
    refine le_of_tendsto hlim.norm ?_
    have hnear : ∀ᶠ p in 𝓝[>] (0 : ℝ), p ∈ Ioc (0 : ℝ) 1 := by
      filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))]
        with p hp hp' using ⟨hp, hp'.le⟩
    filter_upwards [hnear] with p hp
    let q' := Function.update q i p
    have hq' (j : Photon) : q' j ∈ Ioc 0 1 := by
      by_cases hj : j = i
      · subst j
        simpa [q'] using hp
      · simpa [q', Function.update_of_ne hj] using hq j
    have he : ∀ j ∈ s, q' j = q j := by
      intro j hj
      have hji : j ≠ i := fun hji => his (hji ▸ hj)
      exact Function.update_of_ne hji p q
    simpa only [boxDifferences, q', Function.update_self, boxDifferences_congr C he] using h q' hq'

/-- The one-variable face limits and the bounded, ordered jets give the product bound. -/
theorem Chart.HasJets.norm_le {C : Chart} {U : List Photon → Times → ℂ} {M : ℝ}
    (hU : C.HasJets U M) (hv : C.VanishesAtFaces (U [])) {r : Times} (hr : r ∈ positiveCube) :
    ‖U [] r‖ ≤ M * ∏ i, r i ^ C.maxOrder i := by
  have hl : C.IsAllowed [] := fun i => by simp
  have hM := (norm_nonneg _).trans ((hU [] hl).2 r hr.1).1
  let s : List Photon := [0, 1, 2, 3]
  have hs : s.Nodup := by decide
  have huniv : s.toFinset = Finset.univ := by
    ext i
    fin_cases i <;> decide
  rw [← huniv, List.prod_toFinset _ hs]
  apply boxDifferences_unlimit C hv hs hr
  intro q hq
  exact boxDifferences_bound C q hq hM hU hs hl (by simp) hr.1

end

end QED.FourLoop.ProperTime

end
