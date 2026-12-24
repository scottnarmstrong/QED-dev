/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4Image
public import QED.Polylog.HPLMobius
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import QED.Polylog.ExtraIntegrals

/-!
# The substitution `y ↦ (1 - y)/(1 + y)` for words in five letters

The extension of `QED.Polylog.HPLMobius` to the letters `qa`, `qb`. The involution
`φ(t) = (1 - t)/(1 + t)` of `[0, 1]` pulls the kernels back by
`0 ↦ 1 + (-1)`, `1 ↦ 0 - (-1)`, `-1 ↦ -1`, `qa ↦ qa`, `qb ↦ (-1) - qb`, up to a common sign that
is absorbed by the reversal of the path. For a word `w` with first letter not `1` and last
letter not `0`, `hpl4 w 1` is the signed sum of `hpl4 w' 1` over the images `w'` of `w` reversed.

A word that starts with `1` has no value at `1`. For a word that ends with `0` the value exists,
but the rule fails (terms with `log 2`); its trailing zeros are removed first by the shuffle
product `hpl4_one_mul_hpl4_one` with `hpl4 [zero] 1 = 0`.

The proof is the path composition of `QED.Polylog.HPLMobius`: `Φ(x) = ∑_{w = u v} G(u)(x) H(v; x)`
has derivative zero on `(0, 1)`.

## Main definitions

* `QED.Polylog.HPL4.mob4Letter`, `QED.Polylog.HPL4.mob4Image`: the images of a letter and of a
  word; the word is reversed in `mob4Image`.

## Main results

* `QED.Polylog.HPL4.hpl4_one_eq_mob4Image`: the substitution theorem at `1`.
-/

@[expose] public section

open Real Set Filter Topology
open QED.Polylog.HPL

namespace QED.Polylog.HPL4

open Letter4

/-- The signed images of a letter under `t ↦ (1 - t)/(1 + t)`:
`0 ↦ 1 + (-1)`, `1 ↦ 0 - (-1)`, `-1 ↦ -1`, `qa ↦ qa`, `qb ↦ (-1) - qb`. -/
def mob4Letter : Letter4 → List (ℤ × Letter4)
  | zero => [(1, one), (1, negOne)]
  | one => [(1, zero), (-1, negOne)]
  | negOne => [(1, negOne)]
  | qa => [(1, qa)]
  | qb => [(1, negOne), (-1, qb)]

/-- The image of a word under `t ↦ (1 - t)/(1 + t)`: the word is reversed and each letter is
replaced by its images. -/
def mob4Image (w : List Letter4) : List (ℤ × List Letter4) := wordImage mob4Letter w.reverse

/-- The pullback of the kernels. -/
theorem mob4Letter_kernel (c : Letter4) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ((mob4Letter c).map fun p => (p.1 : ℝ) * p.2.kernel (mobMap x)).sum *
      (-2 / (1 + x) ^ 2) = -c.kernel x := by
  have h0 : x ≠ 0 := hx.1.ne'
  have h1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have h2 : 1 + x ≠ 0 := by linarith [hx.1]
  have h3 : 1 + x ^ 2 ≠ 0 := by positivity
  have k0 : (mobMap x)⁻¹ = (1 + x) / (1 - x) := by rw [mobMap, inv_div]
  have k1 : (1 - mobMap x)⁻¹ = (1 + x) / (2 * x) := by
    rw [mobMap, show 1 - (1 - x) / (1 + x) = 2 * x / (1 + x) by field_simp; ring, inv_div]
  have kn : (1 + mobMap x)⁻¹ = (1 + x) / 2 := by
    rw [mobMap, show 1 + (1 - x) / (1 + x) = 2 / (1 + x) by field_simp; ring, inv_div]
  have ka : (1 + mobMap x ^ 2)⁻¹ = (1 + x) ^ 2 / (2 * (1 + x ^ 2)) := by
    rw [mobMap, show 1 + ((1 - x) / (1 + x)) ^ 2 = 2 * (1 + x ^ 2) / (1 + x) ^ 2 by
      field_simp; ring, inv_div]
  cases c <;> simp only [mob4Letter, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    kernel_zero, kernel_one, kernel_negOne, kernel_qa, kernel_qb, k0, k1, kn, ka] <;> push_cast
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · rw [mobMap]
    field_simp
    ring

/-! ### The prefix function `G` -/

/-- `G q x = ∑_{(k, u') ∈ wordImage mob4Letter q} k H(u'; φ(x))`. -/
noncomputable def mob4G (q : List Letter4) (x : ℝ) : ℝ :=
  hpl4Eval (wordImage mob4Letter q) (mobMap x)

/-- The derivative of `mob4G`: `0` for `q = []` and `-f c (x) G q' x` for `q = c :: q'`. -/
noncomputable def mob4GDeriv : List Letter4 → ℝ → ℝ
  | [], _ => 0
  | c :: q, x => -(c.kernel x * mob4G q x)

theorem mob4G_nil : mob4G [] = fun _ => 1 := by
  funext x
  simp [mob4G, wordImage]

theorem hasDerivAt_mob4G (q : List Letter4) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (mob4G q) (mob4GDeriv q x) x := by
  cases q with
  | nil =>
    rw [mob4G_nil]
    exact hasDerivAt_const x 1
  | cons c q =>
    have h1 : 0 < 1 + x := by linarith [hx.1]
    have h := (hasDerivAt_hpl4Eval_wordImage mob4Letter c q (mobMap_mem_Ioo hx)).comp x
      (hasDerivAt_mobMap h1)
    refine h.congr_deriv ?_
    rw [mob4GDeriv, mob4G, ← neg_mul, ← mob4Letter_kernel c hx]
    ring

/-! ### Words of the image -/

theorem not_zeros_of_mem_mob4 : ∀ {q : List Letter4}, (∃ c ∈ q, c ≠ one) →
    ∀ r ∈ wordImage mob4Letter q, ¬MwordZeros zero r.2
  | [], ⟨c, hc, _⟩, _, _ => by simp at hc
  | c :: q, hq, r, hr => by
    obtain ⟨p, hp, r', hr', rfl⟩ := mem_wordImage_cons hr
    simp only [mwordZeros_cons, not_and]
    intro h0
    by_cases hc : c = one
    · have hq' : ∃ c ∈ q, c ≠ one := by
        obtain ⟨d, hd, hd1⟩ := hq
        rcases List.mem_cons.1 hd with rfl | hd
        · exact absurd hc hd1
        · exact ⟨d, hd, hd1⟩
      exact not_zeros_of_mem_mob4 hq' r' hr'
    · have : ∀ d : Letter4, d ≠ one → ∀ p ∈ mob4Letter d, p.2 ≠ zero := by
        intro d hd
        cases d <;> first | exact absurd rfl hd | decide
      exact absurd h0 (this c hc p hp)

theorem head_ne_one_of_mem_mob4 {q : List Letter4} (hq : q.head? ≠ some zero)
    {r : ℤ × List Letter4} (hr : r ∈ wordImage mob4Letter q) : r.2.head? ≠ some one := by
  cases q with
  | nil => simp only [wordImage, List.mem_singleton] at hr; subst hr; simp
  | cons c q =>
    obtain ⟨p, hp, r', -, rfl⟩ := mem_wordImage_cons hr
    have : ∀ d : Letter4, d ≠ zero → ∀ p ∈ mob4Letter d, p.2 ≠ one := by
      intro d hd
      cases d <;> first | exact absurd rfl hd | decide
    simpa using this c (by simpa using hq) p hp

/-- No word of the image starts with `1` if the word does not end with `0`. -/
theorem head_ne_one_of_mem_mob4Image {w : List Letter4} (h0 : w.getLast? ≠ some zero)
    {r : ℤ × List Letter4} (hr : r ∈ mob4Image w) : r.2.head? ≠ some one :=
  head_ne_one_of_mem_mob4 (by rwa [List.head?_reverse]) hr

/-! ### Bounds and limits -/

theorem abs_hpl4_le_rpow {w : List Letter4} (hw : ¬MwordZeros zero w) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) (1 / 2), |hpl4 w t| ≤ C * t ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, h⟩ := mwordK_local_bound (w := w) (fun a _ => good_kernel a)
    (by norm_num : (1 / 2 : ℝ) < 1) (ε := 1 / 4) (by norm_num) le_rfl
  exact ⟨C, hC, fun t ht => (h t ht).2 hw⟩

/-- A common bound for the words of a signed list is a bound for its value. -/
theorem abs_hpl4Eval_le {S : Set ℝ} {g : ℝ → ℝ} : ∀ (L : List (ℤ × List Letter4)),
    (∀ r ∈ L, ∃ C, 0 ≤ C ∧ ∀ t ∈ S, |hpl4 r.2 t| ≤ C * g t) →
    ∃ C, 0 ≤ C ∧ ∀ t ∈ S, |hpl4Eval L t| ≤ C * g t
  | [], _ => ⟨0, le_rfl, fun t _ => by simp⟩
  | r :: L, hL => by
    obtain ⟨C, hC, hCb⟩ := abs_hpl4Eval_le L fun r' hr' => hL r' (List.mem_cons_of_mem _ hr')
    obtain ⟨D, hD, hDb⟩ := hL r List.mem_cons_self
    refine ⟨|(r.1 : ℝ)| * D + C, by positivity, fun t ht => ?_⟩
    rw [hpl4Eval_cons]
    calc |(r.1 : ℝ) * hpl4 r.2 t + hpl4Eval L t|
        ≤ |(r.1 : ℝ)| * |hpl4 r.2 t| + |hpl4Eval L t| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |(r.1 : ℝ)| * (D * g t) + C * g t :=
          add_le_add (mul_le_mul_of_nonneg_left (hDb t ht) (abs_nonneg _)) (hCb t ht)
      _ = (|(r.1 : ℝ)| * D + C) * g t := by ring

theorem getLast?_ne_of_cons4 {c : Letter4} {v : List Letter4}
    (h : (c :: v).getLast? ≠ some zero) : v.getLast? ≠ some zero := by
  cases v with
  | nil => simp
  | cons d v => simpa [List.getLast?_cons_cons] using h

theorem not_zeros_of_getLast?4 {v : List Letter4} (hv : v ≠ []) (h : v.getLast? ≠ some zero) :
    ¬MwordZeros zero v := fun hz => h (by
  rw [List.getLast?_eq_some_getLast hv, hz _ (List.getLast_mem hv)])

/-- `G q x H(v; x) → 0` as `x → 0⁺` when `v` is not all zeros. -/
theorem tendsto_mob4G_mul_hpl4_zero (q : List Letter4) {v : List Letter4}
    (hv : ¬MwordZeros zero v) :
    Tendsto (fun x => mob4G q x * hpl4 v x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, hCv⟩ := abs_hpl4_le_rpow hv
  obtain ⟨D, hD, hDu⟩ := abs_hpl4Eval_le (wordImage mob4Letter q)
    fun r _ => abs_hpl4_le_one_sub_rpow r.2 (ε := 1 / 8) (by norm_num)
  refine tendsto_zero_of_abs_le_rpow (C := D * C) (r := 1 / 8) (b := 1 / 3) (by norm_num)
    (by norm_num) fun t ht => ?_
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have hφ : mobMap t ∈ Ico (1 / 2 : ℝ) 1 := by
    refine ⟨?_, (div_lt_one h1t).2 (by linarith [ht.1])⟩
    rw [mobMap, le_div_iff₀ h1t]
    linarith [ht.2]
  have hle : t ≤ 1 - mobMap t := by
    rw [mobMap, show 1 - (1 - t) / (1 + t) = 2 * t / (1 + t) by field_simp; ring,
      le_div_iff₀ h1t]
    nlinarith [ht.1, ht.2]
  have h1 : |mob4G q t| ≤ D * t ^ (-(1 / 8) : ℝ) := by
    exact (hDu _ hφ).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ht.1 hle (by norm_num)) hD)
  rw [abs_mul]
  calc |mob4G q t| * |hpl4 v t| ≤ (D * t ^ (-(1 / 8) : ℝ)) * (C * t ^ (1 / 4 : ℝ)) :=
        mul_le_mul h1 (hCv t ⟨ht.1, by linarith [ht.2]⟩) (abs_nonneg _)
          (mul_nonneg hD (rpow_nonneg ht.1.le _))
    _ = D * C * (t ^ (-(1 / 8) : ℝ) * t ^ (1 / 4 : ℝ)) := by ring
    _ = D * C * t ^ (1 / 8 : ℝ) := by
      rw [← rpow_add ht.1]
      norm_num

/-- `G q x H(v; x) → 0` as `x → 1⁻` when `q` has a letter other than `1`. -/
theorem tendsto_mob4G_mul_hpl4_one {q : List Letter4} (hq : ∃ c ∈ q, c ≠ one) (v : List Letter4) :
    Tendsto (fun x => mob4G q x * hpl4 v x) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C, hC, hCq⟩ := abs_hpl4Eval_le (wordImage mob4Letter q)
    fun r hr => abs_hpl4_le_rpow (not_zeros_of_mem_mob4 hq r hr)
  obtain ⟨D, hD, hDv⟩ := abs_hpl4_le_one_sub_rpow v (ε := 1 / 8) (by norm_num)
  have h0 : Tendsto (fun s => mob4G q (1 - s) * hpl4 v (1 - s)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_of_abs_le_rpow (C := C * D) (r := 1 / 8) (b := 1 / 2) (by norm_num)
      (by norm_num) fun s hs => ?_
    have h2s : 0 < 1 + (1 - s) := by linarith [hs.2]
    have hφ0 : 0 < mobMap (1 - s) := div_pos (by linarith [hs.1]) h2s
    have hφs : mobMap (1 - s) ≤ s := by
      rw [mobMap, div_le_iff₀ h2s]
      nlinarith [hs.1, hs.2]
    have h1 : |mob4G q (1 - s)| ≤ C * s ^ (1 / 4 : ℝ) := by
      refine (hCq _ ⟨hφ0, hφs.trans hs.2⟩).trans ?_
      gcongr
    have h2 : |hpl4 v (1 - s)| ≤ D * s ^ (-(1 / 8) : ℝ) := by
      have := hDv (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rwa [sub_sub_cancel] at this
    rw [abs_mul]
    calc |mob4G q (1 - s)| * |hpl4 v (1 - s)| ≤
          (C * s ^ (1 / 4 : ℝ)) * (D * s ^ (-(1 / 8) : ℝ)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hC (rpow_nonneg hs.1.le _))
      _ = C * D * (s ^ (1 / 4 : ℝ) * s ^ (-(1 / 8) : ℝ)) := by ring
      _ = C * D * s ^ (1 / 8 : ℝ) := by
        rw [← rpow_add hs.1]
        norm_num
  refine (h0.comp tendsto_one_sub_nhdsLT_one).congr fun x => ?_
  simp only [Function.comp_apply, sub_sub_cancel]

/-! ### The path-composition function -/

/-- `Φ(q, v)(x) = ∑_{v = v₁ v₂} G(v₁ʳᵉᵛ ++ q)(x) H(v₂; x)`. -/
noncomputable def mob4Phi : List Letter4 → List Letter4 → ℝ → ℝ
  | q, [], x => mob4G q x
  | q, c :: v, x => mob4G q x * hpl4 (c :: v) x + mob4Phi (c :: q) v x

theorem hasDerivAt_mob4Phi : ∀ (v q : List Letter4), ∀ x ∈ Ioo (0 : ℝ) 1,
    HasDerivAt (mob4Phi q v) (mob4GDeriv q x * hpl4 v x) x
  | [], q, x, hx => by
    simpa [mob4Phi] using hasDerivAt_mob4G q hx
  | c :: v, q, x, hx => by
    have h := ((hasDerivAt_mob4G q hx).mul (hpl4_hasDerivAt c v hx)).add
      (hasDerivAt_mob4Phi v (c :: q) x hx)
    have e : mob4Phi q (c :: v) = fun x => mob4G q x * hpl4 (c :: v) x + mob4Phi (c :: q) v x :=
      rfl
    rw [e]
    convert h using 1
    simp only [mob4GDeriv]
    ring

/-- `Φ(q, v) → ∑ k H(u'; 1)` (over the images of `vʳᵉᵛ ++ q`) at `0⁺`, if `v` has no trailing
zero and `vʳᵉᵛ ++ q` does not start with `0`. -/
theorem tendsto_mob4Phi_zero : ∀ (v q : List Letter4), v.getLast? ≠ some zero →
    (v.reverse ++ q).head? ≠ some zero →
    Tendsto (mob4Phi q v) (𝓝[>] 0) (𝓝 (hpl4Eval (wordImage mob4Letter (v.reverse ++ q)) 1))
  | [], q, _, hq => by
    simp only [List.reverse_nil, List.nil_append] at hq ⊢
    exact (tendsto_hpl4Eval_one _ fun r hr => head_ne_one_of_mem_mob4 hq hr).comp
      tendsto_mobMap_zero
  | c :: v, q, hv, hq => by
    have ih := tendsto_mob4Phi_zero v (c :: q) (getLast?_ne_of_cons4 hv) (by simpa using hq)
    have h0 := tendsto_mob4G_mul_hpl4_zero q
      (not_zeros_of_getLast?4 (List.cons_ne_nil c v) hv)
    have := h0.add ih
    rw [zero_add] at this
    simpa [mob4Phi] using this

/-- `Φ(q, v) → 0` at `1⁻` if `q` has a letter other than `1`. -/
theorem tendsto_mob4Phi_one : ∀ (v q : List Letter4), (∃ c ∈ q, c ≠ one) →
    Tendsto (mob4Phi q v) (𝓝[<] 1) (𝓝 0)
  | [], q, hq => by
    exact (tendsto_hpl4Eval_zero _ (not_zeros_of_mem_mob4 hq)).comp tendsto_mobMap_one
  | c :: v, q, hq => by
    obtain ⟨d, hd, hd1⟩ := hq
    have := (tendsto_mob4G_mul_hpl4_one ⟨d, hd, hd1⟩ (c :: v)).add
      (tendsto_mob4Phi_one v (c :: q) ⟨d, List.mem_cons_of_mem _ hd, hd1⟩)
    rw [zero_add] at this
    simpa [mob4Phi] using this

/-- **The substitution `y ↦ (1 - y)/(1 + y)` at `1`.** For a word `w` in the letters
`0, 1, -1, qa, qb` with first letter not `1` and last letter not `0`,
`H(w; 1) = ∑_{(k, w') ∈ mob4Image w} k H(w'; 1)`. -/
theorem hpl4_one_eq_mob4Image {w : List Letter4} (h1 : w.head? ≠ some one)
    (h0 : w.getLast? ≠ some zero) :
    hpl4 w 1 = hpl4Eval (mob4Image w) 1 := by
  cases w with
  | nil => simp [mob4Image, wordImage]
  | cons a w' =>
    have ha : a ≠ one := fun h => h1 (by simp [h])
    have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (mob4Phi [] (a :: w')) 0 x := fun x hx => by
      simpa [mob4GDeriv] using hasDerivAt_mob4Phi (a :: w') [] x hx
    have hlim0 := tendsto_mob4Phi_zero (a :: w') [] h0 (by
      rw [List.append_nil, List.head?_reverse]; exact h0)
    have hconst := eq_of_hasDerivAt_zero_of_tendsto_right zero_lt_one hd hlim0
    have hlim1 : Tendsto (mob4Phi [] (a :: w')) (𝓝[<] 1) (𝓝 (hpl4 (a :: w') 1)) := by
      have := (tendsto_hpl4_one ha w').add
        (tendsto_mob4Phi_one w' [a] ⟨a, List.mem_cons_self, ha⟩)
      rw [add_zero] at this
      refine this.congr fun x => ?_
      simp [mob4Phi, mob4G_nil]
    have hlim1' : Tendsto (mob4Phi [] (a :: w')) (𝓝[<] 1)
        (𝓝 (hpl4Eval (wordImage mob4Letter ((a :: w').reverse ++ [])) 1)) :=
      tendsto_nhds_of_eventually_eq (by
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx using hconst x hx)
    rw [tendsto_nhds_unique hlim1 hlim1', List.append_nil, mob4Image]

end QED.Polylog.HPL4

end
