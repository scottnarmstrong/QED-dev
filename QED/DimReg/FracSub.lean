/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracInner

/-!
# The subtraction inside an inner photon, in the values

* `wordQ_resolvent`, `wordQ_resolvent'`: `S(v) = S(w) - S(v) slash(v - w) S(w)`, in both orders;
* `wordQ_ward`: `S(v) slash(v) S(v) = S(v) - M S(v) S(v)`;
* `value_self_sub`: a self-energy minus its subtracted product: a mass term and a term
  `slash (q - k)`;
* `value_vert_sub`: a vertex minus its subtracted products: a multiple of the vertex.

Here `k` is the momentum of the inner photon, `coefS` and `coefB` are the two functions of `k·k`.
-/

@[expose] public section

open QED.DimReg.FormalTrace Set
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.Frac

variable {L N : ℕ} {d M : ℝ}

theorem dotV_sub (v w y : Fin (L + 1) → ℤ) : dotV (v - w) y = dotV v y - dotV w y := by
  simp only [dotV, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [Pi.sub_apply, Int.cast_sub]; ring

theorem wordQ_append_comm {a c : List (Factor (Fin (L + 1) → ℤ))} (h : PairedF (a ++ c)) :
    wordQ d M (a ++ c) = wordQ d M (c ++ a) := by
  rw [wordQ, wordQ, wordTrace_append_comm dotV_comm h]
  simp [denom, mul_comm]

section Rules

variable {v w : Fin (L + 1) → ℤ} (hv : lineV M v ≠ 0) (hw : lineV M w ≠ 0)
  {a c : List (Factor (Fin (L + 1) → ℤ))} (h : PairedF (a ++ c))

theorem denom_split (M : ℝ) (a b c : List (Factor (Fin (L + 1) → ℤ))) :
    denom M (a ++ (b ++ c)) = denom M b * denom M (a ++ c) := by
  simp only [denom, List.map_append, List.prod_append]
  ring

include hv hw h

/-- **The difference of two propagators.** -/
theorem wordQ_resolvent : wordQ d M (a ++ .prop v :: c) = wordQ d M (a ++ .prop w :: c) -
    wordQ d M (a ++ .prop v :: .site (.vec (v - w)) :: .prop w :: c) := by
  have h1 := wordTrace_resolvent (algebraMap ℝ (Fld L) d) (algebraMap ℝ (Fld L) M) dotV_comm
    (z := v - w) (dotV_sub v w) a c h
  change lineV M w * _ - lineV M v * _ = _ at h1
  have e1 := denom_split M a [.prop v] c
  have e2 := denom_split M a [.prop w] c
  have e3 := denom_split M a [.prop v, .site (.vec (v - w)), .prop w] c
  simp only [List.cons_append, List.nil_append] at e1 e2 e3
  simp only [wordQ, e1, e2, e3]
  simp only [denom, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
    mul_inv]
  have h2 : wordTrace (algebraMap ℝ (Fld L) d) dotV (algebraMap ℝ (Fld L) M)
      (a ++ .prop v :: .site (.vec (v - w)) :: .prop w :: c) = _ := neg_eq_iff_eq_neg.1 h1.symm
  rw [h2]
  field_simp
  ring

/-- The same with the propagators in the other order. -/
theorem wordQ_resolvent' : wordQ d M (a ++ .prop v :: c) = wordQ d M (a ++ .prop w :: c) -
    wordQ d M (a ++ .prop w :: .site (.vec (v - w)) :: .prop v :: c) := by
  have h1 := wordQ_resolvent (d := d) hw hv h
  have h2 : PairedF ((a ++ [.prop w]) ++ .prop v :: c) := fun q => by
    simpa [countF_append] using h q
  have h3 := wordTrace_neg (d := algebraMap ℝ (Fld L) d) (M := algebraMap ℝ (Fld L) M) dotV_comm
    (v := v - w) (w := w - v) (fun y => by rw [dotV_sub, dotV_sub]; ring) h2
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h3
  have h4 : wordQ d M (a ++ .prop w :: .site (.vec (v - w)) :: .prop v :: c) =
      -wordQ d M (a ++ .prop w :: .site (.vec (w - v)) :: .prop v :: c) := by
    rw [wordQ, wordQ, h3, mul_neg]
    simp [denom]
  rw [h4, h1]
  ring

omit hw in
/-- **The Ward identity.** -/
theorem wordQ_ward : wordQ d M (a ++ .prop v :: .site (.vec v) :: .prop v :: c) =
    wordQ d M (a ++ .prop v :: c) -
      algebraMap ℝ _ M * wordQ d M (a ++ .prop v :: .prop v :: c) := by
  have h1 := wordTrace_ward (d := algebraMap ℝ (Fld L) d) (M := algebraMap ℝ (Fld L) M) dotV_comm
    v h
  change _ = lineV M v * _ - _ at h1
  have e1 := denom_split M a [.prop v] c
  have e2 := denom_split M a [.prop v, .prop v] c
  have e3 := denom_split M a [.prop v, .site (.vec v), .prop v] c
  simp only [List.cons_append, List.nil_append] at e1 e2 e3
  simp only [wordQ, e1, e2, e3, h1]
  simp only [denom, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
    mul_inv]
  field_simp

end Rules

/-! ### The subtraction -/

variable {u : Fin N → Fin (L + 1) → ℝ} {m : Fin N → ℝ} {j : Fin L}

/-- The function of the mass term, for the photon line `i'` and the line `i`. -/
noncomputable def coefS (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ) (d M : ℝ) (i i' : Fin N) :
    Fld L := algebraMap ℝ _ (-(d * M)) * ((line u m i')⁻¹ * (line u m i)⁻¹)

/-- The function of the vertex. -/
noncomputable def coefB (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ) (d M : ℝ) (i i' : Fin N) :
    Fld L := algebraMap ℝ _ ((d - 2) * M ^ 2) * ((line u m i')⁻¹ * (line u m i)⁻¹ ^ 2) +
      algebraMap ℝ _ ((d - 2) ^ 2 / d) * (line u m i)⁻¹ ^ 2

section Sub

variable (hu : Shell u m) (hd : Irr d) (hd0 : d ≠ 0) (hd1 : d ≠ 1) {i i' : Fin N}
  (T : Tad u m j i i') (hM : m i = M ^ 2) {k : Fin (L + 1) → ℤ} (hk : Only j k) {x : Fld L}
  (hx : x ∈ Free u m j) {a c : List (Factor (Fin (L + 1) → ℤ))} (ha : HasF (Off j) a)
  (hc : HasF (Off j) c) {n : ℕ}
  (hs : ∀ v, .prop v ∈ a ++ c → (lineV M v)⁻¹ ∈ Free u m j)

include hu hd hd0 hd1 T hM hk hx ha hc hs

/-- **A self-energy minus its subtracted product.** -/
theorem value_self_sub (hp : PairedF (a ++ c)) (hn : countF n (a ++ c) = 0)
    {q : Fin (L + 1) → ℤ} (hq : lineV M q ≠ 0) (hqk : Off j (q - k)) :
    value u m d (x * (line u m i')⁻¹ *
        wordQ d M (a ++ .site (.idx n) :: .prop q :: .site (.idx n) :: c)) -
      value u m d (x * (line u m i')⁻¹ * wordQ d M (a ++ .site (.idx n) :: .prop k ::
        .site (.vec (q - k)) :: .prop k :: .site (.vec (q - k)) :: .prop q ::
          .site (.idx n) :: c)) =
    value u m d (x * coefS u m d M i i' * wordQ d M (a ++ c)) -
      value u m d (x * coefB u m d M i i' * wordQ d M (a ++ .site (.vec (q - k)) :: c)) := by
  have hk0 : lineV M k ≠ 0 := by rw [lineV_only T hM hk]; exact line_ne_zero hu.on i
  have h1 : PairedF ((a ++ [.site (.idx n)]) ++ .site (.idx n) :: c) := fun r => by
    have h := hp r
    rw [countF_append] at h hn
    by_cases hr : n = r
    · subst hr
      right; simp only [countF_append, countF_idx, countF_nil, ite_true]; omega
    · simpa [countF_append, hr] using h
  have h2 : PairedF ((a ++ [.site (.idx n), .prop k, .site (.vec (q - k))]) ++
      .site (.idx n) :: c) := fun r => by
    have h := h1 r
    simp only [countF_append, countF_idx, countF_nil, countF_prop, countF_vec] at h ⊢
    exact h
  have e1 := wordQ_resolvent' (d := d) hq hk0 h1
  have e2 := wordQ_resolvent' (d := d) hq hk0 h2
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e1 e2
  rw [e1, e2, mul_sub, mul_sub, map_sub, map_sub,
    value_inner_one hu hd hd0 hd1 T hM hk hx ha hc hs hp hn,
    value_inner_two hu hd hd0 hd1 T hM hk hx ha hc hs (z := .vec (q - k))
      (fun v hv => by rw [Letter.vec.inj (List.mem_singleton.1 hv)]; exact hqk)
      (fun r => by simpa [countF_append] using hp r) (by simpa [countF_append] using hn)]
  rw [coefS, coefB]
  ring

/-- **A vertex minus its subtracted products.** -/
theorem value_vert_sub {z : Letter (Fin (L + 1) → ℤ)} (hz : Has (Off j) [z])
    (hp : PairedF (a ++ .site z :: c)) (hn : countF n (a ++ .site z :: c) = 0)
    {q r : Fin (L + 1) → ℤ} (hq : lineV M q ≠ 0) (hr : lineV M r ≠ 0) :
    value u m d (x * (line u m i')⁻¹ * wordQ d M
        (a ++ .site (.idx n) :: .prop q :: .site z :: .prop r :: .site (.idx n) :: c)) +
      (value u m d (x * (line u m i')⁻¹ * wordQ d M (a ++ .site (.idx n) :: .prop k ::
          .site (.vec (q - k)) :: .prop q :: .site z :: .prop r :: .site (.idx n) :: c)) +
        value u m d (x * (line u m i')⁻¹ * wordQ d M (a ++ .site (.idx n) :: .prop k ::
          .site z :: .prop k :: .site (.vec (r - k)) :: .prop r :: .site (.idx n) :: c))) =
    value u m d (x * coefB u m d M i i' * wordQ d M (a ++ .site z :: c)) := by
  have hk0 : lineV M k ≠ 0 := by rw [lineV_only T hM hk]; exact line_ne_zero hu.on i
  have h0 : ∀ t, countF t (.site z :: c) = countF t [.site z] + countF t c := fun t =>
    countF_append t [.site z] c
  have h1 : ∀ l₁ l₂ : List (Factor (Fin (L + 1) → ℤ)),
      (∀ t, countF t l₁ + countF t l₂ = countF t [.site z] + if n = t then 2 else 0) →
        PairedF ((a ++ l₁) ++ (l₂ ++ c)) := fun l₁ l₂ hl t => by
    have h := hp t
    have ht := hl t
    rw [countF_append, h0] at h hn
    by_cases hnt : n = t
    · subst hnt
      rw [ite_eq_left rfl] at ht
      right; simp only [countF_append]; omega
    · rw [ite_eq_right hnt] at ht
      simp only [countF_append]; omega
  have e1 := wordQ_resolvent' (d := d) hq hk0 (a := a ++ [.site (.idx n)])
    (c := [.site z, .prop r, .site (.idx n)] ++ c) (h1 _ _ fun t => by
      rw [show ([.site z, .prop r, .site (.idx n)] : List (Factor (Fin (L + 1) → ℤ))) =
        [.site z] ++ [.prop r, .site (.idx n)] from rfl, countF_append]
      simp only [countF_idx, countF_nil, countF_prop]
      split_ifs <;> omega)
  have e2 := wordQ_resolvent' (d := d) hr hk0 (a := a ++ [.site (.idx n), .prop k, .site z])
    (c := [.site (.idx n)] ++ c) (h1 _ _ fun t => by
      rw [show ([.site (.idx n), .prop k, .site z] : List (Factor (Fin (L + 1) → ℤ))) =
        [.site (.idx n), .prop k] ++ [.site z] from rfl, countF_append]
      simp only [countF_idx, countF_nil, countF_prop]
      split_ifs <;> omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e1 e2
  have e3 := value_inner_two hu hd hd0 hd1 T hM hk hx ha hc hs hz hp hn
  rw [e1, e2, mul_sub, mul_sub, map_sub, map_sub, coefB, ← e3]
  ring

end Sub

end QED.DimReg.Frac

end
