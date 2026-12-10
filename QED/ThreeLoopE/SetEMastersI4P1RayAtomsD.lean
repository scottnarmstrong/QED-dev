/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterRayUnitPolylog

/-!
# Set (e), master I₄: rational atom identities in the final chart

The arguments and their complements are factored in the four ray
letters. The word identities give their values throughout the unit
interval.
-/

@[expose] public section

open Set Real QED.Polylog

namespace QED.ThreeLoopE


theorem i4_p1_ray_t_43 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4Trilog (-1 / x) =
      (π ^ 2 / 6) * i4RayWord [.harmonic .zero] x
      + i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .zero] x
      + (-1) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .negOne] x := by
  let m : I4RayMonomial := ⟨-1, -1, 0, 0, 0⟩
  have hm : m.value x = -1 / x := by
    have h0 : x ≠ 0 := hx.1.ne'
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals field_simp [h0]
  let q : I4RayMonomial := ⟨1, -1, 0, 1, 0⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    have h0 : t ≠ 0 := ht.1.ne'
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals field_simp [h0]
    all_goals ring
  calc
    _ = (m.trilogWords q m.dilogAtZero m.trilogAtZero).value x :=
      (congrArg i4Trilog hm).symm.trans
        (i4_ray_monomial_trilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.trilogWords, I4RayMonomial.trilogAtZero,
        I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]
      all_goals ring


theorem i4_p1_ray_t_44 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4Trilog (-x) =
      (-1) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .negOne] x := by
  let m : I4RayMonomial := ⟨-1, 1, 0, 0, 0⟩
  have hm : m.value x = -x := by
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals ring
  let q : I4RayMonomial := ⟨1, 0, 0, 1, 0⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals ring
  calc
    _ = (m.trilogWords q m.dilogAtZero m.trilogAtZero).value x :=
      (congrArg i4Trilog hm).symm.trans
        (i4_ray_monomial_trilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.trilogWords, I4RayMonomial.trilogAtZero,
        I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]


theorem i4_p1_ray_t_45 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4Trilog (-x * (x + 1)) =
      (-1) * i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic] x
      + (-1) * i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic] x
      + (-1) * i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic] x
      + (-1) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .quadratic] x := by
  let m : I4RayMonomial := ⟨-1, 1, 0, 1, 0⟩
  have hm : m.value x = -x * (x + 1) := by
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals ring
  let q : I4RayMonomial := ⟨1, 0, 0, 0, 1⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals ring
  calc
    _ = (m.trilogWords q m.dilogAtZero m.trilogAtZero).value x :=
      (congrArg i4Trilog hm).symm.trans
        (i4_ray_monomial_trilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.trilogWords, I4RayMonomial.trilogAtZero,
        I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]
      all_goals ring


theorem i4_p1_ray_t_46 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4Trilog (-x ^ 2 / (x + 1)) =
      (4) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .negOne] x
      + (-4) * i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic] x
      + (-2) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .negOne] x
      + (2) * i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic] x
      + (-2) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .negOne] x
      + (2) * i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic] x
      + i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic .negOne] x
      + (-1) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .quadratic] x := by
  let m : I4RayMonomial := ⟨-1, 2, 0, -1, 0⟩
  have hm : m.value x = -x ^ 2 / (x + 1) := by
    have hN : 1 + x ≠ 0 := (add_pos zero_lt_one hx.1).ne'
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one, show x + 1 = 1 + x by ring]
    all_goals field_simp [hN]
  let q : I4RayMonomial := ⟨1, 0, 0, -1, 1⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    have hN : 1 + t ≠ 0 := (add_pos zero_lt_one ht.1).ne'
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals field_simp [hN]
    all_goals ring
  calc
    _ = (m.trilogWords q m.dilogAtZero m.trilogAtZero).value x :=
      (congrArg i4Trilog hm).symm.trans
        (i4_ray_monomial_trilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.trilogWords, I4RayMonomial.trilogAtZero,
        I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]
      all_goals ring


theorem i4_p1_ray_t_47 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4Trilog (1 - x) =
      zeta3
      + (-π ^ 2 / 6) * i4RayWord [.harmonic .one] x
      + (-1) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .zero] x := by
  let m : I4RayMonomial := ⟨1, 0, 1, 0, 0⟩
  have hm : m.value x = 1 - x := by
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals ring
  let q : I4RayMonomial := ⟨1, 1, 0, 0, 0⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals ring
  calc
    _ = (m.trilogWords q m.dilogAtZero m.trilogAtZero).value x :=
      (congrArg i4Trilog hm).symm.trans
        (i4_ray_monomial_trilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.trilogWords, I4RayMonomial.trilogAtZero,
        I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]
      all_goals ring


theorem i4_p1_ray_t_48 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4Trilog (1 / (x + 1)) =
      zeta3
      + (-π ^ 2 / 6) * i4RayWord [.harmonic .negOne] x
      + (-1) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic .zero] x
      + i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic .negOne] x := by
  let m : I4RayMonomial := ⟨1, 0, 0, -1, 0⟩
  have hm : m.value x = 1 / (x + 1) := by
    have hN : 1 + x ≠ 0 := (add_pos zero_lt_one hx.1).ne'
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one, show x + 1 = 1 + x by ring]
    all_goals field_simp [hN]
  let q : I4RayMonomial := ⟨1, 1, 0, -1, 0⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    have hN : 1 + t ≠ 0 := (add_pos zero_lt_one ht.1).ne'
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals field_simp [hN]
    all_goals ring
  calc
    _ = (m.trilogWords q m.dilogAtZero m.trilogAtZero).value x :=
      (congrArg i4Trilog hm).symm.trans
        (i4_ray_monomial_trilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.trilogWords, I4RayMonomial.trilogAtZero,
        I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]
      all_goals ring


theorem i4_p1_ray_t_49 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4Trilog (1 / (x ^ 2 + x + 1)) =
      zeta3
      + (-π ^ 2 / 6) * i4RayWord [.quadratic] x
      + (-1) * i4RayWord [.quadratic, .quadratic, .harmonic .zero] x
      + (-1) * i4RayWord [.quadratic, .quadratic, .harmonic .negOne] x
      + i4RayWord [.quadratic, .quadratic, .quadratic] x := by
  let m : I4RayMonomial := ⟨1, 0, 0, 0, -1⟩
  have hm : m.value x = 1 / (x ^ 2 + x + 1) := by
    have hQ : 1 + x + x ^ 2 ≠ 0 := (i4_ray_letter_factor_pos .quadratic hx).ne'
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one, show x ^ 2 + x + 1 = 1 + x + x ^ 2 by ring]
    all_goals field_simp [hQ]
  let q : I4RayMonomial := ⟨1, 1, 0, 1, -1⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    have hQ : 1 + t + t ^ 2 ≠ 0 := (i4_ray_letter_factor_pos .quadratic ht).ne'
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals field_simp [hQ]
    all_goals ring
  calc
    _ = (m.trilogWords q m.dilogAtZero m.trilogAtZero).value x :=
      (congrArg i4Trilog hm).symm.trans
        (i4_ray_monomial_trilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.trilogWords, I4RayMonomial.trilogAtZero,
        I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]
      all_goals ring


theorem i4_p1_ray_t_50 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4Trilog (x) =
      i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .one] x := by
  let m : I4RayMonomial := ⟨1, 1, 0, 0, 0⟩
  have hm : m.value x = x := by
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals ring
  let q : I4RayMonomial := ⟨1, 0, 1, 0, 0⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals ring
  calc
    _ = (m.trilogWords q m.dilogAtZero m.trilogAtZero).value x :=
      (congrArg i4Trilog hm).symm.trans
        (i4_ray_monomial_trilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.trilogWords, I4RayMonomial.trilogAtZero,
        I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]


theorem i4_p1_ray_t_51 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4Trilog (x * (x + 1) / (x ^ 2 + x + 1)) =
      i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic] x
      + i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic] x
      + (-1) * i4RayWord [.harmonic .zero, .quadratic, .quadratic] x
      + i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic] x
      + i4RayWord [.harmonic .negOne, .harmonic .negOne, .quadratic] x
      + (-1) * i4RayWord [.harmonic .negOne, .quadratic, .quadratic] x
      + (-1) * i4RayWord [.quadratic, .harmonic .zero, .quadratic] x
      + (-1) * i4RayWord [.quadratic, .harmonic .negOne, .quadratic] x
      + i4RayWord [.quadratic, .quadratic, .quadratic] x := by
  let m : I4RayMonomial := ⟨1, 1, 0, 1, -1⟩
  have hm : m.value x = x * (x + 1) / (x ^ 2 + x + 1) := by
    have hQ : 1 + x + x ^ 2 ≠ 0 := (i4_ray_letter_factor_pos .quadratic hx).ne'
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one, show x ^ 2 + x + 1 = 1 + x + x ^ 2 by ring]
    all_goals field_simp [hQ]
    all_goals ring
  let q : I4RayMonomial := ⟨1, 0, 0, 0, -1⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    have hQ : 1 + t + t ^ 2 ≠ 0 := (i4_ray_letter_factor_pos .quadratic ht).ne'
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals field_simp [hQ]
    all_goals ring
  calc
    _ = (m.trilogWords q m.dilogAtZero m.trilogAtZero).value x :=
      (congrArg i4Trilog hm).symm.trans
        (i4_ray_monomial_trilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.trilogWords, I4RayMonomial.trilogAtZero,
        I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]
      all_goals ring


theorem i4_p1_ray_t_52 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4Trilog (x ^ 2) =
      (4) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .one] x
      + (-4) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .negOne] x := by
  let m : I4RayMonomial := ⟨1, 2, 0, 0, 0⟩
  have hm : m.value x = x ^ 2 := by
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals ring
  let q : I4RayMonomial := ⟨1, 0, 1, 1, 0⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals ring
  calc
    _ = (m.trilogWords q m.dilogAtZero m.trilogAtZero).value x :=
      (congrArg i4Trilog hm).symm.trans
        (i4_ray_monomial_trilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.trilogWords, I4RayMonomial.trilogAtZero,
        I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]


theorem i4_p1_ray_t_53 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4Trilog (x ^ 2 / ((x - 1) * (x + 1))) =
      (-4) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .one] x
      + (4) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .negOne] x
      + (-2) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .one] x
      + (2) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .negOne] x
      + (2) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .one] x
      + (-2) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .negOne] x
      + (-2) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .one] x
      + (2) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .negOne] x
      + (-1) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .one] x
      + i4RayWord [.harmonic .one, .harmonic .one, .harmonic .negOne] x
      + i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic .one] x
      + (-1) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic .negOne] x
      + (2) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .one] x
      + (-2) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .negOne] x
      + i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic .one] x
      + (-1) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic .negOne] x
      + (-1) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic .one] x
      + i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic .negOne] x := by
  let m : I4RayMonomial := ⟨-1, 2, -1, -1, 0⟩
  have hm : m.value x = x ^ 2 / ((x - 1) * (x + 1)) := by
    have h1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hN : 1 + x ≠ 0 := (add_pos zero_lt_one hx.1).ne'
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one, show x - 1 = -(1 - x) by ring, show x + 1 = 1 + x by
      ring]
    all_goals field_simp [h1, hN]
  let q : I4RayMonomial := ⟨1, 0, -1, -1, 0⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    have h1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have hN : 1 + t ≠ 0 := (add_pos zero_lt_one ht.1).ne'
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals field_simp [h1, hN]
    all_goals ring
  calc
    _ = (m.trilogWords q m.dilogAtZero m.trilogAtZero).value x :=
      (congrArg i4Trilog hm).symm.trans
        (i4_ray_monomial_trilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.trilogWords, I4RayMonomial.trilogAtZero,
        I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]
      all_goals ring


theorem i4_p1_ray_t_54 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4Trilog (x ^ 2 / (x ^ 2 + x + 1)) =
      (-4) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .negOne] x
      + (4) * i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic] x
      + (2) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .negOne] x
      + (-2) * i4RayWord [.harmonic .zero, .quadratic, .quadratic] x
      + (2) * i4RayWord [.quadratic, .harmonic .zero, .harmonic .negOne] x
      + (-2) * i4RayWord [.quadratic, .harmonic .zero, .quadratic] x
      + (-1) * i4RayWord [.quadratic, .quadratic, .harmonic .negOne] x
      + i4RayWord [.quadratic, .quadratic, .quadratic] x := by
  let m : I4RayMonomial := ⟨1, 2, 0, 0, -1⟩
  have hm : m.value x = x ^ 2 / (x ^ 2 + x + 1) := by
    have hQ : 1 + x + x ^ 2 ≠ 0 := (i4_ray_letter_factor_pos .quadratic hx).ne'
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one, show x ^ 2 + x + 1 = 1 + x + x ^ 2 by ring]
    all_goals field_simp [hQ]
  let q : I4RayMonomial := ⟨1, 0, 0, 1, -1⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    have hQ : 1 + t + t ^ 2 ≠ 0 := (i4_ray_letter_factor_pos .quadratic ht).ne'
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals field_simp [hQ]
    all_goals ring
  calc
    _ = (m.trilogWords q m.dilogAtZero m.trilogAtZero).value x :=
      (congrArg i4Trilog hm).symm.trans
        (i4_ray_monomial_trilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.trilogWords, I4RayMonomial.trilogAtZero,
        I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]
      all_goals ring


theorem i4_p1_ray_t_55 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4Trilog (x / (x + 1)) =
      i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .negOne] x
      + (-1) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .negOne] x
      + (-1) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .negOne] x
      + i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic .negOne] x := by
  let m : I4RayMonomial := ⟨1, 1, 0, -1, 0⟩
  have hm : m.value x = x / (x + 1) := by
    have hN : 1 + x ≠ 0 := (add_pos zero_lt_one hx.1).ne'
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one, show x + 1 = 1 + x by ring]
    all_goals field_simp [hN]
  let q : I4RayMonomial := ⟨1, 0, 0, -1, 0⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    have hN : 1 + t ≠ 0 := (add_pos zero_lt_one ht.1).ne'
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals field_simp [hN]
    all_goals ring
  calc
    _ = (m.trilogWords q m.dilogAtZero m.trilogAtZero).value x :=
      (congrArg i4Trilog hm).symm.trans
        (i4_ray_monomial_trilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.trilogWords, I4RayMonomial.trilogAtZero,
        I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]
      all_goals ring


theorem i4_p1_ray_t_56 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4Trilog (x / (x + 1) ^ 2) =
      (2) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .negOne] x
      + (-1) * i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic] x
      + (-4) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .negOne] x
      + (2) * i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic] x
      + (-4) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .negOne] x
      + (2) * i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic] x
      + (8) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic .negOne] x
      + (-4) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .quadratic] x := by
  let m : I4RayMonomial := ⟨1, 1, 0, -2, 0⟩
  have hm : m.value x = x / (x + 1) ^ 2 := by
    have hN : 1 + x ≠ 0 := (add_pos zero_lt_one hx.1).ne'
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one, show x + 1 = 1 + x by ring]
    all_goals field_simp [hN]
  let q : I4RayMonomial := ⟨1, 0, 0, -2, 1⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    have hN : 1 + t ≠ 0 := (add_pos zero_lt_one ht.1).ne'
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals field_simp [hN]
    all_goals ring
  calc
    _ = (m.trilogWords q m.dilogAtZero m.trilogAtZero).value x :=
      (congrArg i4Trilog hm).symm.trans
        (i4_ray_monomial_trilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.trilogWords, I4RayMonomial.trilogAtZero,
        I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]
      all_goals ring


theorem i4_p1_ray_t_57 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4Trilog (x / (x - 1)) =
      (-1) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .one] x
      + (-1) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .one] x
      + (-1) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .one] x
      + (-1) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .one] x := by
  let m : I4RayMonomial := ⟨-1, 1, -1, 0, 0⟩
  have hm : m.value x = x / (x - 1) := by
    have h1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one, show x - 1 = -(1 - x) by ring]
    all_goals field_simp [h1]
  let q : I4RayMonomial := ⟨1, 0, -1, 0, 0⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    have h1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals field_simp [h1]
    all_goals ring
  calc
    _ = (m.trilogWords q m.dilogAtZero m.trilogAtZero).value x :=
      (congrArg i4Trilog hm).symm.trans
        (i4_ray_monomial_trilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.trilogWords, I4RayMonomial.trilogAtZero,
        I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]
      all_goals ring

end QED.ThreeLoopE

end
