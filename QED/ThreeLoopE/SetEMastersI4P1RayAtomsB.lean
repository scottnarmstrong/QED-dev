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


theorem i4_p1_ray_d_14 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RealDilog (-1 / ((x - 1) * (x + 1))) =
      π ^ 2 / 6
      + (-2) * i4RayWord [.harmonic .one, .harmonic .zero] x
      + (-1) * i4RayWord [.harmonic .one, .harmonic .one] x
      + i4RayWord [.harmonic .one, .harmonic .negOne] x
      + (2) * i4RayWord [.harmonic .negOne, .harmonic .zero] x
      + i4RayWord [.harmonic .negOne, .harmonic .one] x
      + (-1) * i4RayWord [.harmonic .negOne, .harmonic .negOne] x := by
  let m : I4RayMonomial := ⟨1, 0, -1, -1, 0⟩
  have hm : m.value x = -1 / ((x - 1) * (x + 1)) := by
    have h1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hN : 1 + x ≠ 0 := (add_pos zero_lt_one hx.1).ne'
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one, show x - 1 = -(1 - x) by ring, show x + 1 = 1 + x by
      ring]
    all_goals field_simp [h1, hN]
  let q : I4RayMonomial := ⟨-1, 2, -1, -1, 0⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    have h1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have hN : 1 + t ≠ 0 := (add_pos zero_lt_one ht.1).ne'
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals field_simp [h1, hN]
    all_goals ring
  calc
    _ = (m.dilogWords q m.dilogAtZero).value x :=
      (congrArg i4RealDilog hm).symm.trans
        (i4_ray_monomial_dilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl,
        log_neg_eq_log, log_one]
      all_goals ring


theorem i4_p1_ray_d_15 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RealDilog (-1 / (x - 1)) =
      π ^ 2 / 6
      + (-1) * i4RayWord [.harmonic .one, .harmonic .zero] x
      + (-1) * i4RayWord [.harmonic .one, .harmonic .one] x := by
  let m : I4RayMonomial := ⟨1, 0, -1, 0, 0⟩
  have hm : m.value x = -1 / (x - 1) := by
    have h1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one, show x - 1 = -(1 - x) by ring]
    all_goals field_simp [h1]
  let q : I4RayMonomial := ⟨-1, 1, -1, 0, 0⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    have h1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals field_simp [h1]
    all_goals ring
  calc
    _ = (m.dilogWords q m.dilogAtZero).value x :=
      (congrArg i4RealDilog hm).symm.trans
        (i4_ray_monomial_dilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl,
        log_neg_eq_log, log_one]
      all_goals ring


theorem i4_p1_ray_d_16 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RealDilog (-1 / (x * (x + 1))) =
      -π ^ 2 / 6
      + (-1) * i4RayWord [.harmonic .zero, .harmonic .zero] x
      + (-1) * i4RayWord [.harmonic .zero, .harmonic .negOne] x
      + i4RayWord [.harmonic .zero, .quadratic] x
      + (-1) * i4RayWord [.harmonic .negOne, .harmonic .zero] x
      + (-1) * i4RayWord [.harmonic .negOne, .harmonic .negOne] x
      + i4RayWord [.harmonic .negOne, .quadratic] x := by
  let m : I4RayMonomial := ⟨-1, -1, 0, -1, 0⟩
  have hm : m.value x = -1 / (x * (x + 1)) := by
    have h0 : x ≠ 0 := hx.1.ne'
    have hN : 1 + x ≠ 0 := (add_pos zero_lt_one hx.1).ne'
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one, show x + 1 = 1 + x by ring]
    all_goals field_simp [h0, hN]
  let q : I4RayMonomial := ⟨1, -1, 0, -1, 1⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    have h0 : t ≠ 0 := ht.1.ne'
    have hN : 1 + t ≠ 0 := (add_pos zero_lt_one ht.1).ne'
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals field_simp [h0, hN]
    all_goals ring
  calc
    _ = (m.dilogWords q m.dilogAtZero).value x :=
      (congrArg i4RealDilog hm).symm.trans
        (i4_ray_monomial_dilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]
      all_goals ring


theorem i4_p1_ray_d_17 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RealDilog (-1 / x) =
      -π ^ 2 / 6
      + (-1) * i4RayWord [.harmonic .zero, .harmonic .zero] x
      + i4RayWord [.harmonic .zero, .harmonic .negOne] x := by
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
    _ = (m.dilogWords q m.dilogAtZero).value x :=
      (congrArg i4RealDilog hm).symm.trans
        (i4_ray_monomial_dilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]
      all_goals ring


theorem i4_p1_ray_d_18 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RealDilog (-x) =
      (-1) * i4RayWord [.harmonic .zero, .harmonic .negOne] x := by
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
    _ = (m.dilogWords q m.dilogAtZero).value x :=
      (congrArg i4RealDilog hm).symm.trans
        (i4_ray_monomial_dilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]


theorem i4_p1_ray_d_19 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RealDilog (-x * (x + 1)) =
      (-1) * i4RayWord [.harmonic .zero, .quadratic] x
      + (-1) * i4RayWord [.harmonic .negOne, .quadratic] x := by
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
    _ = (m.dilogWords q m.dilogAtZero).value x :=
      (congrArg i4RealDilog hm).symm.trans
        (i4_ray_monomial_dilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]


theorem i4_p1_ray_d_20 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RealDilog (-x ^ 2 / (x + 1)) =
      (2) * i4RayWord [.harmonic .zero, .harmonic .negOne] x
      + (-2) * i4RayWord [.harmonic .zero, .quadratic] x
      + (-1) * i4RayWord [.harmonic .negOne, .harmonic .negOne] x
      + i4RayWord [.harmonic .negOne, .quadratic] x := by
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
    _ = (m.dilogWords q m.dilogAtZero).value x :=
      (congrArg i4RealDilog hm).symm.trans
        (i4_ray_monomial_dilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]
      all_goals ring


theorem i4_p1_ray_d_21 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RealDilog (1 - x) =
      π ^ 2 / 6
      + i4RayWord [.harmonic .one, .harmonic .zero] x := by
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
    _ = (m.dilogWords q m.dilogAtZero).value x :=
      (congrArg i4RealDilog hm).symm.trans
        (i4_ray_monomial_dilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]


theorem i4_p1_ray_d_22 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RealDilog (1 / (x + 1)) =
      π ^ 2 / 6
      + i4RayWord [.harmonic .negOne, .harmonic .zero] x
      + (-1) * i4RayWord [.harmonic .negOne, .harmonic .negOne] x := by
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
    _ = (m.dilogWords q m.dilogAtZero).value x :=
      (congrArg i4RealDilog hm).symm.trans
        (i4_ray_monomial_dilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]
      all_goals ring


theorem i4_p1_ray_d_23 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RealDilog (1 / (x ^ 2 + x + 1)) =
      π ^ 2 / 6
      + i4RayWord [.quadratic, .harmonic .zero] x
      + i4RayWord [.quadratic, .harmonic .negOne] x
      + (-1) * i4RayWord [.quadratic, .quadratic] x := by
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
    _ = (m.dilogWords q m.dilogAtZero).value x :=
      (congrArg i4RealDilog hm).symm.trans
        (i4_ray_monomial_dilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]
      all_goals ring


theorem i4_p1_ray_d_24 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RealDilog (1 / x) =
      π ^ 2 / 3
      + (-1) * i4RayWord [.harmonic .zero, .harmonic .zero] x
      + (-1) * i4RayWord [.harmonic .zero, .harmonic .one] x := by
  let m : I4RayMonomial := ⟨1, -1, 0, 0, 0⟩
  have hm : m.value x = 1 / x := by
    have h0 : x ≠ 0 := hx.1.ne'
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals field_simp [h0]
  let q : I4RayMonomial := ⟨-1, -1, 1, 0, 0⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    have h0 : t ≠ 0 := ht.1.ne'
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals field_simp [h0]
    all_goals ring
  calc
    _ = (m.dilogWords q m.dilogAtZero).value x :=
      (congrArg i4RealDilog hm).symm.trans
        (i4_ray_monomial_dilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl,
        log_neg_eq_log, log_one]
      all_goals ring


theorem i4_p1_ray_d_25 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RealDilog (x) =
      i4RayWord [.harmonic .zero, .harmonic .one] x := by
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
    _ = (m.dilogWords q m.dilogAtZero).value x :=
      (congrArg i4RealDilog hm).symm.trans
        (i4_ray_monomial_dilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]


theorem i4_p1_ray_d_26 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RealDilog (x + 1) =
      π ^ 2 / 6
      + (-1) * i4RayWord [.harmonic .negOne, .harmonic .zero] x := by
  let m : I4RayMonomial := ⟨1, 0, 0, 1, 0⟩
  have hm : m.value x = x + 1 := by
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals ring
  let q : I4RayMonomial := ⟨-1, 1, 0, 0, 0⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals ring
  calc
    _ = (m.dilogWords q m.dilogAtZero).value x :=
      (congrArg i4RealDilog hm).symm.trans
        (i4_ray_monomial_dilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl,
        log_neg_eq_log, log_one]


theorem i4_p1_ray_d_27 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RealDilog (x * (x + 1) / (x ^ 2 + x + 1)) =
      i4RayWord [.harmonic .zero, .quadratic] x
      + i4RayWord [.harmonic .negOne, .quadratic] x
      + (-1) * i4RayWord [.quadratic, .quadratic] x := by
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
    _ = (m.dilogWords q m.dilogAtZero).value x :=
      (congrArg i4RealDilog hm).symm.trans
        (i4_ray_monomial_dilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl, log_one]
      all_goals ring


theorem i4_p1_ray_d_28 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RealDilog (1 / x ^ 2) =
      π ^ 2 / 3
      + (-4) * i4RayWord [.harmonic .zero, .harmonic .zero] x
      + (-2) * i4RayWord [.harmonic .zero, .harmonic .one] x
      + (2) * i4RayWord [.harmonic .zero, .harmonic .negOne] x := by
  let m : I4RayMonomial := ⟨1, -2, 0, 0, 0⟩
  have hm : m.value x = 1 / x ^ 2 := by
    have h0 : x ≠ 0 := hx.1.ne'
    norm_num only [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals field_simp [h0]
  let q : I4RayMonomial := ⟨-1, -2, 1, 1, 0⟩
  have hcomp (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 - m.value t = q.value t := by
    have h0 : t ≠ 0 := ht.1.ne'
    norm_num only [m, q, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, zpow_natCast,
      zpow_ofNat, zpow_zero, zpow_one]
    all_goals field_simp [h0]
    all_goals ring
  calc
    _ = (m.dilogWords q m.dilogAtZero).value x :=
      (congrArg i4RealDilog hm).symm.trans
        (i4_ray_monomial_dilog_unit_words m q (by norm_num [m])
          (by norm_num [m]) (by norm_num [q]) hcomp hx)
    _ = _ := by
      norm_num [m, q, I4RayMonomial.dilogWords, I4RayMonomial.dilogAtZero, I4RayMonomial.prefix,
        I4RaySum.prefix, I4RaySum.scale, List.map_cons, List.map_nil, I4RayMonomial.logWords,
        i4_ray_sum_value_cons, i4_ray_sum_value_nil, show i4RayWord [] x = 1 from rfl,
        log_neg_eq_log, log_one]
      all_goals ring

end QED.ThreeLoopE

end
