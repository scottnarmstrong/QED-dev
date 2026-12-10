/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterRayWord

/-!
# Set (e), master I₄: shuffle products in the linear ray certificate
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

theorem i4_p1_ray_shuffle_0_0_0 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .zero] x
      =
      (6) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons, add_mul]
  all_goals ring

theorem i4_p1_ray_shuffle_0_0_1 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .one] x
      =
      (2) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .one] x
      + (2) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .zero] x
      + (2) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons, add_mul]
  all_goals ring

theorem i4_p1_ray_shuffle_0_0_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .negOne]
      x =
      (2) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .negOne] x
      + (2) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .zero] x
      + (2) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons, add_mul]
  all_goals ring

theorem i4_p1_ray_shuffle_0_0_Q {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .zero] x * i4RayWord [.quadratic] x =
      (2) * i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic] x
      + (2) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .zero] x
      + (2) * i4RayWord [.quadratic, .harmonic .zero, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons, add_mul]
  all_goals ring

theorem i4_p1_ray_shuffle_0_1 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .one] x =
      i4RayWord [.harmonic .zero, .harmonic .one] x
      + i4RayWord [.harmonic .one, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]

theorem i4_p1_ray_shuffle_0_1_1 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .one] x * i4RayWord [.harmonic .one] x =
      (2) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .one] x
      + (2) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .one] x
      + (2) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons, add_mul]
  all_goals ring

theorem i4_p1_ray_shuffle_0_1_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .one] x * i4RayWord [.harmonic .negOne]
      x =
      i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .negOne] x
      + i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .one] x
      + i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .negOne] x
      + i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic .zero] x
      + i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .one] x
      + i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons, add_mul]
  all_goals ring

theorem i4_p1_ray_shuffle_0_10 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .one, .harmonic .zero] x =
      i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .zero] x
      + (2) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_0_11 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .one, .harmonic .one] x =
      i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .one] x
      + i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .one] x
      + i4RayWord [.harmonic .one, .harmonic .one, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_0_1N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .one, .harmonic .negOne] x =
      i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .negOne] x
      + i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .negOne] x
      + i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_0_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .negOne] x =
      i4RayWord [.harmonic .zero, .harmonic .negOne] x
      + i4RayWord [.harmonic .negOne, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]

theorem i4_p1_ray_shuffle_0_N_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .negOne] x * i4RayWord [.harmonic
      .negOne] x =
      (2) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .negOne] x
      + (2) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .negOne] x
      + (2) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons, add_mul]
  all_goals ring

theorem i4_p1_ray_shuffle_0_N_Q {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .negOne] x * i4RayWord [.quadratic] x =
      i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic] x
      + i4RayWord [.harmonic .zero, .quadratic, .harmonic .negOne] x
      + i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic] x
      + i4RayWord [.harmonic .negOne, .quadratic, .harmonic .zero] x
      + i4RayWord [.quadratic, .harmonic .zero, .harmonic .negOne] x
      + i4RayWord [.quadratic, .harmonic .negOne, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons, add_mul]
  all_goals ring

theorem i4_p1_ray_shuffle_0_N0 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .negOne, .harmonic .zero] x =
      i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .zero] x
      + (2) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_0_N1 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .negOne, .harmonic .one] x =
      i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .one] x
      + i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .one] x
      + i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_0_NN {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .negOne, .harmonic .negOne] x =
      i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .negOne] x
      + i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .negOne] x
      + i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_0_NQ {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.harmonic .negOne, .quadratic] x =
      i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic] x
      + i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic] x
      + i4RayWord [.harmonic .negOne, .quadratic, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_0_Q_Q {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.quadratic] x * i4RayWord [.quadratic] x =
      (2) * i4RayWord [.harmonic .zero, .quadratic, .quadratic] x
      + (2) * i4RayWord [.quadratic, .harmonic .zero, .quadratic] x
      + (2) * i4RayWord [.quadratic, .quadratic, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons, add_mul]
  all_goals ring

theorem i4_p1_ray_shuffle_0_Q0 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.quadratic, .harmonic .zero] x =
      i4RayWord [.harmonic .zero, .quadratic, .harmonic .zero] x
      + (2) * i4RayWord [.quadratic, .harmonic .zero, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_0_QN {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.quadratic, .harmonic .negOne] x =
      i4RayWord [.harmonic .zero, .quadratic, .harmonic .negOne] x
      + i4RayWord [.quadratic, .harmonic .zero, .harmonic .negOne] x
      + i4RayWord [.quadratic, .harmonic .negOne, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_0_QQ {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero] x * i4RayWord [.quadratic, .quadratic] x =
      i4RayWord [.harmonic .zero, .quadratic, .quadratic] x
      + i4RayWord [.quadratic, .harmonic .zero, .quadratic] x
      + i4RayWord [.quadratic, .quadratic, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_00_0 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero, .harmonic .zero] x * i4RayWord [.harmonic .zero] x =
      (3) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_00_1 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero, .harmonic .zero] x * i4RayWord [.harmonic .one] x =
      i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .one] x
      + i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .zero] x
      + i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_00_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero, .harmonic .zero] x * i4RayWord [.harmonic .negOne] x =
      i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .negOne] x
      + i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .zero] x
      + i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_00_Q {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero, .harmonic .zero] x * i4RayWord [.quadratic] x =
      i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic] x
      + i4RayWord [.harmonic .zero, .quadratic, .harmonic .zero] x
      + i4RayWord [.quadratic, .harmonic .zero, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_01_0 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero, .harmonic .one] x * i4RayWord [.harmonic .zero] x =
      (2) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .one] x
      + i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_01_1 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero, .harmonic .one] x * i4RayWord [.harmonic .one] x =
      (2) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .one] x
      + i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .one] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_01_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero, .harmonic .one] x * i4RayWord [.harmonic .negOne] x =
      i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .negOne] x
      + i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .one] x
      + i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .one] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_0N_0 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero, .harmonic .negOne] x * i4RayWord [.harmonic .zero] x =
      (2) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .negOne] x
      + i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_0N_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero, .harmonic .negOne] x * i4RayWord [.harmonic .negOne] x =
      (2) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .negOne] x
      + i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .negOne] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_0N_Q {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero, .harmonic .negOne] x * i4RayWord [.quadratic] x =
      i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic] x
      + i4RayWord [.harmonic .zero, .quadratic, .harmonic .negOne] x
      + i4RayWord [.quadratic, .harmonic .zero, .harmonic .negOne] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_0Q_0 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero, .quadratic] x * i4RayWord [.harmonic .zero] x =
      (2) * i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic] x
      + i4RayWord [.harmonic .zero, .quadratic, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_0Q_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero, .quadratic] x * i4RayWord [.harmonic .negOne] x =
      i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic] x
      + i4RayWord [.harmonic .zero, .quadratic, .harmonic .negOne] x
      + i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_0Q_Q {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .zero, .quadratic] x * i4RayWord [.quadratic] x =
      (2) * i4RayWord [.harmonic .zero, .quadratic, .quadratic] x
      + i4RayWord [.quadratic, .harmonic .zero, .quadratic] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_1_1_1 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .one] x * i4RayWord [.harmonic .one] x * i4RayWord [.harmonic .one] x =
      (6) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .one] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons, add_mul]
  all_goals ring

theorem i4_p1_ray_shuffle_1_1_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .one] x * i4RayWord [.harmonic .one] x * i4RayWord [.harmonic .negOne] x
      =
      (2) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .negOne] x
      + (2) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic .one] x
      + (2) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic .one] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons, add_mul]
  all_goals ring

theorem i4_p1_ray_shuffle_1_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .one] x * i4RayWord [.harmonic .negOne] x =
      i4RayWord [.harmonic .one, .harmonic .negOne] x
      + i4RayWord [.harmonic .negOne, .harmonic .one] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]

theorem i4_p1_ray_shuffle_1_N_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .one] x * i4RayWord [.harmonic .negOne] x * i4RayWord [.harmonic
      .negOne] x =
      (2) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic .negOne] x
      + (2) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic .negOne] x
      + (2) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic .one] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons, add_mul]
  all_goals ring

theorem i4_p1_ray_shuffle_1_N0 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .one] x * i4RayWord [.harmonic .negOne, .harmonic .zero] x =
      i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic .zero] x
      + i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .one] x
      + i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_10_1 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .one, .harmonic .zero] x * i4RayWord [.harmonic .one] x =
      i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .one] x
      + (2) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_10_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .one, .harmonic .zero] x * i4RayWord [.harmonic .negOne] x =
      i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .negOne] x
      + i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic .zero] x
      + i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_11_1 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .one, .harmonic .one] x * i4RayWord [.harmonic .one] x =
      (3) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .one] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_11_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .one, .harmonic .one] x * i4RayWord [.harmonic .negOne] x =
      i4RayWord [.harmonic .one, .harmonic .one, .harmonic .negOne] x
      + i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic .one] x
      + i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic .one] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_1N_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .one, .harmonic .negOne] x * i4RayWord [.harmonic .negOne] x =
      (2) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic .negOne] x
      + i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic .negOne] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_N_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .negOne] x * i4RayWord [.harmonic .negOne] x =
      (2) * i4RayWord [.harmonic .negOne, .harmonic .negOne] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_N_N_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .negOne] x * i4RayWord [.harmonic .negOne] x * i4RayWord [.harmonic
      .negOne] x =
      (6) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic .negOne] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons, add_mul]
  all_goals ring

theorem i4_p1_ray_shuffle_N_N_Q {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .negOne] x * i4RayWord [.harmonic .negOne] x * i4RayWord [.quadratic] x
      =
      (2) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .quadratic] x
      + (2) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic .negOne] x
      + (2) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic .negOne] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons, add_mul]
  all_goals ring

theorem i4_p1_ray_shuffle_N_Q_Q {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .negOne] x * i4RayWord [.quadratic] x * i4RayWord [.quadratic] x =
      (2) * i4RayWord [.harmonic .negOne, .quadratic, .quadratic] x
      + (2) * i4RayWord [.quadratic, .harmonic .negOne, .quadratic] x
      + (2) * i4RayWord [.quadratic, .quadratic, .harmonic .negOne] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons, add_mul]
  all_goals ring

theorem i4_p1_ray_shuffle_N_Q0 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .negOne] x * i4RayWord [.quadratic, .harmonic .zero] x =
      i4RayWord [.harmonic .negOne, .quadratic, .harmonic .zero] x
      + i4RayWord [.quadratic, .harmonic .zero, .harmonic .negOne] x
      + i4RayWord [.quadratic, .harmonic .negOne, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_N_QN {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .negOne] x * i4RayWord [.quadratic, .harmonic .negOne] x =
      i4RayWord [.harmonic .negOne, .quadratic, .harmonic .negOne] x
      + (2) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic .negOne] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_N_QQ {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .negOne] x * i4RayWord [.quadratic, .quadratic] x =
      i4RayWord [.harmonic .negOne, .quadratic, .quadratic] x
      + i4RayWord [.quadratic, .harmonic .negOne, .quadratic] x
      + i4RayWord [.quadratic, .quadratic, .harmonic .negOne] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_N0_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .negOne, .harmonic .zero] x * i4RayWord [.harmonic .negOne] x =
      i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .negOne] x
      + (2) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_N0_Q {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .negOne, .harmonic .zero] x * i4RayWord [.quadratic] x =
      i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic] x
      + i4RayWord [.harmonic .negOne, .quadratic, .harmonic .zero] x
      + i4RayWord [.quadratic, .harmonic .negOne, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_N1_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .negOne, .harmonic .one] x * i4RayWord [.harmonic .negOne] x =
      i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic .negOne] x
      + (2) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic .one] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_NN_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .negOne, .harmonic .negOne] x * i4RayWord [.harmonic .negOne] x =
      (3) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic .negOne] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_NN_Q {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .negOne, .harmonic .negOne] x * i4RayWord [.quadratic] x =
      i4RayWord [.harmonic .negOne, .harmonic .negOne, .quadratic] x
      + i4RayWord [.harmonic .negOne, .quadratic, .harmonic .negOne] x
      + i4RayWord [.quadratic, .harmonic .negOne, .harmonic .negOne] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_NQ_N {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .negOne, .quadratic] x * i4RayWord [.harmonic .negOne] x =
      (2) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .quadratic] x
      + i4RayWord [.harmonic .negOne, .quadratic, .harmonic .negOne] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_NQ_Q {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.harmonic .negOne, .quadratic] x * i4RayWord [.quadratic] x =
      (2) * i4RayWord [.harmonic .negOne, .quadratic, .quadratic] x
      + i4RayWord [.quadratic, .harmonic .negOne, .quadratic] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_Q0_Q {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.quadratic, .harmonic .zero] x * i4RayWord [.quadratic] x =
      i4RayWord [.quadratic, .harmonic .zero, .quadratic] x
      + (2) * i4RayWord [.quadratic, .quadratic, .harmonic .zero] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_QN_Q {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.quadratic, .harmonic .negOne] x * i4RayWord [.quadratic] x =
      i4RayWord [.quadratic, .harmonic .negOne, .quadratic] x
      + (2) * i4RayWord [.quadratic, .quadratic, .harmonic .negOne] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

theorem i4_p1_ray_shuffle_QQ_Q {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [.quadratic, .quadratic] x * i4RayWord [.quadratic] x =
      (3) * i4RayWord [.quadratic, .quadratic, .quadratic] x := by
  simp [i4_ray_word_shuffle _ _ hx, shuffle_cons_cons]
  all_goals ring

end QED.ThreeLoopE

end
