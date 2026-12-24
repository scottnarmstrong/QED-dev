/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8ValueLt
public import QED.ThreeLoopE.SetEI1H8LtU0
public import QED.ThreeLoopE.SetEI1H8LtU1
public import QED.ThreeLoopE.SetEI1H8LtU2
public import QED.ThreeLoopE.SetEI1H8LtU3
public import QED.ThreeLoopE.SetEI1H8LtU4
public import QED.ThreeLoopE.SetEI1H8LtU5
public import QED.ThreeLoopE.SetEI1H8LtU6
public import QED.ThreeLoopE.SetEI1H8LtU7
public import QED.ThreeLoopE.SetEI1H8LtU8

/-!
# The link of the `u` step, chart `lt`

`linkLt_of`: the tables of values and the checks of all prefactors give `H8.LinkLt`. The hypotheses
are the relations between the prefactors (`PrefOk`) and the numbers of the letters (`NTree.Ok`).
-/

@[expose] public section

open QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE.H8.Lt

variable {s g : ℝ}

/-! ### The order of the roots -/

theorem lt_2_8 (hs : 0 < s) (hg : 0 < g) : i1BULt s g 2 < i1BULt s g 8 := by
  have h : i1BULt s g 8 - i1BULt s g 2 = ((2 * g + 1) * (g ^ 2 * s + g ^ 2 + 2 * g + 1)) / ((g + 1)
    ^ 2 * (g ^ 2 * s + 2 * g + 1)) := by
    simp only [i1BULt]
    field_simp
    ring
  exact sub_pos.1 (h ▸ by positivity)

theorem lt_9_2 (hs : 0 < s) (hg : 0 < g) : i1BULt s g 9 < i1BULt s g 2 := by
  have h : i1BULt s g 2 - i1BULt s g 9 = ((2 * g + 1) * (g ^ 2 * s + g ^ 2 + 2 * g + 1)) / (g ^ 4 *
    s) := by
    simp only [i1BULt]
    field_simp
    ring
  exact sub_pos.1 (h ▸ by positivity)

theorem lt_11_2 (hs : 0 < s) (hg : 0 < g) : i1BULt s g 11 < i1BULt s g 2 := by
  have h : i1BULt s g 2 - i1BULt s g 11 = (g ^ 2 * s + g ^ 2 + 2 * g + 1) / (g * (g + 1) * (g ^ 2 *
    s + g + 1)) := by
    simp only [i1BULt]
    field_simp
    ring
  exact sub_pos.1 (h ▸ by positivity)

theorem lt_5_8 (hs : 0 < s) (hg : 0 < g) : i1BULt s g 5 < i1BULt s g 8 := by
  have h : i1BULt s g 8 - i1BULt s g 5 = (g ^ 6 * s ^ 2) / ((g + 1) ^ 2 * (2 * g + 1) * (g ^ 2 * s
    + 2 * g + 1)) := by
    simp only [i1BULt]
    field_simp
    ring
  exact sub_pos.1 (h ▸ by positivity)

theorem lt_9_8 (hs : 0 < s) (hg : 0 < g) : i1BULt s g 9 < i1BULt s g 8 := by
  have h : i1BULt s g 8 - i1BULt s g 9 = ((2 * g + 1) * (g ^ 2 * s + g ^ 2 + 2 * g + 1) * (2 * g ^
    4 * s + 2 * g ^ 3 * s + 2 * g ^ 3 + g ^ 2 * s + 5 * g ^ 2 + 4 * g + 1)) / (g ^ 4 * s * (g + 1)
    ^ 2 * (g ^ 2 * s + 2 * g + 1)) := by
    simp only [i1BULt]
    field_simp
    ring
  exact sub_pos.1 (h ▸ by positivity)

theorem lt_11_8 (hs : 0 < s) (hg : 0 < g) : i1BULt s g 11 < i1BULt s g 8 := by
  have h : i1BULt s g 8 - i1BULt s g 11 = ((g ^ 2 * s + g ^ 2 + 2 * g + 1) * (2 * g ^ 4 * s + 2 * g
    ^ 3 * s + 2 * g ^ 3 + g ^ 2 * s + 5 * g ^ 2 + 4 * g + 1)) / (g * (g + 1) ^ 2 * (g ^ 2 * s + g +
    1) * (g ^ 2 * s + 2 * g + 1)) := by
    simp only [i1BULt]
    field_simp
    ring
  exact sub_pos.1 (h ▸ by positivity)

theorem lt_9_11 (hs : 0 < s) (hg : 0 < g) : i1BULt s g 9 < i1BULt s g 11 := by
  have h : i1BULt s g 11 - i1BULt s g 9 = ((g ^ 2 * s + g ^ 2 + 2 * g + 1) * (2 * g ^ 4 * s + 2 * g
    ^ 3 * s + 2 * g ^ 3 + g ^ 2 * s + 5 * g ^ 2 + 4 * g + 1)) / (g ^ 4 * s * (g + 1) * (g ^ 2 * s +
    g + 1)) := by
    simp only [i1BULt]
    field_simp
    ring
  exact sub_pos.1 (h ▸ by positivity)

theorem roots_lt (hs : 0 < s) (hg : 0 < g) : ∀ p ∈ P, i1BULt s g p.2 < i1BULt s g p.1 := by
  simp only [P, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨lt_2_8 hs hg, lt_9_2 hs hg, lt_11_2 hs hg, lt_5_8 hs hg, lt_9_8 hs hg, lt_11_8 hs hg,
    lt_9_11 hs hg⟩

/-! ### Letters in `s` and `g` -/

theorem kap_eq : kap = kerLt := by
  funext a
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | n + 8 => simp [kap, kerLt]

theorem kap_lt (a : ℕ) : 0 < kap a ∧ kap a < 64 := by
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n + 8 => simp [kap]

theorem g_nonneg (i : ℕ) : 0 ≤ i1BGLt i := by
  match i with
  | 0 | 1 | n + 2 => simp [i1BGLt]

theorem g_zero (i : ℕ) : i1BGLt i = 0 ↔ i = 0 := by
  match i with
  | 0 | 1 | n + 2 => simp [i1BGLt]

theorem heads_ok : headsOk rows H = true := by decide +kernel

theorem rows_eq (s g : ℝ) : (rowsLt s g).map (·.2) = rows := rfl

/-! ### The link -/

/-- **The link**, from the relations between the prefactors and the numbers of the letters. -/
theorem linkLt_of {c : ℕ → ℝ → ℝ → ℝ} {e0 e1 e2 e3 e4 e5 e6 e7 e8 : ℝ → ℝ → ℝ} (h1 : ∀ s g, e1 s g
    = preLt1 s g) (h2 : ∀ s g, e2 s g = preLt2 s g) (h3 : ∀ s g, e3 s g = 3 * preLt3 s g) (h4 : ∀ s
    g, e4 s g = 3 * preLt4 s g) (h5 : ∀ s g, e5 s g = preLt5 s g) (hc : ∀ s > 0, ∀ g > 0, ∀ n, 0 ≤
    c n s g) (hc1 : ∀ s g, c 3 s g = 1) (hN : ∀ s > 0, ∀ g > 0, N.Ok (fun n => c n s g) (i1BULt s
    g)) (hNg : ∀ s > 0, ∀ g > 0, Ng.Ok (fun n => c n s g) fun i => if i = 15 then -g else i1BGLt i)
    (hP : ∀ s > 0, ∀ g > 0, PrefOk (i1BULt s g) 1 (rowsLt s g) [(e0 s g, C0), (e1 s g, C1), (e2 s
    g, C2), (e3 s g, C3), (e4 s g, C4), (e5 s g, C5), (e6 s g, C6), (e7 s g, C7), (e8 s g, C8)] H)
    : LinkLt c := by
  intro s hs g hg Λ Y hΛ hY
  obtain rfl : Λ = fun n => c n s g := funext hΛ
  have hU := i1BULt_ok hs hg
  have hJ : jt.Ok (fun n => c n s g) i1BUSlt.b1 X fun w =>
      gluesV 0 ((i1BZLt s g).sort (· ≤ ·)) (w.map (i1BULt s g)) :=
    WTab.all_of jt_ok fun _ _ hk => uRow_value hU (hc s hs g hg) (hN s hs g hg) (by norm_num)
      (hc1 s g) (by decide) (by decide) (by simp [O]; tauto) (roots_lt hs hg) hk
  have hG : gt.Ok (fun n => c n s g) i1BUSlt.b1 X fun w => mword (w.map i1BGLt) g :=
    WTab.all_of gt_ok fun _ _ hk => gRow_value hg g_nonneg g_zero (hc s hs g hg) (hNg s hs g hg)
      (by norm_num) (hc1 s g) hk
  have h := link (Us := [(e0 s g, u0), (e1 s g, u1), (e2 s g, u2), (e3 s g, u3), (e4 s g, u4), (e5
    s g, u5), (e6 s g, u6), (e7 s g, u7), (e8 s g, u8)]) hU.zero kap_lt (kap_eq ▸ hY) hJ hG
    (rows_eq s g ▸ heads_ok) (hP s hs g hg) (by rw [rows_eq]; simp only [List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨u0_ok, u1_ok, u2_ok, u3_ok,
    u4_ok, u5_ok, u6_ok, u7_ok, u8_ok⟩)
  rw [← valLt] at h
  simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, esVal, h1, h2, h3, h4, h5] at h
  simp only [inVal, unitsLt, esVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, uLt1,
    uLt1z, uLt2, uLt2z, uLt3, uLt3z, uLt3t, uLt4, uLt4z, uLt4t, uLt5, uLt5z, uLt5t]
  push_cast at h
  linear_combination h / 576

end QED.ThreeLoopE.H8.Lt

end
