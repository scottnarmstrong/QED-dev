/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinStartPanel0
public import QED.FourLoop.SetTwoB.TwinStartPanel1
public import QED.FourLoop.SetTwoB.TwinStartPanel2
public import QED.FourLoop.SetTwoB.TwinStartPanel3
public import QED.FourLoop.SetTwoB.TwinStartPanel4
public import QED.FourLoop.SetTwoB.TwinStartPanel5
public import QED.FourLoop.SetTwoB.TwinStartPanel6
public import QED.Quadrature.ResidualDown
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The regular panels in `t` from `32` down to `5 / 3`

The seven panels are joined: `regular` takes an enclosure of the sixteen functions and the forty
integrals at `t = 32` to an enclosure at `t = 5 / 3`. Errors are measured in units of `2 ^ (-432)`
times the weights of the panels. The numbers are written by a script.
-/

@[expose] public section

open Set QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Start.Chain

/-- The exponential of a rational number. -/
theorem exp_le {q : ℝ} {u F : ℕ} (hq : q ≤ u / 10)
    (h : (2.7182818286 : ℝ) ^ u ≤ (F : ℝ) ^ 10) : Real.exp q ≤ F := by
  refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (Nat.cast_nonneg _) (le_trans ?_ h)
  rw [← Real.exp_nat_mul]
  refine (Real.exp_le_exp.mpr (show ((10 : ℕ) : ℝ) * q ≤ u * 1 by push_cast; linarith)).trans ?_
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _

/-- The approximate solution at the right end of a panel. -/
theorem fn_right {N : ℕ} (a p : ℕ) (P : List Code) {c r b : ℝ} (hr : r ≠ 0) (hb : b = c + r)
    (i : Fin N) : fn a p P c r b i = val a p (P.getD i nil) 1 := by
  rw [fn, hb, add_sub_cancel_left, div_self hr]

/-- The approximate solution at the left end of a panel. -/
theorem fn_left {N : ℕ} (a p : ℕ) (P : List Code) {c r b : ℝ} (hr : r ≠ 0) (hb : b = c - r)
    (i : Fin N) : fn a p P c r b i = val a p (P.getD i nil) (-1) := by
  rw [fn, hb, sub_sub_cancel_left, neg_div, div_self hr]

/-- The constants of one panel: `z` is `2 ^ 432` and `F` bounds the exponential. -/
theorem collect {w X ε F ν d z E G : ℝ} (hw : 0 ≤ w) (hz : 0 < z) (hG : 0 ≤ G) (hd : 0 ≤ d)
    (hX : X ≤ w * (E * (ε / z + d))) (hε : 0 ≤ ε) (hE : E ≤ F) (hdν : d * z ≤ ν)
    (hK : F * (ε + ν) ≤ G) : X ≤ w * (G / z) := by
  have h₁ : ε / z + d ≤ (ε + ν) / z := by
    rw [add_div]; gcongr; rwa [le_div_iff₀ hz]
  have h₂ : 0 ≤ ε / z + d := by positivity
  have h₃ : 0 ≤ F * (ε / z + d) → E * (ε / z + d) ≤ F * (ε / z + d) := fun _ => by gcongr
  refine hX.trans (mul_le_mul_of_nonneg_left ?_ hw)
  by_cases hF : 0 ≤ F
  · refine (h₃ (by positivity)).trans ((mul_le_mul_of_nonneg_left h₁ hF).trans ?_)
    rw [← mul_div_assoc]; gcongr
  · have h₄ : E * (ε / z + d) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hE.trans (not_le.mp hF).le) h₂
    exact h₄.trans (by positivity)

/-- The panel `[20, 32]` downwards. -/
theorem down0 {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ i : Fin 56, |wide 32 (32) i - val 440 432 (Panel0.sol.getD i nil) 1| ≤
      (Panel0.wt.getD i 0 : ℝ) * (ε / 2 ^ 432)) (i : Fin 56) :
    |wide 32 (20) i - val 440 432 (Panel0.sol.getD i nil) (-1)| ≤
      (Panel0.wt.getD i 0 : ℝ) * (67 * (ε + 1347482) / 2 ^ 432) := by
  have h := Panel0.error (e := ε / 2 ^ 432) (τ := 32) ⟨by norm_num, le_rfl⟩ (fun i => by
    rw [fn_right _ _ _ (by norm_num) (by norm_num)]; exact he i) (20) ⟨le_rfl, by norm_num⟩ i
  rw [fn_left _ _ _ (by norm_num) (by norm_num)] at h
  have hs : (Panel0.scale : ℝ) = 2 ^ 432 * 2 ^ 40 := by rw [Panel0.scale_cast, ← pow_add]
  rw [hs] at h
  have hz : (0 : ℝ) < 2 ^ 432 := by positivity
  generalize (2 : ℝ) ^ 432 = z at h hz ⊢
  have hd : (123464308166099499 / (z * 2 ^ 40) * 12 : ℝ) * z ≤ 1347482 := by
    rw [show (123464308166099499 / (z * 2 ^ 40) * 12 : ℝ) * z =
      123464308166099499 * (12) / 2 ^ 40 by field_simp]
    norm_num
  exact collect (F := ((67 : ℕ) : ℝ)) (Nat.cast_nonneg _) hz (by positivity) (by positivity) h hε
    (exp_le (u := 42) (by norm_num) (by norm_num)) hd (by norm_num)

/-- The panel `[12, 20]` downwards. -/
theorem down1 {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ i : Fin 56, |wide 32 (20) i - val 439 432 (Panel1.sol.getD i nil) 1| ≤
      (Panel1.wt.getD i 0 : ℝ) * (ε / 2 ^ 432)) (i : Fin 56) :
    |wide 32 (12) i - val 439 432 (Panel1.sol.getD i nil) (-1)| ≤
      (Panel1.wt.getD i 0 : ℝ) * (100 * (ε + 739825) / 2 ^ 432) := by
  have h := Panel1.error (e := ε / 2 ^ 432) (τ := 20) ⟨by norm_num, le_rfl⟩ (fun i => by
    rw [fn_right _ _ _ (by norm_num) (by norm_num)]; exact he i) (12) ⟨le_rfl, by norm_num⟩ i
  rw [fn_left _ _ _ (by norm_num) (by norm_num)] at h
  have hs : (Panel1.scale : ℝ) = 2 ^ 432 * 2 ^ 40 := by rw [Panel1.scale_cast, ← pow_add]
  rw [hs] at h
  have hz : (0 : ℝ) < 2 ^ 432 := by positivity
  generalize (2 : ℝ) ^ 432 = z at h hz ⊢
  have hd : (101680754163612963 / (z * 2 ^ 40) * 8 : ℝ) * z ≤ 739825 := by
    rw [show (101680754163612963 / (z * 2 ^ 40) * 8 : ℝ) * z =
      101680754163612963 * (8) / 2 ^ 40 by field_simp]
    norm_num
  exact collect (F := ((100 : ℕ) : ℝ)) (Nat.cast_nonneg _) hz (by positivity) (by positivity) h hε
    (exp_le (u := 46) (by norm_num) (by norm_num)) hd (by norm_num)

/-- The panel `[20/3, 12]` downwards. -/
theorem down2 {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ i : Fin 56, |wide 32 (12) i - val 440 432 (Panel2.sol.getD i nil) 1| ≤
      (Panel2.wt.getD i 0 : ℝ) * (ε / 2 ^ 432)) (i : Fin 56) :
    |wide 32 (20/3) i - val 440 432 (Panel2.sol.getD i nil) (-1)| ≤
      (Panel2.wt.getD i 0 : ℝ) * (602 * (ε + 2016831) / 2 ^ 432) := by
  have h := Panel2.error (e := ε / 2 ^ 432) (τ := 12) ⟨by norm_num, le_rfl⟩ (fun i => by
    rw [fn_right _ _ _ (by norm_num) (by norm_num)]; exact he i) (20/3) ⟨le_rfl, by norm_num⟩ i
  rw [fn_left _ _ _ (by norm_num) (by norm_num)] at h
  have hs : (Panel2.scale : ℝ) = 2 ^ 432 * 2 ^ 40 := by rw [Panel2.scale_cast, ← pow_add]
  rw [hs] at h
  have hz : (0 : ℝ) < 2 ^ 432 := by positivity
  generalize (2 : ℝ) ^ 432 = z at h hz ⊢
  have hd : (415786653992632258 / (z * 2 ^ 40) * (16/3) : ℝ) * z ≤ 2016831 := by
    rw [show (415786653992632258 / (z * 2 ^ 40) * (16/3) : ℝ) * z =
      415786653992632258 * (16/3) / 2 ^ 40 by field_simp]
    norm_num
  exact collect (F := ((602 : ℕ) : ℝ)) (Nat.cast_nonneg _) hz (by positivity) (by positivity) h hε
    (exp_le (u := 64) (by norm_num) (by norm_num)) hd (by norm_num)

/-- The panel `[4, 20/3]` downwards. -/
theorem down3 {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ i : Fin 56, |wide 32 (20/3) i - val 440 432 (Panel3.sol.getD i nil) 1| ≤
      (Panel3.wt.getD i 0 : ℝ) * (ε / 2 ^ 432)) (i : Fin 56) :
    |wide 32 (4) i - val 440 432 (Panel3.sol.getD i nil) (-1)| ≤
      (Panel3.wt.getD i 0 : ℝ) * (404 * (ε + 835367) / 2 ^ 432) := by
  have h := Panel3.error (e := ε / 2 ^ 432) (τ := 20/3) ⟨by norm_num, le_rfl⟩ (fun i => by
    rw [fn_right _ _ _ (by norm_num) (by norm_num)]; exact he i) (4) ⟨le_rfl, by norm_num⟩ i
  rw [fn_left _ _ _ (by norm_num) (by norm_num)] at h
  have hs : (Panel3.scale : ℝ) = 2 ^ 432 * 2 ^ 40 := by rw [Panel3.scale_cast, ← pow_add]
  rw [hs] at h
  have hz : (0 : ℝ) < 2 ^ 432 := by positivity
  generalize (2 : ℝ) ^ 432 = z at h hz ⊢
  have hd : (344435693344504391 / (z * 2 ^ 40) * (8/3) : ℝ) * z ≤ 835367 := by
    rw [show (344435693344504391 / (z * 2 ^ 40) * (8/3) : ℝ) * z =
      344435693344504391 * (8/3) / 2 ^ 40 by field_simp]
    norm_num
  exact collect (F := ((404 : ℕ) : ℝ)) (Nat.cast_nonneg _) hz (by positivity) (by positivity) h hε
    (exp_le (u := 60) (by norm_num) (by norm_num)) hd (by norm_num)

/-- The panel `[8/3, 4]` downwards. -/
theorem down4 {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ i : Fin 56, |wide 32 (4) i - val 440 432 (Panel4.sol.getD i nil) 1| ≤
      (Panel4.wt.getD i 0 : ℝ) * (ε / 2 ^ 432)) (i : Fin 56) :
    |wide 32 (8/3) i - val 440 432 (Panel4.sol.getD i nil) (-1)| ≤
      (Panel4.wt.getD i 0 : ℝ) * (331 * (ε + 379661) / 2 ^ 432) := by
  have h := Panel4.error (e := ε / 2 ^ 432) (τ := 4) ⟨by norm_num, le_rfl⟩ (fun i => by
    rw [fn_right _ _ _ (by norm_num) (by norm_num)]; exact he i) (8/3) ⟨le_rfl, by norm_num⟩ i
  rw [fn_left _ _ _ (by norm_num) (by norm_num)] at h
  have hs : (Panel4.scale : ℝ) = 2 ^ 432 * 2 ^ 40 := by rw [Panel4.scale_cast, ← pow_add]
  rw [hs] at h
  have hz : (0 : ℝ) < 2 ^ 432 := by positivity
  generalize (2 : ℝ) ^ 432 = z at h hz ⊢
  have hd : (313081041432898514 / (z * 2 ^ 40) * (4/3) : ℝ) * z ≤ 379661 := by
    rw [show (313081041432898514 / (z * 2 ^ 40) * (4/3) : ℝ) * z =
      313081041432898514 * (4/3) / 2 ^ 40 by field_simp]
    norm_num
  exact collect (F := ((331 : ℕ) : ℝ)) (Nat.cast_nonneg _) hz (by positivity) (by positivity) h hε
    (exp_le (u := 58) (by norm_num) (by norm_num)) hd (by norm_num)

/-- The panel `[2, 8/3]` downwards. -/
theorem down5 {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ i : Fin 56, |wide 32 (8/3) i - val 440 432 (Panel5.sol.getD i nil) 1| ≤
      (Panel5.wt.getD i 0 : ℝ) * (ε / 2 ^ 432)) (i : Fin 56) :
    |wide 32 (2) i - val 440 432 (Panel5.sol.getD i nil) (-1)| ≤
      (Panel5.wt.getD i 0 : ℝ) * (299 * (ε + 172298) / 2 ^ 432) := by
  have h := Panel5.error (e := ε / 2 ^ 432) (τ := 8/3) ⟨by norm_num, le_rfl⟩ (fun i => by
    rw [fn_right _ _ _ (by norm_num) (by norm_num)]; exact he i) (2) ⟨le_rfl, by norm_num⟩ i
  rw [fn_left _ _ _ (by norm_num) (by norm_num)] at h
  have hs : (Panel5.scale : ℝ) = 2 ^ 432 * 2 ^ 40 := by rw [Panel5.scale_cast, ← pow_add]
  rw [hs] at h
  have hz : (0 : ℝ) < 2 ^ 432 := by positivity
  generalize (2 : ℝ) ^ 432 = z at h hz ⊢
  have hd : (284165032003259289 / (z * 2 ^ 40) * (2/3) : ℝ) * z ≤ 172298 := by
    rw [show (284165032003259289 / (z * 2 ^ 40) * (2/3) : ℝ) * z =
      284165032003259289 * (2/3) / 2 ^ 40 by field_simp]
    norm_num
  exact collect (F := ((299 : ℕ) : ℝ)) (Nat.cast_nonneg _) hz (by positivity) (by positivity) h hε
    (exp_le (u := 57) (by norm_num) (by norm_num)) hd (by norm_num)

/-- The panel `[5/3, 2]` downwards. -/
theorem down6 {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ i : Fin 56, |wide 32 (2) i - val 440 432 (Panel6.sol.getD i nil) 1| ≤
      (Panel6.wt.getD i 0 : ℝ) * (ε / 2 ^ 432)) (i : Fin 56) :
    |wide 32 (5/3) i - val 440 432 (Panel6.sol.getD i nil) (-1)| ≤
      (Panel6.wt.getD i 0 : ℝ) * (271 * (ε + 116601) / 2 ^ 432) := by
  have h := Panel6.error (e := ε / 2 ^ 432) (τ := 2) ⟨by norm_num, le_rfl⟩ (fun i => by
    rw [fn_right _ _ _ (by norm_num) (by norm_num)]; exact he i) (5/3) ⟨le_rfl, by norm_num⟩ i
  rw [fn_left _ _ _ (by norm_num) (by norm_num)] at h
  have hs : (Panel6.scale : ℝ) = 2 ^ 432 * 2 ^ 40 := by rw [Panel6.scale_cast, ← pow_add]
  rw [hs] at h
  have hz : (0 : ℝ) < 2 ^ 432 := by positivity
  generalize (2 : ℝ) ^ 432 = z at h hz ⊢
  have hd : (384610097481073214 / (z * 2 ^ 40) * (1/3) : ℝ) * z ≤ 116601 := by
    rw [show (384610097481073214 / (z * 2 ^ 40) * (1/3) : ℝ) * z =
      384610097481073214 * (1/3) / 2 ^ 40 by field_simp]
    norm_num
  exact collect (F := ((271 : ℕ) : ℝ)) (Nat.cast_nonneg _) hz (by positivity) (by positivity) h hε
    (exp_le (u := 56) (by norm_num) (by norm_num)) hd (by norm_num)

theorem jump0 : joinAll 439 440 7 10 1 Panel1.sol Panel0.sol Panel1.wt Panel0.wt =
    true := by decide +kernel

theorem weight0 : leAll 56 1031 1024 Panel0.wt Panel1.wt = true := by decide +kernel

/-- The passage at `20`. -/
theorem pass0 {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ i : Fin 56, |wide 32 (20) i - val 440 432 (Panel0.sol.getD i nil) (-1)| ≤
      (Panel0.wt.getD i 0 : ℝ) * (ε / 2 ^ 432)) (i : Fin 56) :
    |wide 32 (20) i - val 439 432 (Panel1.sol.getD i nil) 1| ≤
      (Panel1.wt.getD i 0 : ℝ) * (1031 / 1024 * (ε + 7) / 2 ^ 432) := by
  have h := panel_join_down (N := 56) (Y := wide 32 (20)) rfl (by norm_num) (by positivity)
    jump0 weight0 he i
  refine h.trans (le_of_eq ?_)
  generalize (2 : ℝ) ^ 432 = z
  push_cast; ring

theorem jump1 : joinAll 440 439 7 6 1 Panel2.sol Panel1.sol Panel2.wt Panel1.wt =
    true := by decide +kernel

theorem weight1 : leAll 56 1043 1024 Panel1.wt Panel2.wt = true := by decide +kernel

/-- The passage at `12`. -/
theorem pass1 {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ i : Fin 56, |wide 32 (12) i - val 439 432 (Panel1.sol.getD i nil) (-1)| ≤
      (Panel1.wt.getD i 0 : ℝ) * (ε / 2 ^ 432)) (i : Fin 56) :
    |wide 32 (12) i - val 440 432 (Panel2.sol.getD i nil) 1| ≤
      (Panel2.wt.getD i 0 : ℝ) * (1043 / 1024 * (ε + 7) / 2 ^ 432) := by
  have h := panel_join_down (N := 56) (Y := wide 32 (12)) rfl (by norm_num) (by positivity)
    jump1 weight1 he i
  refine h.trans (le_of_eq ?_)
  generalize (2 : ℝ) ^ 432 = z
  push_cast; ring

theorem jump2 : joinAll 440 440 6 2 1 Panel3.sol Panel2.sol Panel3.wt Panel2.wt =
    true := by decide +kernel

theorem weight2 : leAll 56 1349 1024 Panel2.wt Panel3.wt = true := by decide +kernel

/-- The passage at `20/3`. -/
theorem pass2 {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ i : Fin 56, |wide 32 (20/3) i - val 440 432 (Panel2.sol.getD i nil) (-1)| ≤
      (Panel2.wt.getD i 0 : ℝ) * (ε / 2 ^ 432)) (i : Fin 56) :
    |wide 32 (20/3) i - val 440 432 (Panel3.sol.getD i nil) 1| ≤
      (Panel3.wt.getD i 0 : ℝ) * (1349 / 1024 * (ε + 6) / 2 ^ 432) := by
  have h := panel_join_down (N := 56) (Y := wide 32 (20/3)) rfl (by norm_num) (by positivity)
    jump2 weight2 he i
  refine h.trans (le_of_eq ?_)
  generalize (2 : ℝ) ^ 432 = z
  push_cast; ring

theorem jump3 : joinAll 440 440 3 3 1 Panel4.sol Panel3.sol Panel4.wt Panel3.wt =
    true := by decide +kernel

theorem weight3 : leAll 56 1530 1024 Panel3.wt Panel4.wt = true := by decide +kernel

/-- The passage at `4`. -/
theorem pass3 {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ i : Fin 56, |wide 32 (4) i - val 440 432 (Panel3.sol.getD i nil) (-1)| ≤
      (Panel3.wt.getD i 0 : ℝ) * (ε / 2 ^ 432)) (i : Fin 56) :
    |wide 32 (4) i - val 440 432 (Panel4.sol.getD i nil) 1| ≤
      (Panel4.wt.getD i 0 : ℝ) * (1530 / 1024 * (ε + 3) / 2 ^ 432) := by
  have h := panel_join_down (N := 56) (Y := wide 32 (4)) rfl (by norm_num) (by positivity)
    jump3 weight3 he i
  refine h.trans (le_of_eq ?_)
  generalize (2 : ℝ) ^ 432 = z
  push_cast; ring

theorem jump4 : joinAll 440 440 6 2 1 Panel5.sol Panel4.sol Panel5.wt Panel4.wt =
    true := by decide +kernel

theorem weight4 : leAll 56 1434 1024 Panel4.wt Panel5.wt = true := by decide +kernel

/-- The passage at `8/3`. -/
theorem pass4 {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ i : Fin 56, |wide 32 (8/3) i - val 440 432 (Panel4.sol.getD i nil) (-1)| ≤
      (Panel4.wt.getD i 0 : ℝ) * (ε / 2 ^ 432)) (i : Fin 56) :
    |wide 32 (8/3) i - val 440 432 (Panel5.sol.getD i nil) 1| ≤
      (Panel5.wt.getD i 0 : ℝ) * (1434 / 1024 * (ε + 6) / 2 ^ 432) := by
  have h := panel_join_down (N := 56) (Y := wide 32 (8/3)) rfl (by norm_num) (by positivity)
    jump4 weight4 he i
  refine h.trans (le_of_eq ?_)
  generalize (2 : ℝ) ^ 432 = z
  push_cast; ring

theorem jump5 : joinAll 440 440 4 3 1 Panel6.sol Panel5.sol Panel6.wt Panel5.wt =
    true := by decide +kernel

theorem weight5 : leAll 56 1215 1024 Panel5.wt Panel6.wt = true := by decide +kernel

/-- The passage at `2`. -/
theorem pass5 {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ i : Fin 56, |wide 32 (2) i - val 440 432 (Panel5.sol.getD i nil) (-1)| ≤
      (Panel5.wt.getD i 0 : ℝ) * (ε / 2 ^ 432)) (i : Fin 56) :
    |wide 32 (2) i - val 440 432 (Panel6.sol.getD i nil) 1| ≤
      (Panel6.wt.getD i 0 : ℝ) * (1215 / 1024 * (ε + 4) / 2 ^ 432) := by
  have h := panel_join_down (N := 56) (Y := wide 32 (2)) rfl (by norm_num) (by positivity)
    jump5 weight5 he i
  refine h.trans (le_of_eq ?_)
  generalize (2 : ℝ) ^ 432 = z
  push_cast; ring

/-- **From `32` to `5 / 3`.** An enclosure at `t = 32` gives an enclosure at `t = 5 / 3`. -/
theorem regular {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ i : Fin 56, |wide 32 32 i - val 440 432 (Panel0.sol.getD i nil) 1| ≤
      (Panel0.wt.getD i 0 : ℝ) * (ε / 2 ^ 432)) (i : Fin 56) :
    |wide 32 (5 / 3) i - val 440 432 (Panel6.sol.getD i nil) (-1)| ≤
      (Panel6.wt.getD i 0 : ℝ) *
        ((146586230051742159 * ε + 199173011266392224054043) / 2 ^ 432) := by
  have h₀ := down0 hε he
  have p0 := pass0 (by positivity) h₀
  have h₁ := down1 (by positivity) p0
  have p1 := pass1 (by positivity) h₁
  have h₂ := down2 (by positivity) p1
  have p2 := pass2 (by positivity) h₂
  have h₃ := down3 (by positivity) p2
  have p3 := pass3 (by positivity) h₃
  have h₄ := down4 (by positivity) p3
  have p4 := pass4 (by positivity) h₄
  have h₅ := down5 (by positivity) p4
  have p5 := pass5 (by positivity) h₅
  have h₆ := down6 (by positivity) p5
  refine (h₆ i).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  gcongr
  linarith

end QED.ChainPilot.Twin.Space.Start.Chain

end
