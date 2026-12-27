/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutH1.Value
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Sector16
public import QED.FourLoop.SetThree.Num.Bare
public import QED.DimReg.GaussCert.CutPole

/-!
# The bare density of `f3h` with the massive photon 1 in master integrals, for `d → 4`

All values in the remainder of the certificate have poles of order at most 3 at `d = 4`
(`pole_sound`, `cols_pole`, `target_pole`). The remainder has the factor `(d - 4) ^ 6`, and `q` has
a zero of order 2. So the value of the bare density is the combination of the masters up to a term
which tends to zero, for `d → 4` and `T → T₀`, if the coefficient of `(d - 4) ^ 2` in `q` does not
vanish at `T₀` (`tendsto_bare`).
-/

@[expose] public section

open Filter Topology Asymptotics
open QED.Algebra.CompactCert QED.DimReg.GaussCert QED.FourLoop.SetThree.Num.PoleBGHJ
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.CutH1

/-- The check that a label is in one of the tables of poles, with an order at most 3. -/
noncomputable def pole (κ : ℕ) : Bool :=
  faces16.bound 16 κ 3

variable {l : Filter ℝ} {T₀ : ℝ}

/-- Labels which pass the check have a pole of order at most 3. -/
theorem pole_sound (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < T₀) (κ : ℕ)
    (h : pole κ = true) : prob.PoleAt (l ×ˢ 𝓝 T₀) 3 κ :=
  isBigO16 h hl hi ht₀

theorem cols_pole : poleCols codes pole 16 (colsOf layers rest) = true := by
  decide +kernel

theorem target_pole : poleTgt pole 16 target (target.map fun u => packLab 16 u.1) = true := by
  decide +kernel

theorem q_low : q.low 2 = [] := by
  decide +kernel

/-- **The identity with the remainder**, for the value of the bare density. -/
theorem bare_eq : ∃ v : ℕ → ℕ, ∀ d T : ℝ, 0 < d → Irr d → 0 < T →
    q.eval (T : ℂ) (d - 4) 1 * bareVal d T 7 1 -
      (masters.map fun u => box.val u.2 (T : ℂ) (d - 4) 1 * secVal prob d T 16 (vec 9 u.1)).sum =
      ((d : ℂ) - 4) ^ 6 * cutRem box 9 codes (colsOf layers rest).toList q target v
        (secVal prob d T 16) (T : ℂ) (d - 4) 1 := by
  obtain ⟨v, hv⟩ := reduction
  refine ⟨v, fun d T hd hd' hT => ?_⟩
  have h := checkT_sound (good hd hd' hT) density_ok
  rw [evL_cons, evL_nil, tgLabels_cut rfl target_ok 1] at h
  rw [← hv d T hd hd' hT, ← h, show bareVal d T 7 1 = ((tgtH 1).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topH 1)).sum from rfl]
  simp

/-- **The bare density in master integrals for `d → 4`.** The remainder tends to zero, for
irrational `d → 4` and `T → T₀`, for every `T₀ > 0` at which the lowest
coefficient of `q` does not vanish. -/
theorem tendsto_bare (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < T₀)
    (h0 : (q.high 2).eval (T₀ : ℂ) 0 1 ≠ 0) :
    Tendsto (fun x : ℝ × ℝ => bareVal x.1 x.2 7 1 -
      (masters.map fun u => box.val u.2 (x.2 : ℂ) (x.1 - 4) 1 *
        secVal prob x.1 x.2 16 (vec 9 u.1)).sum / q.eval (x.2 : ℂ) (x.1 - 4) 1)
      (l ×ˢ 𝓝 T₀) (𝓝 0) := by
  obtain ⟨v, hv⟩ := bare_eq
  have h1 : Tendsto (fun x : ℝ × ℝ => (x.1 : ℂ) - 4) (l ×ˢ 𝓝 T₀) (𝓝 (4 - 4)) :=
    Tendsto.sub_const (((Complex.continuous_ofReal.tendsto 4).comp
      ((tendsto_fst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (l ×ˢ 𝓝 T₀) l).mono_right hl)).trans
        (by rw [Complex.ofReal_ofNat])) 4
  have h2 : Tendsto (fun x : ℝ × ℝ => (x.2 : ℂ)) (l ×ˢ 𝓝 T₀) (𝓝 (T₀ : ℂ)) :=
    (Complex.continuous_ofReal.tendsto T₀).comp tendsto_snd
  have h3 : ∀ᶠ x : ℝ × ℝ in l ×ˢ 𝓝 T₀, 0 < x.1 :=
    tendsto_fst.eventually (hl (lt_mem_nhds zero_lt_four))
  have h4 : ∀ᶠ x : ℝ × ℝ in l ×ˢ 𝓝 T₀, 0 < x.2 := tendsto_snd.eventually (lt_mem_nhds ht₀)
  refine tendsto_sub_div (p := 3) (E := 6) q_low h0 (by norm_num) hl
    (hi.mono fun d hd h => hd 4 (by rw [h]; norm_num))
    (cutRem_isBigO_sector (Bx := box) (q := q) rfl (pole_sound hl hi ht₀) cols_pole target_pole
      (h1.isBigO_one ℂ) (h2.isBigO_one ℂ) v) ?_
  filter_upwards [h3, h4, tendsto_fst.eventually hi] with x h5 h6 h7
  exact hv x.1 x.2 h5 h7 h6

/-- The terms of `q` of lowest order in `d - 4`. -/
theorem q_lead (T : ℂ) : (q.high 2).eval T 0 1 =
    6912 * (2 * T + 1) ^ 2 * T ^ 4 * (T + 2) ^ 3 * (T - 1) ^ 4 * (T - 2) ^ 2 * (T - 4) ^ 5 * (T -
      6) := by
  have h : ((q.high 2).filter fun u => u.2.1 = 0) =
      [(4, 0, 0, 1358954496), (5, 0, 0, -1245708288), (6, 0, 0, -8663334912), (7, 0, 0,
        13745258496), (8, 0, 0, 10190389248), (9, 0, 0, -34727215104), (10, 0, 0, 19894173696),
        (11, 0, 0, 9142751232), (12, 0, 0, -14129786880), (13, 0, 0, 3550417920), (14, 0, 0,
        2072991744), (15, 0, 0, -1446481152), (16, 0, 0, 206917632), (17, 0, 0, 86413824), (18, 0,
        0, -43158528), (19, 0, 0, 8135424), (20, 0, 0, -746496), (21, 0, 0, 27648)] := by
    decide +kernel
  rw [eval_zero, h]
  simp only [Poly3.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

/-- **The bare density in master integrals for `d → 4`**, with the excluded points of `T₀`. -/
theorem tendsto_bare_of_ne (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < T₀)
    (h0 : T₀ ≠ 1) (h1 : T₀ ≠ 2) (h2 : T₀ ≠ 4) (h3 : T₀ ≠ 6) :
    Tendsto (fun x : ℝ × ℝ => bareVal x.1 x.2 7 1 -
      (masters.map fun u => box.val u.2 (x.2 : ℂ) (x.1 - 4) 1 *
        secVal prob x.1 x.2 16 (vec 9 u.1)).sum / q.eval (x.2 : ℂ) (x.1 - 4) 1)
      (l ×ˢ 𝓝 T₀) (𝓝 0) := by
  refine tendsto_bare hl hi ht₀ ?_
  have h : 6912 * (2 * T₀ + 1) ^ 2 * T₀ ^ 4 * (T₀ + 2) ^ 3 * (T₀ - 1) ^ 4 * (T₀ - 2) ^ 2 * (T₀ -
      4) ^ 5 * (T₀ - 6) ≠ 0 := by
    have hc : (6912 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hc (pow_ne_zero 2 (by positivity))) (pow_ne_zero 4 (by positivity)))
      (pow_ne_zero 3 (by positivity))) (pow_ne_zero 4 (fun h => h0 (by linarith)))) (pow_ne_zero 2
      (fun h => h1 (by linarith)))) (pow_ne_zero 5 (fun h => h2 (by linarith)))) (fun h => h3 (by
      linarith))
  rw [q_lead]
  exact_mod_cast h

end QED.FourLoop.SetThree.Num.CutH1
