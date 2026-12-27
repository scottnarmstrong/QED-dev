/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutC0.Value
public import QED.FourLoop.SetThree.Num.PoleAll.Sector6
public import QED.FourLoop.SetThree.Num.Bare
public import QED.DimReg.GaussCert.CutPoleMask

/-!
# The bare density of `f3c` with the massive photon 0 in master integrals, for `d → 4`

All values in the remainder of the certificate have poles of order at most 3 at `d = 4`
(`pole_sound`, `cols_pole`, `target_pole`). The remainder has the factor `(d - 4) ^ 9`, and `q` has
a zero of order 5. So the value of the bare density is the combination of the masters up to a term
which tends to zero, for `d → 4` and `T → T₀`, if the coefficient of `(d - 4) ^ 5` in `q` does not
vanish at `T₀` (`tendsto_bare`).
-/

@[expose] public section

open Filter Topology Asymptotics
open QED.Algebra.CompactCert QED.DimReg.GaussCert QED.FourLoop.SetThree.Num.PoleAll
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.CutC0

/-- The check that a label is in one of the tables of poles, with an order at most 3. -/
noncomputable def pole (κ : ℕ) : Bool :=
  faces6.bound 6 κ 3

variable {l : Filter ℝ} {T₀ : ℝ}

/-- Labels which pass the check have a pole of order at most 3. -/
theorem pole_sound (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < T₀) (κ : ℕ)
    (h : pole κ = true) : prob.PoleAt (l ×ˢ 𝓝 T₀) 3 κ :=
  isBigO6 h hl hi ht₀

/-- The numbers of the affine forms with `d - 4`, as the bits of one number. -/
def formBits : ℕ :=
  0x4ca0968e00

theorem formBits_ok : maskOk codes formBits = true := by
  decide +kernel

theorem cols_pole : poleCols codes pole 6 (colsOf layers rest) = true :=
  poleCols_of_mask formBits_ok (by decide +kernel)

theorem target_pole : poleTgt pole 6 target (target.map fun u => packLab 6 u.1) = true := by
  decide +kernel

theorem q_low : q.low 5 = [] := by
  decide +kernel

/-- **The identity with the remainder**, for the value of the bare density. -/
theorem bare_eq : ∃ v : ℕ → ℕ, ∀ d T : ℝ, 0 < d → Irr d → 0 < T →
    q.eval (T : ℂ) (d - 4) 1 * bareVal d T 2 0 -
      (masters.map fun u => box.val u.2 (T : ℂ) (d - 4) 1 * secVal prob d T 6 (vec 9 u.1)).sum =
      ((d : ℂ) - 4) ^ 9 * cutRem box 9 codes (colsOf layers rest).toList q target v
        (secVal prob d T 6) (T : ℂ) (d - 4) 1 := by
  obtain ⟨v, hv⟩ := reduction
  refine ⟨v, fun d T hd hd' hT => ?_⟩
  have h := checkT_sound (good hd hd' hT) density_ok
  rw [evL_cons, evL_nil, tgLabels_cut rfl target_ok 1] at h
  rw [← hv d T hd hd' hT, ← h, show bareVal d T 2 0 = ((tgtC 0).map fun u =>
    evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (topC 0)).sum from rfl]
  simp

/-- **The bare density in master integrals for `d → 4`.** The remainder tends to zero, for
irrational `d → 4` and `T → T₀`, for every `T₀ > 0` at which the lowest
coefficient of `q` does not vanish. -/
theorem tendsto_bare (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < T₀)
    (h0 : (q.high 5).eval (T₀ : ℂ) 0 1 ≠ 0) :
    Tendsto (fun x : ℝ × ℝ => bareVal x.1 x.2 2 0 -
      (masters.map fun u => box.val u.2 (x.2 : ℂ) (x.1 - 4) 1 *
        secVal prob x.1 x.2 6 (vec 9 u.1)).sum / q.eval (x.2 : ℂ) (x.1 - 4) 1)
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
  refine tendsto_sub_div (p := 3) (E := 9) q_low h0 (by norm_num) hl
    (hi.mono fun d hd h => hd 4 (by rw [h]; norm_num))
    (cutRem_isBigO_sector (Bx := box) (q := q) rfl (pole_sound hl hi ht₀) cols_pole target_pole
      (h1.isBigO_one ℂ) (h2.isBigO_one ℂ) v) ?_
  filter_upwards [h3, h4, tendsto_fst.eventually hi] with x h5 h6 h7
  exact hv x.1 x.2 h5 h7 h6

/-- The terms of `q` of lowest order in `d - 4`. -/
theorem q_lead (T : ℂ) : (q.high 5).eval T 0 1 =
    (-4076863488) * (3 * T - 10) ^ 2 * T ^ 6 * (T + 2) ^ 2 * (T - 1) ^ 2 * (T - 2) ^ 5 * (T - 4) ^
      4 * (T - 6) ^ 2 * (T ^ 2 - 3 * T + 4) * (T ^ 2 - T + 6) := by
  have h : ((q.high 5).filter fun u => u.2.1 = 0) =
      [(6, 0, 0, 11542233263741337600), (7, 0, 0, -73293181224757493760), (8, 0, 0,
        209664667235861397504), (9, 0, 0, -355026804851708264448), (10, 0, 0,
        389247322232765546496), (11, 0, 0, -276294028923588575232), (12, 0, 0,
        106171513216916520960), (13, 0, 0, 12227127543538384896), (14, 0, 0,
        -47702140567506911232), (15, 0, 0, 34770544581043814400), (16, 0, 0,
        -14031110805399797760), (17, 0, 0, 2390470276014931968), (18, 0, 0, 965404665908822016),
        (19, 0, 0, -949523488803127296), (20, 0, 0, 419027726414905344), (21, 0, 0,
        -124579913863790592), (22, 0, 0, 26850304469237760), (23, 0, 0, -4234495414763520), (24,
        0, 0, 478232394596352), (25, 0, 0, -36683617665024), (26, 0, 0, 1712282664960), (27, 0, 0,
        -36691771392)] := by
    decide +kernel
  rw [eval_zero, h]
  simp only [Poly3.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

/-- **The bare density in master integrals for `d → 4`**, with the excluded points of `T₀`. -/
theorem tendsto_bare_of_ne (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < T₀)
    (h0 : T₀ ≠ 10 / 3) (h1 : T₀ ≠ 1) (h2 : T₀ ≠ 2) (h3 : T₀ ≠ 4) (h4 : T₀ ≠ 6) :
    Tendsto (fun x : ℝ × ℝ => bareVal x.1 x.2 2 0 -
      (masters.map fun u => box.val u.2 (x.2 : ℂ) (x.1 - 4) 1 *
        secVal prob x.1 x.2 6 (vec 9 u.1)).sum / q.eval (x.2 : ℂ) (x.1 - 4) 1)
      (l ×ˢ 𝓝 T₀) (𝓝 0) := by
  refine tendsto_bare hl hi ht₀ ?_
  have h : (-4076863488) * (3 * T₀ - 10) ^ 2 * T₀ ^ 6 * (T₀ + 2) ^ 2 * (T₀ - 1) ^ 2 * (T₀ - 2) ^ 5
      * (T₀ - 4) ^ 4 * (T₀ - 6) ^ 2 * (T₀ ^ 2 - 3 * T₀ + 4) * (T₀ ^ 2 - T₀ + 6) ≠ 0 := by
    have hc : (-4076863488 : ℝ) ≠ 0 := by norm_num
    have p0 : 0 < T₀ ^ 2 - 3 * T₀ + 4 := by
      nlinarith [sq_nonneg (T₀ - 1), sq_nonneg (T₀ - 2)]
    have p1 : 0 < T₀ ^ 2 - T₀ + 6 := by
      nlinarith [sq_nonneg (T₀ - 1), sq_nonneg (T₀ - 2)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hc (pow_ne_zero 2 (fun h => h0 (by linarith))))
      (pow_ne_zero 6 (by positivity))) (pow_ne_zero 2 (by positivity))) (pow_ne_zero 2 (fun h =>
      h1 (by linarith)))) (pow_ne_zero 5 (fun h => h2 (by linarith)))) (pow_ne_zero 4 (fun h => h3
      (by linarith)))) (pow_ne_zero 2 (fun h => h4 (by linarith)))) p0.ne') p1.ne'
  rw [q_lead]
  exact_mod_cast h

end QED.FourLoop.SetThree.Num.CutC0
