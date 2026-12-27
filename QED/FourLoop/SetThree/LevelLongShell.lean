/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.LevelLongLimit
public import QED.FourLoop.SetThree.LevelShell
public import QED.FourLoop.SetThree.ShareHalves
public import QED.FourLoop.SetThree.CounterJoinShare

/-!
# The self-energy of order `e⁴` with a longitudinal photon at the mass shell

`long_shell`: the first-order change of the 5 self-energy graphs of order `e⁴` by the longitudinal
part of the photon and of the level-`1` share has the value and the slope of `LongHalf X D`.

On the rotated contour the sum of the graphs with the longitudinal photon is `selfGraphs`,
integrated with `longFun`, and the raised counterterms give `longShare X` times the one-loop
self-energy without its counterterm (`self_change`). With the one-loop counterterm added and
subtracted, the first part has a double zero at the mass shell (`long_self_one_small`,
`plain_zero`). There remains `-longShare X` times the counterterm of level `0`, whose coefficients
are the on-shell constants `onShellδ₂` and `onShellδm`.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology
open QED.WickModel QED.OrderNine QED.Dirac
open QED.ChainPilot
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.TwoLoop.PauliZero (restMomentum)
open QED.GradedProof.X1D (pairY)
open QED.FourLoop.Rows QED.FourLoop.Link
open QED.FourLoop.Rows.Step (out back outCt backCt line)
open QED.FourLoop.Shares (withLineShares)

namespace QED.FourLoop.SetThree.Ward

variable {X : Params} {D U : Ct} {β : ℝ}

/-- The two graphs with two photons. -/
def pairStep : Fin 2 → Fin 4 → Rows.Step 2 :=
  ![![out 0, out 1, back 0, back 1], ![out 0, out 1, back 1, back 0]]

theorem matInt_smul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (c : ℂ) (F : Ω → Mat) :
    matInt μ (fun x => c • F x) = c • matInt μ F :=
  Matrix.ext fun i j => integral_const_mul c fun x => F x i j

theorem MatIntegrable.const_smul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (c : ℂ)
    {F : Ω → Mat} (h : MatIntegrable μ F) : MatIntegrable μ fun x => c • F x :=
  fun i j => (h i j).const_mul c

private theorem regroup (M a a' b b' e e' : Mat) (c : ℂ) :
    M + c • (a + a') + c • (b + b') + c • (e + e') =
      M + c • (a + b + e) + c • (a' + b' + e') := by
  simp only [smul_add]
  abel

/-- **The sum of the changes of the 5 self-energy graphs** on the contour. -/
theorem self_change (h : Physical X) (hs : Small X β) (hE : ct₁ X D 0 = ct₂ X D 0) {ζ : ℂ}
    (hU : ct₁ X U 1 = ζ ∧ ct₂ X U 1 = ζ ∧ ctₘ X U 1 = ζ) (p : Fin 4 → ℝ)
    (h1 : ∀ y, denC X.m 0 (cv p + turn (-(X.m * β)) y) ≠ 0)
    (h2 : ∀ y z, denC X.m 0 (cv p + turn (-(X.m * β)) y + turn (-(X.m * β)) z) ≠ 0)
    (hA : ∀ i, (∀ k, MatIntegrable volume (onContour X β (graphSelf i) D
        ((graphSelf i).mark X (Part.long.line X D) k) p p 0)) ∧
      ∀ j, MatIntegrable volume
        (onContour X β ((graphSelf i).raise j) U (fun _ => lightLine X) p p 0)) :
    let Y := plainLoop h hs D
    ∑ i, changeInt X D β D U (graphSelf i) p p 0 =
      pairUnit X • matInt volume (fun z => longFun X D (-(X.m * β)) z •
        Y.selfGraphs (turn (-(X.m * β)) z) (cv p)) +
      ζ • (Y.selfOne (cv p) - stepValue Y.m Y.d₁ Y.dm (cv p)) := by
  intro Y
  have hY : Plain Y X D := plain_loop h hs hE
  set d := -(X.m * β) with hd
  have gl (z : Pt) : I * gaugeFun X D 0 (dotC (turn d z) (turn d z)) = longFun X D d z :=
    gauge_long X D d z
  -- the graphs with two photons
  let F (a : Fin 2 × Fin 2) (ℓ : Fin 2 → Pt) : Mat := (1 / I * I ^ 2 : ℂ) •
    onContour X β ⟨3, 2, pairStep a.1⟩ D
      ((⟨3, 2, pairStep a.1⟩ : LineGraph).mark X (Part.long.line X D) a.2) p p 0 ℓ
  have hF (a) : MatIntegrable volume (F a) := by
    refine MatIntegrable.const_smul _ ?_
    obtain ⟨s, k⟩ := a
    fin_cases s
    · exact (hA 0).1 k
    · exact (hA 1).1 k
  obtain ⟨-, f2, f3⟩ := matInt_pairs (fun a : Fin 2 × Fin 2 => a.2) hF
  let W (z y : Pt) : Mat := ∑ i, (Y.D y * Y.c i) • pairSum (Y.legL (turn d z) (cv p) ::
    (word Y.m (turn d z) (selfWord (cv p) (Y.l y) (Y.A i) (Y.B i)) ++ [Y.legR (turn d z) (cv p)]))
  have fe (z y : Pt) : ∑ a, F a (at2 a.2 z y) = (pairUnit X * longFun X D d z) • W z y := by
    have key := self_two (g := gaugeFun X D) hY p 0 (turn d z) y (h1 y) (h2 y z)
    rw [gl] at key
    refine Eq.trans ?_ key
    have ht (k : Fin 2) : (fun i => turn d (at2 k z y i)) = at2 k (turn d z) (Y.l y) := by
      funext i
      simp only [at2]
      split <;> rfl
    simp only [F, onContour, ← hd, ht, ← Finset.smul_sum, Fintype.sum_prod_type,
      Fin.sum_univ_two, ← add_assoc]
    rfl
  -- the graphs with one photon and a counterterm
  obtain ⟨a3, b3⟩ := hA 2
  obtain ⟨a4, b4⟩ := hA 3
  obtain ⟨a5, b5⟩ := hA 4
  have g3 := matInt_one (a3 (0 : Fin 1))
  have g4 := matInt_one (a4 (0 : Fin 1))
  have g5 := matInt_one (a5 (0 : Fin 1))
  have r3 := matInt_one (b3 (1 : Fin 3))
  have r4 := matInt_one (b4 (0 : Fin 2))
  have r5 := matInt_one (b5 (1 : Fin 2))
  let S (z : Pt) : Mat := pairSum (Y.legL (turn d z) (cv p) ::
    (word Y.m (turn d z) [.step Y.d₁ Y.dm (cv p)] ++ [Y.legR (turn d z) (cv p)]))
  have se (z : Pt) := self_one (g := gaugeFun X D) hY p 0 (turn d z)
  have re (y : Pt) := self_raised (U := U) hY hU p 0 y (h1 y)
  simp only [gl] at se
  have sm := (MatIntegrable.const_smul (1 / I * I ^ 1 : ℂ) ((g3.1.add g4.1).add g5.1))
  have sI : (1 / I * I ^ 1 : ℂ) • (matInt volume _ + matInt volume _ + matInt volume _) = _ :=
    (congrArg ((1 / I * I ^ 1 : ℂ) • ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) g3.2 g4.2) g5.2)).trans
      ((congrArg ((1 / I * I ^ 1 : ℂ) • ·) (((matInt_add (g3.1.add g4.1) g5.1).trans
        (congrArg (· + _) (matInt_add g3.1 g4.1))).symm)).trans (matInt_smul _ _ _).symm)
  have rI : (1 / I * I ^ 1 : ℂ) • (matInt volume _ + matInt volume _ + matInt volume _) = _ :=
    (congrArg ((1 / I * I ^ 1 : ℂ) • ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) r3.2 r4.2) r5.2)).trans
      ((congrArg ((1 / I * I ^ 1 : ℂ) • ·) (((matInt_add (r3.1.add r4.1) r5.1).trans
        (congrArg (· + _) (matInt_add r3.1 r4.1))).symm)).trans (matInt_smul _ _ _).symm)
  have sF := funext se
  have rF := funext re
  replace sm : MatIntegrable volume fun z => (pairUnit X * longFun X D d z) • S z := by
    rw [← sF]; exact sm
  replace sI := sI.trans (congrArg (matInt volume) sF)
  replace rI := rI.trans (congrArg (matInt volume) rF)
  -- the sum over the graphs
  have c3 : changeInt X D β D U (graphSelf 2) p p 0 = _ :=
    changeInt_one ![out 0, line 0, back 0] ![out 0, line 1, back 0] 1 D D U (by decide +kernel)
      (by simp only [LineGraph.raise]; congr 1; decide +kernel) p p 0
  have c4 : changeInt X D β D U (graphSelf 3) p p 0 = _ :=
    changeInt_one ![outCt 0 0, back 0] ![outCt 1 0, back 0] 0 D D U (by decide +kernel)
      (by simp only [LineGraph.raise]; congr 1; decide +kernel) p p 0
  have c5 : changeInt X D β D U (graphSelf 4) p p 0 = _ :=
    changeInt_one ![out 0, backCt 0 0] ![out 0, backCt 1 0] 1 D D U (by decide +kernel)
      (by simp only [LineGraph.raise]; congr 1; decide +kernel) p p 0
  have c1 : changeInt X D β D U (graphSelf 0) p p 0 + changeInt X D β D U (graphSelf 1) p p 0 =
      ∑ a, matInt volume (F a) := by
    rw [show changeInt X D β D U (graphSelf 0) p p 0 = _ from
      changeInt_two ![out 0, out 1, back 0, back 1] D D U (by decide +kernel) p p 0,
      show changeInt X D β D U (graphSelf 1) p p 0 = _ from
      changeInt_two ![out 0, out 1, back 1, back 0] D D U (by decide +kernel) p p 0]
    simp only [F, matInt_smul, ← Finset.smul_sum, Fintype.sum_prod_type, ← smul_add]
    rw [Fin.sum_univ_two (f := fun a : Fin 2 => ∑ b, _)]
    rfl
  rw [Fin.sum_univ_five, c1, c3, c4, c5, f3]
  refine (regroup _ _ _ _ _ _ _ _).trans ?_
  refine (congrArg₂ (· + ·) (congrArg (matInt volume (fun z => matInt volume fun y =>
    ∑ a, F a (at2 a.2 z y)) + ·) sI) rI).trans ?_
  have fz : (fun z => matInt volume fun y => ∑ a, F a (at2 a.2 z y)) = fun z =>
      (pairUnit X * longFun X D d z) • matInt volume (W z) := by
    funext z
    rw [← matInt_smul]
    exact congrArg (matInt volume) (funext (fe z))
  rw [fz] at f2 ⊢
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← matInt_add f2 sm, ← matInt_smul]
    refine congrArg (matInt volume) (funext fun z => ?_)
    rw [← smul_add, mul_smul]
    rfl
  · rw [matInt_smul, Loop₁.selfOne, add_sub_cancel_right]
    rfl

/-! ### The reading at the shell -/

theorem gamma_zero_sq : gamma 0 * gamma 0 = (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma, Matrix.mul_apply, Fin.sum_univ_four]

theorem cv_rest (E : ℝ) : cv (restMomentum E) = rest₀ E := by
  funext μ
  fin_cases μ <;> simp [cv, rest₀, turn, restMomentum] <;> rfl

/-- The part at the shell in terms of the projection `1 + γ⁰` on both sides. -/
theorem shellPart_proj (T : (Fin 4 → ℝ) → Mat) (z : ℝ) : shellPart T z =
    ((1 + gamma 0) * T (restMomentum (-z)) * (1 + gamma 0)).trace / 8 := by
  have e : (1 : Mat) - slash (restMomentum 1) = 1 + gamma 0 := by
    have h : slash (restMomentum 1) = -gamma 0 := by
      rw [← slashC_cv, cv_rest]
      simp [slashC, rest₀, turn, Fin.sum_univ_succ, Minkowski.metric]
    rw [h, sub_neg_eq_add]
  have e2 : ((1 : Mat) + gamma 0) * (1 + gamma 0) = (2 : ℂ) • (1 + gamma 0) := by
    rw [add_mul, mul_add, mul_add, gamma_zero_sq]
    simp only [one_mul, mul_one]
    module
  rw [shellPart, e, Matrix.trace_mul_comm _ ((1 : Mat) + gamma 0), ← Matrix.mul_assoc, e2,
    smul_mul_assoc, trace_smul, smul_eq_mul]
  ring

/-- **The longitudinal half of the level-two share: the self-energy at the mass shell.** -/
theorem long_shell (h : Physical X) (hd : lower X D) :
    ShellReading X.m (fun ε => selfChange { X with ε := ε } D (longLevel X D)
      (longPhoton { X with ε := ε } D))
      (X.m * (longShare X * ((onShellδm X : ℂ) - onShellδ₂ X))) (longShare X * onShellδ₂ X) := by
  obtain ⟨β, hs⟩ := exists_small h
  have hm := h.hm
  obtain ⟨l1, l2, l3⟩ := level_zero_electron h hd
  have k1 : ct₁ X D 0 = onShellδ₂ X := congrArg _ l1
  have k2 : ct₂ X D 0 = onShellδ₂ X := congrArg _ l2
  have k3 : ctₘ X D 0 = onShellδm X := congrArg _ l3
  have hE : ct₁ X D 0 = ct₂ X D 0 := k1.trans k2.symm
  have he : X.e ^ 4 ≠ 0 := pow_ne_zero 4 h.he
  have hU : ct₁ X (longLevel X D) 1 = longShare X ∧ ct₂ X (longLevel X D) 1 = longShare X ∧
      ctₘ X (longLevel X D) 1 = longShare X := by
    have hq : X.e ^ 4 * (longShare X / X.e ^ 4) = longShare X :=
      mul_div_cancel₀ _ he
    exact ⟨congrArg ofReal hq, congrArg ofReal hq, congrArg ofReal hq⟩
  set d := -(X.m * β) with hdd
  let Y := plainLoop h hs D
  have hY : Plain Y X D := plain_loop h hs hE
  have ht : 0 < X.m * β := mul_pos hm hs.pos
  have h4 : X.m * β ≤ X.m / 4 := by nlinarith [hs.quarter]
  have hb : Y.b₀ = X.m - X.m * β / 2 := by
    change X.m * (1 - β / 2) = _
    ring
  have L : Longitudinal (longFun X D d) d := longFun_longitudinal h D (hs.offset h)
  let H := ∫ z, longFun X D d z
  have hH : pairUnit X * H = -(longShare X : ℂ) := by
    rw [← longFun_total h hd (hs.offset h)]
    simp only [pairUnit, Mixed.norm, H]
    push_cast
    ring
  -- the part with a double zero
  let R (p : Fin 4 → ℝ) : Mat :=
    matInt volume (fun z => longFun X D d z • Y.selfGraphs (turn d z) (cv p)) -
      H • Y.selfOne (cv p)
  let P : Mat := 1 + gamma 0
  have hP1 : gamma 0 * P = P := by rw [mul_add, gamma_zero_sq, mul_one, add_comm]
  have hP2 : P * gamma 0 = P := by rw [add_mul, gamma_zero_sq, one_mul, add_comm]
  obtain ⟨S, hS⟩ := plain_zero h hd hY hs.pos hs.photon (by linarith [hs.quarter]) rfl
  obtain ⟨K, hK⟩ := long_self_one_small (X := Y) (w := P) (u := P) L
    (by rw [hb]; change |X.m + d| < _; rw [abs_lt]; constructor <;> linarith)
    (by rw [hb]; change |X.m + d| < _; rw [abs_lt]; constructor <;> linarith)
    (by rw [hb]; change |X.m + d + d| < _; rw [abs_lt]; constructor <;> linarith) hP1 hP2 hS
  have hR : ShellReading X.m (fun _ p => pairUnit X • R p) 0 0 := by
    have hn : Tendsto (fun z : ℝ => -z) (𝓝 (-X.m)) (𝓝 X.m) := by
      simpa using (continuous_neg.tendsto (-X.m) : Tendsto (fun z : ℝ => -z) _ _)
    have hz : ∀ᶠ z in 𝓝 (-X.m), ‖shellPart (fun p => pairUnit X • R p) z‖ ≤
        (‖pairUnit X‖ * K) * |z - -X.m| ^ 2 := by
      filter_upwards [hn.eventually hK] with z hz
      have e : |-z - X.m| = |z - -X.m| := by
        rw [← abs_neg]; congr 1; ring
      have hz' (i j : Fin 4) : ‖(P * R (restMomentum (-z)) * P) i j‖ ≤ K * |z - -X.m| ^ 2 := by
        have := hz i j
        rw [← cv_rest] at this
        exact this.trans (le_of_eq (congrArg (fun t => K * t ^ 2) e))
      have hq : 0 ≤ K * |z - -X.m| ^ 2 := (norm_nonneg _).trans (hz' 0 0)
      rw [shellPart_proj, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul, norm_div,
        norm_mul]
      have ht : ‖(P * R (restMomentum (-z)) * P).trace‖ ≤ 4 * (K * |z - -X.m| ^ 2) := by
        rw [trace]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hz' i i).trans ?_)
        simp
      have h8 : ‖(8 : ℂ)‖ = 8 := by simp
      rw [h8, div_le_iff₀ (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left ht (norm_nonneg (pairUnit X)),
        mul_nonneg (norm_nonneg (pairUnit X)) hq]
    obtain ⟨z0, z1⟩ := double_zero hz
    exact ⟨_, .of_forall fun z => tendsto_const_nhds, z0, z1⟩
  have hT := hR.add (ShellReading.tree X.m (-(longShare X * onShellδ₂ X : ℂ))
    (-(longShare X * onShellδm X : ℂ)))
  -- the limit near rest
  have lim : ∀ᶠ E in 𝓝 X.m, ∀ s t, Tendsto (fun ε =>
      selfChange { X with ε := ε } D (longLevel X D) (longPhoton { X with ε := ε } D)
        (restMomentum E) s t) (𝓝[>] 0)
      (𝓝 ((pairUnit X • R (restMomentum E) + -(-(longShare X * onShellδ₂ X : ℂ) •
        slash (restMomentum E) + (-(longShare X * onShellδm X : ℂ) * X.m) • (1 : Mat))) s t)) := by
    have hc : Continuous fun E : ℝ => (pairY (restMomentum E) (restMomentum E) : Ext) := by
      have : Continuous fun E : ℝ => (restMomentum E : Fin 4 → ℝ) := by
        refine continuous_pi fun μ => ?_
        fin_cases μ <;> simp [restMomentum] <;> fun_prop
      refine continuous_pi fun s => ?_
      fin_cases s <;> exact this
    have hx := (show Tendsto _ _ (𝓝 (rest X.m)) from hc.tendsto X.m).eventually
      (eventually_all.2 fun i => change_limit h D hs (fit_self i) D (longLevel X D))
    filter_upwards [hx, Metric.closedBall_mem_nhds X.m (div_pos ht four_pos)] with E a b s t
    have b' : |E - X.m| ≤ X.m * β / 4 := b
    obtain ⟨b1, b2⟩ := abs_le.mp b'
    have key := self_change h hs hE hU (restMomentum E)
      (fun y => by
        rw [cv_rest, rest₀, turn_add]
        refine den_turn_ne Y.nonneg Y.lt ?_ _
        rw [hb, abs_le]; constructor <;> linarith)
      (fun y z => by
        rw [cv_rest, rest₀, turn_add, turn_add]
        refine den_turn_ne Y.nonneg Y.lt ?_ _
        rw [hb, abs_le]; constructor <;> linarith)
      fun i => ⟨(a i 0).1, (a i 0).2.1⟩
    have hv : ∑ i, changeInt X D β D (longLevel X D) (graphSelf i) (restMomentum E)
        (restMomentum E) 0 = pairUnit X • R (restMomentum E) + -(-(longShare X * onShellδ₂ X : ℂ) •
        slash (restMomentum E) + (-(longShare X * onShellδm X : ℂ) * X.m) • (1 : Mat)) := by
      refine key.trans ?_
      have hst : stepValue Y.m Y.d₁ Y.dm (cv (restMomentum E)) =
          -((onShellδ₂ X : ℂ) • slash (restMomentum E) +
            ((onShellδm X : ℂ) * X.m) • (1 : Mat)) := by
        rw [← slashC_cv, ← k1, ← k3]
        rfl
      change pairUnit X • matInt volume (fun z => longFun X D d z • Y.selfGraphs (turn d z)
        (cv (restMomentum E))) + (longShare X : ℂ) • (Y.selfOne (cv (restMomentum E)) -
          stepValue Y.m Y.d₁ Y.dm (cv (restMomentum E))) = _
      rw [hst]
      simp only [R, smul_sub, smul_smul, hH]
      module
    rw [← hv, Matrix.sum_apply]
    refine (tendsto_finsetSum Finset.univ fun i _ => (a i 0).2.2 s t).congr fun ε => ?_
    rw [selfChange, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    rfl
  obtain ⟨f, f1, f2, f3⟩ := hT
  refine ⟨f, ?_, f2.trans (by ring), f3.congr_deriv (by ring)⟩
  have hn : Tendsto (fun z : ℝ => -z) (𝓝 (-X.m)) (𝓝 X.m) := by
    simpa using (continuous_neg.tendsto (-X.m) : Tendsto (fun z : ℝ => -z) _ _)
  filter_upwards [f1, hn.eventually lim] with z hz hl
  have hf := tendsto_nhds_unique hz tendsto_const_nhds
  rw [hf]
  simp only [shellPart_sum]
  exact tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun t _ => (hl t s).const_mul _

end QED.FourLoop.SetThree.Ward

end
