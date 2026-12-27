/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.LevelLongShell

/-!
# The charge of the longitudinal part of the level-two share

The first-order change of the 11 vertex graphs of order `e⁵` with the longitudinal photon, at rest
and at zero momentum transfer.

* `vertexGraphs_int`: `Loop₁.vertexGraphs` as one integral over the momentum of the other photon.
* `vertex_total`: the sum of the rotated integrals is `e² / (2 π)⁴` times the integral of
  `Loop₁.vertexGraphs` against the longitudinal photon, plus `ζ` times the one-loop vertex without
  its counterterm.
* `long_rest`: the charge is `-e ζ onShellδ₂`, with `ζ = longShare X`. This is the second part of
  `LongHalf`.
* `longHalf`: `LongHalf X D` for physical parameters and the counterterms `D` of the lower orders.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology
open QED.WickModel QED.OrderNine QED.Dirac
open QED.ChainPilot
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.TwoLoop.PauliZero (restMomentum)
open QED.FourLoop.Rows QED.FourLoop.Link
open QED.FourLoop.Rows.Step (out back outCt backCt extCt line)

namespace QED.FourLoop.SetThree
namespace Ward

section Loop
variable {ι : Type*} [Fintype ι] {Y : Loop₁ ι} {b b' e : ℝ}

/-- **The vertex graphs as one integral** over the momentum of the other photon, and the terms with
its counterterms. -/
theorem vertexGraphs_int (h' : Y.Offsets b' e) (h : Y.Offsets b e) (x' x z : Pt) (V : Mat)
    (hi : MatIntegrable volume fun y => ∑ i, (Y.D y * Y.c i) •
      (pairSum (Y.legL (turn e z) (turn b' x') :: (word Y.m (turn e z) (vertexWord (turn b' x')
          (turn b x) (Y.l y) V (Y.A i) (Y.B i)) ++ [Y.legR (turn e z) (turn b x)])) +
        leaveSum [Y.legL (turn e z) (turn b' x'), .vertex V] * epC Y.m 0 (turn b x + turn e z) *
          enterSum (word Y.m (turn e z) (selfWord (turn b x) (Y.l y) (Y.A i) (Y.B i)) ++
            [Y.legR (turn e z) (turn b x)]) +
        leaveSum (Y.legL (turn e z) (turn b' x') :: word Y.m (turn e z) (selfWord (turn b' x')
            (Y.l y) (Y.A i) (Y.B i))) *
          epC Y.m 0 (turn b' x' + turn e z) * enterSum [.vertex V, Y.legR (turn e z) (turn b x)])) :
    matInt volume (fun y => ∑ i, (Y.D y * Y.c i) •
      (pairSum (Y.legL (turn e z) (turn b' x') :: (word Y.m (turn e z) (vertexWord (turn b' x')
          (turn b x) (Y.l y) V (Y.A i) (Y.B i)) ++ [Y.legR (turn e z) (turn b x)])) +
        leaveSum [Y.legL (turn e z) (turn b' x'), .vertex V] * epC Y.m 0 (turn b x + turn e z) *
          enterSum (word Y.m (turn e z) (selfWord (turn b x) (Y.l y) (Y.A i) (Y.B i)) ++
            [Y.legR (turn e z) (turn b x)]) +
        leaveSum (Y.legL (turn e z) (turn b' x') :: word Y.m (turn e z) (selfWord (turn b' x')
            (Y.l y) (Y.A i) (Y.B i))) *
          epC Y.m 0 (turn b' x' + turn e z) * enterSum [.vertex V, Y.legR (turn e z) (turn b x)])) +
      (Y.d₁ • pairSum (Y.legL (turn e z) (turn b' x') :: (word Y.m (turn e z) [.vertex V] ++
          [Y.legR (turn e z) (turn b x)])) +
        leaveSum [Y.legL (turn e z) (turn b' x'), .vertex V] * epC Y.m 0 (turn b x + turn e z) *
          enterSum (word Y.m (turn e z) [.step Y.d₁ Y.dm (turn b x)] ++
            [Y.legR (turn e z) (turn b x)]) +
        leaveSum (Y.legL (turn e z) (turn b' x') :: word Y.m (turn e z)
            [.step Y.d₁ Y.dm (turn b' x')]) *
          epC Y.m 0 (turn b' x' + turn e z) * enterSum [.vertex V, Y.legR (turn e z) (turn b x)]) =
      Y.vertexGraphs (turn e z) V (turn b' x') (turn b x) := by
  set k := turn e z with hk
  set q := turn b x with hq
  set q' := turn b' x' with hq'
  let pa : ι → Pt → Mat := fun i y => pairSum (Y.legL k q' ::
    (word Y.m k (vertexWord q' q (Y.l y) V (Y.A i) (Y.B i)) ++ [Y.legR k q]))
  let en : ι → Pt → Mat := fun i y =>
    enterSum (word Y.m k (selfWord q (Y.l y) (Y.A i) (Y.B i)) ++ [Y.legR k q])
  let le : ι → Pt → Mat := fun i y =>
    leaveSum (Y.legL k q' :: word Y.m k (selfWord q' (Y.l y) (Y.A i) (Y.B i)))
  let P : Mat := leaveSum [Y.legL k q', .vertex V] * epC Y.m 0 (q + k)
  let Q : Mat := epC Y.m 0 (q' + k) * enterSum [.vertex V, Y.legR k q]
  have line' (y) : epC Y.m 0 (q' + Y.l y + k) = epC Y.m 0 (turn (b' + e) (x' + z) + Y.l y) := by
    rw [hq', hk, ← turn_add, add_right_comm]
  have line (y) : epC Y.m 0 (q + Y.l y + k) = epC Y.m 0 (turn (b + e) (x + z) + Y.l y) := by
    rw [hq, hk, ← turn_add, add_right_comm]
  have hen : MatIntegrable volume fun y => ∑ i, (Y.D y * Y.c i) • en i y := by
    have e1 : (fun y => ∑ i, (Y.D y * Y.c i) • en i y) = fun y =>
        ∑ i, (Y.D y * Y.c i) • (Y.A i * (epC Y.m 0 (q + Y.l y) * (slashC k *
          epC Y.m 0 (turn (b + e) (x + z) + Y.l y))) * Y.B i) +
        ∑ i, (Y.D y * Y.c i) • (Y.A i * epC Y.m 0 (turn (b + e) (x + z) + Y.l y) *
          (Y.B i * (epC Y.m 0 (q + k) * slashC k))) := by
      funext y
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_add]
      congr 1
      have hr := h.regular x z y
      have hc := Letter.line_comm (inverse_epC hr.1) (inverse_epC hr.2)
        (slashC_eq Y.m (turn b x + Y.l y) (turn e z))
      refine (enter_line (inv Y.m q) (epC Y.m 0 (q + k)) (slashC k) _ _ (Y.A i) (Y.B i) hc).trans ?_
      have hc' : epC Y.m 0 (q + Y.l y + k) * (slashC k * (epC Y.m 0 (q + Y.l y) * Y.B i)) =
          epC Y.m 0 (q + Y.l y) * (slashC k * (epC Y.m 0 (q + Y.l y + k) * Y.B i)) := by
        simpa only [mul_assoc] using congrArg (· * Y.B i) hc
      rw [hc', line]
      simp only [mul_assoc]
    rw [e1]
    exact (Y.avg_integrable fun i => (((Y.dec h.loop x).mul
      ((Y.dec h.both (x + z)).const_mul _)).const_mul _).mul_const _).add
      (Y.avg_integrable fun i => ((Y.dec h.both (x + z)).const_mul _).mul_const _)
  have hle : MatIntegrable volume fun y => ∑ i, (Y.D y * Y.c i) • le i y := by
    have e1 : (fun y => ∑ i, (Y.D y * Y.c i) • le i y) = fun y =>
        ∑ i, (Y.D y * Y.c i) • (slashC k * epC Y.m 0 (q' + k) * Y.A i *
          epC Y.m 0 (turn (b' + e) (x' + z) + Y.l y) * Y.B i) +
        ∑ i, (Y.D y * Y.c i) • (Y.A i * (epC Y.m 0 (q' + Y.l y) * (slashC k *
          epC Y.m 0 (turn (b' + e) (x' + z) + Y.l y))) * Y.B i) := by
      funext y
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_add]
      congr 1
      refine (leave_line (inv Y.m q') (epC Y.m 0 (q' + k)) (slashC k) _ _ (Y.A i) (Y.B i)).trans ?_
      rw [line']
      simp only [mul_assoc]
    rw [e1]
    exact (Y.avg_integrable fun i => ((Y.dec h'.both (x' + z)).const_mul _).mul_const _).add
      (Y.avg_integrable fun i => (((Y.dec h'.loop x').mul
        ((Y.dec h'.both (x' + z)).const_mul _)).const_mul _).mul_const _)
  have e2 : (fun y => ∑ i, (Y.D y * Y.c i) • pa i y) = fun y =>
      ∑ i, (Y.D y * Y.c i) • (pa i y + P * en i y + le i y * epC Y.m 0 (q' + k) *
        enterSum [.vertex V, Y.legR k q]) - P * ∑ i, (Y.D y * Y.c i) • en i y -
          (∑ i, (Y.D y * Y.c i) • le i y) * Q := by
    funext y
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Q, mul_smul_comm,
      smul_mul_assoc, ← smul_sub, mul_assoc]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    abel
  have key : Y.avg pa = matInt volume (fun y => ∑ i, (Y.D y * Y.c i) • (pa i y + P * en i y +
      le i y * epC Y.m 0 (q' + k) * enterSum [.vertex V, Y.legR k q])) - P * Y.avg en -
        Y.avg le * Q := by
    rw [Loop₁.avg, e2, matInt_sub (hi.sub (hen.mul_left P)) (hle.mul_right Q),
      matInt_sub hi (hen.mul_left P), matInt_mul_left hen, matInt_mul_right hle]
    rfl
  change matInt volume (fun y => ∑ i, (Y.D y * Y.c i) • (pa i y + P * en i y +
    le i y * epC Y.m 0 (q' + k) * enterSum [.vertex V, Y.legR k q])) + (Y.d₁ • _ + P * _ +
      _ * epC Y.m 0 (q' + k) * _) = Y.avg pa + Y.d₁ • _ + P * (Y.avg en + _) +
        (Y.avg le + _) * epC Y.m 0 (q' + k) * _
  rw [key]
  simp only [Q, mul_add, add_mul, mul_assoc]
  abel

end Loop

/-! ### The sum over the graphs -/

section Sum

variable {X : Params} {β : ℝ}

theorem offsets_rest (h : Physical X) (hs : Small X β) (E : Ct) {r : ℝ}
    (hr : |r - X.m| ≤ X.m * β / 4) : (plainLoop h hs E).Offsets r (-(X.m * β)) := by
  have ht : 0 < X.m * β := mul_pos h.hm hs.pos
  have h4 : X.m * β ≤ X.m / 4 := by nlinarith [h.hm, hs.quarter]
  have hb : X.m * (1 - β / 2) = X.m - X.m * β / 2 := by ring
  obtain ⟨a, b⟩ := abs_le.mp hr
  constructor <;> simp only [plainLoop, hb] <;> rw [abs_le] <;> constructor <;> linarith

/-- A graph with two photons at the momenta `z` of the marked photon and `y` of the other. -/
theorem onContour_two {m : ℕ} (s : Fin (m + 1) → Rows.Step 2) (D E : Ct) (k : Fin 2)
    (p' p : Fin 4 → ℝ) (μ : Id) (z y : Pt) :
    onContour X β ⟨m, 2, s⟩ E ((⟨m, 2, s⟩ : LineGraph).mark X (Part.long.line X D) k) p' p μ
        (at2 k z y) =
      longTwo X E (gaugeFun X D) p' p μ (turn (-(X.m * β)) z) (turn (-(X.m * β)) y) s k := by
  have e : (fun i => turn (-(X.m * β)) (at2 k z y i)) =
      at2 k (turn (-(X.m * β)) z) (turn (-(X.m * β)) y) := by
    funext i
    unfold at2
    split <;> rfl
  rw [onContour, longTwo, ← e]
  rfl

theorem matInt_congr_ae {S : Type*} [MeasurableSpace S] {ν : Measure S} {F G : S → Mat}
    (h : F =ᵐ[ν] G) : matInt ν F = matInt ν G :=
  Matrix.ext fun s t => integral_congr_ae (h.mono fun _ hx => congrFun (congrFun hx s) t)

/-- The integrals of five functions of one momentum. -/
theorem matInt_five {F₁ F₂ F₃ F₄ F₅ : (Fin 1 → Pt) → Mat} (h₁ : MatIntegrable volume F₁)
    (h₂ : MatIntegrable volume F₂) (h₃ : MatIntegrable volume F₃) (h₄ : MatIntegrable volume F₄)
    (h₅ : MatIntegrable volume F₅) :
    MatIntegrable volume (fun z => F₁ (fun _ => z) + F₂ (fun _ => z) + F₃ (fun _ => z) +
        F₄ (fun _ => z) + F₅ fun _ => z) ∧
      matInt volume F₁ + matInt volume F₂ + matInt volume F₃ + matInt volume F₄ +
          matInt volume F₅ = matInt volume fun z => F₁ (fun _ => z) + F₂ (fun _ => z) +
            F₃ (fun _ => z) + F₄ (fun _ => z) + F₅ fun _ => z := by
  obtain ⟨i₁, e₁⟩ := matInt_one h₁
  obtain ⟨i₂, e₂⟩ := matInt_one h₂
  obtain ⟨i₃, e₃⟩ := matInt_one h₃
  obtain ⟨i₄, e₄⟩ := matInt_one h₄
  obtain ⟨i₅, e₅⟩ := matInt_one h₅
  refine ⟨(((i₁.add i₂).add i₃).add i₄).add i₅, ?_⟩
  rw [e₁, e₂, e₃, e₄, e₅, matInt_add (((i₁.add i₂).add i₃).add i₄) i₅,
    matInt_add ((i₁.add i₂).add i₃) i₄, matInt_add (i₁.add i₂) i₃, matInt_add i₁ i₂]

/-- The integrals of the first-order change of `x` converge. -/
def Converges (X : Params) (D : Ct) (β : ℝ) (E U : Ct) (x : LineGraph) (p' p : Fin 4 → ℝ)
    (μ : Id) : Prop :=
  (∀ k, MatIntegrable volume (onContour X β x E (x.mark X (Part.long.line X D) k) p' p μ)) ∧
    ∀ j, MatIntegrable volume (onContour X β (x.raise j) U (fun _ => lightLine X) p' p μ)

variable {D E U : Ct}

/-- The pairs of a graph with two photons and one of them. -/
theorem vertex_pairs (h : Physical X) (hs : Small X β) (hE : ct₁ X E 0 = ct₂ X E 0) {r : ℝ}
    (hr : |r - X.m| ≤ X.m * β / 4) (μ : Id)
    (hi : ∀ i, Converges X D β E U ⟨4, 2, twoSteps i⟩ (restMomentum r) (restMomentum r) μ) :
    let Y := plainLoop h hs E
    let k := fun z => turn (-(X.m * β)) z
    let T := fun z y => ∑ i, (Y.D y * Y.c i) •
      (pairSum (Y.legL (k z) (rest₀ r) :: (word Y.m (k z) (vertexWord (rest₀ r) (rest₀ r) (Y.l y)
          (probeAt X μ) (Y.A i) (Y.B i)) ++ [Y.legR (k z) (rest₀ r)])) +
        leaveSum [Y.legL (k z) (rest₀ r), .vertex (probeAt X μ)] * epC Y.m 0 (rest₀ r + k z) *
          enterSum (word Y.m (k z) (selfWord (rest₀ r) (Y.l y) (Y.A i) (Y.B i)) ++
            [Y.legR (k z) (rest₀ r)]) +
        leaveSum (Y.legL (k z) (rest₀ r) :: word Y.m (k z) (selfWord (rest₀ r) (Y.l y) (Y.A i)
            (Y.B i))) * epC Y.m 0 (rest₀ r + k z) *
              enterSum [.vertex (probeAt X μ), Y.legR (k z) (rest₀ r)])
    (∀ᵐ z, MatIntegrable volume fun y => (pairUnit X * longFun X D (-(X.m * β)) z) • T z y) ∧
      MatIntegrable volume (fun z => (pairUnit X * longFun X D (-(X.m * β)) z) •
        matInt volume (T z)) ∧
      ∑ i, changeInt X D β E U ⟨4, 2, twoSteps i⟩ (restMomentum r) (restMomentum r) μ =
        matInt volume fun z => (pairUnit X * longFun X D (-(X.m * β)) z) •
          matInt volume (T z) := by
  intro Y k T
  have hY : Plain Y X E := plain_loop h hs hE
  have ho := offsets_rest h hs E hr
  obtain ⟨a1, a2, a3⟩ := matInt_pairs (J := Fin 6 × Fin 2) (fun a => a.2)
    (F := fun a => onContour X β ⟨4, 2, twoSteps a.1⟩ E
      ((⟨4, 2, twoSteps a.1⟩ : LineGraph).mark X (Part.long.line X D) a.2) (restMomentum r)
        (restMomentum r) μ) fun a => (hi a.1).1 a.2
  have key (z y : Pt) : (1 / I * I ^ 2 : ℂ) • ∑ a : Fin 6 × Fin 2,
      onContour X β ⟨4, 2, twoSteps a.1⟩ E
        ((⟨4, 2, twoSteps a.1⟩ : LineGraph).mark X (Part.long.line X D) a.2) (restMomentum r)
          (restMomentum r) μ (at2 a.2 z y) =
        (pairUnit X * longFun X D (-(X.m * β)) z) • T z y := by
    have hd := ho.regular 0 z y
    have hv := vertex_two (g := gaugeFun X D) hY (restMomentum r) (restMomentum r) μ (k z) y
      (by rw [cv_rest]; exact hd.1) (by rw [cv_rest]; exact hd.2) (by rw [cv_rest]; exact hd.1)
      (by rw [cv_rest]; exact hd.2)
    simp only [cv_rest] at hv
    rw [gauge_long X D (-(X.m * β)) z] at hv
    refine Eq.trans ?_ hv
    rw [Fintype.sum_prod_type]
    simp only [onContour_two]
    rfl
  have key2 (z : Pt) : (1 / I * I ^ 2 : ℂ) • matInt volume (fun y => ∑ a : Fin 6 × Fin 2,
      onContour X β ⟨4, 2, twoSteps a.1⟩ E
        ((⟨4, 2, twoSteps a.1⟩ : LineGraph).mark X (Part.long.line X D) a.2) (restMomentum r)
          (restMomentum r) μ (at2 a.2 z y)) =
        (pairUnit X * longFun X D (-(X.m * β)) z) • matInt volume (T z) := by
    rw [← matInt_smul, ← matInt_smul]
    simp only [key]
  refine ⟨a1.mono fun z hz => ?_, ?_, ?_⟩
  · exact (funext fun y => key z y) ▸ hz.const_smul (1 / I * I ^ 2)
  · exact (funext key2) ▸ a2.const_smul (1 / I * I ^ 2)
  · have hc (i : Fin 6) : (⟨4, 2, twoSteps i⟩ : LineGraph).ctSites = ∅ := by
      revert i
      decide +kernel
    simp only [changeInt_two _ D E U (hc _), ← Finset.smul_sum]
    rw [← Fintype.sum_prod_type', a3, ← matInt_smul]
    simp only [key2]

/-- The graphs with one photon and a counterterm. -/
theorem vertex_singles (h : Physical X) (hs : Small X β) (hE : ct₁ X E 0 = ct₂ X E 0) {ζ : ℂ}
    (hU : ct₁ X U 1 = ζ ∧ ct₂ X U 1 = ζ ∧ ctₘ X U 1 = ζ) {r : ℝ}
    (hr : |r - X.m| ≤ X.m * β / 4) (μ : Id)
    (hi : ∀ i : Fin 11, Converges X D β E U (graphTwo i) (restMomentum r) (restMomentum r) μ) :
    let Y := plainLoop h hs E
    let k := fun z => turn (-(X.m * β)) z
    let S := fun z => Y.d₁ • pairSum (Y.legL (k z) (rest₀ r) ::
          (word Y.m (k z) [.vertex (probeAt X μ)] ++ [Y.legR (k z) (rest₀ r)])) +
        leaveSum [Y.legL (k z) (rest₀ r), .vertex (probeAt X μ)] * epC Y.m 0 (rest₀ r + k z) *
          enterSum (word Y.m (k z) [.step Y.d₁ Y.dm (rest₀ r)] ++ [Y.legR (k z) (rest₀ r)]) +
        leaveSum (Y.legL (k z) (rest₀ r) :: word Y.m (k z) [.step Y.d₁ Y.dm (rest₀ r)]) *
          epC Y.m 0 (rest₀ r + k z) * enterSum [.vertex (probeAt X μ), Y.legR (k z) (rest₀ r)]
    MatIntegrable volume (fun z => (pairUnit X * longFun X D (-(X.m * β)) z) • S z) ∧
      changeInt X D β E U (graphTwo 6) (restMomentum r) (restMomentum r) μ +
        changeInt X D β E U (graphTwo 7) (restMomentum r) (restMomentum r) μ +
        changeInt X D β E U (graphTwo 8) (restMomentum r) (restMomentum r) μ +
        changeInt X D β E U (graphTwo 9) (restMomentum r) (restMomentum r) μ +
        changeInt X D β E U (graphTwo 10) (restMomentum r) (restMomentum r) μ =
      matInt volume (fun z => (pairUnit X * longFun X D (-(X.m * β)) z) • S z) +
        ζ • (Y.vertexOne (probeAt X μ) (rest₀ r) (rest₀ r) - Y.d₁ • probeAt X μ) := by
  intro Y k S
  have hY : Plain Y X E := plain_loop h hs hE
  have ho := offsets_rest h hs E hr
  have e6 : graphTwo 6 = ⟨3, 1, ![out 0, line 0, Step.ext, back 0]⟩ := by decide +kernel
  have e7 : graphTwo 7 = ⟨3, 1, ![out 0, Step.ext, line 0, back 0]⟩ := by decide +kernel
  have e8 : graphTwo 8 = ⟨2, 1, ![outCt 0 0, Step.ext, back 0]⟩ := by decide +kernel
  have e9 : graphTwo 9 = ⟨2, 1, ![out 0, extCt 0, back 0]⟩ := by decide +kernel
  have e10 : graphTwo 10 = ⟨2, 1, ![out 0, Step.ext, backCt 0 0]⟩ := by decide +kernel
  have r6 : (⟨3, 1, ![out 0, line 0, Step.ext, back 0]⟩ : LineGraph).raise 1 =
    ⟨3, 1, ![out 0, line 1, Step.ext, back 0]⟩ :=
    congrArg (LineGraph.mk 3 1) (funext fun i => by fin_cases i <;> rfl)
  have r7 : (⟨3, 1, ![out 0, Step.ext, line 0, back 0]⟩ : LineGraph).raise 2 =
    ⟨3, 1, ![out 0, Step.ext, line 1, back 0]⟩ :=
    congrArg (LineGraph.mk 3 1) (funext fun i => by fin_cases i <;> rfl)
  have r8 : (⟨2, 1, ![outCt 0 0, Step.ext, back 0]⟩ : LineGraph).raise 0 =
    ⟨2, 1, ![outCt 1 0, Step.ext, back 0]⟩ :=
    congrArg (LineGraph.mk 2 1) (funext fun i => by fin_cases i <;> rfl)
  have r9 : (⟨2, 1, ![out 0, extCt 0, back 0]⟩ : LineGraph).raise 1 =
    ⟨2, 1, ![out 0, extCt 1, back 0]⟩ :=
    congrArg (LineGraph.mk 2 1) (funext fun i => by fin_cases i <;> rfl)
  have r10 : (⟨2, 1, ![out 0, Step.ext, backCt 0 0]⟩ : LineGraph).raise 2 =
    ⟨2, 1, ![out 0, Step.ext, backCt 1 0]⟩ :=
    congrArg (LineGraph.mk 2 1) (funext fun i => by fin_cases i <;> rfl)
  have i6 := hi 6
  have i7 := hi 7
  have i8 := hi 8
  have i9 := hi 9
  have i10 := hi 10
  rw [e6] at i6 ⊢
  rw [e7] at i7 ⊢
  rw [e8] at i8 ⊢
  rw [e9] at i9 ⊢
  rw [e10] at i10 ⊢
  have j6 := r6 ▸ i6.2 1
  have j7 := r7 ▸ i7.2 2
  have j8 := r8 ▸ i8.2 0
  have j9 := r9 ▸ i9.2 1
  have j10 := r10 ▸ i10.2 2
  rw [changeInt_one _ _ 1 D E U (by decide +kernel) r6,
    changeInt_one _ _ 2 D E U (by decide +kernel) r7,
    changeInt_one _ _ 0 D E U (by decide +kernel) r8,
    changeInt_one _ _ 1 D E U (by decide +kernel) r9,
    changeInt_one _ _ 2 D E U (by decide +kernel) r10]
  obtain ⟨a1, a2⟩ := matInt_five (i6.1 (0 : Fin 1)) (i7.1 (0 : Fin 1)) (i8.1 (0 : Fin 1))
    (i9.1 (0 : Fin 1)) (i10.1 (0 : Fin 1))
  obtain ⟨-, b2⟩ := matInt_five j6 j7 j8 j9 j10
  have key (z : Pt) := vertex_one (g := gaugeFun X D) hY (restMomentum r) (restMomentum r) μ (k z)
  have key' (y : Pt) := vertex_raised hY hU (restMomentum r) (restMomentum r) μ y
    (by rw [cv_rest]; exact (ho.regular 0 0 y).1) (by rw [cv_rest]; exact (ho.regular 0 0 y).1)
  simp only [cv_rest] at key key'
  have hz (z : Pt) : I * gaugeFun X D 0 (dotC (k z) (k z)) = longFun X D (-(X.m * β)) z :=
    gauge_long X D (-(X.m * β)) z
  simp only [hz] at key
  have c1 := a1.const_smul (1 / I * I ^ 1)
  have c2 := congrArg ((1 / I * I ^ 1 : ℂ) • ·) a2
  have c3 := congrArg ((1 / I * I ^ 1 : ℂ) • ·) b2
  simp only [← matInt_smul] at c2 c3
  have k2 : matInt (volume : Measure Pt) (fun y => ζ • ∑ i, (Y.D y * Y.c i) •
      (Y.A i * epC Y.m 0 (rest₀ r + Y.l y) * probeAt X μ * epC Y.m 0 (rest₀ r + Y.l y) *
        Y.B i)) = ζ • (Y.vertexOne (probeAt X μ) (rest₀ r) (rest₀ r) - Y.d₁ • probeAt X μ) := by
    rw [matInt_smul, Loop₁.vertexOne, add_sub_cancel_right]
    rfl
  refine ⟨(congrArg (MatIntegrable (volume : Measure Pt)) (funext key)).mp c1, ?_⟩
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    (c2.trans (congrArg (matInt (volume : Measure Pt)) (funext key)))
    (c3.trans ((congrArg (matInt (volume : Measure Pt)) (funext key')).trans k2)))
  module

/-- An identity for an integral holds after the multiplication with `c` also when the integral
converges only after the multiplication. -/
theorem smul_cancel {c : ℂ} {T : Pt → Mat} {S G : Mat}
    (hz : MatIntegrable volume fun y => c • T y)
    (hG : MatIntegrable volume T → matInt volume T + S = G) :
    c • matInt volume T + c • S = c • G := by
  rw [← smul_add]
  by_cases h0 : c = 0
  · rw [h0, zero_smul, zero_smul]
  · refine congrArg (c • ·) (hG ?_)
    simpa only [smul_smul, inv_mul_cancel₀ h0, one_smul] using hz.const_smul c⁻¹

/-- **The sum of the 11 graphs near rest.** -/
theorem vertex_total (h : Physical X) (hs : Small X β) (hE : ct₁ X E 0 = ct₂ X E 0) {ζ : ℂ}
    (hU : ct₁ X U 1 = ζ ∧ ct₂ X U 1 = ζ ∧ ctₘ X U 1 = ζ) {r : ℝ}
    (hr : |r - X.m| ≤ X.m * β / 4) (μ : Id)
    (hi : ∀ i : Fin 11, Converges X D β E U (graphTwo i) (restMomentum r) (restMomentum r) μ) :
    let Y := plainLoop h hs E
    let F := fun z => (pairUnit X * longFun X D (-(X.m * β)) z) •
      Y.vertexGraphs (turn (-(X.m * β)) z) (probeAt X μ) (rest₀ r) (rest₀ r)
    MatIntegrable volume F ∧
      ∑ i, changeInt X D β E U (graphTwo i) (restMomentum r) (restMomentum r) μ =
        matInt volume F +
          ζ • (Y.vertexOne (probeAt X μ) (rest₀ r) (rest₀ r) - Y.d₁ • probeAt X μ) := by
  intro Y F
  have ho := offsets_rest h hs E hr
  have e : ∀ i : Fin 6, graphTwo (Fin.castAdd 5 i) = ⟨4, 2, twoSteps i⟩ := by decide +kernel
  obtain ⟨a1, a2, a3⟩ := vertex_pairs (D := D) (U := U) h hs hE hr μ
    fun i => e i ▸ hi (Fin.castAdd 5 i)
  obtain ⟨b1, b2⟩ := vertex_singles h hs hE hU hr μ hi
  have hsum : ∑ i, changeInt X D β E U (graphTwo i) (restMomentum r) (restMomentum r) μ =
      ∑ i, changeInt X D β E U ⟨4, 2, twoSteps i⟩ (restMomentum r) (restMomentum r) μ +
      (changeInt X D β E U (graphTwo 6) (restMomentum r) (restMomentum r) μ +
        changeInt X D β E U (graphTwo 7) (restMomentum r) (restMomentum r) μ +
        changeInt X D β E U (graphTwo 8) (restMomentum r) (restMomentum r) μ +
        changeInt X D β E U (graphTwo 9) (restMomentum r) (restMomentum r) μ +
        changeInt X D β E U (graphTwo 10) (restMomentum r) (restMomentum r) μ) := by
    refine (Fin.sum_univ_add (a := 6) (b := 5) fun i => changeInt X D β E U (graphTwo i)
      (restMomentum r) (restMomentum r) μ).trans ?_
    simp only [e]
    congr 1
    exact Fin.sum_univ_five _
  have hF := a1.mono fun z hz =>
    smul_cancel hz (vertexGraphs_int ho ho 0 0 z (probeAt X μ))
  refine ⟨fun s t => ((a2.add b1) s t).congr
    (hF.mono fun _ hz => congrFun (congrFun hz s) t), ?_⟩
  rw [hsum, a3, b2, ← add_assoc, ← matInt_add a2 b1]
  exact congrArg (· + _) (matInt_congr_ae hF)

end Sum

/-! ### The charge -/

section Charge

variable {X : Params} {D : Ct} {β : ℝ}

theorem long_levels (h : Physical X) (D : Ct) : ct₁ X (longLevel X D) 1 = longShare X ∧
    ct₂ X (longLevel X D) 1 = longShare X ∧ ctₘ X (longLevel X D) 1 = longShare X := by
  have he := h.he
  have hz : X.e ^ (2 * (1 + 1)) * (longShare X / X.e ^ 4) = longShare X := by
    field_simp
    ring
  exact ⟨congrArg ofReal hz, congrArg ofReal hz, congrArg ofReal hz⟩

theorem level_zero_ct (h : Physical X) (hd : lower X D) :
    ct₁ X D 0 = onShellδ₂ X ∧ ct₂ X D 0 = onShellδ₂ X ∧ ctₘ X D 0 = onShellδm X := by
  obtain ⟨h1, h2, h3⟩ := level_zero_electron h hd
  exact ⟨congrArg ofReal h1, congrArg ofReal h2, congrArg ofReal h3⟩

/-- `e² / (2 π)⁴` times the integral of the longitudinal photon is `-ζ`. -/
theorem pairUnit_total (h : Physical X) (hd : lower X D) (hs : Small X β) :
    pairUnit X * ∫ z, longFun X D (-(X.m * β)) z = -(longShare X : ℂ) := by
  rw [← longFun_total h hd (hs.offset h), neg_neg]
  congr 1
  simp [pairUnit, Mixed.norm]
  ring

/-- The projection onto the spinors at rest, times two. -/
theorem proj_mul : (1 + gamma 0) * gamma 0 = 1 + gamma 0 ∧
    gamma 0 * (1 + gamma 0) = 1 + gamma 0 := by
  have := gamma_zero_sq
  constructor
  · rw [add_mul, this, one_mul, add_comm]
  · rw [mul_add, this, mul_one, add_comm]

theorem trace_proj (T : Mat) : ((1 + gamma 0) * T).trace =
    ((1 + gamma 0) * T * (1 + gamma 0)).trace / 2 := by
  have h : (1 + gamma 0) * (1 + gamma 0) = (2 : ℂ) • (1 + gamma 0) := by
    rw [mul_add, mul_one, proj_mul.1, two_smul]
  rw [Matrix.trace_mul_comm ((1 + gamma 0) * T), ← mul_assoc, h, smul_mul_assoc, trace_smul,
    smul_eq_mul]
  ring

/-- **The charge of the longitudinal part**: the second part of `LongHalf`. -/
theorem long_rest (h : Physical X) (hd : lower X D) :
    RestReading X.m (fun ε => vertexChange { X with ε := ε } D (longLevel X D)
      (longPhoton { X with ε := ε } D)) (-(X.e * (longShare X * onShellδ₂ X))) := by
  obtain ⟨β, hs⟩ := exists_small h
  obtain ⟨hl₁, hl₂, -⟩ := level_zero_ct h hd
  have hE : ct₁ X D 0 = ct₂ X D 0 := hl₁.trans hl₂.symm
  have hY := plain_loop h hs hE
  obtain ⟨N, hN⟩ : ∃ N : Mat, N = 1 + gamma 0 := ⟨_, rfl⟩
  have hf : ∀ i, (graphTwo i).Fit := fit_two
  have hlim := (eventually_all.2 fun i => change_limit h D hs (hf i) D (longLevel X D)).self_of_nhds
  change ∀ i μ, _ at hlim
  have hc (i : Fin 11) : Converges X D β D (longLevel X D) (graphTwo i) (restMomentum X.m)
    (restMomentum X.m) 0 := ⟨(hlim i 0).1, (hlim i 0).2.1⟩
  have hr : |X.m - X.m| ≤ X.m * β / 4 := by
    rw [sub_self, abs_zero]
    have := h.hm
    have := hs.pos
    positivity
  have ht := vertex_total h hs hE (long_levels h D) hr 0 hc
  have ho := offsets_rest h hs D hr
  set Y := plainLoop h hs D
  obtain ⟨S, hS⟩ := plain_zero h hd hY hs.pos hs.photon (by linarith [hs.quarter]) rfl
  have hz := hS.self_of_nhds
  rw [← hN] at hz
  have hu' : Y.selfOne (rest₀ X.m) * N = 0 := Matrix.ext fun i j => by
    simpa using (hz i j).1
  have hw' : N * Y.selfOne (rest₀ X.m) = 0 := Matrix.ext fun i j => by
    simpa using (hz i j).2
  have hu : inv Y.m (rest₀ X.m) * N = 0 := by
    rw [hN, hY.mass, inv_rest_mul _ _ proj_mul.2]; simp
  have hw : N * inv Y.m (rest₀ X.m) = 0 := by
    rw [hN, hY.mass, mul_inv_rest _ _ proj_mul.1]; simp
  have L := longFun_longitudinal h D (hs.offset h)
  have hv := long_vertex_one L ho ho 0 0 (probeAt X 0) hw hw' hu hu'
  obtain ⟨hF, ht⟩ := ht
  set T := ∑ i, changeInt X D β D (longLevel X D) (graphTwo i) (restMomentum X.m)
    (restMomentum X.m) 0 with hT
  have key : N * T * N = -(longShare X * onShellδ₂ X * X.e : ℂ) • (N * gamma 0 * N) := by
    have e1 : N * matInt volume (fun z => (pairUnit X * longFun X D (-(X.m * β)) z) •
        Y.vertexGraphs (turn (-(X.m * β)) z) (probeAt X 0) (rest₀ X.m) (rest₀ X.m)) * N =
          -(longShare X : ℂ) • (N * Y.vertexOne (probeAt X 0) (rest₀ X.m) (rest₀ X.m) * N) := by
      rw [← pairUnit_total h hd hs, mul_smul, ← matInt_mul_left hF,
        ← matInt_mul_right (hF.mul_left N)]
      refine Eq.trans ?_ (congrArg (pairUnit X • ·) hv)
      rw [← matInt_smul]
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
      rfl
    have e2 : Y.d₁ = onShellδ₂ X := hl₁
    rw [ht, mul_add, add_mul, e1, e2, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, probeAt]
    simp only [mul_smul_comm, smul_mul_assoc]
    module
  have hval : (N * T).trace / 4 = -(X.e * (longShare X * onShellδ₂ X)) := by
    have hg : (N * gamma 0 * N).trace = 8 := by
      rw [hN, proj_mul.1, mul_add, mul_one, proj_mul.1]
      simp [gamma, trace, Fin.sum_univ_four]
      norm_num
    have tp : (N * T).trace = (N * T * N).trace / 2 := hN ▸ trace_proj T
    rw [tp, key, trace_smul, smul_eq_mul, hg]
    ring
  rw [RestReading, ← hval, ← hN]
  have hlimT (s t : Fin 4) : Tendsto (fun ε => vertexChange { X with ε := ε } D (longLevel X D)
      (longPhoton { X with ε := ε } D) (restMomentum X.m) (restMomentum X.m) 0 s t) (𝓝[>] 0)
        (𝓝 (T s t)) := by
    have := tendsto_finsetSum Finset.univ fun i _ => (hlim i 0).2.2 s t
    rw [hT, Matrix.sum_apply]
    refine this.congr fun ε => ?_
    rw [vertexChange, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    rfl
  refine Tendsto.div_const ?_ 4
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun t _ => (hlimT t s).const_mul _

end Charge

end Ward

/-- **The longitudinal half of the level-two share**, both readings. -/
theorem longHalf {X : Params} {D : Ct} (h : Physical X) (hd : lower X D) : LongHalf X D :=
  ⟨Ward.long_shell h hd, Ward.long_rest h hd⟩

end QED.FourLoop.SetThree

end
