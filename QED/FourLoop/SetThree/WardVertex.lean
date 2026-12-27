/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardShell
public import QED.FourLoop.SetThree.WardPhoton

/-!
# The vertex with a longitudinal photon and two other photons

The results of `WardGraphs` for the graphs of the tables, `lineBlocks`, near rest. The energy offset
of all photons is `-(m β)` with a small number `β` (`Small`).

* `lineField`: the regulated photon on the contour is in the class `Tame`; `offsets_near`: near rest
  the energy offsets are in the domain of absolute convergence;
* `selfVal_eq`, `vertVal_eq`: the sums over `lineBlocks` are sums of integrals over the contour;
* `long_two`: between spinors on the mass shell, the vertex graphs with one longitudinal and `n ≤ 2`
  other photons are the integral of the longitudinal photon times the vertex graphs with `n`
  photons. The mass conditions are those of `contour_shell`.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology
open QED.WickModel QED.OrderNine QED.Dirac QED.OneLoop
open QED.ChainPilot
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ThreeLoop (noLoopRemainder IsVPShareOnShell)
open QED.FourLoop.Rows QED.FourLoop.Link

namespace QED.FourLoop.SetThree.Ward

/-- The conditions on the energy offset, in units of the mass. -/
structure Small (P : Params) (β : ℝ) : Prop where
  pos : 0 < β
  quarter : β ≤ 1 / 4
  photon : β < P.mγ / 2 / P.m

theorem exists_small {P : Params} (h : Physical P) : ∃ β, Small P β := by
  have h1 : 0 < P.mγ / 2 / P.m := div_pos (half_pos h.hγ) h.hm
  refine ⟨min (1 / 4) (P.mγ / 2 / P.m / 2), lt_min (by norm_num) (half_pos h1), min_le_left _ _, ?_⟩
  exact (min_le_right _ _).trans_lt (half_lt_self h1)

variable {P : Params} {D : Ct} {β : ℝ}

theorem Small.offset (hs : Small P β) (h : Physical P) : |-(P.m * β)| < P.mγ / 2 := by
  have h1 := (lt_div_iff₀ h.hm).mp hs.photon
  rw [abs_neg, abs_of_pos (mul_pos h.hm hs.pos), mul_comm]
  exact h1

/-- The regulated photon on the contour decays like the inverse fourth power. -/
theorem tame_plain (h : Physical P) {e : ℝ} (he : |e| < P.mγ / 2) :
    Tame fun y => plainPhi P 0 (dotC (turn e y) (turn e y)) := by
  obtain ⟨K₀, h0⟩ := (fast_photC h 0 (by norm_num)).flat
  obtain ⟨K₂, h2⟩ := (fast_photC h 2 le_rfl).flat
  have he2 : e ^ 2 < (P.mγ / 2) ^ 2 := sq_lt_sq' (by linarith [neg_abs_le e])
    ((le_abs_self e).trans_lt he)
  have hre (z : Pt) : -(P.mγ / 2) ^ 2 ≤ (dotC (turn e z) (turn e z)).re := by
    rw [dotC_turn_re]
    have : 0 ≤ z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) := by positivity
    linarith
  have hcont : Continuous fun z : Pt => dotC (turn e z) (turn e z) := by
    simp only [dotC_turn]; fun_prop
  have hγ := h.hγ
  have hm : Continuous fun z : Pt => photC P 0 (dotC (turn e z) (turn e z)) :=
    (differentiableOn_photC h).continuousOn.comp_continuous hcont fun z => by
      change -(P.mγ ^ 2 / 2) < _
      nlinarith [hre z]
  let R := 2 * (1 + e ^ 2)
  have hR : 0 < R := by positivity
  have hsize (z : Pt) : (1 + ‖z‖) ^ 2 ≤ R * (1 + ‖dotC (turn e z) (turn e z)‖) := by
    have h1 := norm_sq_le z
    have h2 := (le_abs_self _).trans (abs_re_le_norm (dotC (turn e z) (turn e z)))
    have h3 : (dotC (turn e z) (turn e z)).re =
        z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) - e ^ 2 := dotC_turn_re e z
    rw [h3] at h2
    have h4 : ‖z‖ ^ 2 ≤ ‖dotC (turn e z) (turn e z)‖ + e ^ 2 := by linarith
    have h5 : 0 ≤ ‖dotC (turn e z) (turn e z)‖ := norm_nonneg _
    simp only [R]
    nlinarith [sq_nonneg (1 - ‖z‖), mul_nonneg (sq_nonneg e) h5, sq_nonneg e]
  refine tame_of_decay (C := 2 * (K₀ + K₂) * R ^ 2)
    (continuous_const.mul hm).aestronglyMeasurable fun z => ?_
  set s := dotC (turn e z) (turn e z)
  have a := h0 0 le_rfl zero_le_one s (hre z)
  have b := h2 0 le_rfl zero_le_one s (hre z)
  rw [pow_zero, one_mul] at a
  rw [norm_mul, norm_pow] at b
  have hs : 0 ≤ ‖s‖ := norm_nonneg s
  have h3 : ‖photC P 0 s‖ * (1 + ‖s‖) ^ 2 ≤ 2 * (K₀ + K₂) := by
    nlinarith [mul_nonneg (norm_nonneg (photC P 0 s)) (sq_nonneg (1 - ‖s‖))]
  have h4 : (1 + ‖z‖) ^ 4 ≤ R ^ 2 * (1 + ‖s‖) ^ 2 := by
    calc (1 + ‖z‖) ^ 4 = ((1 + ‖z‖) ^ 2) ^ 2 := by ring
      _ ≤ (R * (1 + ‖s‖)) ^ 2 := pow_le_pow_left₀ (by positivity) (hsize z) 2
      _ = _ := by ring
  have h5 : ‖plainPhi P 0 s‖ = ‖photC P 0 s‖ := by simp [plainPhi]
  rw [h5, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc _ ≤ ‖photC P 0 s‖ * (R ^ 2 * (1 + ‖s‖) ^ 2) := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    _ = R ^ 2 * (‖photC P 0 s‖ * (1 + ‖s‖) ^ 2) := by ring
    _ ≤ R ^ 2 * (2 * (K₀ + K₂)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- The regulated photon on the contour with the offset `-(m β)`. -/
noncomputable def lineField (h : Physical P) (hs : Small P β) : Field where
  m := P.m
  b₀ := P.m * (1 - β / 2)
  d := -(P.m * β)
  D y := plainPhi P 0 (dotC (turn (-(P.m * β)) y) (turn (-(P.m * β)) y))
  nonneg := mul_nonneg h.hm.le (by linarith [hs.quarter])
  lt := by nlinarith [h.hm, hs.pos, mul_pos h.hm hs.pos]
  tame := tame_plain h (hs.offset h)

/-- The energies of the two external momenta. -/
def energies (p' p : Fin 4 → ℝ) (o : Bool) : ℝ := (if o then p' else p) 0

theorem ext_pair (p' p : Fin 4 → ℝ) : ext p' p =
    pair (energies p' p) fun o => Function.update (if o then p' else p) 0 0 := by
  funext o μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp [ext, pair, energies, turn, cv]
  · simp [ext, pair, energies, turn, cv, Fin.succ_ne_zero]

theorem offsets_of_close (h : Physical P) (hs : Small P β) {p' p : Fin 4 → ℝ}
    (hc : ∀ o, |energies p' p o - P.m| ≤ P.m * β / 4) :
    (lineField h hs).Offsets 2 (energies p' p) (-(P.m * β)) := by
  have ht : 0 < P.m * β := mul_pos h.hm hs.pos
  have h4 : P.m * β ≤ P.m / 4 := by nlinarith [h.hm, hs.quarter]
  have hb : P.m * (1 - β / 2) = P.m - P.m * β / 2 := by ring
  refine ⟨fun o => ?_, fun o j h1 h2 => ?_, fun o j h1 h2 => ?_⟩
  all_goals
    obtain ⟨a, b⟩ := abs_le.mp (hc o)
    simp only [lineField, hb]
    rw [abs_le]
  · constructor <;> linarith
  · obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    all_goals push_cast; constructor <;> linarith
  · obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    all_goals push_cast; constructor <;> linarith

theorem offsets_near (h : Physical P) (hs : Small P β) :
    ∀ᶠ x in 𝓝 (restMomentum P.m, restMomentum P.m),
      (lineField h hs).Offsets 2 (energies x.1 x.2) (-(P.m * β)) := by
  have ht : 0 < P.m * β / 4 := div_pos (mul_pos h.hm hs.pos) (by norm_num)
  have h1 : Tendsto (fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => x.1 0)
      (𝓝 (restMomentum P.m, restMomentum P.m)) (𝓝 P.m) := by
    have : Continuous fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => x.1 0 := by fun_prop
    simpa [restMomentum] using this.tendsto (restMomentum P.m, restMomentum P.m)
  have h2 : Tendsto (fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => x.2 0)
      (𝓝 (restMomentum P.m, restMomentum P.m)) (𝓝 P.m) := by
    have : Continuous fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => x.2 0 := by fun_prop
    simpa [restMomentum] using this.tendsto (restMomentum P.m, restMomentum P.m)
  filter_upwards [h1.eventually (Metric.closedBall_mem_nhds _ ht),
    h2.eventually (Metric.closedBall_mem_nhds _ ht)] with x a b
  refine offsets_of_close h hs fun o => ?_
  cases o
  · exact b
  · exact a

/-! ### The sums over the graphs -/

theorem selfVal_eq (h : Physical P) (hs : Small P β) (D : Ct) (μ : Id) (n : ℕ) (p : Fin 4 → ℝ) :
    (lineBlocks P D μ).selfVal (lineField h hs) n (cv p) = contourSum P D n (-(P.m * β)) p := by
  have e : (fun _ : Bool => cv p) = ext p p := by
    funext o
    simp [ext]
  rw [Blocks.selfVal, tot, contourSum, e]
  simp only [lineBlocks, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  exact int_toGraph x P D (1 / I) 0 (plainPhi P) (X := lineField h hs) rfl (fun _ => rfl) p p

theorem vertVal_eq (h : Physical P) (hs : Small P β) (D : Ct) (μ : Id) (n : ℕ)
    (p' p : Fin 4 → ℝ) : (lineBlocks P D μ).vertVal (lineField h hs) n (ext p' p) =
      ((vertList n).map fun x => contour x P D (plainPhi P) (-(P.m * β)) p' p μ).sum := by
  rw [Blocks.vertVal, tot]
  simp only [lineBlocks, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  exact (int_toGraph x P D 1 μ (plainPhi P) (X := lineField h hs) rfl (fun _ => rfl) p' p).trans
    (one_smul _ _)

/-! ### Between spinors -/

/-- A row spinor as a matrix with equal rows. -/
def rowMat (w : Fin 4 → ℂ) : Mat := Matrix.of fun _ j => w j

/-- A column spinor as a matrix with equal columns. -/
def colMat (u : Fin 4 → ℂ) : Mat := Matrix.of fun i _ => u i

theorem row_mul_col (w u : Fin 4 → ℂ) (V : Mat) (i j : Fin 4) :
    (rowMat w * V * colMat u) i j = w ⬝ᵥ (V *ᵥ u) := by
  rw [Matrix.mul_assoc]
  rfl

theorem row_inv {p : Fin 4 → ℝ} {w : Fin 4 → ℂ} (hw : w ᵥ* slash p = -((P.m : ℂ) • w)) :
    rowMat w * inv P.m (cv p) = 0 := by
  refine Matrix.ext fun i j => ?_
  have h1 : (rowMat w * inv P.m (cv p)) i j = (w ᵥ* inv P.m (cv p)) j := rfl
  rw [h1, inv, slashC_cv, vecMul_add, hw, vecMul_smul, vecMul_one, neg_add_cancel]
  rfl

theorem inv_col {p : Fin 4 → ℝ} {u : Fin 4 → ℂ} (hu : slash p *ᵥ u = -((P.m : ℂ) • u)) :
    inv P.m (cv p) * colMat u = 0 := by
  refine Matrix.ext fun i j => ?_
  have h1 : (inv P.m (cv p) * colMat u) i j = (inv P.m (cv p) *ᵥ u) i := rfl
  rw [h1, inv, slashC_cv, add_mulVec, hu, smul_mulVec, one_mulVec, neg_add_cancel]
  rfl

/-- **The vertex graphs with one longitudinal and `n ≤ 2` other photons**, near rest and between
spinors on the mass shell, with the mass conditions of the theory: the integral `∫ g` of the
longitudinal photon times the vertex graphs with `n` photons. -/
theorem long_two (h : Physical P) (hd : lower P D) {s : ℝ × ℝ × ℝ}
    (hv : IsVPShareOnShell P (flavors P) D s) (hs : Small P β) {n : ℕ} (hn : n ≤ 2) :
    ∀ᶠ x in 𝓝 (restMomentum P.m, restMomentum P.m),
      Minkowski.dot x.1 x.1 = -P.m ^ 2 → Minkowski.dot x.2 x.2 = -P.m ^ 2 →
      ∀ (μ : Id) (w u : Fin 4 → ℂ), slash x.2 *ᵥ u = -((P.m : ℂ) • u) →
        w ᵥ* slash x.1 = -((P.m : ℂ) • w) → ∀ g : Pt → ℂ, Longitudinal g (-(P.m * β)) →
        let Y := lineBlocks P (noLoopRemainder D s) μ
        let X := lineField h hs
        MatIntegrable volume (fun z => g z • (rowMat w *
          Y.graphs X n (turn (-(P.m * β)) z) (ext x.1 x.2) * colMat u)) ∧
        matInt volume (fun z => g z • (rowMat w *
          Y.graphs X n (turn (-(P.m * β)) z) (ext x.1 x.2) * colMat u)) =
            (∫ z, g z) • (rowMat w * Y.vertVal X n (ext x.1 x.2) * colMat u) := by
  have key : ∀ᶠ p in 𝓝 (restMomentum P.m), ∀ i : Fin 3, Minkowski.dot p p = -P.m ^ 2 → ∃ a : ℂ,
      contourSum P (noLoopRemainder D s) i.val (-(P.m * β)) p = a • inv P.m (cv p) :=
    eventually_all.mpr fun i => contour_shell h hd hv hs.pos hs.photon
      (by linarith [hs.quarter]) (Nat.lt_succ_iff.mp i.isLt)
  filter_upwards [offsets_near h hs, (continuous_fst.tendsto _).eventually key,
    (continuous_snd.tendsto _).eventually key] with x ho k1 k2 h1 h2 μ w u hu hw g hg Y X
  have q1 : ext x.1 x.2 true = cv x.1 := rfl
  have q2 : ext x.1 x.2 false = cv x.2 := rfl
  have a1 (i : ℕ) (hi : i ≤ n) : rowMat w * Y.selfVal X i (cv x.1) = 0 := by
    obtain ⟨a, ha⟩ := k1 ⟨i, by omega⟩ h1
    rw [selfVal_eq h hs, ha, mul_smul_comm, row_inv hw, smul_zero]
  have a2 (i : ℕ) (hi : i ≤ n) : Y.selfVal X i (cv x.2) * colMat u = 0 := by
    obtain ⟨a, ha⟩ := k2 ⟨i, by omega⟩ h2
    rw [selfVal_eq h hs, ha, smul_mul_assoc, inv_col hu, smul_zero]
  rw [ext_pair] at q1 q2 ⊢
  refine Blocks.long_vertex hg ho n ?_ (fun i hi => ?_) ?_ fun i hi => ?_
  · rw [q1]; exact row_inv hw
  · rw [q1]; exact a1 i hi
  · rw [q2]; exact inv_col hu
  · rw [q2]; exact a2 i hi

end QED.FourLoop.SetThree.Ward

end
