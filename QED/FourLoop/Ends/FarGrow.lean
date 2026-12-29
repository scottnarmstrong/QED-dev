/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.FarRate
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Labels with a slow growth far from the mass shell

The external square is `-(1 - t)` with `t → ∞`.

* `farGrow`: the check of a label with a numerator for the growth `t ^ (g / den)`;
* `far_grow_rate`: **the limit for `d → 4` is at most `t ^ (g / den)`**, with all derivatives.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone
open QED.DimReg.GaussForm hiding loopVec
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopA
open QED.Algebra.CompactCert (dgt idx)
open QED.FourLoop.SetThree.Num (toFour)
open QED.DimReg.GaussCert hiding lineQ wgt labOk

namespace QED.FourLoop.Ends

noncomputable section

/-- The check with a numerator `v`, `w` for the growth `g / den`. The circuits are as in `farNum`;
there are none for the external momentum alone. Those for the constant terms have the weights
`1 - g / den` (both forms) and `1 / 2 - g / den` (one form). -/
def farGrow (S : Sec) (L R κ den g b₀ : ℕ) (a b : ℤ)
    (cv cw c1 c2 c3 : List (ℕ × List (ℕ × ℤ))) : Bool :=
  farLines S L κ (some b₀) && Nat.beq (2 * wtL cv) den && Nat.beq (2 * wtL cw) den &&
  farCirc S L (S.var b₀).u a cv && farCirc S L (S.var b₀).v b cw &&
  farCirc S L [] 1 (c1 ++ c2 ++ c3) && farOk S L R κ den (cv ++ cw) &&
  (Nat.beq (wtL c1 + g) den && farOk S L R κ den c1) &&
  (Nat.beq (2 * wtL c2 + 2 * g) den && farOk S L R κ den (c2 ++ cw)) &&
  (Nat.beq (2 * wtL c3 + 2 * g) den && farOk S L R κ den (c3 ++ cv))

namespace FarLabel

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-- The label and its iterated Euler derivatives are bounded by the same power. -/
private def FarAtExponent (P : Prob) (K κ : ℕ) (ρ : ℝ) : Prop :=
  ∀ F : ℝ → ℝ, (∀ t : ℝ, 0 < t → IsLim P K κ F t) →
    ∀ n : ℕ, ∃ C, ∀ t : ℝ, 8 < t → |theta^[n] F t| ≤ C * t ^ ρ

/-- Combine the external circuit inequality with exponential decay without dividing by the Schur
complement. This also applies when that complement is zero. -/
private theorem damped_power_grow {ρ s v C : ℝ} (hv : 0 ≤ v)
    (hev : 0 ≤ s - ρ - v) (hC : ∀ y ≥ 0, y ^ (s - ρ) * Real.exp (-(y / 4)) ≤ C)
    {t R W : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hW : 1 ≤ R ^ (s - ρ - v) * W) :
    t ^ s * R ^ v * Real.exp (-(t * R / 4)) ≤ t ^ ρ * (C * W) := by
  have hRW : 0 < R ^ (s - ρ - v) * W := zero_lt_one.trans_le hW
  have hW₀ := pos_of_mul_pos_right hRW (Real.rpow_nonneg hR _)
  have htp : t ^ s = t ^ ρ * t ^ (s - ρ) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hRp : R ^ v * R ^ (s - ρ - v) = R ^ (s - ρ) := by
    rw [← Real.rpow_add_of_nonneg hR hv hev]
    congr 1
    ring
  calc
    _ ≤ (t ^ s * R ^ v * Real.exp (-(t * R / 4))) * (R ^ (s - ρ - v) * W) :=
      le_mul_of_one_le_right (by positivity) hW
    _ = t ^ ρ * ((t * R) ^ (s - ρ) * Real.exp (-(t * R / 4))) * W := by
      rw [htp, Real.mul_rpow ht.le hR, ← hRp]
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hC (t * R) (mul_nonneg ht.le hR)) hW₀.le)
        (Real.rpow_nonneg ht.le _)

/-- The integrable envelope for a nonnegative numerator_grow amplitude near dimension four. -/
private def RateG (P : Prob) (k κ : ℕ) (ρ : ℝ) (G : ℝ → X P k κ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ h : X P k κ → ℝ, IntegrableOn h (orth (Fin (Dim P k κ))) ∧
    ∀ d, |d - 4| ≤ δ → ∀ t > (8 : ℝ), ∀ x ∈ orth (Fin (Dim P k κ)),
      rawW P k κ d x * Real.exp (-M P k κ x) *
        (G t x * Real.exp (-(t * sch P k κ x / 4))) ≤ t ^ ρ * h x

/-- A pointwise decrease of the amplitude preserves its envelope. -/
private theorem RateG.mono {P : Prob} {k κ : ℕ} {ρ : ℝ} {G H : ℝ → X P k κ → ℝ}
    (h : RateG P k κ ρ H)
    (hdet : ∀ x ∈ orth (Fin (Dim P k κ)), 0 ≤ (loopBlock (Q P k κ x)).det)
    (hG : ∀ t > (8 : ℝ), ∀ x ∈ orth (Fin (Dim P k κ)), G t x ≤ H t x) :
    RateG P k κ ρ G := by
  obtain ⟨δ, hδ, g, hi, h⟩ := h
  refine ⟨δ, hδ, g, hi, fun d hd t ht x hx => le_trans ?_ (h d hd t ht x hx)⟩
  have hw : 0 ≤ rawW P k κ d x := by
    unfold rawW
    exact mul_nonneg (prod_nonneg fun i _ => pow_nonneg (mem_orth.mp hx i).le _)
      (Real.rpow_nonneg (hdet x hx) _)
  gcongr
  exact hG t ht x hx

/-- A sum of amplitudes uses the sum of the two integrable envelopes. -/
private theorem RateG.add {P : Prob} {k κ : ℕ} {ρ : ℝ} {G H : ℝ → X P k κ → ℝ}
    (hG : RateG P k κ ρ G) (hH : RateG P k κ ρ H) :
    RateG P k κ ρ (fun t x => G t x + H t x) := by
  obtain ⟨δ, hδ, g, hg, hG⟩ := hG
  obtain ⟨ε, hε, h, hh, hH⟩ := hH
  refine ⟨min δ ε, lt_min hδ hε, g + h, hg.add hh, fun d hd t ht x hx => ?_⟩
  have h₁ := hG d (hd.trans (min_le_left _ _)) t ht x hx
  have h₂ := hH d (hd.trans (min_le_right _ _)) t ht x hx
  simpa only [add_mul, mul_add, Pi.add_apply] using add_le_add h₁ h₂

/-- Nonnegative scalar multiplication preserves an integrable envelope. -/
private theorem RateG.scale {P : Prob} {k κ : ℕ} {ρ : ℝ} {G : ℝ → X P k κ → ℝ}
    (h : RateG P k κ ρ G) {C : ℝ} (hC : 0 ≤ C) :
    RateG P k κ ρ (fun t x => C * G t x) := by
  obtain ⟨δ, hδ, g, hg, h⟩ := h
  refine ⟨δ, hδ, fun x => C * g x, hg.const_mul C, fun d hd t ht x hx => ?_⟩
  convert mul_le_mul_of_nonneg_left (h d hd t ht x hx) hC using 1 <;> ring

/-- Increasing the exponent preserves the envelope bound for parameters above eight. -/
private theorem RateG.weaken {P : Prob} {k κ : ℕ} {ρ σ : ℝ} {G : ℝ → X P k κ → ℝ}
    (h : RateG P k κ ρ G) (hρσ : ρ ≤ σ) : RateG P k κ σ G := by
  obtain ⟨δ, hδ, g, hg, h⟩ := h
  refine ⟨δ, hδ, fun x => |g x|, hg.abs, fun d hd t ht x hx => (h d hd t ht x hx).trans ?_⟩
  have ht₁ : 1 ≤ t := by linarith
  calc
    t ^ ρ * g x ≤ t ^ ρ * |g x| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg (zero_le_one.trans ht₁) _)
    _ ≤ t ^ σ * |g x| :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht₁ hρσ) (abs_nonneg _)

/-- An external circuit list absorbs one power of the Schur complement for each unit of weight. -/
private theorem rate_term_grow {P : Prob} {k R κ den : ℕ} {ρ : ℝ} {D : ℤ} {b : Option ℕ}
    {exts cs : CircuitList} {s v : ℝ}
    (hshell : (stripped P).Shell k 0 D)
    (hb : ∀ i : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var i).b = 0)
    (hl : farLines (P.sec k) P.L κ b = true)
    (hr : rankOk (P.sec k).N (P.bases k) R = true)
    (hc : farOk (P.sec k) P.L R κ den (exts ++ cs) = true)
    (hcir : farCirc (P.sec k) P.L [] 1 exts = true)
    (hwt : (wtL exts : ℝ) / den = s - ρ - v)
    (hv : 0 ≤ v)
    (hgeo : ∀ x ∈ orth (Fin (Dim P k κ)),
      (loopBlock (Q P k κ x)).PosDef ∧ 0 ≤ sch P k κ x) :
    RateG P k κ ρ (fun t x => t ^ s * sch P k κ x ^ v * cir P k κ den cs x) := by
  let f := lineEmb (P.sec k) κ
  have hw : 0 ≤ s - ρ - v := hwt ▸ (by positivity : 0 ≤ (wtL exts : ℝ) / den)
  have hpow_exp : 0 ≤ s - ρ := by linarith
  have hExt := checked_circuits_far f hcir (fun e he =>
    (cert_circuit_far hc (by
      simpa only [masks, List.map_append] using List.mem_append_left _ he)).1)
  obtain ⟨K, hK⟩ := one_le_schur_mul_circ P.L _ _ (u P k κ) f den (masks exts)
    (far_den hc) (fun e he => by
      have hz : toVec P.L [] = 0 := by funext j; simp [toVec]
      rw [← hz]
      simpa using hExt e he)
  obtain ⟨C, hC, hpow⟩ := rpow_exp_bound hpow_exp
  obtain ⟨δ, hδ, g, hg, hbound⟩ := common_circ hshell hb hl hr hc
    (fun x hx => (hgeo x hx).1.det_pos.le)
  refine ⟨δ, hδ, fun x => (C * max K 0) * g x, hg.const_mul _, ?_⟩
  intro d hd t ht x hx
  obtain ⟨hp, hR⟩ := hgeo x hx
  have hW : 0 ≤ rawW P k κ d x * Real.exp (-M P k κ x) := by
    unfold rawW
    exact mul_nonneg (mul_nonneg (prod_nonneg fun i _ => pow_nonneg (mem_orth.mp hx i).le _)
      (Real.rpow_nonneg hp.det_pos.le _)) (Real.exp_pos _).le
  have hke := hK x (mem_orth.mp hx) hp
  rw [wt_masks, hwt] at hke
  have hke' : 1 ≤ sch P k κ x ^ (s - ρ - v) * (max K 0 * cir P k κ den exts x) := by
    refine hke.trans ?_
    change K * sch P k κ x ^ (s - ρ - v) * cir P k κ den exts x ≤ _
    rw [mul_assoc, mul_left_comm (sch P k κ x ^ _) (max K 0)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (Real.rpow_nonneg hR _) (cir_nonneg exts hx))
  have ht₀ : 0 < t := by linarith
  have hD := damped_power_grow hv hw hpow ht₀ hR hke'
  have hE := mul_le_mul_of_nonneg_right hD (cir_nonneg (den := den) cs hx)
  have hE' := mul_le_mul_of_nonneg_left hE hW
  calc
    _ ≤ (rawW P k κ d x * Real.exp (-M P k κ x)) *
          ((t ^ ρ * (C * (max K 0 * cir P k κ den exts x))) * cir P k κ den cs x) := by
      convert hE' using 1; ring
    _ = t ^ ρ * ((C * max K 0) *
          (rawW P k κ d x * Real.exp (-M P k κ x) * cir P k κ den (exts ++ cs) x)) := by
      rw [cir_append]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hbound d hd x hx) (by positivity)) (by positivity)

/-- Half of the damping bounds the absolute affine kernel. -/
private theorem abs_affine_kernel_le {A B S R t : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R) :
    |(A + t * B) * Real.exp (-S - t * R)| ≤
      (|A| + t * |B|) * Real.exp (-S - t * R / 2) := by
  have hnum := abs_add_le A (t * B)
  rw [abs_mul t, abs_of_nonneg ht] at hnum
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul hnum (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
    (by positivity)

/-- Near a fixed parameter above eight, its growth power admits a constant bound. -/
private theorem eventually_bounded_power {t ρ : ℝ} (ht : 8 < t) (hρ : 0 ≤ ρ) :
    ∀ᶠ z in 𝓝[Set.Iic (1 : ℝ)] (1 - t), 8 < 1 - z ∧ (1 - z) ^ ρ ≤ (t + 1) ^ ρ := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (show -t < 1 - t by linarith) (show 1 - t < 1 - 8 by linarith))]
    with z hz
  have hlo : 8 < 1 - z := by linarith [hz.2]
  have hhi : 1 - z ≤ t + 1 := by linarith [hz.1]
  exact ⟨hlo, Real.rpow_le_rpow (by linarith) hhi hρ⟩

/-- An integrable envelope for the affine numerator_grow implies the claimed rate for the label. -/
private theorem far_of_rate_grow {P : Prob} {k K κ : ℕ} {ρ : ℝ} {b : Option ℕ}
    (hs₀ : P.s₀ = 0) (hs₁ : P.s₁ = -1)
    (hline : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).isLine P.L = true)
    (hb : ∀ i : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var i).b = 0)
    (hfine : ∀ d z : ℝ, Irr d → z ≤ 1 → P.Fine d z k)
    (hK : (P.sec k).N + (P.sec k).M = K) (hk : κ / 16 ^ K = k)
    (hl : farLines (P.sec k) P.L κ b = true)
    (hbase : ∃ a, IsBase (loopPart (u P k κ)) a)
    (hgeo : ∀ x ∈ orth (Fin (Dim P k κ)),
      (loopBlock (Q P k κ x)).PosDef ∧ 0 ≤ sch P k κ x)
    (hρ : 0 ≤ ρ)
    (hRate : RateG P k κ ρ (amplitude P k κ b)) :
    FarAtExponent P K κ ρ := by
  obtain ⟨B, hbmap, hB, hdigit⟩ := checked_num_far hl
  have hlabel := integral_label_far hl (fun i hi => (hB i hi).1) hdigit
  obtain ⟨δ, hδ, g, hg, hRate⟩ := hRate
  let μ := volume.restrict (orth (Fin (Dim P k κ)))
  let A := fun x => fullW P k κ 4 x * coeffA P k κ b 4 x
  let B' := fun x => fullW P k κ 4 x * coeffB P k κ b x
  let S := fun x => M P k κ x - sch P k κ x
  let R := sch P k κ
  have he (d : ℝ) (hd : |d - 4| ≤ min δ 1) (t : ℝ) (ht : 8 < t)
      (x : X P k κ) (hx : x ∈ orth (Fin (Dim P k κ))) :=
    (weighted_half (b := b) hx ht (hd.trans (min_le_right _ _))
      (hgeo x hx).1.det_pos.le (hgeo x hx).2).trans
        (hRate d (hd.trans (min_le_left _ _)) t ht x hx)
  have hMeas := measurable_coeffs_far P k κ b
  have hLap := lap_bound _ _ μ A B' S R g (Set.Ioi 8) ρ hMeas.1 hMeas.2
    ((measurable_M P k κ).sub (measurable_sch P k κ)) (measurable_sch P k κ)
    isOpen_Ioi (fun t ht => lt_trans (by norm_num : (0 : ℝ) < 8) (show 8 < t from ht))
    ((ae_restrict_mem measurableSet_orth).mono fun x hx => (hgeo x hx).2) hg
    (fun t ht => (ae_restrict_mem measurableSet_orth).mono fun x hx =>
      he 4 (by rw [sub_self, abs_zero]; exact (lt_min hδ zero_lt_one).le) t ht x hx)
  have hform (d t : ℝ) (x : X P k κ) :=
    density_formula hs₀ hs₁ hline
      (fun i => ⟨hb ((P.sec k).lines _), (checked_line_far hl (lineEmb (P.sec k) κ i)).2⟩)
      B (fun j hj => ⟨(hB j hj).2.1, hb j⟩) d t x
  simp only [hbmap] at hform
  intro F hF
  have hEq : Set.EqOn F (lap μ A B' S R) (Set.Ioi 8) := by
    intro t ht
    change 8 < t at ht
    have ht₀ : 0 < t := by linarith
    have hz : 1 - t ∈ Set.Iic (1 : ℝ) := by simp; linarith
    have : (𝓝[Set.Iic (1 : ℝ)] (1 - t)).NeBot := nhdsWithin_neBot_of_mem hz
    have hdne : ∀ᶠ d : ℝ in 𝓝 4, |d - 4| ≤ min δ 1 := by
      filter_upwards [Metric.ball_mem_nhds (4 : ℝ) (lt_min hδ zero_lt_one)] with d hd
      exact (show |d - 4| < min δ 1 from hd).le
    let bound := fun x => (t + 1) ^ ρ * |g x|
    have hdom : ∀ᶠ y : ℝ × ℝ in 𝓝 4 ×ˢ 𝓝[Set.Iic 1] (1 - t),
        ∀ x ∈ orth (Fin (Dim P k κ)),
          |labDens P k (lineEmb (P.sec k) κ) (p P k κ) B y.1 y.2 x| ≤ bound x := by
      filter_upwards [hdne.prod_mk (eventually_bounded_power ht hρ)] with y hy x hx
      let r := 1 - y.2
      have hr : 8 < r := hy.2.1
      have hr₀ : 0 ≤ r := by linarith
      have hdens := hform y.1 r x
      rw [show 1 - r = y.2 by dsimp [r]; ring] at hdens
      rw [hdens, mul_add, show fullW P k κ y.1 x * (r * coeffB P k κ b x) =
        r * (fullW P k κ y.1 x * coeffB P k κ b x) by ring]
      calc
        _ ≤ r ^ ρ * g x :=
          (abs_affine_kernel_le hr₀ (hgeo x hx).2).trans (he y.1 hy.1 r hr x hx)
        _ ≤ r ^ ρ * |g x| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ bound x := mul_le_mul_of_nonneg_right hy.2.2 (abs_nonneg _)
    have hLim := (tendsto_val P k _ _ _ B (idx _ κ) (Set.Iic 1) (1 - t)
      bound toFour hlabel hz (fun d z hi _ hz => hfine d z hi hz)
      hbase (hg.abs.const_mul _) hdom inferInstance nhdsWithin_le_nhds toFour_irr).2
    have hlap_eq : (∫ x in orth (Fin (Dim P k κ)),
        labDens P k (lineEmb (P.sec k) κ) (p P k κ) B 4 (1 - t) x) = lap μ A B' S R t := by
      unfold lap
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by rw [hform]; dsimp [A, B', S, R]; ring
    rw [hlap_eq] at hLim
    have hF' := hF t ht₀
    simp only [IsLim, Prob.packVal_eq (show (P.sec k).K = K from hK) hk] at hF'
    exact Complex.ofReal_injective (tendsto_nhds_unique hF' hLim)
  intro n
  obtain ⟨C, hC⟩ := hLap.2 n
  exact ⟨C, fun t ht => (theta_eq hEq n ht).symm ▸ hC t ht⟩

/-- An amplitude bound implies the final derivative estimates. -/
private theorem Context.conclude_grow {P : Prob} {k K R κ den : ℕ} {ρ : ℝ} {D : ℤ}
    (h : Context P k K R κ D) {b : Option ℕ} {cs : CircuitList}
    (hl : farLines (P.sec k) P.L κ b = true) (hc : farOk (P.sec k) P.L R κ den cs = true)
    (hρ : 0 ≤ ρ) (hRate : RateG P k κ ρ (amplitude P k κ b)) :
    FarAtExponent P K κ ρ :=
  far_of_rate_grow h.s₀ h.s₁ h.shell.shell.line h.constants h.fine h.packedSize h.packedSector hl
    (selected_base hl h.rank hc) (h.geometry hl hc) hρ hRate

/-- The rate of one term whose additional power factors are circuit products. -/
private theorem Context.term_grow {P : Prob} {k K R κ den : ℕ} {ρ : ℝ} {D : ℤ}
    (h : Context P k K R κ D)
    {b : Option ℕ} {exts cs : CircuitList} {s v : ℝ}
    (hl : farLines (P.sec k) P.L κ b = true)
    (hc : farOk (P.sec k) P.L R κ den (exts ++ cs) = true)
    (hcir : farCirc (P.sec k) P.L [] 1 exts = true)
    (hwt : (wtL exts : ℝ) / den = s - ρ - v)
    (hv : 0 ≤ v) :
    RateG P k κ ρ (fun t x => t ^ s * sch P k κ x ^ v * cir P k κ den cs x) :=
  rate_term_grow h.stripShell h.constants hl h.rank hc hcir hwt hv (h.geometry hl hc)

/-- The two form circuits give a uniform bound for their Gaussian pairing. -/
private theorem pair_rate_grow {P : Prob} {k K R κ den b₀ : ℕ} {a b : ℤ} {D : ℤ}
    (h : Context P k K R κ D) {cv cw : CircuitList}
    (hl : farLines (P.sec k) P.L κ (some b₀) = true)
    (hc : farOk (P.sec k) P.L R κ den (cv ++ cw) = true)
    (hwtv : 2 * wtL cv = den) (hwtw : 2 * wtL cw = den)
    (hcv : farCirc (P.sec k) P.L ((P.sec k).var b₀).u a cv = true)
    (hcw : farCirc (P.sec k) P.L ((P.sec k).var b₀).v b cw = true) :
    RateG P k κ 0 (fun _ x => |pairAt P k κ b₀ x|) := by
  let v := toVec P.L ((P.sec k).var b₀).u
  let w := toVec P.L ((P.sec k).var b₀).v
  have he := (Bool.and_eq_true_iff.mp hl).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  have hv : v (Fin.last P.L) = 0 := by
    change (((P.sec k).var b₀).u.getD P.L 0 : ℝ) = 0
    rw [he.1.2, Int.cast_zero]
  have hw : w (Fin.last P.L) = 0 := by
    change (((P.sec k).var b₀).v.getD P.L 0 : ℝ) = 0
    rw [he.2, Int.cast_zero]
  have hcv' := circuits_of_sublist hc (fun _ hi => List.mem_append_left _ hi) hcv
  have hcw' := circuits_of_sublist hc (fun _ hi => List.mem_append_right _ hi) hcw
  obtain ⟨C, hC⟩ := abs_numerator_le P.L _ _ (u P k κ) (lineEmb (P.sec k) κ) den
    (masks cv) (masks cw) v w (far_den hc) (by rwa [wt_masks]) (by rwa [wt_masks])
    hv hw (fun e he => ⟨_, hcv' e he⟩) (fun e he => ⟨_, hcw' e he⟩)
  have hh := h.term_grow (ρ := 0) (exts := []) (cs := cv ++ cw) (s := 0) (v := 0) hl
    (by simpa only [List.nil_append] using hc) (by simp [farCirc]) (by simp [wtL]) le_rfl
  have hg := h.geometry hl hc
  have hh' : RateG P k κ 0 (fun _ => cir P k κ den (cv ++ cw)) := by
    simpa only [Real.rpow_zero, one_mul] using hh
  refine (hh'.scale (C := max C 0) (le_max_right _ _)).mono
    (fun x hx => (hg x hx).1.det_pos.le) (fun t ht x hx => ?_)
  have hPair := (hC x (mem_orth.mp hx) (hg x hx).1).1
  rw [← show masks (cv ++ cw) = masks cv ++ masks cw by simp [masks]] at hPair
  exact hPair.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (cir_nonneg _ hx))

/-- The weight for the constant term accounts for one full power of the parameter. -/
private theorem constant_weight {den g w : ℕ} (hden : 0 < den) (h : w + g = den) :
    (w : ℝ) / den = 1 - (g : ℝ) / den - 0 := by
  have hd : (0 : ℝ) < den := by exact_mod_cast hden
  have hw : (w : ℝ) + (g : ℝ) = den := by exact_mod_cast h
  field_simp
  linarith

/-- The mixed terms retain a half power of the Schur complement. -/
private theorem half_weight_grow {den g w : ℕ} (hden : 0 < den) (h : 2 * w + 2 * g = den) :
    (w : ℝ) / den = 1 - (g : ℝ) / den - 1 / 2 := by
  have hd : (0 : ℝ) < den := by exact_mod_cast hden
  have hw : 2 * (w : ℝ) + 2 * (g : ℝ) = den := by exact_mod_cast h
  field_simp
  linarith

/-- Bound each of the four terms in the product of the two centre values. -/
private theorem num_rate_grow {P : Prob} {k K R κ den g b₀ : ℕ} {D : ℤ}
    (h : Context P k K R κ D) {a b : ℤ} {cv cw c1 c2 c3 : CircuitList}
    (hl : farLines (P.sec k) P.L κ (some b₀) = true)
    (hc : farOk (P.sec k) P.L R κ den (cv ++ cw) = true)
    (h1 : farCirc (P.sec k) P.L [] 1 c1 = true)
    (h2 : farCirc (P.sec k) P.L [] 1 c2 = true)
    (h3 : farCirc (P.sec k) P.L [] 1 c3 = true)
    (hwtv : 2 * wtL cv = den) (hwtw : 2 * wtL cw = den)
    (hcv : farCirc (P.sec k) P.L ((P.sec k).var b₀).u a cv = true)
    (hcw : farCirc (P.sec k) P.L ((P.sec k).var b₀).v b cw = true)
    (hc1 : wtL c1 + g = den ∧ farOk (P.sec k) P.L R κ den c1 = true)
    (hc2 : 2 * wtL c2 + 2 * g = den ∧ farOk (P.sec k) P.L R κ den (c2 ++ cw) = true)
    (hc3 : 2 * wtL c3 + 2 * g = den ∧ farOk (P.sec k) P.L R κ den (c3 ++ cv) = true) :
    RateG P k κ ((g : ℝ) / den) (fun t x => t * |centerAt P k κ b₀ x|) := by
  have hden := far_den hc
  have hρ : 0 ≤ (g : ℝ) / den := by positivity
  have hcv' := circuits_of_sublist hc (fun _ hi => List.mem_append_left _ hi) hcv
  have hcw' := circuits_of_sublist hc (fun _ hi => List.mem_append_right _ hi) hcw
  obtain ⟨C, hC⟩ := abs_center_mul_le P.L _ _ (u P k κ) (lineEmb (P.sec k) κ) den
    (masks cv) (masks cw) _ _ (-(a : ℝ)) (-(b : ℝ)) hden
    (by rwa [wt_masks]) (by rwa [wt_masks]) hcv' hcw'
  have rr1 : RateG P k κ ((g : ℝ) / den) (fun t _ => |((a * b : ℤ) : ℝ)| * t) := by
    have hh := h.term_grow (cs := []) hl (by simpa only [List.append_nil] using hc1.2)
      h1 (constant_weight hden hc1.1) le_rfl
    simpa [cir, circ, masks] using hh.scale (abs_nonneg (((a * b : ℤ) : ℝ)))
  have rr2 :=
    (h.term_grow hl hc2.2 h2 (half_weight_grow hden hc2.1) (by norm_num)).scale (abs_nonneg (a : ℝ))
  have rr3 :=
    (h.term_grow hl hc3.2 h3 (half_weight_grow hden hc3.1) (by norm_num)).scale (abs_nonneg (b : ℝ))
  have rr4 := (h.term_grow (ρ := 0) (exts := []) (cs := cv ++ cw) (s := 1) (v := 1) hl
    (by simpa only [List.nil_append] using hc) (by simp [farCirc]) (by simp [wtL])
    zero_le_one).weaken hρ
  have hg := h.geometry hl hc
  refine (((rr1.add rr2).add rr3).add rr4 |>.scale (C := max C 0) (le_max_right _ _)).mono
    (fun x hx => (hg x hx).1.det_pos.le) (fun t ht x hx => ?_)
  have ht' : 0 ≤ t := by linarith
  have hc' := hC x (mem_orth.mp hx) (hg x hx).1
  dsimp only at hc'
  simp only [abs_neg, neg_mul_neg] at hc'
  rw [← show masks (cv ++ cw) = masks cv ++ masks cw by simp [masks]] at hc'
  have hbound := mul_le_mul_of_nonneg_left hc' ht'
  have hsum : 0 ≤ |(a : ℝ) * b| + |(a : ℝ)| * √(sch P k κ x) * cir P k κ den cw x +
      |(b : ℝ)| * √(sch P k κ x) * cir P k κ den cv x +
        sch P k κ x * cir P k κ den (cv ++ cw) x := by
    have hR := (hg x hx).2
    have hcv₀ := cir_nonneg (den := den) cv hx
    have hcw₀ := cir_nonneg (den := den) cw hx
    have hvw := cir_nonneg (den := den) (cv ++ cw) hx
    positivity
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left C 0) hsum) ht'
  refine hbound.trans (he.trans_eq ?_)
  simp only [Real.rpow_one, ← Real.sqrt_eq_rpow, Int.cast_mul]
  ring

/-- The certificates for the pairing and centre terms bound the full affine numerator_grow. -/
private theorem numerator_grow {P : Prob} {k K R κ den g b₀ : ℕ} {D : ℤ}
    (h : Context P k K R κ D) (a b : ℤ) (cv cw c1 c2 c3 : CircuitList)
    (hc : farGrow (P.sec k) P.L R κ den g b₀ a b cv cw c1 c2 c3 = true) :
    FarAtExponent P K κ ((g : ℝ) / den) := by
  simp only [farGrow, Bool.and_eq_true, Nat.beq_eq] at hc
  obtain ⟨⟨⟨hcore, hc1⟩, hc2⟩, hc3⟩ := hc
  obtain ⟨⟨⟨⟨⟨⟨hl, hv⟩, hw⟩, hcv⟩, hcw⟩, hext⟩, hok⟩ := hcore
  simp only [farCirc, List.all_append, Bool.and_eq_true] at hext
  obtain ⟨⟨h1, h2⟩, h3⟩ := hext
  have hρ : 0 ≤ (g : ℝ) / den := by positivity
  apply h.conclude_grow hl hok hρ
  have hpair := (pair_rate_grow h hl hok hv hw hcv hcw).weaken hρ
  have hcenter := num_rate_grow h hl hok h1 h2 h3 hv hw hcv hcw hc1 hc2 hc3
  exact (hpair.scale (C := 3) (by norm_num)).add (hcenter.scale (C := 2) (by norm_num))

end FarLabel

open FarLabel in
/-- Growth at most `t ^ (g / den)`, with all derivatives. The hypotheses are those of
`far_rate`. -/
theorem far_grow_rate :
  ∀ (L : ℕ) (secs : List Sec), let P₀ : Prob := ⟨L, -1, 0, secs⟩; let P : Prob := ⟨L, 0, -1, secs⟩
  let P' : Prob := ⟨L, -1, 0, secs.map (noExt L)⟩
  ∀ (k K : ℕ) (D : ℤ) (R κ den g b₀ : ℕ) (a b : ℤ)
    (cv cw c1 c2 c3 : List (ℕ × List (ℕ × ℤ))), P₀.Shell k 0 D → P'.Shell k 0 D →
    (∀ i : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var i).b = 0) →
    (∀ d z : ℝ, Irr d → z ≤ 1 → P.Fine d z k) → (P.sec k).N + (P.sec k).M = K →
    κ / 16 ^ K = k → rankOk (P.sec k).N (P.bases k) R = true →
    farGrow (P.sec k) L R κ den g b₀ a b cv cw c1 c2 c3 = true →
    ∀ F : ℝ → ℝ, (∀ t : ℝ, 0 < t → IsLim P K κ F t) →
      ∀ n : ℕ, ∃ C, ∀ t : ℝ, 8 < t → |theta^[n] F t| ≤ C * t ^ ((g : ℝ) / den) := by
  intro L secs P₀ P P' k K D R κ den g b₀ a b cv cw c1 c2 c3 hs hs' hb hf hK hk hr hc
  have h : Context P k K R κ D := ⟨hs, hs', rfl, rfl, hb, hf, hK, hk, hr⟩
  exact numerator_grow h a b cv cw c1 c2 c3 hc

end

end QED.FourLoop.Ends

end
