/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.MetricSlope
public import QED.FourLoop.SetThree.ShareHalves
public import QED.FourLoop.SetThree.CounterVertexInner
import Mathlib.Tactic.LinearCombination

/-!
# The readings of single graphs with metric photons

* `Units X c Φ q w`: in units of the electron mass the photon function `Φ` is `q` times the
  superposition `photonOf w`.
* `shell_units`, `rest_units`: the readings of one graph with metric photons are the constant
  `unitC` times integrals over the shifted contour in units of the mass.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology Set
open QED.WickModel QED.OrderNine QED.Dirac QED.ThreeLoopE QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV slashV)
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id)
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.RepsIntBB (cv)
open QED.ChainProof.SetEFixed (VertexFun)
open QED.ChainProof.SetECtProj
open QED.ThreeLoopD.SetDTrace
open QED.TwoLoop.PauliZero (restMomentum)
open QED.GradedProof.X1D (pairY)
open QED.FourLoop.Rows QED.FourLoop.Rows.Step

namespace QED.FourLoop.SetThree

variable {X : Params} {c : ℝ}

/-- In units of the electron mass, the photon function `Φ` is `q` times `photonOf w`. -/
structure Units (X : Params) (c : ℝ) (Φ : ℝ → ℂ → ℂ) (q : ℂ) (w : ℝ → ℝ) : Prop where
  decays : (PhotonFun.scalar Φ).Decays ((X.mγ / 2) ^ 2)
  weight : PhotonWeight c w
  ne : q ≠ 0
  eq : ∀ z : ℂ, -c < z.re → Φ 0 ((X.m : ℂ) ^ 2 * z) = q * photonOf w z

/-- The constant of a graph with metric photons with the factors `q`. -/
noncomputable def unitC (X : Params) {n : ℕ} (q : Fin n → ℂ) : ℂ :=
  I ^ n * ((X.m : ℂ) ^ (4 * n) * (Mixed.norm n * (∏ s, q s) / 4))

section General

variable {x : LineGraph} {Φ : Fin x.c → ℝ → ℂ → ℂ} {q : Fin x.c → ℂ} {w : Fin x.c → ℝ → ℝ}
  {β : Fin x.c → ℝ}

theorem one_sub_slash : 1 - slash (restMomentum 1) = 1 + gamma 0 := by
  have : slash (restMomentum 1) = -gamma 0 := by
    simp [slash, restMomentum, Minkowski.lower, Fin.sum_univ_four, Minkowski.metric]
  rw [this, sub_neg_eq_add]

/-- The shell part of the integrand in units of the mass. -/
theorem shellPart_ker (hm : X.m ≠ 0) (E : Ct) (k : Fin x.c → Fin 4 → ℂ) (z : ℝ) :
    shellPart (fun p => x.ker X E (fun s => .scalar (Φ s)) 0 (fun s => (X.m : ℂ) • -k s) p p 0) z =
      Mixed.norm x.c * (∏ s, Φ s 0 ((X.m : ℂ) ^ 2 * dotV (k s) (k s))) / 4 *
        ((1 + gamma 0) * x.lineSum X E (shellU X.m z) k 0).trace := by
  have hm' : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  have hu : cv (restMomentum (-z)) = (X.m : ℂ) • shellU X.m z := by
    funext μ
    fin_cases μ <;> simp [cv, restMomentum, shellU, sdUnitRestMomentum]
    field_simp
  rw [shellPart, one_sub_slash, x.ker_wordU X hm E Φ k hu, mul_smul_comm, trace_smul, smul_eq_mul]
  ring

/-- The limit of a graph near rest and its readings, as integrals over the shifted contour. -/
private theorem shell_raw (h : Physical X) (hx : x.Fit)
    (hΦ : ∀ s, (PhotonFun.scalar (Φ s)).Decays ((X.mγ / 2) ^ 2))
    (hβ : LowShift (X.mγ / 2 / X.m) β) (E : Ct) :
    let K := fun ℓ p => x.ker X E (fun s => .scalar (Φ s)) 0 (lowPt X.m β ℓ) p p 0
    Integrable (fun ℓ => shellPart (K ℓ) (-X.m)) ∧
      Integrable (fun ℓ => deriv (shellPart (K ℓ)) (-X.m)) ∧
        ShellReading X.m (fun ε p => x.amp X E (fun s => .scalar (Φ s)) ε p p 0)
          (I ^ x.c * ∫ ℓ, shellPart (K ℓ) (-X.m))
            (I ^ x.c * ∫ ℓ, deriv (shellPart (K ℓ)) (-X.m)) := by
  intro K
  let T : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ := fun p => Matrix.of fun s t =>
    I ^ x.c * ∫ ℓ, K ℓ p s t
  have hc : Continuous fun p : Fin 4 → ℝ => (pairY p p : Ext) :=
    continuous_pi fun i => by fin_cases i <;> exact continuous_id
  have hT : ∀ᶠ p in 𝓝 (restMomentum X.m), ∀ s t, Tendsto (fun ε =>
      x.amp X E (fun s => .scalar (Φ s)) ε p p 0 s t) (𝓝[>] 0) (𝓝 (T p s t)) := by
    filter_upwards [(hc.tendsto (restMomentum X.m)).eventually
      (x.tendsto_low hx h.hm hΦ hβ E)] with p hp s t
    exact (hp 0 s t).2
  obtain ⟨h1, h2, h3, h4⟩ := x.shell_low hx h.hm hΦ hβ E 0 hT
  refine ⟨h1, h3, shellPart T, ?_, h2, h4⟩
  have hr : Tendsto (fun z : ℝ => restMomentum (-z)) (𝓝 (-X.m)) (𝓝 (restMomentum X.m)) := by
    have h0 : Continuous fun z : ℝ => restMomentum (-z) := by
      refine continuous_pi fun ν => ?_
      fin_cases ν <;> simp [restMomentum] <;> fun_prop
    simpa only [neg_neg] using h0.tendsto (-X.m)
  filter_upwards [hr.eventually hT] with z hz
  simp only [shellPart_sum]
  exact tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun t _ => (hz t s).const_mul _

/-- An integral over the contour in units of the mass. -/
private theorem integral_core (h : Physical X) (hu : ∀ s, Units X c (Φ s) (q s) (w s))
    (hc : (X.mγ / 2 / X.m) ^ 2 < c) (hβ : LowShift (X.mγ / 2 / X.m) β)
    {F : (Fin x.c → Fin 4 → ℂ) → ℂ} {f : (Fin x.c → Fin 4 → ℂ) → ℂ}
    (hF : ∀ᵐ ℓ, F (fun s => (X.m : ℂ) • -shiftPt I β ℓ s) =
      Mixed.norm x.c * (∏ s, Φ s 0 ((X.m : ℂ) ^ 2 *
        dotV (shiftPt I β ℓ s) (shiftPt I β ℓ s))) / 4 * f (shiftPt I β ℓ))
    (hi : Integrable fun ℓ => F (lowPt X.m β ℓ)) :
    Integrable (fun ℓ => (∏ s, photonOf (w s) (dotV (shiftPt I β ℓ s) (shiftPt I β ℓ s))) *
        f (shiftPt I β ℓ)) ∧
      I ^ x.c * ∫ ℓ, F (lowPt X.m β ℓ) = unitC X q *
        ∫ ℓ, (∏ s, photonOf (w s) (dotV (shiftPt I β ℓ s) (shiftPt I β ℓ s))) *
          f (shiftPt I β ℓ) := by
  obtain ⟨h1, h2⟩ := integral_units h.hm β F
  have hn : (Mixed.norm x.c * (∏ s, q s) / 4 : ℂ) ≠ 0 := by
    refine div_ne_zero (mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun s _ => (hu s).ne))
      (by norm_num)
    rw [Mixed.norm]
    exact inv_ne_zero (ofReal_ne_zero.2 (by positivity))
  have e : ∀ᵐ ℓ, F (fun s => (X.m : ℂ) • -shiftPt I β ℓ s) =
      (Mixed.norm x.c * (∏ s, q s) / 4) *
        ((∏ s, photonOf (w s) (dotV (shiftPt I β ℓ s) (shiftPt I β ℓ s))) *
          f (shiftPt I β ℓ)) := by
    filter_upwards [hF] with ℓ hℓ
    have hp (s : Fin x.c) := (hu s).eq _ (contour_re hβ hc ℓ s)
    simp only [hℓ, hp, Finset.prod_mul_distrib]
    ring
  refine ⟨(((h1 hi).congr e).const_mul (Mixed.norm x.c * (∏ s, q s) / 4)⁻¹).congr
    (.of_forall fun ℓ => inv_mul_cancel_left₀ hn _), ?_⟩
  rw [h2, integral_congr_ae e, integral_const_mul, unitC]
  ring

/-- **The readings of a graph at the mass shell** in units of the mass. The functions `f` and `g`
are the trace of the open line at rest and its derivative. -/
theorem shell_units (h : Physical X) (hx : x.Fit) (hu : ∀ s, Units X c (Φ s) (q s) (w s))
    (hc : (X.mγ / 2 / X.m) ^ 2 < c) (hβ : LowShift (X.mγ / 2 / X.m) β) (E : Ct)
    {f g : (Fin x.c → Fin 4 → ℂ) → ℂ}
    (hf : ∀ᵐ ℓ, ((1 + gamma 0) * x.lineSum X E sdUnitRestMomentum (shiftPt I β ℓ) 0).trace =
        f (shiftPt I β ℓ) ∧
      HasDerivAt (fun z => ((1 + gamma 0) * x.lineSum X E (shellU X.m z)
        (shiftPt I β ℓ) 0).trace) (g (shiftPt I β ℓ)) (-X.m)) :
    Integrable (fun ℓ => (∏ s, photonOf (w s) (dotV (shiftPt I β ℓ s) (shiftPt I β ℓ s))) *
        f (shiftPt I β ℓ)) ∧
      Integrable (fun ℓ => (∏ s, photonOf (w s) (dotV (shiftPt I β ℓ s) (shiftPt I β ℓ s))) *
        g (shiftPt I β ℓ)) ∧
      ShellReading X.m (fun ε p => x.amp X E (fun s => .scalar (Φ s)) ε p p 0)
        (unitC X q * ∫ ℓ, (∏ s, photonOf (w s) (dotV (shiftPt I β ℓ s) (shiftPt I β ℓ s))) *
          f (shiftPt I β ℓ))
        (unitC X q * ∫ ℓ, (∏ s, photonOf (w s) (dotV (shiftPt I β ℓ s) (shiftPt I β ℓ s))) *
          g (shiftPt I β ℓ)) := by
  obtain ⟨i1, i2, r⟩ := shell_raw h hx (fun s => (hu s).decays) hβ E
  have hm := h.hm.ne'
  obtain ⟨a1, a2⟩ := integral_core h hu hc hβ (f := f)
    (F := fun v => shellPart (fun p => x.ker X E (fun s => .scalar (Φ s)) 0 v p p 0) (-X.m))
    (hf.mono fun ℓ hℓ => by rw [shellPart_ker hm, shellU_neg hm, hℓ.1]) i1
  obtain ⟨b1, b2⟩ := integral_core h hu hc hβ (f := g)
    (F := fun v => deriv (shellPart fun p => x.ker X E (fun s => .scalar (Φ s)) 0 v p p 0) (-X.m))
    (hf.mono fun ℓ hℓ => by
      rw [funext (shellPart_ker (Φ := Φ) hm E (shiftPt I β ℓ))]
      exact (hℓ.2.const_mul _).deriv) i2
  exact ⟨a1, b1, a2 ▸ b2 ▸ r⟩

/-- **The charge of a graph at rest** in units of the mass. -/
theorem rest_units (h : Physical X) (hx : x.Fit) (hu : ∀ s, Units X c (Φ s) (q s) (w s))
    (hc : (X.mγ / 2 / X.m) ^ 2 < c) (hβ : LowShift (X.mγ / 2 / X.m) β) (E : Ct)
    {f : (Fin x.c → Fin 4 → ℂ) → ℂ}
    (hf : ∀ᵐ ℓ, ((1 + gamma 0) * x.lineSum X E sdUnitRestMomentum (shiftPt I β ℓ) 0).trace =
      f (shiftPt I β ℓ)) :
    Integrable (fun ℓ => (∏ s, photonOf (w s) (dotV (shiftPt I β ℓ s) (shiftPt I β ℓ s))) *
        f (shiftPt I β ℓ)) ∧
      RestReading X.m (x.amp X E fun s => .scalar (Φ s))
        (unitC X q * ∫ ℓ, (∏ s, photonOf (w s) (dotV (shiftPt I β ℓ s) (shiftPt I β ℓ s))) *
          f (shiftPt I β ℓ)) := by
  obtain ⟨i1, -, t, r1, r2, -⟩ := shell_raw h hx (fun s => (hu s).decays) hβ E
  have hm := h.hm.ne'
  obtain ⟨a1, a2⟩ := integral_core h hu hc hβ (f := f)
    (F := fun v => shellPart (fun p => x.ker X E (fun s => .scalar (Φ s)) 0 v p p 0) (-X.m))
    (hf.mono fun ℓ hℓ => by rw [shellPart_ker hm, shellU_neg hm, hℓ]) i1
  refine ⟨a1, ?_⟩
  have := r1.self_of_nhds
  rw [r2, a2] at this
  simpa only [RestReading, shellPart, one_sub_slash, neg_neg] using this

end General

end QED.FourLoop.SetThree

end
