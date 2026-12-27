/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtProjGraph
public import QED.GradedProof.X0Sep

/-!
# The projection of a finite sum of rational integrands

`Integrand`: the entries of a vertex function as rational functions of the loop momenta, with the
external momenta at rest plus and minus half a transfer along one of the three axes. The number of
loop momenta is arbitrary and may differ between the terms of a sum.

`linkProj_sum`: let the vertex function `X ε` be, at these momenta, for small transfers and small
`ε > 0`, a finite sum of energy-first integrals of such integrands, with coefficients
`c k + ε * r k`, and let `V` be its limit near rest. Then the projection
`linkProj m V` is the sum of the absolutely convergent integrals of the projected integrands over
the shifted contours. The first derivative in the transfer, which the projection contains, is
under the integral.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Matrix
open QED.Integration.ThreeLoop (rotRect integral_eq_rotate one_add_mem_rotRect)
open QED.TwoLoop (jointEnergyFirstIntegral jointEnergyFirstIntegrable)
open QED.TwoLoop.JointIntegralInvariance (joinMomenta)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetECtProj
open QED.ChainProof.SetEFixed (EntryLim VertexFun)

namespace QED.FourLoop.Ring

/-- Both stages of the energy-first integral exist on the real contour, for `0 < ε ≤ 1`. -/
theorem _root_.QED.ChainProof.SetECtProj.ShiftBound.integrable {L : ℕ}
    {G : ℝ → (Fin L → Fin 4 → ℂ) → ℂ} {b : Fin L → ℝ} (H : ShiftBound G b) {ε : ℝ} (hε : 0 < ε)
    (h1 : ε ≤ 1) : jointEnergyFirstIntegrable L fun ℓ => G ε fun s μ => ((ℓ s μ : ℝ) : ℂ) := by
  have mem : (1 + I : ℂ) ∈ rotRect 2 := by
    simpa using one_add_mem_rotRect (h := 2) zero_le_one one_le_two
  have mem1 : (1 : ℂ) ∈ rotRect 2 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  have hc (z) (hz : z ∈ rotRect 2) : Continuous fun ℓ => G ε (shiftPt z b ℓ) :=
    continuous_iff_continuousAt.2 fun ℓ => (H.diff₁ ε hε z hz ℓ).continuousAt.comp
      (continuous_shiftPt _ b).continuousAt
  obtain ⟨g, hg, hg1, -⟩ := H.bound
  have hi : Integrable fun ℓ => G ε (shiftPt (1 + I) b ℓ) :=
    hg.mono' (hc _ mem).aestronglyMeasurable (.of_forall (hg1 ε hε h1))
  have shift (v : Fin L → Fin 3 → ℝ) (τ : Fin L → ℝ) :
      (G ε fun s μ => ((joinMomenta (τ + b) v s μ : ℝ) : ℂ)) =
        G ε (shiftPt 1 b (joinMomenta τ v)) := by rw [shiftPt_one]
  constructor
  · intro v
    obtain ⟨g', hg', hb'⟩ := H.bound₁ ε hε v
    have h2 : Integrable fun τ => G ε (shiftPt 1 b (joinMomenta τ v)) :=
      hg'.mono' ((hc 1 mem1).comp (continuous_joinMomenta_left v)).aestronglyMeasurable
        (.of_forall (hb' 1 mem1))
    have h3 := h2.comp_sub_right b
    refine h3.congr (.of_forall fun τ => ?_)
    simp only
    rw [← shift, sub_add_cancel]
    rfl
  · refine ((integrable_join hi).integral_prod_left.const_mul ((1 + I) ^ L)).congr
      (.of_forall fun v => ?_)
    obtain ⟨g', hg', hb'⟩ := H.bound₁ ε hε v
    have h := integral_eq_rotate (f := fun z τ => G ε (shiftPt z b (joinMomenta τ v)))
      (fun z τ r _ => by rw [shiftPt_smul]) two_pos hg' hb'
      (fun τ z hz => (H.diff₁ ε hε z hz _).comp z (f := fun z => shiftPt z b (joinMomenta τ v))
        (differentiable_shiftPt b _ _))
      (fun z hz => ((hc z hz).comp (continuous_joinMomenta_left v)).aestronglyMeasurable)
      one_pos one_lt_two
    simp only
    refine Eq.trans ?_ (integral_add_right_eq_self
      (fun τ => G ε fun s μ => ((joinMomenta τ v s μ : ℝ) : ℂ)) b)
    simp only [shift]
    simpa using h.symm

/-- The entries of a vertex function as rational functions of `L` loop momenta: `num a μ i j` over
the product of the denominators of `lines`, at the transfer along the axis `a`. -/
structure Integrand where
  L : ℕ
  ι : Type
  [fin : Fintype ι]
  lines : ProjLines L ι
  deg : ι → ℕ
  num : Fin 3 → Fin 4 → Fin 4 → Fin 4 → ℂ → (Fin L → Fin 4 → ℂ) → ℂ
  numer : ∀ a μ i j, lines.Numer a (num a μ i j) deg
  power : lines.PowerCount deg

namespace Integrand

attribute [instance] Integrand.fin

variable (F : Integrand)

/-- The entry `μ i j` at the transfer `t` along the axis `a`. -/
noncomputable def entry (a : Fin 3) (μ i j : Fin 4) (ε : ℝ) (t : ℂ) (w : Fin F.L → Fin 4 → ℂ) : ℂ :=
  F.lines.ratF a (F.num a μ i j) ε t w

/-- The entries at zero transfer and `m` times their derivatives in the transfer. -/
noncomputable def vec (m : ℝ) (w : Fin F.L → Fin 4 → ℂ) : ProjIx → ℂ :=
  Sum.elim (fun k => F.entry 0 k.1 k.2.1 k.2.2 0 0 w)
    fun k => m * F.lines.dratF k.1 (F.num k.1 k.2.1 k.2.2.1 k.2.2.2) w

/-- **The projected integrand** at `ε = 0` and complex loop momenta. -/
noncomputable def proj (m : ℝ) (w : Fin F.L → Fin 4 → ℂ) : ℂ := seLin (F.vec m w)

variable {F} {m : ℝ} {b : Fin F.L → ℝ}

theorem integrable_vec (hb : F.lines.Gap b) (k : ProjIx) :
    Integrable fun ℓ => F.vec m (shiftPt I b ℓ) k := by
  rcases k with ⟨μ, i, j⟩ | ⟨a, μ, i, j⟩
  · exact (ProjLines.hasDerivAt_ratF (F.numer 0 μ i j) F.power hb).1
  · exact (ProjLines.hasDerivAt_ratF (F.numer a μ i j) F.power hb).2.1.const_mul _

theorem integrable_proj (hb : F.lines.Gap b) : Integrable fun ℓ => F.proj m (shiftPt I b ℓ) := by
  simp only [proj, seLin_eq_sum (F.vec _ _)]
  exact integrable_finsetSum _ fun k _ => (integrable_vec hb k).mul_const _

end Integrand

/-- The energy-first integral of an entry exists for small transfers and `0 < ε ≤ 1`. -/
theorem Integrand.eventually_integrable (F : Integrand) {b : Fin F.L → ℝ} (hb : F.lines.Gap b)
    (a : Fin 3) : ∀ᶠ t : ℝ in 𝓝 0, ∀ μ i j, ∀ ε, 0 < ε → ε ≤ 1 →
      jointEnergyFirstIntegrable F.L fun ℓ => F.entry a μ i j ε t fun s ν => (ℓ s ν : ℂ) := by
  refine eventually_all.2 fun μ => eventually_all.2 fun i => eventually_all.2 fun j => ?_
  obtain ⟨δ, hδ, -, h⟩ := ProjLines.shiftBound_ratF (F.numer a μ i j) F.power hb
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ] with t ht ε hε h1
  exact (h t (by simpa using ht)).integrable hε h1

/-- **The projection of the limit of a finite sum.** The coefficients are `c k + ε * r k`, and the
part with `r` does not contribute. -/
theorem linkProj_sum {m : ℝ} {κ : Type*} (T : Finset κ) (c r : κ → ℂ) (F : κ → Integrand)
    {b : ∀ k, Fin (F k).L → ℝ} (hb : ∀ k, (F k).lines.Gap (b k)) {X : ℝ → VertexFun}
    (hX : ∀ a : Fin 3, ∀ᶠ t : ℝ in 𝓝 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ μ i j,
      X ε (restMomentum m + (t / 2) • axis a) (restMomentum m - (t / 2) • axis a) μ i j =
        ∑ k ∈ T, (c k + ε * r k) * jointEnergyFirstIntegral (F k).L fun ℓ =>
          (F k).entry a μ i j ε t fun s ν => (ℓ s ν : ℂ))
    {V : VertexFun}
    (hV : ∀ᶠ x in 𝓝 (restMomentum m, restMomentum m), EntryLim X x.1 x.2 (V x.1 x.2)) :
    linkProj m V = ∑ k ∈ T, c k * (I ^ (F k).L * ∫ ℓ, (F k).proj m (shiftPt I (b k) ℓ)) := by
  have key (a : Fin 3) : ∀ᶠ t : ℝ in 𝓝 0, ∀ μ i j,
      V (restMomentum m + (t / 2) • axis a) (restMomentum m - (t / 2) • axis a) μ i j =
        ∑ k ∈ T, c k * (I ^ (F k).L * ∫ ℓ, (F k).entry a μ i j 0 t (shiftPt I (b k) ℓ)) := by
    have hc : Tendsto (fun t : ℝ => (restMomentum m + (t / 2) • axis a,
        restMomentum m - (t / 2) • axis a)) (𝓝 0) (𝓝 (restMomentum m, restMomentum m)) := by
      have : Continuous fun t : ℝ => (restMomentum m + (t / 2) • axis a,
        restMomentum m - (t / 2) • axis a) := by fun_prop
      simpa using this.tendsto 0
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ μ i j, ∀ k ∈ T, _ := eventually_all.2 fun μ =>
      eventually_all.2 fun i => eventually_all.2 fun j => (Finset.eventually_all T).2 fun k _ =>
        ProjLines.tendsto_ratF ((F k).numer a μ i j) (F k).power (hb k)
    have h0 (k) : Tendsto (fun ε : ℝ => c k + ε * r k) (𝓝[>] 0) (𝓝 (c k)) := by
      have : Continuous fun ε : ℝ => c k + ε * r k := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [hc.eventually hV, h1, hX a] with t h2 h3 h4 μ i j
    refine tendsto_nhds_unique (h2 μ i j)
      ((tendsto_finsetSum T fun k hk => (h0 k).mul (h3 μ i j k hk)).congr' ?_)
    filter_upwards [h4] with ε hε
    exact (hε μ i j).symm
  have e : ∑ k ∈ T, c k * (I ^ (F k).L * ∫ ℓ, (F k).proj m (shiftPt I (b k) ℓ)) =
      seLin (∑ k ∈ T, (c k * I ^ (F k).L) • fun x => ∫ ℓ, (F k).vec m (shiftPt I (b k) ℓ) x) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, seLin_integral fun x => Integrand.integrable_vec (hb k) x, smul_eq_mul, mul_assoc]
    rfl
  rw [e]
  refine linkProj_eq_seLin (fun μ i j => ?_) fun a μ i j => ?_
  · have h := (key 0).self_of_nhds μ i j
    simpa [Integrand.vec, Finset.sum_apply, mul_assoc] using h
  · have h := (HasDerivAt.fun_sum fun k (_ : k ∈ T) =>
      ((ProjLines.hasDerivAt_ratF ((F k).numer a μ i j) (F k).power (hb k)).2.2.const_mul
        (I ^ (F k).L)).const_mul (c k)).congr_of_eventuallyEq ((key a).mono fun t ht => ht μ i j)
    rw [h.deriv, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Integrand.vec, Pi.smul_apply, Sum.elim_inr, smul_eq_mul, integral_const_mul]
    ring

end QED.FourLoop.Ring

end
