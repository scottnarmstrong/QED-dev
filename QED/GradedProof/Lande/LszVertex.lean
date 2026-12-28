/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.IsLSZResponseMomentThrough
public import QED.GradedProof.Lande.Reduction
public import QED.GradedProof.Lande.VertexMoment
public import QED.GradedProof.Lande.VertexThrough

/-!
# The LSZ amplitude and the 1PI vertex have the same magnetic moment

`isLSZResponseMomentThrough_iff_vertex`: for the electron theory renormalized through order
`e^(2b)`, `2 ≤ b ≤ 4`, and `L ≤ b` loops, `μ` is the magnetic moment of the LSZ amplitude through
`L` loops if and only if it is the magnetic moment of the renormalized 1PI vertex.

The insertions on the fermion legs vanish on shell; the vacuum-polarization chain on the external
photon is `o(q)`, because each vacuum polarization is.
-/

@[expose] public section

open Matrix Complex Filter Topology Asymptotics
open QED.WickModel (Params IsOnePI)
open QED.Graded QED.OneLoop
open QED.OrderNine (Ct flavors Regulated)
open QED.PowerCounting (vertex0)

namespace QED.GradedProof.Lande

variable {P : Params} {D : Ct} {b L : ℕ}

/-- The magnetic component of the 1PI vertex of order `K` at the Breit pair. -/
noncomputable def magneticVertex (P : Params) (D : Ct) (K : ℕ) (q : ℝ) : ℂ :=
  Dirac.bar (Dirac.spinor P.m (breitOut P.m q) 0) ⬝ᵥ
    (breitVertex P D K q 2 *ᵥ Dirac.spinor P.m (breitIn P.m q) 0)

/-- The magnetic component of the LSZ amplitude of order `K` at the Breit pair. -/
noncomputable def magneticLSZ (P : Params) (D : Ct) (K : ℕ) (q : ℝ) : ℂ :=
  (1 / I) * (Dirac.bar (Dirac.spinor P.m (breitOut P.m q) 0) ⬝ᵥ
    (chainAt P D K (breitOut P.m q) (breitIn P.m q) 2 *ᵥ Dirac.spinor P.m (breitIn P.m q) 0))

/-- The vertex moment is a statement on the asymptotics of the magnetic component. -/
theorem isVertexResponseMomentThrough_iff (hp : Regulated P) (hd : OrderNine.lower P D)
    (hL : L ≤ 4) {μ : ℝ} :
    IsVertexResponseMomentThrough P (flavors P) D L μ ↔
      (fun q : ℝ => ∑ j ∈ Finset.range (L + 1), magneticVertex P D (2 * j + 1) q -
        2 * I * P.m * μ * q) =o[𝓝[>] 0] fun q : ℝ => q := by
  have hm := hp.hm
  have hlim (j : ℕ) (hj : j ≤ L) (q : ℝ) :=
    isFamilyVertexLimit_breitVertex hp hd (K := 2 * j + 1) (by omega) q
  constructor
  · intro h
    refine isLittleO_iff.2 fun c hc => ?_
    obtain ⟨δ, hδ, H⟩ := h c hc
    filter_upwards [Ioo_mem_nhdsGT hδ] with q hq
    obtain ⟨V, hV, hb⟩ := H q (breitOut P.m q) (breitIn P.m q) (dot_breitOut q) (dot_breitIn q)
      (breitOut_zero_pos hm q) (breitIn_zero_pos hm q) hq.1 hq.2 rfl rfl rfl rfl rfl rfl
    have e : ∑ j ∈ Finset.range (L + 1), magneticVertex P D (2 * j + 1) q =
        ∑ j ∈ Finset.range (L + 1), Dirac.bar (Dirac.spinor P.m (breitOut P.m q) 0) ⬝ᵥ
          (V j 2 *ᵥ Dirac.spinor P.m (breitIn P.m q) 0) :=
      Finset.sum_congr rfl fun j hj => by
        have hj' : j ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have : V j = breitVertex P D (2 * j + 1) q := funext fun μ => Matrix.ext fun a b =>
          tendsto_nhds_unique (hV j hj' μ a b) (hlim j hj' q μ a b)
        rw [this, magneticVertex]
    rw [e, Real.norm_of_nonneg hq.1.le]
    exact hb
  · intro h c hc
    obtain ⟨δ, hδ, H⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : ℝ))).1 (isLittleO_iff.1 h hc)
    refine ⟨δ, hδ, fun q p' p hp' hpp hp0' hp0 hq hqδ h1' h1 h2' h2 h3' h3 => ?_⟩
    obtain ⟨rfl, rfl⟩ := eq_breit q hp' hpp hp0' hp0 h1' h1 h2' h2 h3' h3
    refine ⟨fun j => breitVertex P D (2 * j + 1) q, fun j hj => hlim j hj q, ?_⟩
    have hb := H ⟨hq, hqδ⟩
    rw [Set.mem_ofPred_eq, Real.norm_of_nonneg hq.le] at hb
    exact hb

/-- The LSZ moment is a statement on the asymptotics of the magnetic component. -/
theorem isLSZResponseMomentThrough_iff (hp : Regulated P)
    (hD : IsRenormalizedThrough P (flavors P) D leptonRep b) (h2 : 2 ≤ b) (hb : b ≤ 4)
    (hL : L ≤ b) {μ : ℝ} :
    IsLSZResponseMomentThrough P (flavors P) D L μ ↔
      (fun q : ℝ => ∑ j ∈ Finset.range (L + 1), magneticLSZ P D (2 * j + 1) q -
        2 * I * P.m * μ * q) =o[𝓝[>] 0] fun q : ℝ => q := by
  have hm := hp.hm
  have hlim (j : ℕ) (hj : j ≤ L) (q : ℝ) :=
    isLSZAmplitudePart_chain hp hD h2 hb (dot_breitOut (m := P.m) q) (dot_breitIn q)
      (by rw [dot_breit_sub]; positivity) (K := 2 * j + 1) (by omega)
  constructor
  · intro h
    refine isLittleO_iff.2 fun c hc => ?_
    obtain ⟨δ, hδ, H⟩ := h c hc
    filter_upwards [Ioo_mem_nhdsGT hδ] with q hq
    obtain ⟨M, hM, hb⟩ := H q (breitOut P.m q) (breitIn P.m q) (dot_breitOut q) (dot_breitIn q)
      (breitOut_zero_pos hm q) (breitIn_zero_pos hm q) hq.1 hq.2 rfl rfl rfl rfl rfl rfl
    have e : ∑ j ∈ Finset.range (L + 1), magneticLSZ P D (2 * j + 1) q =
        ∑ j ∈ Finset.range (L + 1), M j 0 0 2 :=
      Finset.sum_congr rfl fun j hj => by
        have hj' : j ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [X1.eq_of_isLSZAmplitudePart (Φ := flavors P) hm.ne' (dot_breitOut q) (dot_breitIn q)
          (hM j hj') (hlim j hj' q), magneticLSZ]
    rw [e, Real.norm_of_nonneg hq.1.le]
    exact hb
  · intro h c hc
    obtain ⟨δ, hδ, H⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : ℝ))).1 (isLittleO_iff.1 h hc)
    refine ⟨δ, hδ, fun q p' p hp' hpp hp0' hp0 hq hqδ h1' h1 h2' h2 h3' h3 => ?_⟩
    obtain ⟨rfl, rfl⟩ := eq_breit q hp' hpp hp0' hp0 h1' h1 h2' h2 h3' h3
    refine ⟨_, fun j hj => hlim j hj q, ?_⟩
    have hb := H ⟨hq, hqδ⟩
    rw [Set.mem_ofPred_eq, Real.norm_of_nonneg hq.le] at hb
    exact hb

/-- The photon-leg insertion of every order is `o(q)` in the Breit frame. -/
theorem photonAt_breit_isLittleO (hp : Regulated P)
    (hD : IsRenormalizedThrough P (flavors P) D leptonRep b) {K : ℕ} (hK : K ≤ 2 * b + 1)
    (ν μ : Fin 4) :
    (fun q : ℝ => photonAt P D K (breitOut P.m q - breitIn P.m q) ν μ) =o[𝓝[>] 0]
      fun q : ℝ => q := by
  set d : ℝ → Fin 4 → ℝ := fun q => breitOut P.m q - breitIn P.m q with hd
  have hdq (q : ℝ) : d q = q • ![0, 1, 0, 0] := by
    ext i
    fin_cases i <;> simp [hd, breitOut, breitIn]
  have hd0 : Tendsto d (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous d := continuous_breitOut.sub continuous_breitIn
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [hdq 0, zero_smul] at this
  have hO : d =O[𝓝[>] 0] fun q : ℝ => q :=
    IsBigO.of_bound ‖(![0, 1, 0, 0] : Fin 4 → ℝ)‖ (Eventually.of_forall fun q => by
      rw [hdq, norm_smul, mul_comm])
  have h00 : 0 ≤ Minkowski.dot (0 : Fin 4 → ℝ) 0 := by simp [Minkowski.dot_eq]
  refine IsLittleO.fun_sum fun ρ _ => ?_
  have h1 : (fun q => photonPropagator P.mγ P.Λ 0 (d q) ν ρ) =O[𝓝[>] 0] fun _ => (1 : ℝ) :=
    ((X2.continuousAt_photonPropagator_spacelike h00 hp.hγ hp.hΛ ν ρ).tendsto.comp hd0).isBigO_one ℝ
  have h2 : (fun q => vacuumAt P D K (d q) μ ρ) =o[𝓝[>] 0] fun q : ℝ => q :=
    ((vacuumAt_isLittleO hp hD hK μ ρ).comp_tendsto hd0).trans_isBigO hO
  simpa using h1.mul_isLittleO h2

/-- **The photon chain changes the magnetic component by `o(q)`.** -/
theorem magneticLSZ_sub_magneticVertex (hp : Regulated P)
    (hD : IsRenormalizedThrough P (flavors P) D leptonRep b) (h2 : 2 ≤ b) (hb : b ≤ 4) {K : ℕ}
    (hK : K ≤ 2 * b + 1) :
    (fun q : ℝ => magneticLSZ P D K q - magneticVertex P D K q) =o[𝓝[>] 0] fun q : ℝ => q := by
  set w : ℝ → Fin 4 → ℂ := fun q => Dirac.bar (Dirac.spinor P.m (breitOut P.m q) 0) with hw
  set u : ℝ → Fin 4 → ℂ := fun q => Dirac.spinor P.m (breitIn P.m q) 0 with hu
  set A : ℕ → Fin 4 → ℝ → ℂ := fun i ν q =>
    w q ⬝ᵥ (chainAt P D i (breitOut P.m q) (breitIn P.m q) ν *ᵥ u q) with hA
  have e (q : ℝ) : magneticLSZ P D K q - magneticVertex P D K q =
      (1 / I) * ∑ i : Fin K, ∑ ν,
        photonAt P D (K - i) (breitOut P.m q - breitIn P.m q) ν 2 * A i ν q := by
    have h : chainAt P D K (breitOut P.m q) (breitIn P.m q) 2 =
        I • breitVertex P D K q 2 + ∑ i : Fin K, ∑ ν,
          photonAt P D (K - i) (breitOut P.m q - breitIn P.m q) ν 2 •
            chainAt P D i (breitOut P.m q) (breitIn P.m q) ν := by
      rw [chainAt, solvePhoton]
      rfl
    rw [magneticLSZ, magneticVertex, h, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      smul_eq_mul, mul_add, ← mul_assoc, one_div_mul_cancel I_ne_zero, one_mul, add_sub_cancel_left]
    simp only [hA, hw, hu, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hbd (i : ℕ) (hi : i ≤ 2 * b + 1) (ν : Fin 4) : A i ν =O[𝓝[>] 0] fun _ => (1 : ℝ) := by
    have hx : Tendsto (fun q => (breitOut P.m q, breitIn P.m q)) (𝓝 0)
        (𝓝 (breitOut P.m 0, breitIn P.m 0)) :=
      (continuous_breitOut.prodMk continuous_breitIn).tendsto 0
    have hC := (tendsto_chainAt hp hD h2 hb (vertexRegion_breit hp 0)
      (by rw [dot_breit_sub]; positivity) hi ν).comp hx
    have hw0 : Continuous w := by
      have h := continuous_spinor_breitOut hp.hm (m := P.m) 0
      simp only [hw, Dirac.bar]
      fun_prop
    have hu0 := (continuous_spinor_breitIn hp.hm 0).tendsto (0 : ℝ)
    have hT : Tendsto (A i ν) (𝓝 0) (𝓝 (A i ν 0)) := by
      simp only [hA, mulVec, dotProduct]
      exact tendsto_finsetSum _ fun a _ => (tendsto_pi_nhds.1 (hw0.tendsto 0) a).mul
        (tendsto_finsetSum _ fun c _ =>
          (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hC a) c).mul (tendsto_pi_nhds.1 hu0 c))
    exact (hT.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  simp only [e]
  refine IsLittleO.const_mul_left (IsLittleO.fun_sum fun i _ => IsLittleO.fun_sum fun ν _ => ?_) _
  simpa using (photonAt_breit_isLittleO hp hD ((Nat.sub_le K i).trans hK) ν 2).mul_isBigO
    (hbd i (i.2.le.trans hK) ν)

/-- **The LSZ amplitude and the renormalized 1PI vertex have the same magnetic moment**, at every
number `L ≤ b` of loops, for the electron theory renormalized through order `e^(2b)`,
`2 ≤ b ≤ 4`. -/
theorem isLSZResponseMomentThrough_iff_vertex (hp : Regulated P)
    (hD : IsRenormalizedThrough P (flavors P) D leptonRep b) (h2 : 2 ≤ b) (hb : b ≤ 4)
    (hL : L ≤ b) {μ : ℝ} :
    IsLSZResponseMomentThrough P (flavors P) D L μ ↔
      IsVertexResponseMomentThrough P (flavors P) D L μ := by
  have hd : OrderNine.lower P D := isRenormalizedThrough_mono h2 hD
  rw [isLSZResponseMomentThrough_iff hp hD h2 hb hL,
    isVertexResponseMomentThrough_iff hp hd (hL.trans hb)]
  have h : (fun q : ℝ => ∑ j ∈ Finset.range (L + 1),
      (magneticLSZ P D (2 * j + 1) q - magneticVertex P D (2 * j + 1) q)) =o[𝓝[>] 0]
        fun q : ℝ => q :=
    IsLittleO.fun_sum fun j hj => magneticLSZ_sub_magneticVertex hp hD h2 hb (by
      have := Finset.mem_range.1 hj
      omega)
  constructor
  · intro h1
    refine (h1.sub h).congr_left fun q => ?_
    rw [Finset.sum_sub_distrib]
    ring
  · intro h1
    refine (h1.add h).congr_left fun q => ?_
    rw [Finset.sum_sub_distrib]
    ring

end QED.GradedProof.Lande

end
