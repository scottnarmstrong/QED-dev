/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.PowerCounting.OriginProof
public import QED.FourLoop.PowerCounting.JointVertex
public import QED.FourLoop.PowerCounting.DiskMass
public import QED.GradedProof.X1FLeg
public import QED.GradedProof.X1CCountDysonMat

/-!
# The on-shell limits of the external legs, at every order

For the electron theory renormalized through order `e^(2b)`, `b ≤ 4`:

* `exists_leg_limit`: the fermion-leg insertions `S̃ Σ_K` and `Σ_K S̃`, `K ≤ 2b + 1`, have limits
  on shell, and the limits annihilate the on-shell spinors.
* `vacuumAt_isLittleO`: the vacuum polarization of each order is `o(k)` at `k = 0`: it is
  differentiable there and vanishes on the light cone, which spans.
-/

@[expose] public section

open Matrix Complex Filter Topology
open QED.WickModel (Params IsOnePI)
open QED.Graded QED.OneLoop
open QED.OrderNine (Ct flavors Regulated)
open QED.PowerCounting (Uniform self0 selected0 collar lightRadius)

namespace QED.GradedProof.Lande

open QED.GradedProof.X1C

variable {P : Params} {D : Ct} {b : ℕ}

/-- The self-energy limit is differentiable in the momentum. -/
theorem differentiableAt_self0 (hp : Regulated P) (hd : OrderNine.lower P D) {k : ℕ} (hk : k ≤ 4)
    {p : Fin 4 → ℝ} (h : -(P.m + collar P) ^ 2 < Minkowski.dot p p) (i j : Fin 4) :
    DifferentiableAt ℝ (fun q => self0 P D k q i j) p := by
  have h1 : DifferentiableAt ℝ (fun t : PowerCounting.Joint.Data 1 => self0 P D k (t 0) i j)
      (fun _ => p) := by
    apply PowerCounting.Joint.translate
    unfold self0
    simp only [Matrix.of_apply]
    refine DifferentiableAt.const_mul (PowerCounting.Joint.selected (fun C _ => IsOnePI C) ?_) _
    intro N κ C g hg hc
    exact PowerCounting.Joint.differentiate hp (.of_one hc (by decide))
      (PowerCounting.ninth hd hc (by decide) (g := g) (by omega) _)
      (by simpa using PowerCounting.self_clear hp hc ((PowerCounting.size_le g).trans (by omega)) h)
      (((PowerCounting.Joint.Chart.const p).add (PowerCounting.Joint.Chart.port 0)).self_path) _ _ _
  exact h1.comp (f := fun q : Fin 4 → ℝ => (fun _ => q : PowerCounting.Joint.Data 1)) p
    (differentiableAt_pi.2 fun _ => differentiableAt_id)

/-- The `ε → 0⁺` limit of the order-`K` vacuum polarization. -/
noncomputable def vacuumAt (P : Params) (D : Ct) (K : ℕ) (k : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  (1 / I) * selected0 P D 0 2 (fun C _ => IsOnePI C) K ![] ![] ![k, -k] ![] ![] ![μ, ν]

theorem tendsto_vacuumAt (hp : Regulated P) (hu : Uniform (flavors P) D b) {K : ℕ}
    (hK : K ≤ 2 * b + 1) {k : Fin 4 → ℝ} (h : -(lightRadius P) ^ 2 < Minkowski.dot k k)
    (μ ν : Fin 4) :
    Tendsto (fun ε : ℝ => (1 / I) * onePIPart { P with ε := ε } (flavors P) D 0 2 K ![] ![]
      ![k, -k] ![] ![] ![μ, ν]) (𝓝[>] 0) (𝓝 (vacuumAt P D K k μ ν)) := by
  refine Tendsto.const_mul (1 / I) (PowerCounting.selected_pass (P := P) (D := D)
    (fun C _ => IsOnePI C) (K := K) (po := ![]) (pi := ![]) (q := ![k, -k]) (a := ![]) (b := ![])
    (μ := ![μ, ν]) ?_)
  intro N κ C g hg hc
  exact (PowerCounting.chosen_passage ![] ![] ![μ, ν] hp (.of_one hc (by decide))
    (PowerCounting.sufficient _ _ hu hc (g := g) (.inr (by omega)))
    (PowerCounting.photon_clear hp hc h)).limit

theorem differentiableAt_vacuumAt (hp : Regulated P) (hu : Uniform (flavors P) D b) {K : ℕ}
    (hK : K ≤ 2 * b + 1) {k : Fin 4 → ℝ} (h : -(lightRadius P) ^ 2 < Minkowski.dot k k)
    (μ ν : Fin 4) : DifferentiableAt ℝ (fun q => vacuumAt P D K q μ ν) k := by
  have h1 : DifferentiableAt ℝ (fun t : PowerCounting.Joint.Data 1 => vacuumAt P D K (t 0) μ ν)
      (fun _ => k) := by
    apply PowerCounting.Joint.translate
    unfold vacuumAt
    refine DifferentiableAt.const_mul (PowerCounting.Joint.selected (fun C _ => IsOnePI C) ?_) _
    intro N κ C g hg hc
    exact PowerCounting.Joint.differentiate hp (.of_one hc (by decide))
      (PowerCounting.sufficient _ _ hu hc (g := g) (.inr (by omega)))
      (by simpa using PowerCounting.photon_clear hp hc h)
      (((PowerCounting.Joint.Chart.const k).add (PowerCounting.Joint.Chart.port 0)).photon_path)
      _ _ _
  exact h1.comp (f := fun q : Fin 4 → ℝ => (fun _ => q : PowerCounting.Joint.Data 1)) k
    (differentiableAt_pi.2 fun _ => differentiableAt_id)

/-- On the light cone the vacuum polarization of every order vanishes. -/
theorem vacuumAt_eq_zero (hp : Regulated P) (hD : IsRenormalizedThrough P (flavors P) D leptonRep b)
    {K : ℕ} (hK : K ≤ 2 * b + 1) {k : Fin 4 → ℝ} (h : Minkowski.dot k k = 0) (μ ν : Fin 4) :
    vacuumAt P D K k μ ν = 0 := by
  have hr : -(lightRadius P) ^ 2 < Minkowski.dot k k := by
    have := PowerCounting.radius_pos hp
    rw [h]
    nlinarith
  refine tendsto_nhds_unique (tendsto_vacuumAt hp (PowerCounting.uniform hD _) hK hr μ ν) ?_
  by_cases hK2 : 2 ≤ K ∧ 2 ∣ K
  · obtain ⟨h2, j, rfl⟩ := hK2
    exact (hD.2 j (by omega) (by omega)).2 k h μ ν
  · refine tendsto_const_nhds.congr fun ε => ?_
    rw [countDyson_onePIPart_eq_zero { P with ε := ε } (flavors P) D (by norm_num) (.inr two_pos)
      hK2, mul_zero]

/-- **The vacuum polarization of every order is `o(k)` at `k = 0`.** -/
theorem vacuumAt_isLittleO (hp : Regulated P)
    (hD : IsRenormalizedThrough P (flavors P) D leptonRep b) {K : ℕ} (hK : K ≤ 2 * b + 1)
    (μ ν : Fin 4) : (fun k => vacuumAt P D K k μ ν) =o[𝓝 0] fun k : Fin 4 → ℝ => k := by
  set f := fun k : Fin 4 → ℝ => vacuumAt P D K k μ ν with hf
  have hcone (k : Fin 4 → ℝ) (h : Minkowski.dot k k = 0) : f k = 0 :=
    vacuumAt_eq_zero hp hD hK h μ ν
  have h00 : Minkowski.dot (0 : Fin 4 → ℝ) 0 = 0 := by simp [Minkowski.dot_eq]
  have hd : HasFDerivAt f (fderiv ℝ f 0) 0 :=
    (differentiableAt_vacuumAt hp (PowerCounting.uniform hD _) hK (by
      have := PowerCounting.radius_pos hp
      rw [h00]
      nlinarith) μ ν).hasFDerivAt
  have key (n : Fin 4 → ℝ) (hn : Minkowski.dot n n = 0) : fderiv ℝ f 0 n = 0 := by
    have h2 : HasDerivAt (fun t : ℝ => t • n) n 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const n
    have h3 : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • n) := by simpa using hd
    have h1 := h3.comp_hasDerivAt (0 : ℝ) h2
    have e : f ∘ (fun t : ℝ => t • n) = fun _ => 0 := funext fun t => hcone _ (by
      have : Minkowski.dot (t • n) (t • n) = t ^ 2 * Minkowski.dot n n := by
        simp only [Minkowski.dot_eq, Pi.smul_apply, smul_eq_mul]
        ring
      rw [this, hn, mul_zero])
    rw [e] at h1
    exact h1.unique (hasDerivAt_const _ _)
  have h0 : fderiv ℝ f 0 = 0 := by
    ext v
    have e : v = ((v 0 + v 1) / 2) • ![1, 1, 0, 0] + ((v 0 - v 1) / 2) • ![1, -1, 0, 0] +
        (v 2 / 2) • ![1, 0, 1, 0] + (-(v 2 / 2)) • ![1, 0, -1, 0] +
        (v 3 / 2) • ![1, 0, 0, 1] + (-(v 3 / 2)) • ![1, 0, 0, -1] := by
      ext i
      fin_cases i <;> simp <;> ring
    rw [e]
    simp only [map_add, map_smul]
    rw [key _ (by norm_num [Minkowski.dot_eq]), key _ (by norm_num [Minkowski.dot_eq]),
      key _ (by norm_num [Minkowski.dot_eq]), key _ (by norm_num [Minkowski.dot_eq]),
      key _ (by norm_num [Minkowski.dot_eq]), key _ (by norm_num [Minkowski.dot_eq])]
    simp
  rw [h0] at hd
  simpa [hcone 0 h00] using hd.isLittleO

/-- **The fermion-leg insertions of every order on shell.** At off-shell momenta near `p` the
insertions `S̃ Σ_K`, `Σ_K S̃` converge as `ε → 0⁺`; their limits converge to one matrix `T` as the
momentum tends to `p` through off-shell momenta, and `T` annihilates the on-shell spinors. -/
theorem exists_leg_limit (hp : Regulated P)
    (hD : IsRenormalizedThrough P (flavors P) D leptonRep b) (h2 : 2 ≤ b) (hb : b ≤ 4)
    {p : Fin 4 → ℝ} (hs : Minkowski.dot p p = -P.m ^ 2) {K : ℕ} (hK : K ≤ 2 * b + 1) :
    ∃ (X₀ Y₀ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) (T : Matrix (Fin 4) (Fin 4) ℂ),
      (∀ᶠ r in 𝓝 p, Minkowski.dot r r ≠ -P.m ^ 2 →
        Tendsto (fun ε : ℝ => countDysonX { P with ε := ε } (flavors P) D r K) (𝓝[>] 0)
          (𝓝 (X₀ r)) ∧
        Tendsto (fun ε : ℝ => countDysonY { P with ε := ε } (flavors P) D r K) (𝓝[>] 0)
          (𝓝 (Y₀ r))) ∧
      Tendsto X₀ (𝓝[{r | Minkowski.dot r r ≠ -P.m ^ 2}] p) (𝓝 T) ∧
      Tendsto Y₀ (𝓝[{r | Minkowski.dot r r ≠ -P.m ^ 2}] p) (𝓝 T) ∧
      (∀ u, Dirac.slash p *ᵥ u = -((P.m : ℂ) • u) → T *ᵥ u = 0) ∧
      ∀ w, w ᵥ* Dirac.slash p = -((P.m : ℂ) • w) → w ᵥ* T = 0 := by
  by_cases hK2 : 2 ≤ K ∧ 2 ∣ K
  swap
  · refine ⟨fun _ => 0, fun _ => 0, 0, Eventually.of_forall fun r _ => ⟨?_, ?_⟩,
      tendsto_const_nhds, tendsto_const_nhds, fun u _ => zero_mulVec u, fun w _ => vecMul_zero w⟩
    · refine tendsto_const_nhds.congr fun ε => ?_
      rw [countDysonX, show (Matrix.of fun δ β => (1 / I) * onePIPart { P with ε := ε } (flavors P)
        D 1 0 K ![r] ![r] ![] ![δ] ![β] ![]) = 0 from by
          ext δ β
          simp [countDyson_onePIPart_eq_zero (nf := 1) (nA := 0) { P with ε := ε } (flavors P) D
            (dvd_zero 2) (.inl one_pos) hK2], Matrix.mul_zero]
    · refine tendsto_const_nhds.congr fun ε => ?_
      rw [countDysonY, show (Matrix.of fun δ β => (1 / I) * onePIPart { P with ε := ε } (flavors P)
        D 1 0 K ![r] ![r] ![] ![δ] ![β] ![]) = 0 from by
          ext δ β
          simp [countDyson_onePIPart_eq_zero (nf := 1) (nA := 0) { P with ε := ε } (flavors P) D
            (dvd_zero 2) (.inl one_pos) hK2], Matrix.zero_mul]
  obtain ⟨hK2, j, rfl⟩ := hK2
  have hd : OrderNine.lower P D := ⟨fun f k hk => hD.1 f k (by omega),
    fun j h1 hj => hD.2 j h1 (by omega)⟩
  obtain ⟨ρ, hρ, A, B, hlim, h0, hder⟩ :=
    ((hD.2 j (by omega) (by omega)).1 (Sum.inl 0) rfl).1
  change ∀ p : Fin 4 → ℝ, -(P.m + ρ) ^ 2 < Minkowski.dot p p → _ at hlim
  have hc := PowerCounting.collar_pos hp
  have hm := hp.hm
  have hself (p : Fin 4 → ℝ) (h1 : -(P.m + ρ) ^ 2 < Minkowski.dot p p)
      (h2 : -(P.m + collar P) ^ 2 < Minkowski.dot p p) :
      self0 P D j p = PowerCounting.form P.m A B p := by
    ext α β
    exact tendsto_nhds_unique (PowerCounting.self_limit hp hd (by omega) h2 α β) (hlim p h1 α β)
  have hA : ContinuousAt A (-P.m ^ 2) := by
    have h1 : ContinuousAt (PowerCounting.coeffA (self0 P D j)) (-P.m ^ 2) := by
      have hax : ContinuousAt PowerCounting.axis (-P.m ^ 2) := by
        unfold PowerCounting.axis
        fun_prop
      have hF : ContinuousAt (self0 P D j) (PowerCounting.axis (-P.m ^ 2)) :=
        continuousAt_pi.2 fun α => continuousAt_pi.2 fun β => (differentiableAt_self0 hp hd
          (by omega) (by rw [PowerCounting.axis_sq]; nlinarith) α β).continuousAt
      have h := hF.comp hax
      unfold PowerCounting.coeffA
      have hT : Continuous fun M : Matrix (Fin 4) (Fin 4) ℂ =>
          trace (Dirac.slash PowerCounting.ray * M) / 4 :=
        ((continuous_const.matrix_mul continuous_id).matrix_trace).div_const _
      exact hT.continuousAt.comp h
    refine h1.congr ?_
    filter_upwards [lt_mem_nhds (show -(P.m + ρ) ^ 2 < -P.m ^ 2 by nlinarith),
      lt_mem_nhds (show -(P.m + collar P) ^ 2 < -P.m ^ 2 by nlinarith)] with x hx1 hx2
    exact (PowerCounting.read_coeffs hm (hself _ (by rwa [PowerCounting.axis_sq])
      (by rwa [PowerCounting.axis_sq]))).1
  have hm' : (P.m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨fun r => electronPropagator P.m 0 r * X1F.seForm P.m A B r,
    fun r => X1F.seForm P.m A B r * electronPropagator P.m 0 r,
    A (-P.m ^ 2) • 1 + (-A (-P.m ^ 2) / (2 * P.m)) • ((P.m : ℂ) • 1 - Dirac.slash p),
    ?_, X1F.tendsto_prop_mul_seForm hm hs hA h0 hder, X1F.tendsto_seForm_mul_prop hm hs hA h0 hder,
    fun u hu => ?_, fun w hw => ?_⟩
  · have hdot : Continuous fun r : Fin 4 → ℝ => Minkowski.dot r r := by
      simp only [Minkowski.dot_eq]
      fun_prop
    filter_upwards [hdot.continuousAt.eventually (lt_mem_nhds
      (show -(P.m + ρ) ^ 2 < Minkowski.dot p p by rw [hs]; nlinarith))] with r hr hoff
    have hS : Tendsto (fun ε : ℝ => openProp { P with ε := ε } (flavors P) r) (𝓝[>] 0)
        (𝓝 (electronPropagator P.m 0 r)) :=
      QED.WickModel.tendsto_electronPropagator_zero hoff
    have hE : Tendsto (fun ε : ℝ => selfEnergyPart { P with ε := ε } (flavors P) D (Sum.inl 0) j r)
        (𝓝[>] 0) (𝓝 (X1F.seForm P.m A B r)) :=
      tendsto_pi_nhds.2 fun α => tendsto_pi_nhds.2 fun β => hlim r hr α β
    exact ⟨hS.mul hE, hE.mul hS⟩
  · rw [add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, smul_mulVec, one_mulVec, hu]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, Pi.zero_apply]
    field_simp
    ring
  · rw [vecMul_add, vecMul_smul, vecMul_smul, vecMul_sub, vecMul_smul, vecMul_one, hw]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, Pi.zero_apply]
    field_simp
    ring

end QED.GradedProof.Lande

end
