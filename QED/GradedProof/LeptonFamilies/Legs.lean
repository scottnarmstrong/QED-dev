/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.Joint
public import QED.GradedProof.Lande.LegLimits

/-!
# The external legs on shell, for any family of leptons and at every order

For a theory renormalized through order `e^(2b)`:

* `leg_limit`: the insertions `S̃ Σ_K` and `Σ_K S̃` on the open lepton line, `K ≤ 2b + 1`, have
  limits on its mass shell, and the limits annihilate the on-shell spinors;
* `vacuumLimit_isLittleO`: the vacuum polarization of each order is `o(k)` at `k = 0`: it is
  differentiable there and vanishes on the light cone, which spans.
-/

@[expose] public section

open Matrix Complex Filter Topology Asymptotics QED.WickModel
open QED.Graded QED.OneLoop QED.PowerCounting
open QED.Minkowski (dot dot_eq)

namespace QED.LeptonFamilies

open QED.GradedProof QED.GradedProof.X1C

noncomputable section

variable {F : Type} [Fintype F] [DecidableEq F] {P : Params} {Φ : Lepton.Flavors F}
variable {D : Counterterms F} {rep : F → F} {b K : ℕ}

/-- On the light cone the vacuum polarization of every order vanishes. -/
theorem vacuumLimit_eq_zero (hA : Admissible P Φ rep) (hD : IsRenormalizedThrough P Φ D rep b)
    (hK : K ≤ 2 * b + 1) {k : Vec} (h : dot k k = 0) (μ ν : Fin 4) :
    vacuumLimit P Φ D K k μ ν = 0 := by
  have hr : -(lightRadius P) ^ 2 < dot k k := by
    have := hA.lightRadius_pos
    rw [h]
    nlinarith
  refine tendsto_nhds_unique (vacuumLimit_tendsto hA hD.1 hK hr μ ν) ?_
  by_cases hK2 : 2 ≤ K ∧ 2 ∣ K
  · obtain ⟨h2, j, rfl⟩ := hK2
    exact (hD.2 j (by omega) (by omega)).2 k h μ ν
  · refine tendsto_const_nhds.congr fun ε => ?_
    rw [countDyson_onePIPart_eq_zero {P with ε := ε} Φ D (by norm_num) (.inr two_pos) hK2, mul_zero]

/-- **The vacuum polarization of every order is `o(k)` at `k = 0`.** -/
theorem vacuumLimit_isLittleO (hA : Admissible P Φ rep) (hD : IsRenormalizedThrough P Φ D rep b)
    (hK : K ≤ 2 * b + 1) (μ ν : Fin 4) :
    (fun k => vacuumLimit P Φ D K k μ ν) =o[𝓝 0] fun k : Vec => k := by
  set f := fun k : Vec => vacuumLimit P Φ D K k μ ν with hf
  have hcone (k : Vec) (h : dot k k = 0) : f k = 0 := vacuumLimit_eq_zero hA hD hK h μ ν
  have h00 : dot (0 : Vec) 0 = 0 := by simp [dot_eq]
  have hd : HasFDerivAt f (fderiv ℝ f 0) 0 :=
    (vacuumLimit_differentiable hA hD.1 hK (by
      have := hA.lightRadius_pos
      rw [h00]
      nlinarith) μ ν).hasFDerivAt
  have key (n : Vec) (hn : dot n n = 0) : fderiv ℝ f 0 n = 0 := by
    have h2 : HasDerivAt (fun t : ℝ => t • n) n 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const n
    have h3 : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • n) := by simpa using hd
    have h1 := h3.comp_hasDerivAt (0 : ℝ) h2
    have e : f ∘ (fun t : ℝ => t • n) = fun _ => 0 := funext fun t => hcone _ (by
      have : dot (t • n) (t • n) = t ^ 2 * dot n n := by
        simp only [dot_eq, Pi.smul_apply, smul_eq_mul]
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
    rw [key _ (by norm_num [dot_eq]), key _ (by norm_num [dot_eq]), key _ (by norm_num [dot_eq]),
      key _ (by norm_num [dot_eq]), key _ (by norm_num [dot_eq]), key _ (by norm_num [dot_eq])]
    simp
  rw [h0] at hd
  simpa [hcone 0 h00] using hd.isLittleO

/-- **The insertions of every order on the open lepton line, on shell.** At off-shell momenta near
`p` the insertions `S̃ Σ_K`, `Σ_K S̃` converge as `ε → 0⁺`; their limits converge to one matrix `T`
as the momentum tends to `p` through off-shell momenta, and `T` annihilates the on-shell spinors. -/
theorem leg_limit (hA : Admissible P Φ rep) (hD : IsRenormalizedThrough P Φ D rep b)
    (ho : rep Φ.openLine = Φ.openLine) {p : Vec} (hs : dot p p = -Φ.mass Φ.openLine ^ 2)
    (hK : K ≤ 2 * b + 1) :
    ∃ (X₀ Y₀ : Vec → Matrix (Fin 4) (Fin 4) ℂ) (T : Matrix (Fin 4) (Fin 4) ℂ),
      (∀ᶠ r in 𝓝 p, dot r r ≠ -Φ.mass Φ.openLine ^ 2 →
        Tendsto (fun ε : ℝ => countDysonX {P with ε := ε} Φ D r K) (𝓝[>] 0) (𝓝 (X₀ r)) ∧
        Tendsto (fun ε : ℝ => countDysonY {P with ε := ε} Φ D r K) (𝓝[>] 0) (𝓝 (Y₀ r))) ∧
      Tendsto X₀ (𝓝[{r | dot r r ≠ -Φ.mass Φ.openLine ^ 2}] p) (𝓝 T) ∧
      Tendsto Y₀ (𝓝[{r | dot r r ≠ -Φ.mass Φ.openLine ^ 2}] p) (𝓝 T) ∧
      (∀ u, Dirac.slash p *ᵥ u = -((Φ.mass Φ.openLine : ℂ) • u) → T *ᵥ u = 0) ∧
      ∀ w, w ᵥ* Dirac.slash p = -((Φ.mass Φ.openLine : ℂ) • w) → w ᵥ* T = 0 := by
  by_cases hK2 : 2 ≤ K ∧ 2 ∣ K
  swap
  · refine ⟨fun _ => 0, fun _ => 0, 0, Eventually.of_forall fun r _ => ⟨?_, ?_⟩,
      tendsto_const_nhds, tendsto_const_nhds, fun u _ => zero_mulVec u, fun w _ => vecMul_zero w⟩
    · refine tendsto_const_nhds.congr fun ε => ?_
      rw [countDysonX, show (Matrix.of fun δ β => (1 / I) * onePIPart {P with ε := ε} Φ
        D 1 0 K ![r] ![r] ![] ![δ] ![β] ![]) = 0 from by
          ext δ β
          simp [countDyson_onePIPart_eq_zero (nf := 1) (nA := 0) {P with ε := ε} Φ D
            (dvd_zero 2) (.inl one_pos) hK2], Matrix.mul_zero]
    · refine tendsto_const_nhds.congr fun ε => ?_
      rw [countDysonY, show (Matrix.of fun δ β => (1 / I) * onePIPart {P with ε := ε} Φ
        D 1 0 K ![r] ![r] ![] ![δ] ![β] ![]) = 0 from by
          ext δ β
          simp [countDyson_onePIPart_eq_zero (nf := 1) (nA := 0) {P with ε := ε} Φ D
            (dvd_zero 2) (.inl one_pos) hK2], Matrix.zero_mul]
  obtain ⟨hK2, j, rfl⟩ := hK2
  have hb : BlockedBelow D rep j := fun f k hk => hD.1 f k (by omega)
  obtain ⟨ρ, hρ, A, B, hlim, h0, hder⟩ := ((hD.2 j (by omega) (by omega)).1 Φ.openLine ho).1
  have hr := hA.lightRadius_pos
  have hm := hA.mass_pos Φ.openLine
  set m := Φ.mass Φ.openLine with hmdef
  have hreach : LeptonFamilies.reach P Φ = m + lightRadius P := rfl
  have hself (p : Vec) (h1 : -(m + ρ) ^ 2 < dot p p)
      (h2 : -(LeptonFamilies.reach P Φ) ^ 2 < dot p p) :
      selfLimit P Φ D j p = PowerCounting.form m A B p := by
    ext α β
    exact tendsto_nhds_unique (selfLimit_tendsto hA hb h2 α β) (hlim p h1 α β)
  have hcont : ContinuousAt A (-m ^ 2) := by
    have h1 : ContinuousAt (coeffA (selfLimit P Φ D j)) (-m ^ 2) := by
      have hax : ContinuousAt PowerCounting.axis (-m ^ 2) := by
        unfold PowerCounting.axis
        fun_prop
      have hF : ContinuousAt (selfLimit P Φ D j) (PowerCounting.axis (-m ^ 2)) :=
        continuousAt_pi.2 fun α => continuousAt_pi.2 fun β => (selfLimit_differentiable hA hb
          (by rw [axis_sq, hreach]; nlinarith) α β).continuousAt
      have hT : Continuous fun M : Matrix (Fin 4) (Fin 4) ℂ =>
          trace (Dirac.slash PowerCounting.ray * M) / 4 :=
        ((continuous_const.matrix_mul continuous_id).matrix_trace).div_const _
      exact hT.continuousAt.comp (hF.comp hax)
    refine h1.congr ?_
    filter_upwards [lt_mem_nhds (show -(m + ρ) ^ 2 < -m ^ 2 by nlinarith),
      lt_mem_nhds (show -(LeptonFamilies.reach P Φ) ^ 2 < -m ^ 2 by rw [hreach]; nlinarith)]
      with x hx1 hx2
    exact (read_coeffs hm (hself _ (by rwa [axis_sq]) (by rwa [axis_sq]))).1
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨fun r => electronPropagator m 0 r * X1F.seForm m A B r,
    fun r => X1F.seForm m A B r * electronPropagator m 0 r,
    A (-m ^ 2) • 1 + (-A (-m ^ 2) / (2 * m)) • ((m : ℂ) • 1 - Dirac.slash p),
    ?_, X1F.tendsto_prop_mul_seForm hm hs hcont h0 hder,
    X1F.tendsto_seForm_mul_prop hm hs hcont h0 hder, fun u hu => ?_, fun w hw => ?_⟩
  · have hdot : Continuous fun r : Vec => dot r r := by
      simp only [dot_eq]
      fun_prop
    filter_upwards [hdot.continuousAt.eventually (lt_mem_nhds
      (show -(m + ρ) ^ 2 < dot p p by rw [hs]; nlinarith))] with r hr hoff
    have hS : Tendsto (fun ε : ℝ => openProp {P with ε := ε} Φ r) (𝓝[>] 0)
        (𝓝 (electronPropagator m 0 r)) := tendsto_electronPropagator_zero hoff
    have hE : Tendsto (fun ε : ℝ => selfEnergyPart {P with ε := ε} Φ D Φ.openLine j r)
        (𝓝[>] 0) (𝓝 (X1F.seForm m A B r)) :=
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

end

end QED.LeptonFamilies

end
