/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerEpsTilt

/-!
# Group IV(d): the rotation of the three outer momenta

The integrand `outerKer` of the three outer momenta belongs to the class `Flow` near the external
momenta at rest (`flow_outerKer`): it is holomorphic on the path of the energies, its absolute value
and that of its derivatives in the external momenta are bounded on the rotated path by one
integrable function, uniformly in the prescription. So the energy-first integral `outerAmp` has the
limit `limitVertex` for every pair of external momenta near rest (`eventually_outerAmp`), and this
limit is differentiable at rest (`smooth_outerAmp`).

The five classes of lines are `a₀, a₁, a₂, a₁ - a₀, a₂ - a₁`. The three electron lines of the open
line have the exponent one, the four photons the exponent four, the closed loop the exponent zero.
-/

@[expose] public section

open Complex MeasureTheory Matrix Filter Topology
open QED.TotalProof.Lbl (gammaE numE slashE)
open QED.WickModel (Params)
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.FourLoop.Link QED.FourLoop.SetThree

namespace QED.FourLoop.InnerLight

/-! ### Euclidean and Minkowski components -/

theorem sqC_toE (v : Fin 4 → ℂ) : sqC (toE v) = dotC v v := by
  simp only [sqC, toE, dotC, Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ,
    Minkowski.metric, Fin.sum_univ_three]
  simp
  linear_combination (v 0 ^ 2) * I_sq

theorem numE_toE (M : ℝ) (v : Fin 4 → ℂ) : numE M (toE v) = numC M v := by
  have h : slashE (toE v) = slashC v := by
    have e : -I * v 0 * -I = -v 0 := by linear_combination (v 0) * I_mul_I
    simp only [slashE, slashC, toE, gammaE, Fin.sum_univ_succ (n := 3), Fin.cons_zero,
      Fin.cons_succ, Minkowski.metric, Fin.sum_univ_three, ite_true, smul_smul, e]
    simp
  rw [numE, numC, h]

theorem propAt_toE (M ε : ℝ) (v : Fin 4 → ℂ) :
    propAt M ((M ^ 2 : ℝ) - ε * I) (toE v) = epC M ε v := by
  rw [propAt, epC, numE_toE, sqC_toE, denC, ofReal_pow, add_sub_assoc]

/-! ### Rows and classes -/

/-- The classes of the lines: the three outer momenta and the two differences. -/
def outerClass : Fin 5 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![-1, 1, 0], ![0, -1, 1]]

/-- The rows of the photons. -/
def outerPhoton : Fin 4 → Fin 3 → ℤ := ![![1, 0, 0], ![-1, 1, 0], ![0, -1, 1], ![0, 0, -1]]

/-- The classes of the photons. -/
def photonClass : Fin 4 → Fin 5 := ![0, 3, 4, 2]

/-- The class of the electron line `j`. -/
def lineClass : Fin 3 → Fin 5 := ![0, 1, 2]

private theorem photon_row (i : Fin 4) : outerPhoton i = outerClass (photonClass i) ∨
    outerPhoton i = -outerClass (photonClass i) := by revert i; decide

private theorem line_row (j : Fin 3) :
    (-Pi.single j 1 : Fin 3 → ℤ) = outerClass (lineClass j) ∨
      (-Pi.single j 1 : Fin 3 → ℤ) = -outerClass (lineClass j) := by revert j; decide

theorem photon_toE (w : CLoops) (i : Fin 4) :
    photon (fun j => toE (w j)) i = toE (lc (outerPhoton i) 0 w) := by
  funext μ
  refine Fin.cases ?_ (fun l => ?_) μ
  · fin_cases i <;> simp [photon, toE, lc, cv, outerPhoton, Fin.sum_univ_three] <;> ring
  · fin_cases i <;> simp [photon, toE, lc, cv, outerPhoton, Fin.sum_univ_three] <;> ring

theorem realE_sub_toE (P : Fin 4 → ℝ) (w : CLoops) (j : Fin 3) :
    realE P - toE (w j) = toE (lc (-Pi.single j 1) P w) := by
  funext μ
  refine Fin.cases ?_ (fun l => ?_) μ
  · fin_cases j <;> simp [realE, toE, lc, cv, Fin.sum_univ_three] <;> ring
  · fin_cases j <;> simp [realE, toE, lc, cv, Fin.sum_univ_three] <;> ring

/-! ### The photons -/

/-- The regulated photon decays like the inverse fourth power of the momentum. -/
theorem fast_photonAt {μ Λ G : ℝ} (hG : 0 ≤ G) (hμ : G < μ) (hΛ : μ < Λ) :
    Fast 2 (G ^ 2) (photonAt μ Λ) := by
  have h1 : G ^ 2 < μ ^ 2 := pow_lt_pow_left₀ hμ hG two_ne_zero
  have h2 : G ^ 2 < Λ ^ 2 := pow_lt_pow_left₀ (hμ.trans hΛ) hG two_ne_zero
  intro i hi
  have hm (ε : ℝ) : Measurable fun s : ℂ => s ^ i * photonAt μ Λ ε s := by
    unfold photonAt; fun_prop
  have key (i : ℕ) (Φ₁ Φ₂ : ℝ → ℂ → ℂ) (h3 : Mild (G ^ 2) fun ε s =>
      ((Λ : ℂ) ^ 2 - (μ : ℂ) ^ 2) * (Φ₁ ε s * Φ₂ ε s))
      (hm : ∀ ε, Measurable fun s : ℂ => s ^ i * photonAt μ Λ ε s)
      (h4 : ∀ ε s, Φ₁ ε s * Φ₂ ε s = s ^ i * ((s + (μ : ℂ) ^ 2 - (ε : ℂ) * I)⁻¹ *
        (s + (Λ : ℂ) ^ 2 - (ε : ℂ) * I)⁻¹)) :
      Mild (G ^ 2) fun ε s => s ^ i * photonAt μ Λ ε s := by
    refine mild_congr_den h1 h2 h3 hm fun ε s h5 h6 => ?_
    rw [h4, photonAt, ofReal_pow, ofReal_pow, ← add_sub_assoc, ← add_sub_assoc, inv_sub_inv h5 h6]
    field_simp
    ring
  have hr1 := Mild.ratio h1
  have hr2 := Mild.ratio h2
  have hp1 := Mild.pole h1
  have hp2 := Mild.pole h2
  interval_cases i
  · exact key 0 _ _ ((Mild.const _).mul (hp1.mul hp2)) hm fun ε s => by ring
  · exact key 1 _ _ ((Mild.const _).mul (hr1.mul hp2)) hm fun ε s => by ring
  · exact key 2 _ _ ((Mild.const _).mul (hr1.mul hr2)) hm fun ε s => by ring

section Path

variable {X : Params} {c : Fin 3 → ℝ}

private theorem photon_shift (hc : Shifts X.m X.mγ c) (i : Fin 4) :
    |∑ s, (outerPhoton i s : ℝ) * c s| ≤ max (c 0) (max (c 1) (c 2)) := by
  generalize hb : max (c 0) (max (c 1) (c 2)) = b
  have h0 := hc.pos 0
  have h1 := hc.pos 1
  have h2 := hc.pos 2
  have m0 : c 0 ≤ b := hb ▸ le_max_left _ _
  have m1 : c 1 ≤ b := hb ▸ (le_max_left _ _).trans (le_max_right _ _)
  have m2 : c 2 ≤ b := hb ▸ (le_max_right _ _).trans (le_max_right _ _)
  have e : ∑ s, (outerPhoton i s : ℝ) * c s = ![c 0, c 1 - c 0, c 2 - c 1, -c 2] i := by
    fin_cases i <;> simp [outerPhoton, Fin.sum_univ_three] <;> ring
  rw [e, abs_le]
  fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp <;> linarith

/-- The four photons on the path. -/
theorem tilt_photonAt (h : Physical X) (hc : Shifts X.m X.mγ c) (i : Fin 4) :
    Tilt (nearRoute c (rest X.m) (radius X.m c)) outerClass
      (Pi.single (photonClass i) 2 + Pi.single (photonClass i) 2) fun ω w =>
        photonAt X.mγ X.Λ ω.1.1 (sqC (photon (fun j => toE (w j)) i)) := by
  set b := max (c 0) (max (c 1) (c 2))
  have hb0 : 0 < b := (hc.pos 0).trans_le (le_max_left _ _)
  have hb : b < X.mγ := max_lt (hc.lt 0) (max_lt (hc.lt 1) (hc.lt 2))
  set G := (b + X.mγ) / 2 with hG
  have hs : Safe (nearRoute c (rest X.m) (radius X.m c)) (outerPhoton i) (fun _ => 0) G := by
    refine ⟨_, fun ω => low_rest (b := b) (by linarith) ?_⟩
    have e : height ((nearRoute c (rest X.m) (radius X.m c)).c ω) 0 (outerPhoton i) 0 =
        ∑ s, (outerPhoton i s : ℝ) * c s := by simp [height, nearRoute]
    exact (congrArg abs e).trans_le (photon_shift hc i)
  have hq : Ray (nearRoute c (rest X.m) (radius X.m c)) outerClass (photonClass i)
      (outerPhoton i) fun _ => 0 := ray_zero (photon_row i)
  have h1 := Tilt.inv hq hs
  have h2 := Tilt.fast_aux (N := fun _ => 1) hq hs
    (fast_photonAt (G := G) (by linarith) (by linarith) h.hL) continuous_const
    (by simpa only [pow_two, one_mul] using h1.mul h1)
  simp only [one_mul] at h2
  simp only [photon_toE, sqC_toE]
  exact h2

/-! ### The electron lines -/

private theorem safe_line (hc : Shifts X.m X.mγ c) (j : Fin 3) (s : Fin 2) :
    Safe (nearRoute c (rest X.m) (radius X.m c)) (-Pi.single j 1) (fun ω => ω.1.2 s) X.m := by
  have hr := hc.radius_pos
  refine ⟨_, fun ω => low_rest (b := X.m - radius X.m c) (by linarith) ?_⟩
  have h8 : |ω.1.2 s 0 - X.m| ≤ radius X.m c := by
    have h9 := (norm_le_pi_norm (ω.1.2 s - rest X.m s) 0).trans
      ((norm_le_pi_norm (ω.1.2 - rest X.m) s).trans (mem_closedBall_iff_norm.1 ω.2.2))
    simpa only [Pi.sub_apply, rest_zero, Real.norm_eq_abs] using h9
  have h10 : 2 * radius X.m c ≤ 2 * X.m - ∑ s, c s := by
    unfold radius
    linarith [min_le_right (min (c 0) (min (c 1) (c 2))) (2 * X.m - ∑ s, c s)]
  have h11 := Shifts.radius_le (m := X.m) (c := c) j
  have h13 : c j ≤ ∑ s, c s :=
    Finset.single_le_sum (fun s _ => (hc.pos s).le) (Finset.mem_univ j)
  have e : height ((nearRoute c (rest X.m) (radius X.m c)).c ω) 0 (-Pi.single j 1) (ω.1.2 s) =
      ω.1.2 s 0 - c j := by
    simp [height, nearRoute, Pi.single_apply, sub_eq_add_neg]
  have h12 := abs_le.1 h8
  refine (congrArg abs e).trans_le (abs_le.2 ⟨?_, ?_⟩) <;> linarith

private theorem flow_propAt (hc : Shifts X.m X.mγ c) (j : Fin 3) (s : Fin 2) :
    FlowM c (rest X.m) (radius X.m c) outerClass (Pi.single (lineClass j) 1) fun ε y w =>
      propAt X.m ((X.m ^ 2 : ℝ) - ε * I) (realE (y s) - toE (w j)) := by
  simp only [realE_sub_toE, propAt_toE]
  exact FlowM.propagator (ray_near (line_row j) s) (safe_line hc j s)

/-- The exponents of the open line. -/
def lineExp : Fin 5 → ℕ :=
  Pi.single (lineClass 0) 1 + Pi.single (lineClass 1) 1 + Pi.single (lineClass 2) 1

private theorem flow_lineAt (hc : Shifts X.m X.mγ c) (ν : Fin 4 → Fin 4) (μ : Fin 4) :
    FlowM c (rest X.m) (radius X.m c) outerClass lineExp fun ε y w =>
      lineAt X.m ((X.m ^ 2 : ℝ) - ε * I) (realE (y 0)) (realE (y 1)) (fun j => toE (w j)) ν μ := by
  have key (j i : Fin 3) : FlowM c (rest X.m) (radius X.m c) outerClass
      (Pi.single (lineClass i) 1) fun ε y w =>
        (if i < j then propAt X.m ((X.m ^ 2 : ℝ) - ε * I) (realE (y 0) - toE (w i))
        else if j < i then propAt X.m ((X.m ^ 2 : ℝ) - ε * I) (realE (y 1) - toE (w i))
        else propAt X.m ((X.m ^ 2 : ℝ) - ε * I) (realE (y 0) - toE (w j)) * Dirac.gamma μ *
          propAt X.m ((X.m ^ 2 : ℝ) - ε * I) (realE (y 1) - toE (w j))) := by
    by_cases h1 : i < j
    · simp only [h1, ite_true]
      exact flow_propAt hc i 0
    · by_cases h2 : j < i
      · simp only [h1, h2, ite_true, ite_false]
        exact flow_propAt hc i 1
      · simp only [h1, h2, ite_false]
        have e : j = i := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
        subst e
        intro s t
        exact (((flow_propAt hc j 0).mul_const _).mul (flow_propAt hc j 1) s t).mono
          (le_add_of_nonneg_right zero_le)
  intro s t
  simp only [lineAt, Matrix.sum_apply]
  refine Flow.sum _ fun j _ => ?_
  have h := ((((((key j 0).const_mul (gammaE (ν 0))).mul_const (gammaE (ν 1))).mul
    (key j 1)).mul_const (gammaE (ν 2))).mul (key j 2)).mul_const (gammaE (ν 3))
  exact h s t

/-! ### The integrand -/

/-- The exponents of the integrand. -/
def outerExp : Fin 5 → ℕ :=
  ∑ i : Fin 4, (Pi.single (photonClass i) 2 + Pi.single (photonClass i) 2) + 0 + lineExp

theorem fair_outer : Fair outerClass outerExp := by
  have e : outerExp = ![5, 1, 5, 4, 4] := by decide
  rw [e]
  exact fair_of_crit (basisCrit_of_critB (by decide +kernel))

/-- **The integrand of the outer momenta** is in the class `Flow`; its majorant is integrable. -/
theorem flow_outerKer (h : Physical X) (hc : Shifts X.m X.mγ c) (μ α β : Fin 4) :
    Flow c (rest X.m) (radius X.m c) outerClass outerExp fun ε y w =>
      outerKer X ε w (y 0) (y 1) μ α β := by
  simp only [outerKer, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Flow.sum _ fun ν _ => Flow.mul (Flow.of_tilt (G := fun ε w =>
    (∏ i, photonAt X.mγ X.Λ ε (sqC (photon (fun j => toE (w j)) i))) *
      boxAt X ε (photon fun j => toE (w j)) ν) ?_) (flow_lineAt hc ν μ α β)
  exact (Tilt.prod Finset.univ fun i _ => tilt_photonAt h hc i).mul (tilt_boxAt h hc outerClass ν)

/-! ### The limit of the prescription -/

/-- The amplitude as an energy-first integral over the three outer momenta. -/
noncomputable def outerAmp (X : Params) (ε : ℝ) (p' p : Fin 4 → ℝ) (μ : Fin 4) : Spin :=
  Matrix.of fun α β => front X * QED.TwoLoop.jointEnergyFirstIntegral 3 fun a =>
    outerKer X ε (fun j κ => (a j κ : ℂ)) p' p μ α β

attribute [local irreducible] outerKer

theorem limitVertex_apply (X : Params) (c : Fin 3 → ℝ) (p' p : Fin 4 → ℝ) (μ α β : Fin 4) :
    limitVertex X c p' p μ α β = front X * (I ^ 3 * ∫ ℓ : Fin 3 → Fin 4 → ℝ,
      outerKer X 0 (turnPt c ℓ) p' p μ α β) := by
  simp only [turnPt_eq]
  rfl

/-- **The limit of the prescription** near rest, on and off the mass shell. -/
theorem tendsto_outerAmp (h : Physical X) (hc : Shifts X.m X.mγ c) {y : Ext}
    (hy : y ∈ Metric.closedBall (rest X.m) (radius X.m c)) :
    Approaches (fun ε => outerAmp X ε (y 0) (y 1)) (limitVertex X c (y 0) (y 1)) := by
  intro μ α β
  obtain ⟨g, hg⟩ := flow_outerKer h hc μ α β
  rw [limitVertex_apply]
  exact (hg.tendsto fair_outer hy).const_mul (front X)

private theorem continuous_pair : Continuous fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
    QED.GradedProof.X1D.pairY x.1 x.2 := by
  refine continuous_pi fun s => ?_
  fin_cases s
  · exact continuous_fst
  · exact continuous_snd

theorem eventually_outerAmp (h : Physical X) (hc : Shifts X.m X.mγ c) :
    ∀ᶠ x : (Fin 4 → ℝ) × (Fin 4 → ℝ) in 𝓝 (QED.TwoLoop.PauliZero.restMomentum X.m,
      QED.TwoLoop.PauliZero.restMomentum X.m),
      Approaches (fun ε => outerAmp X ε x.1 x.2) (limitVertex X c x.1 x.2) := by
  filter_upwards [continuous_pair.continuousAt.eventually
    (Metric.closedBall_mem_nhds (rest X.m) hc.radius_pos)] with x hx
  exact tendsto_outerAmp h hc hx

/-- The limit is differentiable at rest. -/
theorem smooth_outerAmp (h : Physical X) (hc : Shifts X.m X.mγ c) :
    QED.ChainProof.SetECtSmooth.SmoothVertex X.m (outerAmp X) := by
  intro μ α β
  refine ⟨fun y => limitVertex X c (y 0) (y 1) μ α β, ?_, ?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds (rest X.m) hc.radius_pos] with y hy
    exact tendsto_outerAmp h hc hy μ α β
  · obtain ⟨g, hg⟩ := flow_outerKer h hc μ α β
    simp only [limitVertex_apply]
    exact ((hg.hasFDerivAt fair_outer hc.radius_pos).differentiableAt.const_mul
      (I ^ 3)).const_mul (front X)

end Path

end QED.FourLoop.InnerLight

end
