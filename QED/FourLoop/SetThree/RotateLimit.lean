/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RotatePhoton
public import QED.ChainProof.SetEThreeContourValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Tactic.FinCases

/-!
# The limit of the open line with three free photon functions

For the fifty graphs `seDiag f j` and photon functions in the class `PhotonFun.Decays`, near the
pair of external momenta at rest:

* `integrable_open`: the energy-first integrals exist at every prescription `0 < ε ≤ 1`.
* `smooth_open`: the amplitude has an `ε → 0⁺` limit at every pair near rest, on or off the mass
  shell, and the limit is jointly differentiable at rest.
* `linkProj_open`: the Pauli projection of the limit, which contains the first derivative in the
  external momenta, is `i³` times the absolutely convergent integral of the projected integrand at
  `ε = 0` over the shifted contour.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology Set
open QED.ThreeLoopE.SetETrace
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.ChainProof.SetEEnum QED.ChainProof.SetEThree QED.ChainProof.SetEFixed
open QED.ChainProof.SetECtSmooth QED.ChainProof.SetECtProj QED.ChainProof.SetECtNumLink
open QED.TwoLoop.PauliZero (restMomentum)
open QED.TwoLoop (jointEnergyFirstIntegral jointEnergyFirstIntegrable)
open QED.GradedProof.X1D (pairY)
open QED.FourLoop.Link

namespace QED.FourLoop.SetThree

/-! ### Matrices -/

section Matrix

variable {c : Fin 3 → ℝ} {y₀ : Ext} {ρ : ℝ} {n : ℕ} {a : Fin n → Fin 3 → ℤ} {e e' : Fin n → ℕ}
  {X Y : ℝ → Ext → CLoops → Spin4}

/-- Every entry of the matrix-valued family is in the class `Flow`. -/
def FlowM (c : Fin 3 → ℝ) (y₀ : Ext) (ρ : ℝ) (a : Fin n → Fin 3 → ℤ) (e : Fin n → ℕ)
    (X : ℝ → Ext → CLoops → Spin4) : Prop := ∀ s t, Flow c y₀ ρ a e fun ε y w => X ε y w s t

theorem FlowM.const (A : Spin4) : FlowM c y₀ ρ a 0 fun _ _ _ => A := fun _ _ => Flow.const _

theorem FlowM.mul (h : FlowM c y₀ ρ a e X) (g : FlowM c y₀ ρ a e' Y) :
    FlowM c y₀ ρ a (e + e') fun ε y w => X ε y w * Y ε y w := fun s t => by
  simp only [Matrix.mul_apply]
  exact Flow.sum _ fun u _ => (h s u).mul (g u t)

theorem FlowM.mul_const (h : FlowM c y₀ ρ a e X) (A : Spin4) :
    FlowM c y₀ ρ a e fun ε y w => X ε y w * A := by simpa only [add_zero] using h.mul (.const A)

theorem FlowM.const_mul (h : FlowM c y₀ ρ a e X) (A : Spin4) :
    FlowM c y₀ ρ a e fun ε y w => A * X ε y w := by
  simpa only [zero_add] using (FlowM.const A).mul h

theorem FlowM.propagator {j : Fin n} {r : Fin 3 → ℤ} {s : Fin 2} {M : ℝ}
    (hq : Ray (nearRoute c y₀ ρ) a j r fun ω => ω.1.2 s)
    (hs : Safe (nearRoute c y₀ ρ) r (fun ω => ω.1.2 s) M) :
    FlowM c y₀ ρ a (Pi.single j 1) fun ε y w => epC M ε (lc r (y s) w) := fun s' t => by
  simp only [epC, Matrix.smul_apply, smul_eq_mul, mul_comm (denC _ _ _)⁻¹, numC_apply]
  exact Flow.affine hq hs _ _

/-- The ordered product of seven constant vertices and six propagators. -/
theorem FlowM.line {P : Fin 6 → ℝ → Ext → CLoops → Spin4} {e : Fin 6 → Fin n → ℕ}
    (h : ∀ i, FlowM c y₀ ρ a (e i) (P i)) (V : Fin 7 → Spin4) :
    FlowM c y₀ ρ a (∑ i, e i) fun ε y w => line13 V fun i => P i ε y w := by
  have := ((((((((((((h 5).const_mul (V 6)).mul_const (V 5)).mul (h 4)).mul_const (V 4)).mul
    (h 3)).mul_const (V 3)).mul (h 2)).mul_const (V 2)).mul (h 1)).mul_const (V 1)).mul
      (h 0)).mul_const (V 0)
  have he : ∑ i, e i = e 5 + e 4 + e 3 + e 2 + e 1 + e 0 := by
    simp only [Fin.sum_univ_six]
    abel
  rw [he]
  exact this

end Matrix

/-! ### The lines -/

variable {f : Fin 10} {j : Fin 5} {m G : ℝ} {A : Fin 3 → PhotonFun}

/-- Shifts of the loop energies which keep the contour away from the poles. -/
structure Shifts (m G : ℝ) (c : Fin 3 → ℝ) : Prop where
  pos : ∀ s, 0 < c s
  lt : ∀ s, c s < G
  sum : ∑ s, c s < 2 * m

theorem Shifts.of_unit (hm : 0 < m) {β : Fin 3 → ℝ} (hβ : ShiftThree (G / m) β) :
    Shifts m G (m • β) where
  pos s := mul_pos hm (hβ.1 s).1
  lt s := by
    have := (lt_div_iff₀ hm).1 (hβ.1 s).2
    simpa [mul_comm] using this
  sum := by
    have := mul_lt_mul_of_pos_left hβ.2 hm
    simpa [Finset.mul_sum, mul_comm] using this

theorem Shifts.exists (hm : 0 < m) (hG : 0 < G) : ∃ β, ShiftThree (G / m) β :=
  exists_shiftThree (div_pos hG hm)

/-- Which of the two external momenta is in the electron slot `i`. -/
def side (j : Fin 5) (i : Fin 6) : Fin 2 := if i.val ≤ j.val then 1 else 0

theorem openExt_eq (j : Fin 5) (i : Fin 6) (y : Ext) : openExt j i (y 0) (y 1) = y (side j i) := by
  unfold openExt side
  split_ifs <;> rfl

/-- The pair of the external momenta at rest. -/
abbrev rest (m : ℝ) : Ext := pairY (restMomentum m) (restMomentum m)

theorem rest_zero (m : ℝ) (s : Fin 2) : rest m s 0 = m := by
  fin_cases s <;> simp [rest, pairY, restMomentum]

/-- The radius of the ball of external momenta. -/
noncomputable def radius (m : ℝ) (c : Fin 3 → ℝ) : ℝ :=
  min (min (c 0) (min (c 1) (c 2))) (2 * m - ∑ s, c s) / 2

theorem Shifts.radius_pos {c : Fin 3 → ℝ} (h : Shifts m G c) : 0 < radius m c := by
  have := h.sum
  exact half_pos (lt_min (lt_min (h.pos 0) (lt_min (h.pos 1) (h.pos 2))) (by linarith))

theorem Shifts.radius_le {c : Fin 3 → ℝ} (s : Fin 3) : 2 * radius m c ≤ c s := by
  have h : 2 * radius m c ≤ min (c 0) (min (c 1) (c 2)) := by
    unfold radius
    linarith [min_le_left (min (c 0) (min (c 1) (c 2))) (2 * m - ∑ s, c s)]
  fin_cases s
  · exact h.trans (min_le_left _ _)
  · exact h.trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact h.trans ((min_le_right _ _).trans (min_le_right _ _))

/-- **Every electron line is on the safe side of the path.** -/
theorem Shifts.safe_electron {c : Fin 3 → ℝ} (h : Shifts m G c) (f : Fin 10) (j : Fin 5)
    (i : Fin 6) (s : Fin 2) :
    Safe (nearRoute c (rest m) (radius m c)) (openRow f j i) (fun ω => ω.1.2 s) m := by
  have hr := h.radius_pos
  refine ⟨_, fun ω => low_rest (b := m - radius m c) (by linarith) ?_⟩
  obtain ⟨h3, s₀, h4⟩ := row_electron f j i
  have h5 : ∀ s, 0 ≤ -((openRow f j i s : ℤ) : ℝ) * c s ∧
      -((openRow f j i s : ℤ) : ℝ) * c s ≤ c s := fun s => by
    have := (h.pos s).le
    unfold openRow
    rcases h3 s with h | h <;> simp [h, this]
  have h6 : c s₀ ≤ ∑ s, -((openRow f j i s : ℤ) : ℝ) * c s := by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun s _ => (h5 s).1)
      (Finset.mem_univ s₀))
    simp [openRow, h4]
  have h7 := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => (h5 s).2
  have h8 : |ω.1.2 s 0 - m| ≤ radius m c := by
    have h9 := (norm_le_pi_norm (ω.1.2 s - rest m s) 0).trans
      ((norm_le_pi_norm (ω.1.2 - rest m) s).trans (mem_closedBall_iff_norm.1 ω.2.2))
    simpa only [Pi.sub_apply, rest_zero, Real.norm_eq_abs] using h9
  have h10 : 2 * radius m c ≤ 2 * m - ∑ s, c s := by
    unfold radius
    linarith [min_le_right (min (c 0) (min (c 1) (c 2))) (2 * m - ∑ s, c s)]
  have h11 := Shifts.radius_le (m := m) (c := c) s₀
  have e : height (((nearRoute c (rest m) (radius m c)).c) ω) 0 (openRow f j i) (ω.1.2 s) =
      ω.1.2 s 0 - ∑ s, -((openRow f j i s : ℤ) : ℝ) * c s := by
    simp [height, nearRoute]
  have h12 := abs_le.1 h8
  refine (congrArg abs e).trans_le (abs_le.2 ⟨?_, ?_⟩) <;> linarith

/-- The row of the photon `c`. -/
def photonRow (f : Fin 10) (j : Fin 5) (c : Fin 3) : Fin 3 → ℤ :=
  rowThree f j (.inr ((openThree f j).phot c))

theorem lc_photonRow (f : Fin 10) (j : Fin 5) (c : Fin 3) (w : CLoops) :
    lc (photonRow f j c) 0 w = w c := by
  funext μ
  simp [lc, cv, photonRow, row_openThree', ite_smul]

/-- **Every photon line is on the safe side of the path.** -/
theorem Shifts.safe_photon {c : Fin 3 → ℝ} (h : Shifts m G c) (f : Fin 10) (j : Fin 5)
    (s : Fin 3) :
    Safe (nearRoute c (rest m) (radius m c)) (photonRow f j s) (fun _ => 0) G := by
  refine ⟨_, fun ω => low_rest (h.lt s) (le_of_eq ?_)⟩
  simp [height, nearRoute, photonRow, row_openThree', abs_of_pos (h.pos s)]

/-! ### The integrand -/

theorem ray_near {c : Fin 3 → ℝ} {y₀ : Ext} {ρ : ℝ} {n : ℕ} {a : Fin n → Fin 3 → ℤ} {i : Fin n}
    {r : Fin 3 → ℤ} (hr : r = a i ∨ r = -a i) (s : Fin 2) :
    Ray (nearRoute c y₀ ρ) a i r fun ω => ω.1.2 s := by
  refine ⟨hr, ?_, ‖y₀‖ + ρ, fun ω => ?_⟩
  · exact (continuous_apply s).comp (continuous_snd.comp continuous_subtype_val)
  · refine (norm_le_pi_norm ω.1.2 s).trans ?_
    have h1 := mem_closedBall_iff_norm.1 ω.2.2
    have h2 := norm_le_norm_add_norm_sub' ω.1.2 y₀
    linarith

theorem ray_zero {c : Fin 3 → ℝ} {y₀ : Ext} {ρ : ℝ} {n : ℕ} {a : Fin n → Fin 3 → ℤ} {i : Fin n}
    {r : Fin 3 → ℤ} (hr : r = a i ∨ r = -a i) :
    Ray (nearRoute c y₀ ρ) a i r fun _ => 0 := ⟨hr, continuous_const, 0, fun _ => by simp⟩

/-- **The integrand of each of the fifty graphs** is in the class `Flow`, with an integrable
majorant. -/
theorem Shifts.flow {c : Fin 3 → ℝ} (h : Shifts m G c) (hA : ∀ s, (A s).Decays (G ^ 2))
    (f : Fin 10) (j : Fin 5) : ∃ (k : ℕ) (b : Fin k → Fin 3 → ℤ) (e : Fin k → ℕ), Fair b e ∧
      ∀ μ s t, Flow c (rest m) (radius m c) b e fun ε y w =>
        openKer f j m A ε w (y 0) (y 1) μ s t := by
  obtain ⟨k, b, cls, hr, hc⟩ := limAlloc f j
  refine ⟨k, b, _, fair_of_third hc, fun μ s t => ?_⟩
  have he : ((∑ i : Fin 6, Pi.single (cls (i.castLE (by decide))) 1) + ∑ s : Fin 3,
      (Pi.single (cls ⟨6 + s, by omega⟩) 2 + Pi.single (cls ⟨9 + s, by omega⟩) 2) :
        Fin k → ℕ) = mergeE cls fun i => 2 - limDeg i := by
    funext x
    simp only [mergeE_eq, Pi.add_apply, Pi.single_apply, Finset.sum_filter,
      Fin.sum_univ_succ, Fin.sum_univ_zero, limDeg]
    simp [eq_comm, Fin.castLE, add_assoc]
    ring
  rw [← he, add_comm]
  simp only [openKer, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Flow.sum _ fun u _ => Flow.mul ?_ ?_
  · refine Flow.of_tilt (G := fun ε w => openPhotons f A ε u w)
      (Tilt.prod Finset.univ fun s _ => ?_)
    have hr' (i : Fin 12) (hi : i.val = 6 + s.val ∨ i.val = 9 + s.val) :
        photonRow f j s = b (cls i) ∨ photonRow f j s = -b (cls i) := by
      rw [photonRow, ← limRow_photon f j s i hi]
      exact hr i
    have h1 := Tilt.photonFun (R := nearRoute c (rest m) (radius m c)) (a := b)
      (ray_zero (hr' ⟨6 + s, by omega⟩ (.inl rfl))) (ray_zero (hr' ⟨9 + s, by omega⟩ (.inr rfl)))
      (h.safe_photon f j s) (hA s) (u (ends f s).1) (u (ends f s).2)
    simp only [lc_photonRow] at h1
    exact h1
  · simp only [openLine, openExt_eq]
    refine FlowM.line (P := fun i ε y w => epC m ε (lc (openRow f j i) (y (side j i)) w))
      (fun i => ?_) (openVertex j u μ) s t
    refine FlowM.propagator (ray_near ?_ _) (h.safe_electron f j i _)
    rw [openRow, ← limRow_electron f j i]
    exact hr (i.castLE (by decide))

/-! ### The limit and its derivative -/

theorem pairY_zero (p' p : Fin 4 → ℝ) : pairY p' p 0 = p' := rfl

theorem pairY_one (p' p : Fin 4 → ℝ) : pairY p' p 1 = p := rfl

attribute [local irreducible] openKer

theorem Shifts.tendsto {c : Fin 3 → ℝ} (h : Shifts m G c) (hA : ∀ s, (A s).Decays (G ^ 2))
    (f : Fin 10) (j : Fin 5) {y : Ext} (hy : y ∈ Metric.closedBall (rest m) (radius m c))
    (μ s t : Fin 4) :
    Tendsto (fun ε => openAmp f j m A ε (y 0) (y 1) μ s t) (𝓝[>] 0)
      (𝓝 (I ^ 3 * ∫ ℓ, openKer f j m A 0 (turnPt c ℓ) (y 0) (y 1) μ s t)) := by
  obtain ⟨k, b, e, hf, hF⟩ := h.flow hA f j
  obtain ⟨g, hg⟩ := hF μ s t
  exact hg.tendsto hf hy

/-- **The energy-first integrals exist** at every prescription `0 < ε ≤ 1`, for all external momenta
near rest. -/
theorem integrable_open (hm : 0 < m) (hG : 0 < G) (hA : ∀ c, (A c).Decays (G ^ 2)) :
    ∀ᶠ x : (Fin 4 → ℝ) × (Fin 4 → ℝ) in 𝓝 (restMomentum m, restMomentum m),
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ μ a b, jointEnergyFirstIntegrable 3 fun ℓ =>
        openKer f j m A ε (fun s => cv (ℓ s)) x.1 x.2 μ a b := by
  obtain ⟨β, hβ⟩ := Shifts.exists hm hG
  have h := Shifts.of_unit hm hβ
  obtain ⟨k, b, e, hf, hF⟩ := h.flow hA f j
  have hc : Continuous fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => pairY x.1 x.2 := by
    refine continuous_pi fun s => ?_
    fin_cases s
    · exact continuous_fst
    · exact continuous_snd
  filter_upwards [hc.continuousAt.eventually
    (Metric.closedBall_mem_nhds (rest m) h.radius_pos)] with x hx ε hε μ s t
  have := (hF μ s t).integrable hf hε hx
  simpa only [pairY_zero, pairY_one] using this

/-- **The amplitude has a differentiable limit**: near the pair at rest the limits `ε → 0⁺` exist,
on or off the mass shell, and they are jointly differentiable at rest. -/
theorem smooth_open (hm : 0 < m) (hG : 0 < G) (hA : ∀ c, (A c).Decays (G ^ 2)) :
    SmoothVertex m (openAmp f j m A) := by
  obtain ⟨β, hβ⟩ := Shifts.exists hm hG
  have h := Shifts.of_unit hm hβ
  intro μ s t
  refine ⟨fun y => I ^ 3 * ∫ ℓ, openKer f j m A 0 (turnPt (m • β) ℓ) (y 0) (y 1) μ s t, ?_, ?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds (rest m) h.radius_pos] with y hy
    exact h.tendsto hA f j hy μ s t
  · obtain ⟨k, b, e, hf, hF⟩ := h.flow hA f j
    obtain ⟨g, hg⟩ := hF μ s t
    exact (hg.hasFDerivAt hf h.radius_pos).differentiableAt.const_mul _

/-- The symmetric pair of external momenta along the axis `a`. -/
noncomputable def symm (m : ℝ) (a : Fin 3) (t : ℝ) : Ext :=
  pairY (restMomentum m + (t / 2) • axis a) (restMomentum m - (t / 2) • axis a)

theorem symm_zero (m : ℝ) (a : Fin 3) : symm m a 0 = rest m := by simp [symm, rest]

theorem hasDerivAt_symm (m : ℝ) (a : Fin 3) :
    HasDerivAt (symm m a) (pairY ((1 / 2 : ℝ) • axis a) (-((1 / 2 : ℝ) • axis a))) 0 := by
  have h : HasDerivAt (fun t : ℝ => (t / 2) • axis a) ((1 / 2 : ℝ) • axis a) 0 :=
    ((hasDerivAt_id (0 : ℝ)).div_const 2).smul_const (axis a)
  refine hasDerivAt_pi.2 fun s => ?_
  fin_cases s
  · exact h.const_add _
  · exact h.const_sub _

/-- **The projection of the limit.** The first derivative at rest, which the projection contains,
goes under the integral over the shifted contour. -/
theorem linkProj_open (hm : 0 < m) (hA : ∀ c, (A c).Decays (G ^ 2)) {β : Fin 3 → ℝ}
    (hβ : ShiftThree (G / m) β) {V : VertexFun}
    (hV : ∀ᶠ x in 𝓝 (restMomentum m, restMomentum m),
      EntryLim (openAmp f j m A) x.1 x.2 (V x.1 x.2)) :
    Integrable (fun ℓ => linkProj m (openKer f j m A 0 (shiftPt I (m • β) ℓ))) ∧
      linkProj m V = I ^ 3 * ∫ ℓ, linkProj m (openKer f j m A 0 (shiftPt I (m • β) ℓ)) := by
  have h := Shifts.of_unit hm hβ
  obtain ⟨k, b, e, hf, hF⟩ := h.flow hA f j
  have hρ := h.radius_pos
  have hb : rest m ∈ Metric.closedBall (rest m) (radius m (m • β)) :=
    Metric.mem_closedBall_self hρ.le
  simp only [← turnPt_eq]
  -- the entries of the projected integrand
  set K : (Fin 3 → Fin 4 → ℝ) → VertexFun := fun ℓ => openKer f j m A 0 (turnPt (m • β) ℓ)
  set F : (Fin 3 → Fin 4 → ℝ) → ProjIx → ℂ := fun ℓ => Sum.elim
    (fun k => K ℓ (restMomentum m) (restMomentum m) k.1 k.2.1 k.2.2)
    fun k => m * deriv (fun t : ℝ => K ℓ (symm m k.1 t 0) (symm m k.1 t 1) k.2.1 k.2.2.1 k.2.2.2) 0
    with hFdef
  have e1 (ℓ : Fin 3 → Fin 4 → ℝ) : linkProj m (K ℓ) = seLin (F ℓ) :=
    linkProj_eq_seLin (fun _ _ _ => rfl) fun _ _ _ _ => rfl
  have hder (a : Fin 3) (μ s t : Fin 4) := (hF μ s t).hasDerivAt hf hρ (hasDerivAt_symm m a)
    (symm_zero m a)
  have hint : ∀ k, Integrable fun ℓ => F ℓ k := by
    rintro (⟨μ, s, t⟩ | ⟨a, μ, s, t⟩)
    · obtain ⟨g, hg⟩ := hF μ s t
      have := hg.integrable hf hb
      simp only [rest, pairY_zero, pairY_one] at this
      exact this
    · exact (hder a μ s t).1.const_mul _
  -- the limit near rest
  have hc (a : Fin 3) : Tendsto (fun t : ℝ => (symm m a t 0, symm m a t 1)) (𝓝 0)
      (𝓝 (restMomentum m, restMomentum m)) := by
    have : Continuous fun t : ℝ => (restMomentum m + (t / 2) • axis a,
      restMomentum m - (t / 2) • axis a) := by fun_prop
    simpa [symm, pairY_zero, pairY_one] using this.tendsto 0
  have key (a : Fin 3) : ∀ᶠ t : ℝ in 𝓝 0, ∀ μ s u, V (symm m a t 0) (symm m a t 1) μ s u =
      I ^ 3 * ∫ ℓ, K ℓ (symm m a t 0) (symm m a t 1) μ s u := by
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, symm m a t ∈ Metric.closedBall (rest m) (radius m (m • β)) :=
      (hasDerivAt_symm m a).continuousAt.eventually
        (symm_zero m a ▸ Metric.closedBall_mem_nhds (rest m) hρ)
    filter_upwards [(hc a).eventually hV, h1] with t h2 h3 μ s u
    exact tendsto_nhds_unique (h2 μ s u) (h.tendsto hA f j h3 μ s u)
  change Integrable (fun ℓ => linkProj m (K ℓ)) ∧ _ = I ^ 3 * ∫ ℓ, linkProj m (K ℓ)
  simp only [e1]
  constructor
  · simp only [seLin_eq_sum (F _)]
    exact integrable_finsetSum _ fun k _ => (hint k).mul_const _
  · rw [← seLin_integral hint, ← smul_eq_mul, ← map_smul]
    refine linkProj_eq_seLin (fun μ s t => ?_) fun a μ s t => ?_
    · have h2 := (key 0).self_of_nhds μ s t
      simp only [symm_zero, rest, pairY_zero, pairY_one] at h2
      exact h2
    · have h2 := ((hder a μ s t).2.const_mul (I ^ 3)).congr_of_eventuallyEq
        ((key a).mono fun t ht => ht _ _ _)
      refine (congrArg _ h2.deriv).trans ?_
      simp only [hFdef, Pi.smul_apply, Sum.elim_inr, smul_eq_mul, integral_const_mul]
      ring

end QED.FourLoop.SetThree

end
