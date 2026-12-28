/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.OpenLine
public import QED.GradedProof.LeptonFamilies.PhotonData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The self-energy of every lepton on its own mass shell

The limit `ε → 0⁺` of the self-energy of the open lepton, of mass `M = Φ.mass Φ.openLine`, for
`p² > -(M + r)²` with `r = lightRadius P`: it exists (`selfLimit_tendsto`), it is
`A(p²) p̸ + B(p²) M` (`selfLimit_form`), it is analytic along curves of momenta
(`selfLimit_analytic`) and real (`selfLimit_sharp`). So the mass and field conditions of each order
hold up to two real numbers (`selfData_exists`).
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.Graded
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Plane QED.PowerCounting.Source
open QED.PowerCounting.RealForm
open QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.ReflCovariance
open QED.Numerical.Level QED.GradedProof QED.GradedProof.GEx2 QED.GradedProof.SE2Real
open QED.Minkowski (dot dot_eq)
open scoped Classical Matrix ComplexConjugate

namespace QED.LeptonFamilies

noncomputable section

variable {F : Type} [Fintype F] [DecidableEq F] (P : Params) (Φ : Lepton.Flavors F)
  (D : Counterterms F)

/-- The limit of the self-energy of order `e^{2k}` of the open lepton. -/
def selfLimit (k : ℕ) (p : Vec) : Mat :=
  Matrix.of fun α β => (1 / Complex.I) * limitPart P Φ D 1 0 (2 * k) ![p] ![p] ![] ![α] ![β] ![]

/-- The boundary of the region of analyticity: the mass of the open lepton plus the lightest
mass. -/
def reach (P : Params) (Φ : Lepton.Flavors F) : ℝ := Φ.mass Φ.openLine + lightRadius P

variable {P Φ D} {rep : F → F} {k : ℕ} {p : Vec}

theorem Admissible.reach_pos (hA : Admissible P Φ rep) : 0 < LeptonFamilies.reach P Φ :=
  add_pos (hA.mass_pos _) hA.lightRadius_pos

theorem selfLimit_tendsto (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k)
    (h : -(LeptonFamilies.reach P Φ) ^ 2 < dot p p) (α β : Fin 4) :
    Tendsto (fun ε => selfEnergyPart {P with ε} Φ D Φ.openLine k p α β) (𝓝[>] 0)
      (𝓝 (selfLimit P Φ D k p α β)) := by
  refine Tendsto.const_mul _ (limitPart_tendsto fun C g hg hc => ?_)
  exact limitValue_tendsto _ _ _ hA.toBlocks (hD.blocked (by omega)) (.of_one hc (by decide))
    (hA.self_clear hc h)

theorem Admissible.self_ray (hA : Admissible P Φ rep) {N : ℕ} {κ : Fin N → Wick.VertexKind}
    {C : Contraction 1 0 κ} (hc : IsOnePI C) (h : -(LeptonFamilies.reach P Φ) ^ 2 < dot p p) :
    RayClear P Φ C ![p] ![p] ![] := by
  intro t ht
  rw [smul_singleton, smul_empty]
  exact hA.self_clear hc (safe_scale h hA.reach_pos ht)

/-! ### Lorentz covariance and the two form factors -/

variable {M : RealMat} {S T : Mat}

theorem selfLimit_move (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k)
    (h : IsSpinLift M S T) (hr : -(LeptonFamilies.reach P Φ) ^ 2 < dot p p) :
    S * selfLimit P Φ D k (M *ᵥ p) * T = selfLimit P Φ D k p := by
  have he : selfLimit P Φ D k (M *ᵥ p) = T * selfLimit P Φ D k p * S := by
    refine Matrix.ext fun i j => ?_
    rw [Frame.expand]
    have hv := covariant_scale (1 / Complex.I) (limitPart_covariant (P := P) (Φ := Φ) (D := D)
      (K := 2 * k) (po := ![p]) (pi := ![p]) (q := ![]) (po' := ![M *ᵥ p]) (pi' := ![M *ᵥ p])
      (q' := ![]) (M := M) (S := S) (T := T)
      fun C g hg hc => by
        have ht := hA.self_ray hc (p := M *ᵥ p) (by rwa [spin_orth h p p])
        have hh := limitValue_covariant hA (hD.blocked (C := C) (g := g) (by omega))
          (.of_one hc (by decide)) h (hA.self_ray hc hr)
          (by rw [act_one, act_empty]; exact ht)
        intro e
        simpa only [act_one, act_empty] using hh e) (spinPair (i, j))
    rw [← spinPair.sum_comp] at hv
    simp only [Fintype.sum_prod_type, spin_action] at hv
    exact hv
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.mul_eq_one, Matrix.one_mul,
    Matrix.mul_assoc, h.mul_eq_one, Matrix.mul_one]

/-- The self-energy is analytic along every polynomial curve of momenta in the region. -/
theorem selfLimit_analytic (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k) {v : ℝ → Vec}
    (h : -(LeptonFamilies.reach P Φ) ^ 2 < dot (v 0) (v 0)) (hv : Curve v) (i j : Fin 4) :
    AnalyticAt ℝ (fun t => selfLimit P Φ D k (v t) i j) 0 := by
  have hh (N : ℕ) (κ : Fin N → Wick.VertexKind) (C : Contraction 1 0 κ) (g : Grading κ)
      (hg : gradedOrder κ g = 2 * k) (hc : IsOnePI C) :
      AnalyticAt ℝ (fun t => limitValue P Φ D C g ![v t] ![v t] ![] ![i] ![j] ![]) 0 :=
    limitValue_analytic (P := P) (D := D) (g := g) ![i] ![j] ![] hA.toBlocks
      (hD.blocked (C := C) (by omega)) (.of_one hc (by decide)) (hA.self_clear hc h) hv.self_path
  have hs {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ) (h : ∀ i ∈ s, AnalyticAt ℝ (f i) 0) :
      AnalyticAt ℝ (fun t => ∑ i ∈ s, f i t) 0 := by
    simpa only [Finset.sum_fn] using s.analyticAt_sum h
  simp only [selfLimit, limitPart, Matrix.of_apply]
  refine analyticAt_const.mul (hs _ _ fun N _ => analyticAt_const.mul ?_)
  refine hs _ _ fun κ _ => hs _ _ fun g hg => hs _ _ fun C hc => analyticAt_const.mul ?_
  exact hh N κ C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

theorem selfLimit_form (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k)
    (hr : -(LeptonFamilies.reach P Φ) ^ 2 < dot p p) :
    selfLimit P Φ D k p = form (Φ.mass Φ.openLine) (coeffA (selfLimit P Φ D k))
      (coeffB (Φ.mass Φ.openLine) (selfLimit P Φ D k)) p := by
  have hM := hA.mass_pos Φ.openLine
  have h0 : -(LeptonFamilies.reach P Φ) ^ 2 <
      dot ((0 : ℝ) • SE2.nullVec) ((0 : ℝ) • SE2.nullVec) := by
    simpa [dot_eq] using neg_neg_of_pos (sq_pos_of_pos hA.reach_pos)
  obtain ⟨u, v, h⟩ := SE2.exists_seMat_of_cov (T := LeptonFamilies.reach P Φ)
    (W := selfLimit P Φ D k)
    (fun a ha p hp => by
      rw [← reflectMatrix_mulVec]
      exact selfLimit_move hA hD (isSpinLift_reflect ha) hp)
    (fun i j => by
      have ht := (selfLimit_analytic hA hD h0 (mul_curve SE2.nullVec) i j).continuousAt.tendsto
      simpa only [zero_smul] using ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have hm : (Φ.mass Φ.openLine : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hf (x : Vec) (hx : -(LeptonFamilies.reach P Φ) ^ 2 < dot x x) :
      selfLimit P Φ D k x =
        form (Φ.mass Φ.openLine) u (fun t => v t / Φ.mass Φ.openLine) x := by
    rw [h x hx, SE2.seMat, form, div_mul_cancel₀ _ hm]
  obtain ⟨ha, hb⟩ := read_coeffs hM (hf (PowerCounting.axis (dot p p)) (by rwa [axis_sq]))
  rw [hf p hr]
  simp only [form, ha, hb]

/-! ### Reality -/

theorem selfLimit_sharp (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k)
    (hr : -(LeptonFamilies.reach P Φ) ^ 2 < dot p p) :
    sharp (selfLimit P Φ D k p) = selfLimit P Φ D k p := by
  have hx := Skew.normalize (limitPart_skew (P := P) (Φ := Φ) (D := D) (K := 2 * k)
    (po := ![p]) (pi := ![p]) (q := ![]) fun C g hg hc =>
      limitValue_conj hA (hD.blocked (C := C) (g := g) (by omega)) (.of_one hc (by decide))
        (hA.self_ray hc hr))
  refine Matrix.ext fun i j => ?_
  rw [expand_sharp]
  have he := hx (spinPair (i, j))
  unfold transform RealForm.mirror at he
  rw [← spinPair.sum_comp] at he
  simp only [Fintype.sum_prod_type, spin_action] at he
  exact he

theorem selfLimit_real (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k) {z : ℝ}
    (hz : -(LeptonFamilies.reach P Φ) ^ 2 < -z ^ 2) :
    conj (PowerCounting.scalar (Φ.mass Φ.openLine) (selfLimit P Φ D k) z) =
      PowerCounting.scalar (Φ.mass Φ.openLine) (selfLimit P Φ D k) z := by
  obtain ⟨ha, hb⟩ := coeffs (m := Φ.mass Φ.openLine)
    (selfLimit_sharp hA hD (p := PowerCounting.axis (-z ^ 2)) (by rwa [axis_sq]))
  simp only [PowerCounting.scalar, shellFun, map_add, map_mul, ha, hb, Complex.conj_ofReal]

/-! ### The mass and field conditions -/

/-- **Mass and field conditions of the open lepton**: on its mass shell the self-energy of order
`e^{2k}` and its derivative are two real numbers. -/
theorem openData_exists (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k) :
    ∃ s a, SelfData P Φ D k Φ.openLine s a := by
  have hM := hA.mass_pos Φ.openLine
  have hr := hA.lightRadius_pos
  have hz : -(LeptonFamilies.reach P Φ) ^ 2 < -(-Φ.mass Φ.openLine) ^ 2 := by
    unfold LeptonFamilies.reach
    nlinarith
  have h0 : -(LeptonFamilies.reach P Φ) ^ 2 <
      dot (shellPath (Φ.mass Φ.openLine) 0) (shellPath (Φ.mass Φ.openLine) 0) := by
    rw [shellPath, axis_sq, zero_sub]
    exact hz
  obtain ⟨-, hd⟩ := mass_derivative (m := Φ.mass Φ.openLine) (F := selfLimit P Φ D k)
    (H := Matrix.of fun i j =>
      deriv (fun t => selfLimit P Φ D k (shellPath (Φ.mass Φ.openLine) t) i j) 0)
    fun i j => by
      have ha := selfLimit_analytic hA hD h0 (curve_shell _) i j
      exact ⟨ha, ha.differentiableAt.hasDerivAt⟩
  have hreal : ∀ᶠ z : ℝ in 𝓝 (-Φ.mass Φ.openLine),
      -(LeptonFamilies.reach P Φ) ^ 2 < -z ^ 2 :=
    continuousAt_const.eventually_lt (continuousAt_id.pow 2).neg hz
  obtain ⟨s, hs⟩ := Complex.conj_eq_iff_real.mp (selfLimit_real hA hD hz)
  obtain ⟨a, ha⟩ := Complex.conj_eq_iff_real.mp ((hd.star.congr_of_eventuallyEq
    (hreal.mono fun z h => (selfLimit_real hA hD h).symm)).unique hd)
  refine ⟨s, a, lightRadius P, hr, coeffA (selfLimit P Φ D k),
    coeffB (Φ.mass Φ.openLine) (selfLimit P Φ D k), fun p hp α β => ?_, ?_, ?_⟩
  · have ht := selfLimit_tendsto hA hD hp α β
    rwa [selfLimit_form hA hD hp] at ht
  · rw [← hs, PowerCounting.scalar, shellFun, neg_sq]
  · rw [← ha]
    exact hd

/-- The same family of leptons with the external lepton `f`. -/
theorem Admissible.at (hA : Admissible P Φ rep) (f : F) :
    Admissible P {Φ with openLine := f} rep :=
  { idem := hA.idem, charge := hA.charge, mass := hA.mass, electron_pos := hA.electron_pos,
    photon_pos := hA.photon_pos, cutoff_pos := hA.cutoff_pos, lightest := hA.lightest }

/-- **Mass and field conditions of every lepton `f`**, each on its own mass shell. -/
theorem selfData_exists (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k) (f : F) :
    ∃ s a, SelfData P Φ D k f s a := openData_exists (hA.at f) hD

end

end QED.LeptonFamilies

end
