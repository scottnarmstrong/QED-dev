module

public import QED.FourLoop.MuonTau.ShellShares.Selected

/-! The self-energy reading of a selected lepton-family sum at the mass shell. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Complex Matrix
open scoped Classical ComplexConjugate Matrix.Norms.Operator

namespace QED.FourLoop.MuonTau

open WickModel (Params Contraction)
open Graded LeptonFamilies
open PowerCounting PowerCounting.Frame PowerCounting.Source PowerCounting.RealForm
open TwoLoop.LimitCovariance TwoLoop.ReflCovariance
open GradedProof GradedProof.GEx2 GradedProof.SE2Real
open Dirac OneLoop ChainProof.RepsIntBB
open Minkowski (dot dot_eq)
open Shares (Selection Irreducible SelfReading)

noncomputable section

variable {F : Type} [Fintype F] [DecidableEq F]
variable {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F} {rep : F → F}
variable {S : Selection 1 0} {p : Vec}

/-- The selected self-energy of order six after removal of the prescription. -/
def selectedSelf (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (S : Selection 1 0) (p : Vec) : Mat :=
  Matrix.of fun i j => (1 / I) * selectedLimit P Φ D S 6 ![p] ![p] ![] ![i] ![j] ![]

variable (hA : Admissible P Φ rep) (hD : BlockedBelow D rep 3) (hs : Irreducible S)
include hA hD hs

theorem selectedSelf_tendsto (h : -(reach P Φ) ^ 2 < dot p p) (i j : Fin 4) :
    Tendsto (fun ε => selfEnergySelPart {P with ε} Φ D S Φ.openLine 3 p i j)
      (𝓝[>] 0) (𝓝 (selectedSelf P Φ D S p i j)) := by
  refine Tendsto.const_mul _ (selectedLimit_tendsto S fun C g hg hc => ?_)
  exact limitValue_tendsto _ _ _ hA.toBlocks (hD.blocked (by omega))
    (.of_one (hs C g hc) (by decide)) (hA.self_clear (hs C g hc) h)

theorem selectedSelf_move {M : RealMat} {A B : Mat} (h : IsSpinLift M A B)
    (hr : -(reach P Φ) ^ 2 < dot p p) :
    A * selectedSelf P Φ D S (M *ᵥ p) * B = selectedSelf P Φ D S p := by
  have he : selectedSelf P Φ D S (M *ᵥ p) = B * selectedSelf P Φ D S p * A := by
    refine Matrix.ext fun i j => ?_
    rw [Frame.expand]
    have hv := covariant_scale (1 / I) (selectedLimit_covariant S (P := P) (Φ := Φ) (D := D)
      (K := 6) (po := ![p]) (pi := ![p]) (q := ![]) (po' := ![M *ᵥ p]) (pi' := ![M *ᵥ p])
      (q' := ![]) (M := M) (S := A) (T := B) fun C g hg hc => by
        have hi := hs C g hc
        have ht := hA.self_ray hi (p := M *ᵥ p) (by rwa [spin_orth h p p])
        have hh := limitValue_covariant hA (hD.blocked (C := C) (g := g) (by omega))
          (.of_one hi (by decide)) h (hA.self_ray hi hr)
          (by rw [act_one, act_empty]; exact ht)
        intro e
        simpa only [act_one, act_empty] using hh e) (spinPair (i,j))
    rw [← spinPair.sum_comp] at hv
    simp only [Fintype.sum_prod_type, spin_action] at hv
    exact hv
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.mul_eq_one, Matrix.one_mul,
    Matrix.mul_assoc, h.mul_eq_one, Matrix.mul_one]

theorem selectedSelf_analytic {v : ℝ → Vec} (h : -(reach P Φ) ^ 2 < dot (v 0) (v 0))
    (hv : Curve v) (i j : Fin 4) : AnalyticAt ℝ (fun t => selectedSelf P Φ D S (v t) i j) 0 := by
  refine analyticAt_const.mul (selectedLimit_analytic S fun C g hg hc => ?_)
  exact limitValue_analytic ![i] ![j] ![] hA.toBlocks
    (hD.blocked (by omega)) (.of_one (hs C g hc) (by decide))
    (hA.self_clear (hs C g hc) h) hv.self_path

theorem selectedSelf_form (hr : -(reach P Φ) ^ 2 < dot p p) :
    selectedSelf P Φ D S p = form (Φ.mass Φ.openLine) (coeffA (selectedSelf P Φ D S))
      (coeffB (Φ.mass Φ.openLine) (selectedSelf P Φ D S)) p := by
  have hM := hA.mass_pos Φ.openLine
  have h0 : -(reach P Φ) ^ 2 < dot ((0 : ℝ) • SE2.nullVec) ((0 : ℝ) • SE2.nullVec) := by
    simpa [dot_eq] using neg_neg_of_pos (sq_pos_of_pos hA.reach_pos)
  obtain ⟨u, v, h⟩ := SE2.exists_seMat_of_cov (T := reach P Φ) (W := selectedSelf P Φ D S)
    (fun a ha p hp => by
      rw [← reflectMatrix_mulVec]
      exact selectedSelf_move hA hD hs (isSpinLift_reflect ha) hp)
    (fun i j => by
      have ht := (selectedSelf_analytic hA hD hs h0 (mul_curve SE2.nullVec) i j).continuousAt.tendsto
      simpa only [zero_smul] using ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have hm : (Φ.mass Φ.openLine : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hf (x : Vec) (hx : -(reach P Φ) ^ 2 < dot x x) :
      selectedSelf P Φ D S x = form (Φ.mass Φ.openLine) u (fun t => v t / Φ.mass Φ.openLine) x := by
    rw [h x hx, SE2.seMat, form, div_mul_cancel₀ _ hm]
  obtain ⟨ha, hb⟩ := read_coeffs hM (hf (PowerCounting.axis (dot p p)) (by rwa [axis_sq]))
  rw [hf p hr]
  simp only [form, ha, hb]

theorem selectedSelf_sharp (hr : -(reach P Φ) ^ 2 < dot p p) :
    sharp (selectedSelf P Φ D S p) = selectedSelf P Φ D S p := by
  have hx := Skew.normalize (selectedLimit_skew S (P := P) (Φ := Φ) (D := D) (K := 6)
    (po := ![p]) (pi := ![p]) (q := ![]) fun C g hg hc =>
      limitValue_conj hA (hD.blocked (C := C) (g := g) (by omega))
        (.of_one (hs C g hc) (by decide)) (hA.self_ray (hs C g hc) hr))
  refine Matrix.ext fun i j => ?_
  rw [expand_sharp]
  have he := hx (spinPair (i,j))
  unfold transform RealForm.mirror at he
  rw [← spinPair.sum_comp] at he
  simp only [Fintype.sum_prod_type, spin_action] at he
  exact he

/-- The scalar shell function of the selected self-energy. -/
def selectedShell (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (S : Selection 1 0) : ℝ → ℂ := PowerCounting.scalar (Φ.mass Φ.openLine) (selectedSelf P Φ D S)

theorem selectedShell_real {z : ℝ} (hz : -(reach P Φ) ^ 2 < -z ^ 2) :
    conj (selectedShell P Φ D S z) = selectedShell P Φ D S z := by
  obtain ⟨ha, hb⟩ := coeffs (m := Φ.mass Φ.openLine)
    (selectedSelf_sharp hA hD hs (p := PowerCounting.axis (-z ^ 2)) (by rwa [axis_sq]))
  simp only [selectedShell, PowerCounting.scalar, shellFun, map_add, map_mul, ha, hb, conj_ofReal]

theorem selectedShell_hasDeriv :
    HasDerivAt (selectedShell P Φ D S)
      ((deriv (selectedShell P Φ D S) (-Φ.mass Φ.openLine)).re : ℂ) (-Φ.mass Φ.openLine) := by
  have hM := hA.mass_pos Φ.openLine
  have hr := hA.lightRadius_pos
  have hz : -(reach P Φ) ^ 2 < -(-Φ.mass Φ.openLine) ^ 2 := by
    unfold LeptonFamilies.reach
    nlinarith
  have h0 : -(reach P Φ) ^ 2 < dot (shellPath (Φ.mass Φ.openLine) 0) (shellPath (Φ.mass Φ.openLine) 0) := by
    rw [shellPath, axis_sq, zero_sub]
    exact hz
  obtain ⟨-, hd⟩ := mass_derivative (m := Φ.mass Φ.openLine) (F := selectedSelf P Φ D S)
    (H := Matrix.of fun i j =>
      deriv (fun t => selectedSelf P Φ D S (shellPath (Φ.mass Φ.openLine) t) i j) 0)
    fun i j => by
      have ha := selectedSelf_analytic hA hD hs h0 (curve_shell _) i j
      exact ⟨ha, ha.differentiableAt.hasDerivAt⟩
  have hreal : ∀ᶠ z : ℝ in 𝓝 (-Φ.mass Φ.openLine), -(reach P Φ) ^ 2 < -z ^ 2 :=
    continuousAt_const.eventually_lt (continuousAt_id.pow 2).neg hz
  change HasDerivAt (selectedShell P Φ D S) _ _ at hd
  have ha := (hd.star.congr_of_eventuallyEq
    (hreal.mono fun z h => (selectedShell_real hA hD hs h).symm)).unique hd
  rw [hd.deriv]
  obtain ⟨a, h⟩ := Complex.conj_eq_iff_real.mp ha
  have he := congrArg Complex.re h
  simp only [ofReal_re] at he
  rw [he, ← h]
  exact hd

/-- The real value and slope determined by the selected prescription limit give
an actual self-energy reading of the cleared selection. -/
theorem selectedSelf_reading :
    SelfReading P Φ D S Φ.openLine (selectedShell P Φ D S (-Φ.mass Φ.openLine)).re
      (deriv (selectedShell P Φ D S) (-Φ.mass Φ.openLine)).re := by
  have hM := hA.mass_pos Φ.openLine
  have hr := hA.lightRadius_pos
  have hz : -(reach P Φ) ^ 2 < -(-Φ.mass Φ.openLine) ^ 2 := by
    unfold LeptonFamilies.reach
    nlinarith
  refine ⟨lightRadius P, hr, coeffA (selectedSelf P Φ D S),
    coeffB (Φ.mass Φ.openLine) (selectedSelf P Φ D S), fun p hp α β => ?_, ?_, ?_⟩
  · have ht := selectedSelf_tendsto hA hD hs hp α β
    rwa [selectedSelf_form hA hD hs hp] at ht
  · have hx := selectedShell_real hA hD hs hz
    obtain ⟨s, he⟩ := Complex.conj_eq_iff_real.mp hx
    have he' := congrArg Complex.re he
    simp only [ofReal_re] at he'
    rw [he', ← he]
    simp only [selectedShell, PowerCounting.scalar, shellFun, neg_sq]
  · exact selectedShell_hasDeriv hA hD hs

end
end QED.FourLoop.MuonTau

end
