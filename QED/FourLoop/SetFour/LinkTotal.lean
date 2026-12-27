/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LinkLimit
public import QED.FourLoop.SetFour.RingLongFlavour
public import QED.ChainProof.SetDWardIntegrated
import QED.ChainProof.SetDWardFTC
import QED.ChainProof.SetDWardOuterEnergy
import QED.GradedProof.X0Sep
import QED.TwoLoop.ClassLimitVP

/-!
# The total derivative of the triangle times a function of the photon momenta

`gainSum` depends only on the first two loop momenta. It is therefore constant along the shifts of
the momentum of the closed loop, and bounded and continuous at real momenta. The total derivative of
the light-by-light triangles times `gainSum` is the derivative of an integrable function
(`joint_triangle_gain`), and its energy-first integral is zero (`total_zero`).
-/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology Matrix.Norms.Operator

namespace QED.FourLoop.Link

open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.ChainProof.SetDWard QED.ChainProof.SetDNest
open QED.TwoLoop (jointEnergyFirstIntegrable jointEnergyFirstIntegral)
open QED.TwoLoop.ClassIntegrable (jointEnergyFirstIntegrable_add)
open QED.TwoLoop.ClassLimit (jointEnergyFirstIntegrable_const_mul)
open QED.GradedProof.X0 (jointEnergyFirstIntegrable_sum')
open QED.TwoLoop.Bridge (propDenom propDenom_ne_zero photonPropagator_eq_sub
  photonPropagator_eq_mul)
open QED.GradedProof.VP2 (tr3 isOddG_gamma)
open QED.OneLoop (photonPropagator electronPropagator)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainPilot.KS (Physical)
open QED.WickModel (Params)
open QED.OrderNine

variable {X : Params}

/-! ### The factor of the photon momenta at real momenta -/

/-- The factor does not depend on the momentum of the closed loop. -/
theorem gainSum_congr (D : Ct) (ε : ℝ) (q : Fin 4 → ℝ) {ℓ ℓ' : Fin 3 → Fin 4 → ℝ}
    (h0 : ℓ 0 = ℓ' 0) (h1 : ℓ 1 = ℓ' 1) :
    gainSum X D ε q (fun s => cv (ℓ s)) = gainSum X D ε q fun s => cv (ℓ' s) := by
  unfold gainSum photonSq
  refine Finset.sum_congr rfl fun i _ => ?_
  have : photonC q i (fun s => cv (ℓ s)) = photonC q i fun s => cv (ℓ' s) := by
    fin_cases i <;> simp [photonC, lc, Fin.sum_univ_three, h0, h1]
  rw [this]

theorem photonSq_im (q : Fin 4 → ℝ) (i : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ) :
    (photonSq q i fun s => cv (ℓ s)).im = 0 := by
  rw [photonSq, photonC, QED.ChainProof.SetALinkV.lc_cv, dotC_cv, ofReal_im]

theorem gainSum_bound (h : Physical X) (D : Ct) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (q : Fin 4 → ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ ℓ : Fin 3 → Fin 4 → ℝ, ‖gainSum X D ε q fun s => cv (ℓ s)‖ ≤ K := by
  obtain ⟨K, hK⟩ := (mild_gainC h D).bdd ε hε.1 hε.2
  have hb (i : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ) :
      ‖gainC X D ε (photonSq q i fun s => cv (ℓ s))‖ ≤ K := hK _ (.inl (photonSq_im q i ℓ).le)
  refine ⟨∑ _i : Fin 3, K, ?_, fun ℓ => norm_sum_le_of_le _ fun i _ => hb i ℓ⟩
  exact Finset.sum_nonneg fun i _ => (norm_nonneg _).trans (hb i 0)

theorem continuous_gainSum (h : Physical X) (D : Ct) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (q : Fin 4 → ℝ) :
    Continuous fun ℓ : Fin 3 → Fin 4 → ℝ => gainSum X D ε q fun s => cv (ℓ s) := by
  have hv : Continuous fun (ℓ : Fin 3 → Fin 4 → ℝ) (s : Fin 3) => cv (ℓ s) :=
    continuous_pi fun s => continuous_pi fun μ =>
      continuous_ofReal.comp ((continuous_apply μ).comp (continuous_apply s))
  have hs (i : Fin 3) : Continuous (photonSq q i) :=
    (differentiable_dotC.comp (QED.ChainProof.SetALinkV.differentiable_lc _ _)).continuous
  refine continuous_finsetSum _ fun i _ => continuous_iff_continuousAt.2 fun ℓ => ?_
  exact ContinuousAt.comp (f := fun ℓ : Fin 3 → Fin 4 → ℝ => photonSq q i fun s => cv (ℓ s))
    ((mild_gainC h D).diff ε hε.1 hε.2 _ (.inl (photonSq_im q i ℓ).le)).continuousAt
    ((hs i).comp hv).continuousAt

/-! ### The primitive is integrable -/

/-- The exponents of the lines outside the closed loop. -/
def outsideExpo : Fin 6 → ℕ :=
  ∑ i : Fin 3, (Pi.single (photonRow i) 2 + Pi.single (photonRow i) 2) +
    (Pi.single 0 1 + Pi.single 2 1)

/-- The lines outside the closed loop at complex momenta. -/
noncomputable def outside (X : Params) (u : Fin 3 → Fin 4) (α β : Fin 4) (ω : Corner (topQ X))
    (w : CLoops) : ℂ :=
  (∏ i, ((Minkowski.metric (u i) (u i) * (X.Λ ^ 2 - X.mγ ^ 2) : ℝ) : ℂ) *
    ((denC X.mγ ω.1.1 (photonC (shellQ X.m ω.1.2) i w))⁻¹ *
      (denC X.Λ ω.1.1 (photonC (shellQ X.m ω.1.2) i w))⁻¹)) *
    (Dirac.gamma (u 0) * epC X.m ω.1.1 (lc ![-1, 0, 0] (shellLine X 1 1 ω) w) *
      Dirac.gamma (u 1) * epC X.m ω.1.1 (lc ![-1, -1, 0] (shellLine X 1 1 ω) w) *
      Dirac.gamma (u 2)) α β

theorem tilt_outside (h : Physical X) (o : Bool) (u : Fin 3 → Fin 4) (α β : Fin 4) :
    Tilt (shellRoute X) (sdWardRows o) outsideExpo (outside X u α β) := by
  have hγ := h.hγ
  have hL := h.hL
  have r0 : (![-1, 0, 0] : Fin 3 → ℤ) = sdWardRows o 0 ∨
      (![-1, 0, 0] : Fin 3 → ℤ) = -sdWardRows o 0 := by revert o; decide
  have r2 : (![-1, -1, 0] : Fin 3 → ℤ) = sdWardRows o 2 ∨
      (![-1, -1, 0] : Fin 3 → ℤ) = -sdWardRows o 2 := by revert o; decide
  have hP := Tilt.prod (R := shellRoute X) (a := sdWardRows o) Finset.univ fun i _ =>
    ((tilt_pole h (M := X.mγ) (by linarith) o i).mul
      (tilt_pole h (M := X.Λ) (by linarith) o i)).const_mul
        ((Minkowski.metric (u i) (u i) * (X.Λ ^ 2 - X.mγ ^ 2) : ℝ) : ℂ)
  have c0 := Cell.propagator (ray_shell (X := X) r0 1 1) (safe_open h rfl le_rfl)
  have c2 := Cell.propagator (ray_shell (X := X) r2 1 1) (safe_open h rfl le_rfl)
  have hE := ((((Cell.const (R := shellRoute X) (a := sdWardRows o) (Dirac.gamma (u 0))).mul
    c0).mul (Cell.const (Dirac.gamma (u 1)))).mul c2).mul (Cell.const (Dirac.gamma (u 2)))
  have := hP.mul (hE α β)
  simp only [zero_add, add_zero] at this
  exact this

private theorem propDenom_neg (M ε : ℝ) (k : Fin 4 → ℝ) : propDenom M ε (-k) = propDenom M ε k := by
  simp [propDenom, Minkowski.dot]

/-- The lines outside the closed loop at real momenta. -/
theorem outside_real (h : Physical X) {ε Q : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (hQ : Q ∈ Ioo 0 (topQ X))
    (u : Fin 3 → Fin 4) (α β : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) :
    outside X u α β (corner h ε Q) (fun s => cv (ℓ s)) =
      sdExterior { X with ε } X.m (restMomentum X.m) (shellQ X.m Q) ℓ u α β := by
  have hω := corner_eq h ⟨hε.1.le, hε.2⟩ ⟨hQ.1.le, hQ.2.le⟩
  have e0 : rowMom3 ![-1, 0, 0] (shellLine X 1 1 (corner h ε Q)) ℓ =
      restMomentum X.m + shellQ X.m Q - ℓ 0 := by
    simp only [rowMom3, shellLine, hω, Fin.sum_univ_three]
    simp
    abel
  have e2 : rowMom3 ![-1, -1, 0] (shellLine X 1 1 (corner h ε Q)) ℓ =
      restMomentum X.m + sdAbsorbed (shellQ X.m Q) ℓ 2 := by
    simp only [rowMom3, shellLine, hω, Fin.sum_univ_three, sdAbsorbed]
    simp
    abel
  have eP (i : Fin 3) : photonC (shellQ X.m Q) i (fun s => cv (ℓ s)) =
      cv (-(-sdAbsorbed (shellQ X.m Q) ℓ i)) ∨ photonC (shellQ X.m Q) i (fun s => cv (ℓ s)) =
      cv (-sdAbsorbed (shellQ X.m Q) ℓ i) := by
    simp only [photonC, QED.ChainProof.SetALinkV.lc_cv]
    fin_cases i
    · left; congr 1; simp [rowMom3, sdAbsorbed, Fin.sum_univ_three]
    · left; congr 1; simp [rowMom3, sdAbsorbed, Fin.sum_univ_three]
    · right; congr 1; simp [rowMom3, sdAbsorbed, Fin.sum_univ_three]; abel
  have eD (M : ℝ) (i : Fin 3) : denC M ε (photonC (shellQ X.m Q) i fun s => cv (ℓ s)) =
      propDenom M ε (-sdAbsorbed (shellQ X.m Q) ℓ i) := by
    rcases eP i with h | h <;> rw [h, denC_real]
    rw [propDenom_neg]
  unfold outside sdExterior
  simp only [QED.ChainProof.SetALinkV.lc_cv, e0, e2, epC_cv]
  simp only [hω, eD, photonPropagator_eq_mul _ _ hε.1.ne']

private theorem moments (h : Physical X) : ∑ f, (flavors X).coeff f = 0 ∧
    ∑ f, (flavors X).coeff f * (flavors X).mass f ^ 2 = 0 := by
  have ha := h.ha
  have hb := h.hb
  constructor
  · rw [Fintype.sum_sum_type, Fintype.sum_empty (ι := Fin 0 × Fin 3), add_zero, Fin.sum_univ_three]
    exact ha
  · rw [Fintype.sum_sum_type, Fintype.sum_empty (ι := Fin 0 × Fin 3), add_zero, Fin.sum_univ_three]
    change 1 * X.m ^ 2 + X.c₁ * X.M₁ ^ 2 + X.c₂ * X.M₂ ^ 2 = 0
    rwa [one_mul]

private theorem flavor_mass (h : Physical X) (f : Fin 3 ⊕ Fin 0 × Fin 3) :
    X.m ≤ (flavors X).mass f := by
  rcases f with f | ⟨j, _⟩
  · exact mass_ge h f
  · exact j.elim0

/-- The class of the propagator `i` in the order of the trace. -/
def traceRow (i : Fin 3) : Fin 6 := i.rev.natAdd 3

private theorem traceRow_le : ∀ (o : Bool) (i : Fin 3), |sdWardRows o (traceRow i) 0| ≤ 1 := by
  decide +kernel

/-- The flavour sum of one oriented triangle, with the lines outside of it and the factor of the
photon momenta, is integrable. -/
theorem joint_term_gain (h : Physical X) (D : Ct) {ε Q : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hQ : Q ∈ Ioo 0 (topQ X)) (u : Fin 3 → Fin 4) (α β : Fin 4) (o : Bool) :
    jointEnergyFirstIntegrable 3 fun ℓ => ∑ f, ((flavors X).coeff f : ℂ) *
      (sdTriangleTerm { X with ε } X.m ((flavors X).mass f) (restMomentum X.m) (shellQ X.m Q) u
        α β o ℓ * gainSum X D ε (shellQ X.m Q) fun s => cv (ℓ s)) := by
  have hω := corner_eq h ⟨hε.1.le, hε.2⟩ ⟨hQ.1.le, hQ.2.le⟩
  have hG : Tilt (shellRoute X) (sdWardRows o) 0 fun ω w =>
      gainSum X D ω.1.1 (shellQ X.m ω.1.2) w :=
    Tilt.sum Finset.univ fun i _ => tilt_photon_mild h (mild_gainC h D) o i
  have hW := (tilt_outside h o u α β).mul hG
  have hc (j : Fin 3) : BasisCrit (sdWardRows o) (triExp (outsideExpo + 0) traceRow j) 5 := by
    have : triExp (outsideExpo + 0) traceRow j =
        sdWardBase + sdWardAdd j.rev 1 + sdWardAdd j.rev 1 := by
      revert j; decide +kernel
    rw [this]
    exact sd_basis_derivative o j.rev j.rev
  have hr (i : Fin 3) : |sdWardRows o (traceRow i) 0| ≤ 1 := traceRow_le o i
  have key := triangle_integrable (R := shellRoute X) (c := traceRow)
    (r := fun i => sdWardRows o (traceRow i)) (q := fun _ => shellLine X 0 1)
    (fun i => ray_shell (.inl rfl) 0 1)
    ![Dirac.gamma (u 2), Dirac.gamma (u (if o then 0 else 1)),
      Dirac.gamma (u (if o then 1 else 0))] hW
    (fun i => by fin_cases i <;> exact isOddG_gamma _) hc (flavors X).coeff (flavors X).mass X.m
    (moments h).1 (moments h).2 (fun i => safe_loop h (hr i) (by simp) le_rfl)
    (fun i f => safe_loop h (hr i) (by simp) (flavor_mass h f)) (ω := corner h ε Q)
    (by rw [shellRoute_ε, hω]; exact hε.1)
  have hs : shellLine X 0 1 (corner h ε Q) = shellQ X.m Q := by simp [shellLine, hω]
  refine (iff_of_eq (congrArg _ (funext fun ℓ => ?_))).mp key
  have hk (i : Fin 3) : rowMom3 (sdWardRows o (traceRow i)) (shellQ X.m Q) ℓ =
      sdTriangleMomentum o (shellQ X.m Q) ℓ i.rev := sd_triangle_rowMomentum o _ ℓ i.rev
  simp only [outside_real h hε hQ, hs, hk, shellRoute_ε, hω, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have ht : (tr3 ![Dirac.gamma (u 2), Dirac.gamma (u (if o then 0 else 1)),
      Dirac.gamma (u (if o then 1 else 0))] fun i => electronPropagator ((flavors X).mass f) ε
        (sdTriangleMomentum o (shellQ X.m Q) ℓ i.rev)) =
      sdTriangleWord (Dirac.gamma (u (if o then 1 else 0))) (Dirac.gamma (u (if o then 0 else 1)))
        (Dirac.gamma (u 2))
        (electronPropagator ((flavors X).mass f) ε (sdTriangleMomentum o (shellQ X.m Q) ℓ 0))
        (electronPropagator ((flavors X).mass f) ε (sdTriangleMomentum o (shellQ X.m Q) ℓ 1))
        (electronPropagator ((flavors X).mass f) ε (sdTriangleMomentum o (shellQ X.m Q) ℓ 2)) := rfl
  rw [ht]
  simp only [sdTriangleTerm]
  ring

/-- **The primitive is integrable**: the light-by-light triangles times the factor of the photon
momenta. -/
theorem joint_triangle_gain (h : Physical X) (D : Ct) {ε Q : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hQ : Q ∈ Ioo 0 (topQ X)) (α β : Fin 4) :
    jointEnergyFirstIntegrable 3 fun ℓ => sdModelTriangle { X with ε } (flavors X)
      (restMomentum X.m) (shellQ X.m Q) α β ℓ *
        gainSum X D ε (shellQ X.m Q) fun s => cv (ℓ s) := by
  have key := jointEnergyFirstIntegrable_const_mul (sdModelNorm { X with ε })
    (jointEnergyFirstIntegrable_sum' Finset.univ fun u₁ _ =>
      jointEnergyFirstIntegrable_sum' Finset.univ fun u₀ _ =>
        jointEnergyFirstIntegrable_sum' Finset.univ fun u₂ _ =>
          jointEnergyFirstIntegrable_add (joint_term_gain h D hε hQ ![u₀, u₁, u₂] α β false)
            (joint_term_gain h D hε hQ ![u₀, u₁, u₂] α β true))
  refine (iff_of_eq (congrArg _ (funext fun ℓ => ?_))).mp key
  have hO : (flavors X).mass (flavors X).openLine = X.m := rfl
  rw [sd_modelTriangle_sum, mul_assoc, hO]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun f _ => ?_)
  ring

/-! ### The derivative in the direction of the energy -/

private theorem raised_time : sdRaisedDirection 0 = Fin.cons (-1) 0 := by
  funext μ
  fin_cases μ <;> rfl

private theorem timeCurve_shift (s : Fin 3 → Fin 3 → ℝ) (v : Fin 2 → ℝ) (x y : ℝ) :
    sdShiftInner (fun j => Fin.cons (Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) x v j) (s j))
        (sdRaisedDirection 0) (x - y) =
      fun j => Fin.cons (Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) y v j) (s j) := by
  funext j
  fin_cases j
  · rfl
  · rfl
  · funext μ
    refine Fin.cases ?_ (fun _ => ?_) μ
    · simp [sdShiftInner, raised_time]
    · simp [sdShiftInner, raised_time]

private theorem hasDerivAt_triangle_time (P : Params) {F : Type} [Fintype F]
    (Φ : Lepton.Flavors F) (hε : 0 < P.ε) (p q : Fin 4 → ℝ) (α β : Fin 4)
    (s : Fin 3 → Fin 3 → ℝ) (v : Fin 2 → ℝ) (x : ℝ) :
    HasDerivAt
      (fun y => -sdModelTriangle P Φ p q α β
        (fun j => Fin.cons (Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) y v j) (s j)))
      (sdModelTotalDerivative P Φ p q (sdRaisedDirection 0) α β
        (fun j => Fin.cons (Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) x v j) (s j))) x := by
  have h := sd_hasDerivAt_modelTriangle_shift P Φ hε p q (sdRaisedDirection 0) α β
    (fun j => Fin.cons (Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) x v j) (s j))
  have hs : HasDerivAt (fun y : ℝ => x - y) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub x
  have hc := (h.scomp_of_eq x hs (by simp)).neg
  change HasDerivAt
    (-(fun y => sdModelTriangle P Φ p q α β
      (fun j => Fin.cons (Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) y v j) (s j))))
    _ x
  simpa only [Function.comp_def, timeCurve_shift, neg_smul, one_smul, neg_neg] using hc

/-! ### The derivative in a spatial direction -/

private theorem continuous_photon (P : Params) (hε : 0 < P.ε) (u : Fin 4) :
    Continuous (fun p => photonPropagator P.mγ P.Λ P.ε p u u) := by
  have hD (M : ℝ) : Continuous (propDenom M P.ε) := by
    unfold propDenom Minkowski.dot
    fun_prop
  simp only [photonPropagator_eq_sub]
  exact ((hD P.mγ).inv₀ (propDenom_ne_zero hε.ne')).sub
    ((hD P.Λ).inv₀ (propDenom_ne_zero hε.ne')) |>.const_mul _

private theorem continuous_exterior_vol (P : Params) (hε : 0 < P.ε) (m : ℝ)
    (p q : Fin 4 → ℝ) (u : Fin 3 → Fin 4) (α β : Fin 4) (s₀ s₁ : Fin 3 → ℝ) :
    Continuous (fun t : Fin 3 → ℝ =>
      sdExterior P m p q ![Fin.cons (t 0) s₀, Fin.cons (t 1) s₁, Fin.cons (t 2) 0] u α β) := by
  let ℓ (t : Fin 3 → ℝ) : Fin 3 → Fin 4 → ℝ :=
    ![Fin.cons (t 0) s₀, Fin.cons (t 1) s₁, Fin.cons (t 2) 0]
  have hℓ (i : Fin 3) : Continuous (fun t => ℓ t i) := by
    fin_cases i <;> simp [ℓ] <;> fun_prop
  have ha (i : Fin 3) : Continuous (fun t => sdAbsorbed q (ℓ t) i) := by
    fin_cases i
    · exact hℓ 0
    · exact hℓ 1
    · exact (continuous_const.sub (hℓ 0)).sub (hℓ 1)
  have hc₀ : Continuous (fun t => electronPropagator m P.ε (p + q - ℓ t 0)) :=
    (sd_continuous_propagator m P.ε hε).comp (continuous_const.sub (hℓ 0))
  have hc₁ : Continuous (fun t => electronPropagator m P.ε (p + sdAbsorbed q (ℓ t) 2)) :=
    (sd_continuous_propagator m P.ε hε).comp (continuous_const.add (ha 2))
  have hc : Continuous (fun t => (Dirac.gamma (u 0) *
        electronPropagator m P.ε (p + q - ℓ t 0) * Dirac.gamma (u 1) *
        electronPropagator m P.ε (p + sdAbsorbed q (ℓ t) 2) * Dirac.gamma (u 2)) α β) :=
    (((hc₀.const_mul _).mul_const _).mul hc₁ |>.mul_const _).matrix_elem α β
  exact (continuous_finsetProd _ fun i _ =>
    (continuous_photon P hε (u i)).comp (ha i).neg).mul hc

private theorem insertNth_affine (r : Fin 3) (s : Fin 2 → ℝ) (x : ℝ) :
    r.insertNth x s = r.insertNth 0 s + x • Pi.single r 1 := by
  funext j
  refine r.succAboveCases ?_ (fun i => ?_) j
  · simp [Fin.insertNth_apply_same]
  · simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]

private theorem triangle_displaced (r : Fin 3) (s₀ s₁ : Fin 3 → ℝ) (s : Fin 2 → ℝ)
    (q : Fin 4 → ℝ) (o : Bool) (x : ℝ) (t : Fin 3 → ℝ) (j : Fin 3) :
    sdTriangleMomentum o q (sdSpatialLoop r s₀ s₁ s x t) j =
      sdDisplacedTriangleMomentum o (q 0)
        (fun i => Fin.tail (sdTriangleMomentum o q (sdSpatialLoop r s₀ s₁ s 0 0) i))
        (Pi.single r 1) t x j := by
  funext μ
  refine Fin.cases ?_ (fun k => ?_) μ
  · cases o <;> fin_cases j <;>
      simp [sdTriangleMomentum, sdSpatialLoop, sdTriangleEnergies, sdDisplacedTriangleMomentum]
  · cases o <;> fin_cases j <;>
      simp [sdTriangleMomentum, sdSpatialLoop, sdDisplacedTriangleMomentum,
        insertNth_affine r s x, Fin.tail] <;> abel

private theorem transport_triangle_integrals (x : ℝ)
    {A B C D : ℝ → (Fin 3 → ℝ) → ℂ}
    (eA : A = B) (eC : C = D)
    (h : Integrable (B x) ∧ Integrable (D x) ∧
      HasDerivAt (fun y => ∫ t, B y t) (∫ t, D x t) x) :
    Integrable (A x) ∧ Integrable (C x) ∧
      HasDerivAt (fun y => ∫ t, A y t) (∫ t, C x t) x := by
  rw [eA, eC]
  exact h

/-- One oriented triangle term times a bounded continuous function of the energies may be
differentiated under the energy integral. -/
private theorem hasDerivAt_term_spatial (P : Params) (hε : 0 < P.ε) (m M : ℝ)
    (p q : Fin 4 → ℝ) (u : Fin 3 → Fin 4) (α β : Fin 4) (o : Bool)
    (r : Fin 3) (s₀ s₁ : Fin 3 → ℝ) (s : Fin 2 → ℝ) (x : ℝ)
    {g : (Fin 3 → ℝ) → ℂ} (hg : Continuous g) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (hgb : ∀ t, ‖g t‖ ≤ B₀) :
    let k (y : ℝ) (t : Fin 3 → ℝ) := sdSpatialLoop r s₀ s₁ s y t
    let V := sdRaisedDirection r.succ
    Integrable (fun t => sdTriangleTerm P m M p q u α β o (k x t) * g t) ∧
      Integrable (fun t => sdTriangleTermDeriv P m M p q V u α β o (k x t) * g t) ∧
      HasDerivAt (fun y => ∫ t, sdTriangleTerm P m M p q u α β o (k y t) * g t)
        (∫ t, sdTriangleTermDeriv P m M p q V u α β o (k x t) * g t) x := by
  let E (t : Fin 3 → ℝ) :=
    sdExterior P m p q ![Fin.cons (t 0) s₀, Fin.cons (t 1) s₁, Fin.cons (t 2) 0] u α β
  obtain ⟨K, hK, hb⟩ := sd_exterior_energy_bound P hε m p q u α β s₀ s₁
  have he (y : ℝ) (t : Fin 3 → ℝ) :
      sdExterior P m p q (sdSpatialLoop r s₀ s₁ s y t) u α β = E t := rfl
  let k := sdSpatialLoop r s₀ s₁ s
  let k' := sdDisplacedTriangleMomentum o (q 0)
    (fun j => Fin.tail (sdTriangleMomentum o q (k 0 0) j)) (Pi.single r 1)
  let A := Dirac.gamma (u (if o then 1 else 0))
  let B := Dirac.gamma (u (if o then 0 else 1))
  let C := Dirac.gamma (u 2)
  have hk (y : ℝ) (t : Fin 3 → ℝ) : sdTriangleMomentum o q (k y t) = k' t y :=
    funext (triangle_displaced r s₀ s₁ s q o y t)
  have eF : (fun y t => sdTriangleTerm P m M p q u α β o (k y t) * g t) =
      fun y t => E t * g t * sdTriangleWord A B C (electronPropagator M P.ε (k' t y 0))
        (electronPropagator M P.ε (k' t y 1)) (electronPropagator M P.ε (k' t y 2)) := by
    funext y t
    unfold sdTriangleTerm
    rw [he y t, hk y t]
    ring
  have eJ : (fun y t =>
      sdTriangleTermDeriv P m M p q (sdRaisedDirection r.succ) u α β o (k y t) * g t) =
      fun y t => E t * g t *
        sdTriangleTangent M P.ε A B C (k' t y) (Fin.cons 0 (Pi.single r 1)) := by
    funext y t
    unfold sdTriangleTermDeriv
    rw [he y t, hk y t, sd_raised_spatialDirection]
    ring
  have h := sd_hasDerivAt_triangle_energyIntegral M P.ε hε
    (Dirac.gamma (u (if o then 1 else 0))) (Dirac.gamma (u (if o then 0 else 1)))
    (Dirac.gamma (u 2)) o (q 0)
    (fun j => Fin.tail (sdTriangleMomentum o q (sdSpatialLoop r s₀ s₁ s 0 0) j))
    (Pi.single r 1) x (fun t => E t * g t)
    ((continuous_exterior_vol P hε m p q u α β s₀ s₁).mul hg) (K * B₀) (mul_nonneg hK hB₀)
    (fun t => by
      rw [norm_mul, mul_right_comm]
      exact mul_le_mul (hb t 0) (hgb t) (norm_nonneg _) (by positivity))
  exact transport_triangle_integrals x eF eJ h

private theorem integral_triangleIndex_sum {F : Type*} [Fintype F] (c : F → ℂ) (K : ℂ)
    (W : Fin 4 → Fin 4 → Fin 4 → F → Bool → (Fin 3 → ℝ) → ℂ)
    (hW : ∀ a b d f o, Integrable (W a b d f o)) :
    (∫ t, K * ∑ a, ∑ b, ∑ d, ∑ f, c f * (W a b d f false t + W a b d f true t)) =
      K * ∑ a, ∑ b, ∑ d, ∑ f, c f * ((∫ t, W a b d f false t) + ∫ t, W a b d f true t) := by
  let U a b d f t := c f * (W a b d f false t + W a b d f true t)
  have hU (a b d : Fin 4) (f : F) : Integrable (U a b d f) :=
    ((hW a b d f false).add (hW a b d f true)).const_mul _
  rw [integral_const_mul]
  apply congrArg (K * ·)
  change (∫ t, ∑ a, ∑ b, ∑ d, ∑ f, U a b d f t) = _
  refine (integral_finsetSum Finset.univ (f := fun a t => ∑ b, ∑ d, ∑ f, U a b d f t)
    (fun a _ => integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun d _ =>
      integrable_finsetSum _ fun f _ => hU a b d f)).trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (integral_finsetSum Finset.univ (f := fun b t => ∑ d, ∑ f, U a b d f t)
    (fun b _ => integrable_finsetSum _ fun d _ =>
      integrable_finsetSum _ fun f _ => hU a b d f)).trans ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine (integral_finsetSum Finset.univ (f := fun d t => ∑ f, U a b d f t)
    (fun d _ => integrable_finsetSum _ fun f _ => hU a b d f)).trans ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  refine (integral_finsetSum Finset.univ (fun f _ => hU a b d f)).trans ?_
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [U, integral_const_mul, integral_add (hW a b d f false) (hW a b d f true)]

/-- The light-by-light triangles times a bounded continuous function of the energies may be
differentiated with respect to a spatial component under the energy integral. -/
theorem hasDerivAt_triangle_spatial (P : Params) {F : Type} [Fintype F]
    (Φ : Lepton.Flavors F) (hε : 0 < P.ε) (p q : Fin 4 → ℝ) (α β : Fin 4)
    (r : Fin 3) (s₀ s₁ : Fin 3 → ℝ) (s : Fin 2 → ℝ) (x : ℝ)
    {g : (Fin 3 → ℝ) → ℂ} (hg : Continuous g) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (hgb : ∀ t, ‖g t‖ ≤ B₀) :
    HasDerivAt (fun y => ∫ t, sdModelTriangle P Φ p q α β (sdSpatialLoop r s₀ s₁ s y t) * g t)
      (∫ t, sdModelTotalDerivative P Φ p q (sdRaisedDirection r.succ) α β
        (sdSpatialLoop r s₀ s₁ s x t) * g t) x := by
  let k := sdSpatialLoop r s₀ s₁ s
  let F₀ a b d f o y t := sdTriangleTerm P (Φ.mass Φ.openLine) (Φ.mass f) p q ![b, a, d] α β o
    (k y t) * g t
  let F₁ a b d f o y t := sdTriangleTermDeriv P (Φ.mass Φ.openLine) (Φ.mass f) p q
    (sdRaisedDirection r.succ) ![b, a, d] α β o (k y t) * g t
  have H (a b d : Fin 4) (f : F) (o : Bool) (y : ℝ) :=
    hasDerivAt_term_spatial P hε (Φ.mass Φ.openLine) (Φ.mass f) p q
      ![b, a, d] α β o r s₀ s₁ s y hg hB₀ hgb
  have e₀ (y : ℝ) :=
    integral_triangleIndex_sum (fun f => (Φ.coeff f : ℂ)) (sdModelNorm P)
      (fun a b d f o => F₀ a b d f o y) (fun a b d f o => (H a b d f o y).1)
  have e₁ :=
    integral_triangleIndex_sum (fun f => (Φ.coeff f : ℂ)) (sdModelNorm P)
      (fun a b d f o => F₁ a b d f o x) (fun a b d f o => (H a b d f o x).2.1)
  simp_rw [sd_modelTriangle_sum, sd_modelTotalDerivative_sum P Φ hε, mul_assoc, Finset.sum_mul,
    mul_assoc, add_mul]
  change HasDerivAt (fun y => ∫ t, sdModelNorm P * ∑ a, ∑ b, ∑ d, ∑ f, (Φ.coeff f : ℂ) *
      (F₀ a b d f false y t + F₀ a b d f true y t))
    (∫ t, sdModelNorm P * ∑ a, ∑ b, ∑ d, ∑ f, (Φ.coeff f : ℂ) *
      (F₁ a b d f false x t + F₁ a b d f true x t)) x
  simp only [e₀, e₁]
  exact HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
    HasDerivAt.fun_sum fun d _ => HasDerivAt.fun_sum fun f _ =>
      ((H a b d f false x).2.2.fun_add (H a b d f true x).2.2).const_mul _)

/-! ### The integral of the total derivative -/

/-- **The total derivative of the triangles** times the factor of the photon momenta has the
energy-first integral zero. -/
theorem total_zero (h : Physical X) (D : Ct) {ε Q : ℝ} (hε : ε ∈ Ioc 0 1)
    (hQ : Q ∈ Ioo 0 (topQ X)) (ρ α β : Fin 4)
    (hG : jointEnergyFirstIntegrable 3 fun ℓ => sdModelTotalDerivative { X with ε } (flavors X)
      (restMomentum X.m) (shellQ X.m Q) (sdRaisedDirection ρ) α β ℓ *
        gainSum X D ε (shellQ X.m Q) fun s => cv (ℓ s)) :
    jointEnergyFirstIntegral 3 (fun ℓ => sdModelTotalDerivative { X with ε } (flavors X)
      (restMomentum X.m) (shellQ X.m Q) (sdRaisedDirection ρ) α β ℓ *
        gainSum X D ε (shellQ X.m Q) fun s => cv (ℓ s)) = 0 := by
  have hT := joint_triangle_gain h D hε hQ α β
  revert hG
  refine Fin.cases (fun hG => ?_) (fun r hG => ?_) ρ
  · refine sd_joint_energy_deriv_zero (fun ℓ => -sdModelTriangle { X with ε } (flavors X)
      (restMomentum X.m) (shellQ X.m Q) α β ℓ * gainSum X D ε (shellQ X.m Q) fun s => cv (ℓ s))
      _ (by simpa only [neg_mul, one_mul] using jointEnergyFirstIntegrable_const_mul (-1) hT)
      hG fun s v x => ?_
    have hd := (hasDerivAt_triangle_time { X with ε } (flavors X) hε.1 (restMomentum X.m)
      (shellQ X.m Q) α β s v x).mul_const (gainSum X D ε (shellQ X.m Q) fun j => cv
        (Fin.cons (Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) x v j) (s j)))
    refine hd.congr_of_eventuallyEq (.of_forall fun y => ?_)
    exact congrArg _ (gainSum_congr D ε _ rfl rfl)
  · refine sd_joint_spatial_deriv_zero r _ _ hT hG fun s₀ s₁ s x => ?_
    have he (y : ℝ) (t : Fin 3 → ℝ) :
        (fun j => (Fin.cons (t j) (![s₀, s₁, r.insertNth y s] j) : Fin 4 → ℝ)) =
          sdSpatialLoop r s₀ s₁ s y t := by
      funext j
      fin_cases j <;> rfl
    have hg (y : ℝ) (t : Fin 3 → ℝ) : (gainSum X D ε (shellQ X.m Q) fun j => cv
        (Fin.cons (t j) (![s₀, s₁, r.insertNth y s] j))) =
        gainSum X D ε (shellQ X.m Q) fun j => cv (sdSpatialLoop r s₀ s₁ s 0 t j) :=
      gainSum_congr D ε _ rfl rfl
    obtain ⟨K, hK, hb⟩ := gainSum_bound h D hε (shellQ X.m Q)
    have hc : Continuous (sdSpatialLoop r s₀ s₁ s 0) := continuous_pi fun j => by
      fin_cases j <;> simp [sdSpatialLoop] <;> fun_prop
    simp only [he, hg]
    exact hasDerivAt_triangle_spatial { X with ε } (flavors X) hε.1 (restMomentum X.m)
      (shellQ X.m Q) α β r s₀ s₁ s x ((continuous_gainSum h D hε _).comp hc) hK fun t => hb _

end QED.FourLoop.Link
