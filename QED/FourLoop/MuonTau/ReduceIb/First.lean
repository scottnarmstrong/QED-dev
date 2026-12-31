module

public import QED.FourLoop.MuonTau.ReduceIb.Polarization
public import QED.LeptonProof.HMAssemblyAux
public import QED.TotalProof.LeptonBPauli
import QED.FourLoop.SetOne.SpectralVP

@[expose] public section

set_option autoImplicit false

open Filter Topology Complex
open scoped Real

namespace QED.FourLoop.MuonTau

open WickModel (Params vacuumPolarizationLoop)
open Lepton (HeavyLepton leptonFlavors)
open Lepton.Proof.HM
open ChainProof (ChainAdmissible)
open ChainPilot.Spectral
open ChainPilot.Dispersion
open TwoLoop.VPHalfAtAssembly (vpT)
open GradedProof (onePIPart_two_photon)
open Graded (vacuumPolarizationPart)

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

/-- The auxiliary three-flavour theories all have the same open mass. -/
theorem Physical.aux_ok (h : Physical P H) :
    AuxOK H (fun i => auxMass (H i)) P.m :=
  auxOK_of h.hm h.heavy (fun i => (h.pairs i).first) (fun i => (h.pairs i).second)
    (fun i => (h.pairs i).charge) (fun i => (h.pairs i).mass)

theorem Physical.aux_gt (h : Physical P H) :
    AuxGt H (fun i => auxMass (H i)) P.m :=
  auxGt_of h.hm h.heavy (fun i => (h.pairs i).first) (fun i => (h.pairs i).second)

/-- The one-loop tensor with the photon counterterm read from the graded data. -/
def photonParams (P : Params) (D : Terms n) : Params :=
  { P with δ₃ := P.e ^ 2 * D.d₃ 0 }

def auxiliary (P : Params) (H : Fin n → HeavyLepton) (i : Fin n) (j : Fin 3) : Params :=
  auxParams P (H i) (auxMass (H i)) j

/-- Make the auxiliary photon on shell when constructing its spectral coefficients. -/
def shellPhoton (P : Params) : Params := { P with δ₃ := vacuumPolarizationLoop P 0 }

private theorem admissible (X : Params) (hm : 0 < X.m) (he : X.e ≠ 0)
    (hg : 0 < X.mγ) (hl : X.mγ < X.Λ) (hs : X.mγ < 2 * X.m)
    (h₁ : X.m < X.M₁) (h₂ : X.m < X.M₂) (ha : 1 + X.c₁ + X.c₂ = 0)
    (hb : X.m ^ 2 + X.c₁ * X.M₁ ^ 2 + X.c₂ * X.M₂ ^ 2 = 0) :
    ChainAdmissible (shellPhoton X) :=
  ⟨hm, hg, hg.trans hl, h₁, h₂, ha, hb, he, hl, hs,
    (TwoLoop.Scaling.isPhotonOnShell_iff (shellPhoton X) hm h₁ h₂ ha hb).mpr rfl⟩

theorem Physical.photon_admissible (h : Physical P H) :
    ChainAdmissible (shellPhoton (photonParams P D)) :=
  admissible _ h.hm h.he h.photon h.ordered h.small h.electron.first h.electron.second
    h.electron.charge h.electron.mass

theorem Physical.aux_admissible (h : Physical P H) (i : Fin n) (j : Fin 3) :
    ChainAdmissible (shellPhoton (auxiliary (photonParams P D) H i j)) :=
  admissible _ h.hm h.he h.photon h.ordered h.small
    (h.aux_gt.lt_mass i j) (h.aux_gt.lt_X i)
    (auxParams_PV₁ (photonParams P D) (H i) (auxMass (H i)) j)
    (auxParams_PV₂ (photonParams P D) (H i) j (h.aux_ok.hX i j))

/-- Scalar coefficients of an arbitrary three-flavour photon at positive prescription. -/
def firstA {X : Params} (h : ChainAdmissible (shellPhoton X)) : Scalar :=
  fun ε s => polar h ε s - X.δ₃

def firstB {X : Params} (h : ChainAdmissible (shellPhoton X)) : Scalar :=
  E h 0

theorem firstA_built {X : Params} (h : ChainAdmissible (shellPhoton X)) :
    Built X.m 1 (firstA h) :=
  (built_polar h).sub (Built.const _)

theorem firstB_built {X : Params} (h : ChainAdmissible (shellPhoton X)) :
    Built X.m 1 (firstB h) :=
  built_E h 0

/-- The positive-prescription one-loop identity for a general photon counterterm. -/
theorem first_tensor {X : Params} (h : ChainAdmissible (shellPhoton X))
    {ε : ℝ} (he : 0 < ε) (k : Momentum) (u v : Fin 4) :
    (1 / I) * Lepton.onePIFunction₂ { X with ε } (t1F X)
      0 2 2 ![] ![] ![k, -k] ![] ![] ![u, v] =
      vpT (firstA h ε (Minkowski.dot k k)) (firstB h ε (Minkowski.dot k k)) k u v := by
  change (1/I) * WickModel.onePIFunction₂ { X with ε } 0 2 2 ![] ![] ![k, -k]
    ![] ![] ![u, v] = _
  rw [WickModel.onePIFunction₂_eq_onePIFunction _ 0 2 2 (by norm_num),
    WickModel.onePIFunction_vacuumPolarization]
  have hv := TwoLoop.VPHalfAt.energyFirstIntegral_vacuumPolarizationIntegrand_eq
    (P := { X with ε }) h.hm h.hM₁ h.hM₂ h.hPV₁ h.hPV₂ he k u v
  rw [hv]
  simp only [firstA, firstB, E, ↓reduceIte, polar_at h he, remainder_at h he,
    vpT, ofReal_mul, ofReal_sub]
  change (1/I) * (-I * ((X.δ₃ : ℂ) * (((Minkowski.dot k k) : ℂ) *
      (Minkowski.metric u v : ℂ) - (k u : ℂ) * (k v : ℂ))) +
    (I * TwoLoop.VPHalfAt.vpLoopEps X ε (Minkowski.dot k k) *
      (((Minkowski.dot k k) : ℂ) * (Minkowski.metric u v : ℂ) - (k u : ℂ) * (k v : ℂ)) +
     (ε : ℂ) * TwoLoop.VPHalfAt.vpExtraEps X ε (Minkowski.dot k k) * (Minkowski.metric u v : ℂ))) = _
  rw [show TwoLoop.VPHalfAt.vpLoopEps (shellPhoton X) ε (Minkowski.dot k k) =
    TwoLoop.VPHalfAt.vpLoopEps X ε (Minkowski.dot k k) from rfl,
    show TwoLoop.VPHalfAt.vpExtraEps (shellPhoton X) ε (Minkowski.dot k k) =
    TwoLoop.VPHalfAt.vpExtraEps X ε (Minkowski.dot k k) from rfl]
  field_simp
  ring


/-- The coefficients in the auxiliary three-flavour decomposition. -/
def auxiliaryWeight (P : Params) (H : Fin n → HeavyLepton) (i : Fin n) (j : Fin 3) : ℂ :=
  auxWeight P (H i) (auxMass (H i)) j

/-- Summation of the spectral coefficients of all complete flavour blocks. -/
theorem Physical.first_simple (h : Physical P H) :
    Simple P (gradedPol P H D 1) := by
  let Q := photonParams P D
  let a : Scalar := fun ε s => firstA (h.photon_admissible (D := D)) ε s +
    ∑ i, ∑ j, auxiliaryWeight Q H i j * firstA (h.aux_admissible (D := D) i j) ε s
  let b : Scalar := fun ε s => firstB (h.photon_admissible (D := D)) ε s +
    ∑ i, ∑ j, auxiliaryWeight Q H i j * firstB (h.aux_admissible (D := D) i j) ε s
  have ha : Built P.m 1 a := by
    refine (firstA_built (h.photon_admissible (D := D))).add (Built.sum _ fun i _ =>
      Built.sum _ fun j _ => ?_)
    exact (firstA_built (h.aux_admissible (D := D) i j)).scale
      (c := fun _ => auxiliaryWeight Q H i j) tendsto_const_nhds
  have hb : Built P.m 1 b := by
    refine (firstB_built (h.photon_admissible (D := D))).add (Built.sum _ fun i _ =>
      Built.sum _ fun j _ => ?_)
    exact (firstB_built (h.aux_admissible (D := D) i j)).scale
      (c := fun _ => auxiliaryWeight Q H i j) tendsto_const_nhds
  refine ⟨a, b, ha, hb, fun ε he _ k => ?_⟩
  funext u v
  unfold gradedPol vacuumPolarizationPart
  rw [show 2 * 1 = 2 by rfl, onePIPart_two_photon]
  change (1/I) * Lepton.onePIFunction₂ { Q with ε } (leptonFlavors { Q with ε } H) 0 2 2
    ![] ![] ![k, -k] ![] ![] ![u,v] = _
  rw [onePIFunction₂_photon_leptonFlavors_eq { Q with ε } he h.hm
    h.electron.first h.electron.second h.electron.charge h.electron.mass h.aux_ok h.aux_gt]
  simp only [mul_add, Finset.mul_sum]
  have heq (i : Fin n) (j : Fin 3) :
      (1/I) * ((auxWeight { Q with ε } (H i) (auxMass (H i)) j : ℂ) *
        Lepton.onePIFunction₂ (auxParams { Q with ε } (H i) (auxMass (H i)) j)
          (t1F (auxParams { Q with ε } (H i) (auxMass (H i)) j))
          0 2 2 ![] ![] ![k, -k] ![] ![] ![u,v]) =
        auxiliaryWeight Q H i j * vpT
          (firstA (h.aux_admissible (D := D) i j) ε (Minkowski.dot k k))
          (firstB (h.aux_admissible (D := D) i j) ε (Minkowski.dot k k)) k u v := by
    rw [mul_left_comm]
    exact congrArg (auxiliaryWeight Q H i j * ·) (first_tensor
      (h.aux_admissible (D := D) i j) he k u v)
  rw [show t1F { Q with ε } = t1F (photonParams P D) from rfl,
    first_tensor (h.photon_admissible (D := D)) he k u v]
  simp only [heq, vpT, a, b]
  simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
  ring


/-- The photon condition fixes the subtraction of the entire sum of flavour blocks. -/
theorem Physical.first_subtraction (h : Physical P H) (hd : Lower P H D) :
    (photonParams P D).δ₃ = vacuumPolarizationLoop (photonParams P D) 0 +
      ∑ i, heavyPi0 (photonParams P D) (H i) (auxMass (H i)) :=
  (isPhotonOnShell_leptonFlavors_iff (photonParams P D) h.hm h.electron.first
    h.electron.second h.electron.charge h.electron.mass h.aux_ok h.aux_gt).mp
    ((GradedProof.isPhotonOnShellAt_one_iff' P (leptonFlavors P H) D).mp
      (hd.2 1 le_rfl (by decide)).2)

private theorem specJ_mass {M : ℝ} (hM : 0 < M) {s : ℝ} (hs : 0 ≤ s) :
    TwoLoop.UnitVPLink.specJ M s = ThreeLoop.piHatTwo (s / M ^ 2) := by
  have h := ChainProof.HCValue.specJ_mul_sq hM.ne' M (s / M ^ 2)
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hM.ne'), div_self hM.ne'] at h
  rw [h, Chain.ChainB.specJ_one_eq_piHat (by linarith [div_nonneg hs (sq_nonneg M)])]
  rfl

private theorem subtracted_loop {X : Params} (h : ChainAdmissible (shellPhoton X))
    {s : ℝ} (hs : 0 ≤ s) :
    vacuumPolarizationLoop X s - vacuumPolarizationLoop X 0 =
      X.e ^ 2 / (4 * Real.pi ^ 2) *
        ∑ f : Fin 3, X.loopCoeff f * ThreeLoop.piHatTwo (s / X.mass f ^ 2) := by
  have hm (f : Fin 3) : 0 < X.mass f := by
    fin_cases f
    · exact h.hm
    · exact h.hm.trans h.hM₁
    · exact h.hm.trans h.hM₂
  rw [TwoLoop.UnitVPLink.vacuumPolarizationLoop_sub_zero X (fun f => (hm f).ne') hs]
  congr 1
  exact Finset.sum_congr rfl fun f _ => by rw [specJ_mass (hm f) hs]

/-- The real first polarization after subtracting the full one-loop value at zero. -/
theorem Physical.first_scalar (h : Physical P H) (hd : Lower P H D) {s : ℝ} (hs : 0 ≤ s) :
    (-(photonParams P D).δ₃ + vacuumPolarizationLoop (photonParams P D) s +
      ∑ i, ∑ j, auxWeight (photonParams P D) (H i) (auxMass (H i)) j *
        vacuumPolarizationLoop (auxiliary (photonParams P D) H i j) s) =
      P.e ^ 2 / (4 * Real.pi ^ 2) * regulatedP P H s := by
  let Q := photonParams P D
  change -Q.δ₃ + vacuumPolarizationLoop Q s + _ = _
  rw [h.first_subtraction hd]
  simp only [heavyPi0]
  have heq : - (vacuumPolarizationLoop Q 0 +
      ∑ i, ∑ j, auxWeight Q (H i) (auxMass (H i)) j *
        vacuumPolarizationLoop (auxiliary Q H i j) 0) +
      vacuumPolarizationLoop Q s +
      ∑ i, ∑ j, auxWeight Q (H i) (auxMass (H i)) j *
        vacuumPolarizationLoop (auxiliary Q H i j) s =
      (vacuumPolarizationLoop Q s - vacuumPolarizationLoop Q 0) +
      ∑ i, ∑ j, auxWeight Q (H i) (auxMass (H i)) j *
        (vacuumPolarizationLoop (auxiliary Q H i j) s -
          vacuumPolarizationLoop (auxiliary Q H i j) 0) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  change - (vacuumPolarizationLoop Q 0 +
      ∑ i, ∑ j, auxWeight Q (H i) (auxMass (H i)) j *
        vacuumPolarizationLoop (auxiliary Q H i j) 0) +
      vacuumPolarizationLoop Q s +
      ∑ i, ∑ j, auxWeight Q (H i) (auxMass (H i)) j *
        vacuumPolarizationLoop (auxiliary Q H i j) s = _
  rw [heq, subtracted_loop (h.photon_admissible (D := D)) hs]
  have hsub (i : Fin n) (j : Fin 3) :
      vacuumPolarizationLoop (auxiliary Q H i j) s -
        vacuumPolarizationLoop (auxiliary Q H i j) 0 =
        (auxiliary Q H i j).e ^ 2 / (4 * Real.pi ^ 2) *
          ∑ f : Fin 3, (auxiliary Q H i j).loopCoeff f *
            ThreeLoop.piHatTwo (s / (auxiliary Q H i j).mass f ^ 2) :=
    subtracted_loop (h.aux_admissible (D := D) i j) hs
  simp only [hsub]
  have hcharge (i : Fin n) (j : Fin 3) : (auxiliary Q H i j).e = P.e := rfl
  simp only [hcharge]
  have hsplit (i : Fin n) := sum_auxWeight_loop Q (h.pairs i).charge (h.pairs i).mass
    (h.aux_ok.hXm i) (h.aux_ok.hX i) (fun M : ℝ => ThreeLoop.piHatTwo (s / M ^ 2))
  simp only [smul_eq_mul] at hsplit
  have haux (i : Fin n) : (∑ j, auxWeight Q (H i) (auxMass (H i)) j *
      (P.e ^ 2 / (4 * Real.pi ^ 2) *
        ∑ f : Fin 3, (auxiliary Q H i j).loopCoeff f *
          ThreeLoop.piHatTwo (s / (auxiliary Q H i j).mass f ^ 2))) =
      P.e ^ 2 / (4 * Real.pi ^ 2) *
        ∑ f : Fin 3, hCoeff (H i) f * ThreeLoop.piHatTwo (s / hMass (H i) f ^ 2) := by
    calc
      _ = P.e ^ 2 / (4 * Real.pi ^ 2) *
          (∑ j, auxWeight Q (H i) (auxMass (H i)) j *
            ∑ f : Fin 3, (auxiliary Q H i j).loopCoeff f *
              ThreeLoop.piHatTwo (s / (auxiliary Q H i j).mass f ^ 2)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := congrArg (fun x : ℝ => P.e ^ 2 / (4 * Real.pi ^ 2) * x) (hsplit i)
  simp only [haux, show (photonParams P D).e = P.e from rfl]
  rw [← Finset.mul_sum, ← mul_add]
  congr 1
  rw [regulatedP, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1


private theorem one_loop_limit {X : Params} (h : ChainAdmissible (shellPhoton X))
    {k : Momentum} (hk : 0 ≤ Minkowski.dot k k) (u v : Fin 4) :
    Tendsto (fun ε => (1/I) * Lepton.onePIFunction₂ { X with ε } (t1F X)
      0 2 2 ![] ![] ![k, -k] ![] ![] ![u, v]) (𝓝[>] 0)
      (𝓝 ((-(X.δ₃ : ℂ) + vacuumPolarizationLoop X (Minkowski.dot k k)) *
        ((Minkowski.dot k k * Minkowski.metric u v - k u * k v : ℝ) : ℂ))) := by
  have hs : -(4 * X.m ^ 2) < Minkowski.dot k k := by
    have hm : 0 < X.m := h.hm
    nlinarith
  refine (WickModel.tendsto_onePIFunction_vacuumPolarizationLoop X h.hm h.hM₁ h.hM₂
    h.hPV₁ h.hPV₂ hs u v).congr fun ε => ?_
  change _ = (1/I) * WickModel.onePIFunction₂ { X with ε } 0 2 2
    ![] ![] ![k, -k] ![] ![] ![u,v]
  rw [WickModel.onePIFunction₂_eq_onePIFunction _ 0 2 2 (by norm_num)]

/-- The full one-loop tensor has the transverse limit of the signed physical scalar. -/
theorem Physical.first_limit (h : Physical P H) (hd : Lower P H D)
    {k : Momentum} (hk : 0 < Minkowski.dot k k) (u v : Fin 4) :
    Tendsto (fun ε => gradedPol P H D 1 ε k u v) (𝓝[>] 0)
      (𝓝 (vpT ((P.e ^ 2 / (4 * Real.pi ^ 2) *
        regulatedP P H (Minkowski.dot k k) : ℝ) : ℂ) 0 k u v)) := by
  let Q := photonParams P D
  let s := Minkowski.dot k k
  let T : ℂ := ((s * Minkowski.metric u v - k u * k v : ℝ) : ℂ)
  have hl := one_loop_limit (h.photon_admissible (D := D)) hk.le u v
  have haux (i : Fin n) (j : Fin 3) :=
    (one_loop_limit (h.aux_admissible (D := D) i j) hk.le u v).const_mul
      (auxiliaryWeight Q H i j)
  have ht := hl.add (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => haux i j)
  have hscalar := h.first_scalar hd hk.le
  have hsum (i : Fin n) : (∑ j : Fin 3, auxiliaryWeight Q H i j) = 0 := by
    unfold auxiliaryWeight
    rw [← Complex.ofReal_sum, sum_auxWeight Q _ (h.pairs i).charge (h.pairs i).mass]
    rfl
  have heq : (-(Q.δ₃ : ℂ) + vacuumPolarizationLoop Q s) * T +
      ∑ i, ∑ j, auxiliaryWeight Q H i j *
        ((-(Q.δ₃ : ℂ) + vacuumPolarizationLoop (auxiliary Q H i j) s) * T) =
      vpT ((P.e ^ 2 / (4 * Real.pi ^ 2) * regulatedP P H s : ℝ) : ℂ) 0 k u v := by
    have hterm (i : Fin n) : (∑ j, auxiliaryWeight Q H i j *
        ((-(Q.δ₃ : ℂ) + vacuumPolarizationLoop (auxiliary Q H i j) s) * T)) =
        (∑ j, auxiliaryWeight Q H i j *
          (vacuumPolarizationLoop (auxiliary Q H i j) s : ℂ)) * T := by
      simp only [← mul_assoc, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        hsum i, zero_mul, zero_add]
    simp only [hterm, ← Finset.sum_mul, ← add_mul, vpT, zero_mul, add_zero]
    change _ * T = _ * T
    congr 1
    have eq := congrArg (fun x : ℝ => (x : ℂ)) hscalar
    push_cast at eq ⊢
    exact eq
  change Tendsto _ _ (𝓝 ((-(Q.δ₃ : ℂ) + vacuumPolarizationLoop Q s) * T +
      ∑ i, ∑ j, auxiliaryWeight Q H i j *
        ((-(Q.δ₃ : ℂ) + vacuumPolarizationLoop (auxiliary Q H i j) s) * T))) at ht
  rw [heq] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  unfold gradedPol vacuumPolarizationPart
  rw [show 2 * 1 = 2 from rfl, onePIPart_two_photon]
  change _ = (1/I) * Lepton.onePIFunction₂ { Q with ε } (leptonFlavors { Q with ε } H)
    0 2 2 ![] ![] ![k, -k] ![] ![] ![u,v]
  rw [onePIFunction₂_photon_leptonFlavors_eq { Q with ε } he h.hm
    h.electron.first h.electron.second h.electron.charge h.electron.mass h.aux_ok h.aux_gt]
  simp only [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]
  rfl

end

end QED.FourLoop.MuonTau

end
