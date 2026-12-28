/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.Covariance
public import QED.GradedProof.LeptonFamilies.PhotonZero
public import QED.FourLoop.Roster.SourceNull

/-!
# The vacuum polarization of order `e⁶` on the light cone, with muon and tau loops

`photon_form`: on the light cone the vacuum polarization of order `e⁶` tends to `b p^μ p^ν`, with
one number `b` for all momenta. The form follows from Lorentz covariance and from the vanishing at
zero momentum (`vacuumPolarization_zero`).
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.Graded
open QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.ReflCovariance
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Plane QED.PowerCounting.Source
open QED.Numerical.Level QED.GradedProof
open QED.OrderNine (Regulated)
open QED.Minkowski (dot dot_eq)
open scoped Classical Matrix

namespace QED.LeptonFamilies

noncomputable section

variable {nf na : ℕ} {F : Type} [Fintype F] [DecidableEq F] (P : Params) (Φ : Lepton.Flavors F)
  (D : Counterterms F)

/-- The sum of the limit values over the irreducible graphs of one order. -/
def limitPart (nf na K : ℕ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) : ℂ :=
  ∑ N ∈ Finset.range (K + 1), (N.factorial : ℂ)⁻¹ *
    ∑ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : CtVertex κ => Finset.range (K + 1)).filter
          (fun g => gradedOrder κ g = K),
        ∑ C ∈ (Finset.univ : Finset (Contraction nf na κ)).filter (fun C => IsOnePI C),
          ((fermionSign C : ℤ) : ℂ) * limitValue P Φ D C g po pi q a b μ

variable {P Φ D}

theorem limitPart_tendsto {K : ℕ} {po pi : Fin nf → Vec} {q : Fin na → Vec}
    {a b : Fin nf → Fin 4} {μ : Fin na → Fin 4}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → IsOnePI C →
      Tendsto (fun ε => Graded.contractionValue {P with ε} Φ D C g po pi q a b μ)
        (𝓝[>] 0) (𝓝 (limitValue P Φ D C g po pi q a b μ))) :
    Tendsto (fun ε => onePIPart {P with ε} Φ D nf na K po pi q a b μ)
      (𝓝[>] 0) (𝓝 (limitPart P Φ D nf na K po pi q a b μ)) := by
  unfold onePIPart selectedPart limitPart
  refine tendsto_finsetSum _ fun N _ => Tendsto.const_mul _ ?_
  refine tendsto_finsetSum _ fun κ _ => tendsto_finsetSum _ fun g hg =>
    tendsto_finsetSum _ fun C hc => Tendsto.const_mul _ ?_
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

variable {M : RealMat} {S T : Mat}

theorem covariant_scale {u v : Pins nf na → ℂ} (c : ℂ) (h : Covariant M S T u v) :
    Covariant M S T (fun e => c * u e) (fun e => c * v e) := by
  intro e
  simp only [h e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

theorem covariant_sum {ι : Type*} (s : Finset ι) {u v : ι → Pins nf na → ℂ}
    (h : ∀ i ∈ s, Covariant M S T (u i) (v i)) :
    Covariant M S T (fun e => ∑ i ∈ s, u i e) (fun e => ∑ i ∈ s, v i e) := by
  intro e
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi => h i hi e

omit [DecidableEq F] in
theorem limitPart_covariant {K : ℕ} {po pi po' pi' : Fin nf → Vec} {q q' : Fin na → Vec}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → IsOnePI C →
      Covariant M S T (fun e => limitValue P Φ D C g po pi q e.1 e.2.1 e.2.2)
        (fun e => limitValue P Φ D C g po' pi' q' e.1 e.2.1 e.2.2)) :
    Covariant M S T (fun e => limitPart P Φ D nf na K po pi q e.1 e.2.1 e.2.2)
      (fun e => limitPart P Φ D nf na K po' pi' q' e.1 e.2.1 e.2.2) := by
  unfold limitPart
  refine covariant_sum _ fun N _ => covariant_scale _ ?_
  refine covariant_sum _ fun κ _ => covariant_sum _ fun g hg => covariant_sum _ fun C hc =>
    covariant_scale _ ?_
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

/-! ### Two external photons -/

variable (P Φ D) in
/-- The limit of the vacuum polarization of order `e^{2k}`. -/
def photonLimit (k : ℕ) (p : Vec) (μ ν : Fin 4) : ℂ :=
  (1 / Complex.I) * limitPart P Φ D 0 2 (2 * k) ![] ![] ![p, -p] ![] ![] ![μ, ν]

variable {rep : F → F} {k : ℕ} {p : Vec}

theorem photonLimit_tendsto (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k)
    (h : -(lightRadius P) ^ 2 < dot p p) (μ ν : Fin 4) :
    Tendsto (fun ε => vacuumPolarizationPart {P with ε} Φ D k p μ ν) (𝓝[>] 0)
      (𝓝 (photonLimit P Φ D k p μ ν)) := by
  refine Tendsto.const_mul _ (limitPart_tendsto fun C g hg hc => ?_)
  exact limitValue_tendsto _ _ _ hA.toBlocks (hD.blocked (by omega)) (.of_one hc (by decide))
    (hA.photon_clear hc h)

theorem Admissible.photon_ray (hA : Admissible P Φ rep) {N : ℕ} {κ : Fin N → Wick.VertexKind}
    {C : Contraction 0 2 κ} (hc : IsOnePI C) (h : -(lightRadius P) ^ 2 < dot p p) :
    RayClear P Φ C ![] ![] ![p, -p] := by
  intro t ht
  rw [smul_two, smul_empty]
  exact hA.photon_clear hc (safe_scale h hA.lightRadius_pos ht)

theorem photonLimit_covariant (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k) :
    VP2.TCov (lightRadius P) (photonLimit P Φ D k) := by
  intro a ha p hr
  rw [← reflectMatrix_mulVec]
  funext i j
  have h := isSpinLift_reflect ha
  have hv := covariant_scale (1 / Complex.I) (limitPart_covariant (P := P) (Φ := Φ) (D := D)
    (K := 2 * k) (po := ![]) (pi := ![]) (q := ![p, -p]) (po' := ![]) (pi' := ![])
    (q' := ![reflectMatrix a *ᵥ p, -(reflectMatrix a *ᵥ p)]) (M := reflectMatrix a)
    fun C g hg hc => by
      have ht := hA.photon_ray hc (p := reflectMatrix a *ᵥ p) (by rwa [spin_orth h p p])
      have hh := limitValue_covariant hA (hD.blocked (C := C) (g := g) (by omega))
        (.of_one hc (by decide)) h (hA.photon_ray hc hr)
        (by rw [act_two, act_empty]; exact ht)
      intro e
      simpa only [act_two, act_empty] using hh e) (lightPair (i, j))
  rw [← lightPair.sum_comp] at hv
  simp only [Fintype.sum_prod_type, light_action] at hv
  exact hv

theorem photonLimit_continuous (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k) (v : Vec)
    (i j : Fin 4) :
    Tendsto (fun t : ℝ => photonLimit P Φ D k (t • v) i j) (𝓝[>] 0)
      (𝓝 (photonLimit P Φ D k 0 i j)) := by
  have h (N : ℕ) (κ : Fin N → Wick.VertexKind) (C : Contraction 0 2 κ) (g : Grading κ)
      (hg : gradedOrder κ g = 2 * k) (hc : IsOnePI C) :
      Tendsto (fun t : ℝ => limitValue P Φ D C g ![] ![] ![t • v, -(t • v)] ![] ![] ![i, j])
        (𝓝[>] 0) (𝓝 (limitValue P Φ D C g ![] ![] ![0, -0] ![] ![] ![i, j])) := by
    have ha := limitValue_analytic (P := P) (D := D) (g := g) ![] ![] ![i, j] hA.toBlocks
      (hD.blocked (C := C) (by omega)) (.of_one hc (by decide))
      (po := fun _ => ![]) (pi := fun _ => ![]) (q := fun t : ℝ => ![t • v, -(t • v)])
      (hA.photon_clear hc (by
        simpa [dot_eq] using neg_neg_of_pos (sq_pos_of_pos hA.lightRadius_pos)))
      (Curve.photon_path (mul_curve v))
    have hh := ha.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [zero_smul] using hh
  unfold photonLimit limitPart
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun N _ => Tendsto.const_mul _ ?_)
  refine tendsto_finsetSum _ fun κ _ => tendsto_finsetSum _ fun g hg =>
    tendsto_finsetSum _ fun C hc => Tendsto.const_mul _ ?_
  exact h N κ C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

/-! ### The electron and heavier leptons -/

variable {n : ℕ} {H : Fin n → Lepton.HeavyLepton} {E : Counterterms (Fin 3 ⊕ Fin n × Fin 3)}

/-- **On the light cone the vacuum polarization of order `e⁶` tends to `b p^μ p^ν`**, with any
number of heavier leptons on the closed loops. -/
theorem photon_form (hA : Admissible P (Lepton.leptonFlavors P H) leptonRep)
    (hp : ∀ b, Regulated (own P H b)) (hD : BlockedBelow E leptonRep 2) {p : Vec}
    (hn : dot p p = 0) (μ ν : Fin 4) :
    Tendsto (fun ε => vacuumPolarizationPart {P with ε} (Lepton.leptonFlavors P H)
      (cleared E 2) 3 p μ ν) (𝓝[>] 0)
      (𝓝 (photonLimit P (Lepton.leptonFlavors P H) (cleared E 2) 3 SE2.nullVec 0 0 *
        ((p μ * p ν : ℝ) : ℂ))) := by
  have hr := neg_neg_of_pos (sq_pos_of_pos hA.lightRadius_pos)
  have hz : photonLimit P (Lepton.leptonFlavors P H) (cleared E 2) 3 0 2 2 = 0 :=
    tendsto_nhds_unique (photonLimit_tendsto hA hD.cleared (by simpa [dot_eq] using hr) 2 2)
      (vacuumPolarization_zero hA hp hD)
  have h := on_null (photonLimit_covariant hA hD.cleared) hr
    (photonLimit_continuous hA hD.cleared _ 2 2) hz hn μ ν
  rw [← h]
  exact photonLimit_tendsto hA hD.cleared (by rwa [hn]) μ ν

end

end QED.LeptonFamilies

end
