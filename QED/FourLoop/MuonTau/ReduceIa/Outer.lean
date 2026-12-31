module

public import QED.FourLoop.MuonTau.ReduceIa.Blocks
public import QED.FourLoop.MuonTau.ReduceIa.Energy

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Complex QED.WickModel QED.OneLoop QED.ChainProof.RepsIntBB
open QED.TwoLoop.NestedVPFubiniBound
open QED.TwoLoop.Insertion
open QED.ChainPilot
open QED.ChainProof.HCLimit (piEps)

namespace QED.ChainPilot.Spectral.Path

variable {k d : ℕ}

/-- The open-line factor and local counterterms, as a finite sum of the already verified
outer monomials. -/
theorem outerPart_monomials (P : Params) (p' p : Vec) (μ i j u v : Index)
    (b : Fin d → Pair) (q : Vec) :
    outerPart P p' p q μ i j u v b =
      ∑ x : Fin d → Option Pair, (∏ r, co P (b r) (x r)) *
        Energy.outer (⟨p,p'-p,i,j,μ,u,v,mono b x,
          fun _ : Fin k => 0, fun _ : Fin k => 0⟩ : Energy.Data k (2*d)) P 4 q := by
  rw [outerPart, polynomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Energy.outer, Energy.spin_outer, Energy.delta_photon, photonPropagator_eq_metric_mul,
    show Minkowski.metric 1 1 = 1 by rfl, ofReal_one, one_mul, spinor,
    QED.TwoLoop.NestedVP.outerChain, show p + (p'-p) = p' by abel]
  unfold cv
  ring

theorem outerPart_meas (P : Params) (hε : 0 < P.ε) (p' p : Vec) (μ i j u v : Index)
    (b : Fin d → Pair) (w : Energy.Spatial) :
    StronglyMeasurable (fun t : ℝ => outerPart P p' p (Fin.cons t w) μ i j u v b) := by
  simp_rw [outerPart_monomials (k := 0)]
  exact Finset.stronglyMeasurable_fun_sum _ fun x _ =>
    stronglyMeasurable_const.mul (Energy.time_meas _ P 4 hε w)

theorem outerPart_decay (P : Params) (hε : 0 < P.ε) (p' p : Vec) (μ i j u v : Index)
    (b : Fin d → Pair) (w : Energy.Spatial) (h : k+d=3) :
    DecaysLike (fun t : ℝ => outerPart P p' p (Fin.cons t w) μ i j u v b) (4*k+6) := by
  refine (DecaysLike.sum (s := Finset.univ) (f := fun x : Fin d → Option Pair => fun t =>
    (∏ r, co P (b r) (x r)) * Energy.outer (⟨p,p'-p,i,j,μ,u,v,mono b x,
      fun _ : Fin k => 0, fun _ : Fin k => 0⟩ : Energy.Data k (2*d)) P 4 (Fin.cons t w)) ?_).congr
      fun t => (outerPart_monomials (k := k) ..).symm
  intro x _
  exact ((DecaysLike.const _).mul (Energy.decays_outer _ P 4 hε w)).mono (by push_cast; omega)

/-- After the bubble integrations, every closed insertion is an integrated full PV block sum. -/
def flavorDone {n : ℕ} (P : Params) (H : Fin n → Lepton.HeavyLepton)
    (b : Fin k → Pair) (q : Vec) : ℂ :=
  ∏ i, ∑ s : Option (Fin n), piEps (QED.FourLoop.MuonTau.blockParams P H s) q (b i)

open QED.FourLoop.MuonTau in
/-- Integrate all closed cycles in the routed chain while preserving the total energy-first sum. -/
theorem flavor_nested {n : ℕ} (P : Params) (H : Fin n → Lepton.HeavyLepton)
    (hp : Fermions P H) (hε : 0 < P.ε) (S : Shape k d) (p' p : Vec) (μ i j : Index)
    (hj : TwoLoop.jointEnergyFirstIntegrable (k+1) (flavorRaw P (Lepton.leptonFlavors P H) S p' p μ i j)) :
    TwoLoop.jointEnergyFirstIntegral (k+1) (flavorRaw P (Lepton.leptonFlavors P H) S p' p μ i j) =
      energyFirstIntegral (fun q => ∑ u, ∑ v, ∑ a : Assign,
        coef P u v a * (outerPart P p' p q μ i j u v (a ∘ S.ct) *
          flavorDone P H (a ∘ S.bubble) q)) := by
  let ι := Index × Index × Assign × (Fin k → Option (Fin n))
  let B (t : ι) (r : Fin k) := blockParams P H (t.2.2.2 r)
  let a (t : ι) := t.2.2.1 ∘ S.bubble
  let O (t : ι) (q : Vec) := coef P t.1 t.2.1 t.2.2.1 *
    outerPart P p' p q μ i j t.1 t.2.1 (t.2.2.1 ∘ S.ct)
  have he : flavorRaw P (Lepton.leptonFlavors P H) S p' p μ i j =
      fun ℓ => ∑ t : ι, Energy.mixedTerm (B t) (a t) (O t) ℓ := by
    funext ℓ
    simp only [flavorRaw, ι, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun t _ => ?_
    rw [strand_eq]
    simp only [flavorBubble_blocks, Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Energy.mixedTerm, B, a, O, coef, outerPart, Function.comp_apply]
    -- Each species carries the same prescription.
    have hpres (s : Option (Fin n)) : (blockParams P H s).ε = P.ε := by cases s <;> rfl
    simp only [hpres]
    ring
  rw [he] at hj ⊢
  rw [Energy.mixed_joint_value B (fun t r => block_regular hp hε _) a O
    (fun t w => stronglyMeasurable_const.mul (outerPart_meas P hε p' p μ i j _ _ _ w))
    (fun t w => ((DecaysLike.const _).mul (outerPart_decay P hε p' p μ i j _ _ _ w S.size)).mono (by omega))
    hj]
  congr 1
  funext q
  simp only [ι, Fintype.sum_prod_type, flavorDone, Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun f _ => ?_
  simp only [O, a, B, Function.comp_apply]
  ring

end QED.ChainPilot.Spectral.Path
end
end
