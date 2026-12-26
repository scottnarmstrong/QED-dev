/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicLowEval
public import QED.FourLoop.SetOne.CubicHostFold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Insert the full longitudinal sum, including at both coincident masses
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open Sample
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitVPLink
open QED.Chain QED.ChainPilot.Same QED.ChainPilot.Same.Folded
open QED.ChainPilot.Insert (Cut photon)
open QED.OrderNine
open QFT.Corner (J Has inside square prod_mem reparam)
open QFT.Fold
open QED.TwoLoop.UnitSCLimit

/-- The twelve complete (transverse and longitudinal) responses and the
complete shell terms. The two fixed corrections use continuous integrals. -/
def complete (P : Params) (p q T : ℝ) :=
  let a := p/P.m
  let b := q/P.m
  kerRe P (uBD P) (fun _ _ _ _ => 0) (uSC P) p q T +
    ladderDeltaOne 1 a b * charge a b T - scMassCt a b * vpInsertW T (a^2) (b^2)

variable {P : Params} {p q T : ℝ}

/-- Cancellation at any positive mass. In particular, no spectral threshold
is required at the two samples in the partial fractions for the third line. -/
theorem cancel (he : P.e ≠ 0) (hm : 0 < P.m) (hp : 0 < p) (hpq : p < q) (ht : 0 < T) :
    kerRe P (uBD P) (fun _ _ _ _ => 0) (uSC P) p q T =
      kerRe P (uBDT P) (fun _ _ _ _ => 0) (uSF P) p q T := by
  have h := Long.setCKerRe_eq_feyn he hm (Long.cancel P he hm) hp hpq ht
  simp only [setCKerRe,kerRe,Finset.sum_const_zero,add_zero,mul_add,Complex.add_re] at h ⊢
  linarith only [h]

theorem complete_eq (he : P.e ≠ 0) (hm : 0 < P.m) (hp : 0 < p) (hpq : p < q) (ht : 0 < T) :
    complete P p q T = host P p q T := by
  dsimp only [complete,host]
  rw [cancel he hm hp hpq ht]
  simp only [main,single,kerNorm,kerRe,Finset.sum_const_zero,add_zero,zero_add,
    mul_add,Complex.add_re,Finset.mul_sum,Complex.re_sum]
  ring

theorem complete_continuous (he : P.e ≠ 0) (hm : 0 < P.m) (hp : 0 < p) (hpq : p < q)
    (ht : 0 < T) : ContinuousAt (complete P p q) T := by
  refine (host_continuous hm hp hpq ht).congr ?_
  filter_upwards [lt_mem_nhds ht] with t h
  exact (complete_eq he hm hp hpq h).symm

theorem complete_extra (he : P.e ≠ 0) (hm : 0 < P.m) (hp : 0 < p) (hpq : p < q)
    (ht : 0 < T) :
    extra ((p/P.m)^2) ((q/P.m)^2) T (complete P p q) = response P p q T := by
  have h {t : ℝ} (h : 0 < t) := complete_eq he hm hp hpq h
  simp only [response,extra,h ht,h (sq_pos_of_pos (div_pos hp hm)),
    h (sq_pos_of_pos (div_pos (hp.trans hpq) hm))]

def resolved (P X : Params) := applyTo (profileAt X)
  (factor (fun T => extra ((X.mγ/P.m)^2) ((X.Λ/P.m)^2) T (complete P X.mγ X.Λ)))

theorem resolved_ae (he : P.e ≠ 0) (hm : 0 < P.m) {X : Params}
    (hp : 0 < X.mγ) (hpq : X.mγ < X.Λ) :
    resolved P X =ᵐ[ν] superposition P X := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae inside] with u hu
  exact congrArg (fun y => weight (profileAt X) u * (y/u.1^2))
    (complete_extra he hm hp hpq (mass_pos hu))

theorem resolved_limit (he : P.e ≠ 0) (hm : 0 < P.m) {η : ℝ} (hη : 0 < η) :
    Cutoffs P fun X => Integrable (resolved P X) ν ∧
      (∫ u, resolved P X u ∂ν) = prediction P X ∧ |prediction P X - Same.value| < η := by
  apply Cutoffs.zip (predicted he hm hη) (ordered_masses P)
  intro X _ _ h k
  have hX := resolved_ae he hm k.1 k.2
  exact ⟨h.1.congr hX.symm,integral_congr_ae hX,h.2.2⟩

end
end QED.ChainPilot.Cubic
end
