/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UniformAll
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pass the finite Pauli projection through the spectral integral
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.KS (Physical)
variable {T : ℝ} {L : ℕ}
open Metric
open QFT.Corner (square J)
open QED.ChainPilot.Same.Folded (mass pull_null)
open QED.ChainProof.SetCRegDisp (ae_ne_heavy_spectral_mass)

def result (P : Params) (D : Ct) : Unity.VFn := fun p' p μ =>
  Matrix.of fun i j => ∫ v, Photon.weighted P D p' p (i,j,μ) v ∂square

def sectionAt (P : Params) (D : Ct) (u : ℝ) (v : ℝ × ℝ) :=
  (Photon.adjusted P v:ℂ) * numerator P D u (mass v.1)

def divided (P : Params) (D : Ct) (u : ℝ) (v : ℝ × ℝ) :=
  (Photon.adjusted P v:ℂ) * quotient P D u (mass v.1)

def response (P : Params) (v : ℝ × ℝ) :=
  (Photon.adjusted P v:ℂ) * Local.image P (mass v.1)

theorem project (hp : Physical P) (hd : lower P D) {u : ℝ}
    (hu : band P (curveMomentum P.m u) (restMomentum P.m)) :
    Integrable (sectionAt P D u) square ∧
    pauliNum P.m (curveMomentum P.m u) (restMomentum P.m)
      (result P D (curveMomentum P.m u) (restMomentum P.m)) =
        ∫ v, sectionAt P D u v ∂square := by
  let q := curveMomentum P.m u
  let p := restMomentum P.m
  let W (j : Idx) := pauliWt P.m q p j.1 j.2.1 j.2.2
  let f (j : Idx) := Photon.weighted P D q p (j.2.1,j.2.2,j.1)
  have hi (j : Idx) (_ : j ∈ Finset.univ) : Integrable (fun v => W j * f j v) square :=
    ((Photon.resolved hp hd hu).1 _).const_mul _
  have he : sectionAt P D u = fun v => ∑ j, W j * f j v := by
    funext v
    rw [sectionAt,numerator,pauliNum_eq_sum_idx,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [he,integral_finsetSum _ hi]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [pauliNum_eq_sum_idx]
  simp only [integral_const_mul]
  rfl

theorem divide (hp : Physical P) (hd : lower P D) :
    ∀ᶠ u in 𝓝[≠] (0:ℝ), Integrable (divided P D u) square ∧
    evenQuot (fun t => pauliNum P.m (curveMomentum P.m t) (restMomentum P.m)
      (result P D (curveMomentum P.m t) (restMomentum P.m))) u =
        ∫ v, divided P D u v ∂square := by
  have hn : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  have he := Unity.nearby hp.toRegulated
  filter_upwards [nhdsWithin_le_nhds he,nhdsWithin_le_nhds (hn.eventually he)] with u hu hn'
  obtain ⟨hi,hi'⟩ := project hp hd hu.1
  obtain ⟨hj,hj'⟩ := project hp hd hn'.1
  have hv : divided P D u = fun v =>
      (sectionAt P D u v + sectionAt P D (-u) v) / (2*(u:ℂ)^2) := by
    funext v
    unfold divided quotient evenQuot sectionAt
    ring
  rw [hv,integral_div,integral_add hi hj,evenQuot,hi',hj']
  exact ⟨(hi.add hj).div_const _,rfl⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
end
