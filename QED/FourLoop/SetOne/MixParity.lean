/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixResolvent

/-!
# Charge regulation for traces of pairs of chirality-changing factors
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

open QED.TwoLoop QED.ChainProof.SetANest KS Dispersion
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

open QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
open QED.TwoLoop.Bridge
open Energy (Mom arg rotate)
noncomputable section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


variable {Y E : Type} {n : ℕ}


variable {R : Radius Y}

theorem slash_odd (p : Mom) : gamma5 * slashC p * gamma5 = -slashC p := by
  simp only [slashC,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    gamma5_conj_gamma,smul_neg,Finset.sum_neg_distrib]

theorem prop_odd (m ε : ℝ) (p : Mom) :
    gamma5 * epC m ε p * gamma5 = -epC (-m) ε p := by
  simp only [epC, numC, denC, ofReal_neg, neg_sq, Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, gamma5_mul_gamma5,slash_odd,
    neg_smul, ← smul_neg, neg_sub, sub_neg_eq_add]
  simp only [smul_neg,sub_neg_eq_add,add_comm]

theorem kin_odd (a b m : ℝ) (p : Mom) :
    gamma5 * kinC a b m p * gamma5 = -kinC a b (-m) p := by
  simp only [kinC, ofReal_mul, ofReal_neg, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,gamma5_mul_gamma5,slash_odd,
    smul_neg,mul_neg,neg_smul,neg_add,neg_neg]

structure OddJet (R : Radius Y) (S : Y → ℂ) (T : ℝ → Y → Mat) : Prop where
  series : Jet R 4 (fun m y => S y • T m y)
  parity : ∀ m y, gamma5 * T m y * gamma5 = -T (-m) y

structure EvenJet (R : Radius Y) (S : Y → ℂ) (T : ℝ → Y → Mat) : Prop where
  series : Jet R 4 (fun m y => S y • T m y)
  parity : ∀ m y, gamma5 * T m y * gamma5 = T (-m) y

variable {S T : Y → ℂ} {A B : ℝ → Y → Mat}

theorem OddJet.times (ha : OddJet R S A) (hb : OddJet R T B) :
    EvenJet R (fun y => S y * T y) (fun m y => A m y * B m y) := by
  refine ⟨(ha.series.mul hb.series).congr ?_, fun m y => ?_⟩
  · intro m y
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  · rw [gamma5_conj_mul,ha.parity,hb.parity,neg_mul_neg]

theorem EvenJet.times (ha : EvenJet R S A) (hb : EvenJet R T B) :
    EvenJet R (fun y => S y * T y) (fun m y => A m y * B m y) := by
  refine ⟨(ha.series.mul hb.series).congr ?_, fun m y => ?_⟩
  · intro m y
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  · rw [gamma5_conj_mul,ha.parity,hb.parity]

theorem EvenJet.trace (h : EvenJet R S A) (hp : Energy.Regular P) :
    Uniform (fun y => R.val y^4 * (S y * pv P (fun m => (A m y).trace))) := by
  have he (m : ℝ) (y : Y) :
      (S y • A (-m) y).trace = (S y • A m y).trace := by
    rw [← h.parity,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_mul_comm,
      ← Matrix.mul_assoc,gamma5_mul_gamma5,Matrix.one_mul]
  refine (h.series.trace.gain he hp).congr (fun y => ?_)
  rw [← pv_linear P (S y)]
  simp only [Matrix.trace_smul,smul_eq_mul]

theorem OddJet.gamma (R : Radius Y) (a : Id) :
    OddJet R (fun _ => 1) (fun _ _ => Dirac.gamma a) :=
  ⟨Jet.const _,fun _ _ => gamma5_conj_gamma a⟩

theorem Estimates.pair {q : Y → Mom} {L : Radius Y} (h : Estimates P L q)
    (hr : ∀ y, R.u y ≤ L.u y) (a : Id) :
    EvenJet R L.val (fun m y => gamma a * epC m P.ε (q y)) := by
  have h' : OddJet R L.val (fun m y => epC m P.ε (q y)) :=
    ⟨h.prop hr,fun m y => prop_odd ..⟩
  simpa only [one_mul] using (OddJet.gamma R a).times h'

theorem Estimates.insertion {q : Y → Mom} {L : Radius Y} (h : Estimates P L q)
    (hr : ∀ y, R.u y ≤ L.u y) (a b : ℝ) :
    EvenJet R (fun _ => 1) (fun m y => kinC a b m (q y) * epC m P.ε (q y)) := by
  have he : OddJet R L.val (fun m y => epC m P.ε (q y)) :=
    ⟨h.prop hr,fun m y => prop_odd ..⟩
  have hk : OddJet R (fun y => (L.val y)⁻¹) (fun m y => kinC a b m (q y)) :=
    ⟨h.kinetic hr a b,fun m y => kin_odd ..⟩
  simpa only [inv_mul_cancel₀ (L.ne _)] using hk.times he

end

end QED.ChainPilot.Mixed
end
