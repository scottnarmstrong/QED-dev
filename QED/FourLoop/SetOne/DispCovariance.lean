/-
Adapted from QED/ChainProof/SetASpecLimTerm.lean and SetACovTerm.lean.
Copyright (c) 2026 Scott Armstrong.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.DispLimit
public import QED.ChainProof.SetACovTerm

/-!
# Covariance of the matrix limit

The matrix limit exists for all positive-transfer on-shell pairs, with
the same spectral measure in Lorentz-related frames.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
open QED.ChainProof.SetASpec QED.Integration.Feynman QED.ChainPilot.Spectral
namespace QED.ChainPilot.Dispersion
noncomputable section


open QED.ChainProof.SetACov

variable {m lo : ℝ} {k j : ℕ} {Ms : Fin (k+2) → ℝ} {N : Num} {F : Scalar}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def matrix (m : ℝ) (Ms : Fin (k+2) → ℝ) (N : Num) (j : ℕ) (F : Scalar) : Family :=
  fun p' p ε ℓ u => Matrix.of fun a b => term m Ms (fun v => N p' p u v a b) p' p j F ε ℓ

theorem term_pow (m : ℝ) (Ms : Fin (k+2) → ℝ) (N : Vec → ℂ) (p' p : Vec)
    (j : ℕ) (F : Scalar) : term m Ms N p' p 0 (power F j) = term m Ms N p' p j F := by
  funext ε ℓ
  simp only [term,powInt,power,pow_zero,one_mul]
  ring

def DegreeTwo (N : Num) := ∀ p' p u a b, IsLoopPoly 2 2 fun ℓ => N p' p u (ℓ 0) a b
theorem degG (m : ℝ) : DegreeTwo (NG m) := by
  simpa only [DegreeTwo,outMatG_eq] using isLoopPoly_outMatG m
theorem degS : DegreeTwo (fun _ _ => NS) := by
  simpa only [DegreeTwo,outMatS_eq] using isLoopPoly_outMatS
theorem degL (m : ℝ) : DegreeTwo (NL m) := by
  simpa only [DegreeTwo,outMatL_eq] using isLoopPoly_outMatL m
theorem degQ (m : ℝ) : DegreeTwo (NQ m) := by
  simpa only [DegreeTwo,outMatQ_eq] using isLoopPoly_outMatQ m

theorem atom_stable [IsFiniteMeasure μ] (hm : 0 < m) (hlo : 0 < lo) (hk : 1 ≤ k)
    (hMs : ∀ i, lo ≤ Ms i) (hn : Numerator N) (hd : DegreeTwo N) (hj : j ≤ k)
    (d : Density lo μ) (r : ℕ) : Stable m (matrix m Ms N j (d.val r)) := by
  let E := fun p' p u a b ℓ => N p' p u ℓ a b
  let α := fun p' p u a b => (hn.quad p' p u a b).quad.choose
  let VF := fun p' p t => d.w 0 t •
    specM (α p' p) (E p' p) m p' p j r Ms (fun _ => d.M t) (fun _ => d.x t)
  have hv (p' p) (hs : IsPairQ m p' p) (u a b : Fin 4) :=
    limit hm hlo hs (hn.quad p' p u a b) (hn.quad p' p u a b).quad.choose_spec hMs hj d r
  refine ⟨fun p' p u => Matrix.of fun a b => ∫ t, VF p' p t u a b ∂μ,
    fun p' p hs u a b => (hv p' p hs u a b).2,?_⟩
  intro L S T h p' p hs h0 h1
  have hs' := isPairQ_map h hs h0 h1
  refine covRel_integral (F:=VF p' p) (F':=VF (L *ᵥ p') (L *ᵥ p)) (ν:=μ)
    (fun u a b => (hv p' p hs u a b).1) (fun u a b => (hv _ _ hs' u a b).1) ?_
  filter_upwards [d.lo,d.mem] with t ht hx
  exact ((CovNum.of_quadN (Nf:=N) hm h hs h0 h1 hn.quad hd (hn.cov h p' p)).covRel_specM
    hlo j r k Ms (fun _ => d.M t) (fun _ => d.x t) (by omega) hk hMs
    (fun _ => ht) (fun _ => hx)).smul _

theorem Series.stable (hm : 0 < m) (hlo : 0 < lo) (hk : 1 ≤ k) (hMs : ∀ i, lo ≤ Ms i)
    (hn : Numerator N) (hd : DegreeTwo N) (h : Series lo k F) : Stable m (matrix m Ms N 0 F) := by
  induction h with
  | @atom Ω inst μ fin d r j hj =>
    have he : matrix m Ms N 0 (power (d.val r) j) = matrix m Ms N j (d.val r) := by
      funext p' p ε ℓ u
      ext i l
      simp only [matrix,Matrix.of_apply,term_pow]
    rw [he]
    exact atom_stable hm hlo hk hMs hn hd hj d r
  | add _ _ i l =>
    apply (i.add l).congr
    exact fun _ _ _ => .of_forall fun ε ℓ u a b => (mul_add _ _ _).symm
  | scale hc _ i =>
    apply (i.scale hc).congr
    exact fun _ _ _ => .of_forall fun ε ℓ u a b => mul_left_comm _ _ _
  | congr _ he i =>
    apply i.congr
    intro _ _ _
    filter_upwards [ev_pos_le_one] with ε ht ℓ u a b
    simp only [matrix,Matrix.of_apply,term,he.1 ε ht.1 ht.2]
end
end QED.ChainPilot.Dispersion
end
