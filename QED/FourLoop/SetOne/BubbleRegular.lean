/-
Some estimates and proofs adapted from QED/ChainProof/RepsIntBBComplex.lean and
QED/ChainProof/RepsIntBBJoint.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.FourLoop.SetOne.BubbleMajorant

/-! # Absence of poles and analytic dependence on a common rotation parameter -/

@[expose] public section
open Complex QED.WickModel QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
namespace QED.ChainPilot.Energy
noncomputable section
variable {n r h : ℕ} (D : Data n r) (P : Params)
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

def Good (ℓ : Fin (n+1) → Mom) : Prop :=
  NZ P.ε (cv D.p + cv D.transfer - ℓ 0) ∧ NZ P.ε (cv D.p - ℓ 0) ∧
  (∀ i, NZ P.ε (ℓ i)) ∧ (∀ i : Fin n, NZ P.ε (ℓ i.succ+ℓ 0))

theorem good (hε : 0 < P.ε) {u : ℝ}
    (hp : u * D.p 0 ^ 2 ≤ P.ε / 4) (hp' : u * (D.p 0 + D.transfer 0) ^ 2 ≤ P.ε / 4)
    {z : ℂ} (hz : z ∈ rotRect u) (τ : Fin (n+1) → ℝ) (v : Fin (n+1) → Spatial) :
    Good D P (rotate z τ v) := by
  have h0 : u * (0:ℝ)^2 ≤ P.ε/4 := by simp; positivity
  unfold Good rotate
  rw [after,before]
  refine ⟨nz_rect hz hε hp' _ _ rfl, nz_rect hz hε hp _ _ rfl,
    fun i => nz_rect hz hε h0 (v i) (τ i) rfl,fun i => ?_⟩
  rw [arg,arg,mk_add]
  apply nz_rect hz hε h0 _ (τ i.succ + τ 0)
  push_cast
  ring

theorem prod_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*}
    (s : Finset ι) {x : E} {f : E → ι → ℂ} (hf : ∀ i, DifferentiableAt ℂ (fun y => f y i) x) :
    DifferentiableAt ℂ (fun y => ∏ i ∈ s, f y i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

theorem spin_diff {ℓ : Fin (n+1) → Mom} (hg : Good D P ℓ) :
    DifferentiableAt ℂ (fun l : Fin (n+1) → Mom => spin D P (l 0)) ℓ := by
    have hk : DifferentiableAt ℂ (fun l : Fin (n+1) → Mom => l 0) ℓ :=
      differentiableAt_pi.1 differentiableAt_id 0
    unfold spin
    refine differentiableAt_entry (x := ℓ) (A := fun l : Fin (n+1) → Mom => outerChainC P (cv D.p) (cv D.transfer) (l 0) D.μ D.ρ D.ν) ?_ D.α D.β
    unfold outerChainC
    have h1 := differentiableAt_epC P.m P.ε
      ((differentiableAt_const (cv D.p + cv D.transfer)).sub hk) (hg.1 P.m)
    have h2 := differentiableAt_epC P.m P.ε
      ((differentiableAt_const (cv D.p)).sub hk) (hg.2.1 P.m)
    exact ((((differentiableAt_const (Dirac.gamma D.ν)).mul h1).mul
      (differentiableAt_const (Dirac.gamma D.μ))).mul h2).mul
      (differentiableAt_const (Dirac.gamma D.ρ))

theorem proj_diff (ℓ : Fin (n+1) → Mom) (i : Fin (n+1)) :
    DifferentiableAt ℂ (fun l : Fin (n+1) → Mom => l i) ℓ :=
  differentiableAt_pi.1 differentiableAt_id i

theorem delta_diff {ℓ : Fin (n+1) → Mom} (hg : Good D P ℓ) :
    DifferentiableAt ℂ (fun l : Fin (n+1) → Mom => delta P (l 0)) ℓ := by
  unfold delta
  exact (differentiableAt_inv_denC P.mγ P.ε (proj_diff ℓ 0) (hg.2.2.1 0 P.mγ)).sub
    (differentiableAt_inv_denC P.Λ P.ε (proj_diff ℓ 0) (hg.2.2.1 0 P.Λ))

theorem mono_diff (ℓ : Fin (n+1) → Mom) :
    DifferentiableAt ℂ (fun l : Fin (n+1) → Mom => ∏ j, l 0 (D.monomial j)) ℓ :=
  prod_diff (x := ℓ) Finset.univ (f := fun (l : Fin (n+1) → Mom) (j : Fin r) => l 0 (D.monomial j))
    (fun j => differentiableAt_pi.1 (proj_diff ℓ 0) (D.monomial j))

theorem vp_diff {ℓ : Fin (n+1) → Mom} (hg : Good D P ℓ) :
    DifferentiableAt ℂ (fun l : Fin (n+1) → Mom =>
      ∏ i : Fin n, vpC P (l 0) (l i.succ) (D.left i) (D.right i)) ℓ :=
  prod_diff (x := ℓ) Finset.univ
    (f := fun (l : Fin (n+1) → Mom) (i : Fin n) => vpC P (l 0) (l i.succ) (D.left i) (D.right i))
    (fun i => differentiableAt_vpC P (proj_diff ℓ 0) (proj_diff ℓ i.succ) (hg.2.2.2 i)
      (hg.2.2.1 i.succ) (D.left i) (D.right i))

theorem term_diff (h : ℕ) {ℓ : Fin (n+1) → Mom} (hg : Good D P ℓ) :
    DifferentiableAt ℂ (term D P h) ℓ := by
  unfold term
  exact (((spin_diff D P hg).mul ((delta_diff D P hg).pow h)).mul (mono_diff D ℓ)).mul
    (vp_diff D P hg)

theorem rotating (h : ℕ) (τ : Fin (n+1) → ℝ) (v : Fin (n+1) → Spatial) {z : ℂ}
    (hg : Good D P (rotate z τ v)) :
    DifferentiableAt ℂ (fun w => term D P h (rotate w τ v)) z := by
  refine (term_diff D P h hg).comp (f := fun w : ℂ => rotate w τ v) z ?_
  refine differentiableAt_pi.2 fun i => ?_
  change DifferentiableAt ℂ (fun w => (Fin.cons (w * (τ i:ℂ) + ↑(0:ℝ)) (fun j => (v i j:ℂ)) : Mom)) z
  apply differentiableAt_cons
  · exact (differentiableAt_id.mul_const _).add_const _
  · exact differentiableAt_const _

theorem arg_cont (z : ℂ) (i : Fin 4) :
    Continuous fun x : ℝ × Spatial => arg z x.1 x.2 i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [arg,QED.ChainProof.RepsIntBB.mk,Fin.cons_zero]; fun_prop
  · simp only [arg,QED.ChainProof.RepsIntBB.mk,Fin.cons_succ]; fun_prop

theorem slice_cont {X : Type*} [TopologicalSpace X] (h : ℕ) (z : ℂ)
    {τ : X → Fin (n+1) → ℝ} {v : X → Fin (n+1) → Spatial}
    (ht : Continuous τ) (hv : Continuous v) (hg : ∀ x, Good D P (rotate z (τ x) (v x))) :
    Continuous fun x => term D P h (rotate z (τ x) (v x)) := by
  have hc : Continuous fun x => rotate z (τ x) (v x) := continuous_pi fun i =>
    continuous_pi fun j => (arg_cont z j).comp
      (((continuous_apply i).comp ht).prodMk ((continuous_apply i).comp hv))
  exact continuous_iff_continuousAt.mpr fun x => (term_diff D P h (hg x)).continuousAt.comp
    (f := fun x => rotate z (τ x) (v x)) hc.continuousAt

end
end QED.ChainPilot.Energy
end
