/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.HCBBWick
public import QED.ChainProof.EnumVertex
public import QED.LeptonProof.HMFlavourLoop
public import QED.TotalProof.LeptonBAtoms
import Mathlib.Tactic.Ring

/-!
# Set (b) with `n` heavy leptons: the amplitudes are quadratic forms of the loop measure

For every class representative of set (b), with the photon counterterm `δ₃ = ∑_f c_f π(M_f)`,
the regulated amplitude at arbitrary flavours `Φ` (open line of the electron mass) is a
quadratic form of the loop measure of `Φ`, with a kernel that does not depend on `Φ`
(`isQuad_repBB`, `isQuad_repBD`, `isQuad_repDB`, `isQuad_repDD`).
-/

@[expose] public section

open Complex Matrix
open QED.WickModel (Params Contraction)
open QED.Lepton (Flavors Flavoring Preserves loopWeight contractionAmplitude₂
  regulatedAmplitude₂ fermionFlavor)
open QED.Lepton.Proof.HM (IsSimple HasLoop loopAmp)
open QED.ChainProof.Enum
open QED.ChainProof.HCBB (loop56 loop34 loop56_ne_loop34 eq_loop56_or_loop34 fermionPerm_repBB)

namespace QED.TotalProof.LeptonB

/-- The photon counterterm of the flavours `Φ`: `∑_f c_f π(M_f)`. -/
noncomputable def dOf (e : ℝ) {F : Type} [Fintype F] (Φ : Flavors F) : ℝ :=
  ∑ f, Φ.coeff f * piZero e (Φ.mass f)

/-! ### The dependence on `δ₃` -/

section Scaling

variable {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}

theorem vertexFactor_δ₃ (e δ₁ δ₂ δm δ₃ m : ℝ) (α β : Wick.FermionVertex κ → Fin 4)
    (lor : Wick.PhotonSlot κ → Fin 4) (kψ : Wick.FermionVertex κ → Fin 4 → ℝ)
    (kA : Wick.PhotonSlot κ → Fin 4 → ℝ) (t : Fin N) :
    Wick.vertexFactor e δ₁ δ₂ δm δ₃ m α β lor kψ kA t =
      (if κ t = .photonCt then (δ₃ : ℂ) else 1) *
        Wick.vertexFactor e δ₁ δ₂ δm 1 m α β lor kψ kA t := by
  unfold Wick.vertexFactor
  split <;> rename_i h <;> simp only [h, reduceCtorEq, ite_true, ite_false, one_mul]
  push_cast
  ring

/-- **The amplitude is homogeneous in `δ₃`** of degree the number of `photonCt` vertices. -/
theorem contractionAmplitude₂_δ₃ (B : Params) (d : ℝ) {F : Type} (Φ : Flavors F)
    (C : Contraction nf nA κ) (φ : Flavoring Φ κ) (pIn : Fin nf → Fin 4 → ℝ)
    (kIn : Fin nA → Fin 4 → ℝ) (k : QED.WickModel.Line C → Fin 4 → ℝ)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4) :
    contractionAmplitude₂ { B with δ₃ := d } Φ C φ pIn kIn k αOut βIn μ =
      (d : ℂ) ^ ctCount κ *
        contractionAmplitude₂ { B with δ₃ := 1 } Φ C φ pIn kIn k αOut βIn μ := by
  unfold contractionAmplitude₂
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun lor _ => ?_
  have h : ∀ kψ : Wick.FermionVertex κ → Fin 4 → ℝ, ∀ kA : Wick.PhotonSlot κ → Fin 4 → ℝ,
      ∏ t, Wick.vertexFactor B.e B.δ₁ B.δ₂ B.δm d B.m α β lor kψ kA t =
        (d : ℂ) ^ ctCount κ *
          ∏ t, Wick.vertexFactor B.e B.δ₁ B.δ₂ B.δm 1 B.m α β lor kψ kA t := by
    intro kψ kA
    rw [Finset.prod_congr rfl fun t _ => vertexFactor_δ₃ B.e B.δ₁ B.δ₂ B.δm d B.m α β lor kψ kA t,
      Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
      mul_one]
    rfl
  rw [h]
  ring

theorem regulatedAmplitude₂_δ₃ (B : Params) (d : ℝ) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Flavors F) (C : Contraction nf nA κ) (pIn : Fin nf → Fin 4 → ℝ)
    (kIn : Fin nA → Fin 4 → ℝ) (k : QED.WickModel.Line C → Fin 4 → ℝ)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4) :
    regulatedAmplitude₂ { B with δ₃ := d } Φ C pIn kIn k αOut βIn μ =
      (d : ℂ) ^ ctCount κ *
        regulatedAmplitude₂ { B with δ₃ := 1 } Φ C pIn kIn k αOut βIn μ := by
  unfold regulatedAmplitude₂
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [contractionAmplitude₂_δ₃]
  ring

end Scaling

/-! ### The quadratic forms -/

/-- The amplitude of `C` at these momenta is a quadratic form of the loop measure, at every
flavour datum with open line of mass `B.m` and `δ₃ = dOf`. -/
def IsQuad (B : Params) {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
    (pIn kIn : Fin 1 → Fin 4 → ℝ) (k : QED.WickModel.Line C → Fin 4 → ℝ)
    (α β μ : Fin 1 → Fin 4) : Prop :=
  ∃ K : ℝ → ℝ → ℂ, ∀ (F : Type) [Fintype F] [DecidableEq F] (Φ : Flavors F),
    Φ.mass Φ.openLine = B.m →
      regulatedAmplitude₂ { B with δ₃ := dOf B.e Φ } Φ C pIn kIn k α β μ = loopBil Φ K

section Simple

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
  (B : Params) (pIn kIn : Fin 1 → Fin 4 → ℝ) (k : QED.WickModel.Line C → Fin 4 → ℝ)
  (α β μ : Fin 1 → Fin 4)

/-- A simple contraction with a loop and one `photonCt` vertex. -/
theorem isQuad_of_hasLoop (hS : IsSimple C) (hL : HasLoop C) (hc : ctCount κ = 1) :
    IsQuad B C pIn kIn k α β μ := by
  refine ⟨fun M M' => (piZero B.e M : ℂ) *
    loopAmp { B with δ₃ := 1 } hS B.m M' pIn kIn k α β μ, fun F _ _ Φ hΦ => ?_⟩
  rw [QED.Lepton.Proof.HM.regulatedAmplitude₂_of_hasLoop Φ _ hS hL]
  have h : ∀ f, loopAmp { B with δ₃ := dOf B.e Φ } hS (Φ.mass Φ.openLine) (Φ.mass f)
      pIn kIn k α β μ =
      (dOf B.e Φ : ℂ) * loopAmp { B with δ₃ := 1 } hS B.m (Φ.mass f) pIn kIn k α β μ := by
    intro f
    rw [hΦ]
    unfold loopAmp
    rw [contractionAmplitude₂_δ₃, hc, pow_one]
  simp only [h]
  unfold loopBil dOf
  refine Eq.symm (Finset.sum_comm.trans (Finset.sum_congr rfl fun g _ => ?_))
  rw [ofReal_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Complex.real_smul]
  push_cast
  ring

/-- A contraction without a loop and with two `photonCt` vertices. -/
theorem isQuad_of_not_hasLoop (hS : IsSimple C) (hL : ¬ HasLoop C) (hc : ctCount κ = 2) :
    IsQuad B C pIn kIn k α β μ := by
  refine ⟨fun M M' => (piZero B.e M : ℂ) * (piZero B.e M' : ℂ) *
    loopAmp { B with δ₃ := 1 } hS B.m B.m pIn kIn k α β μ, fun F _ _ Φ hΦ => ?_⟩
  rw [QED.Lepton.Proof.HM.regulatedAmplitude₂_of_not_hasLoop Φ _ hS hL, hΦ]
  unfold loopAmp
  rw [contractionAmplitude₂_δ₃, hc]
  unfold loopBil dOf
  rw [sq, ofReal_sum, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Complex.real_smul]
  push_cast
  ring

end Simple

/-! ### The one-loop and no-loop representatives -/

theorem pow_repBD (s : Fin 2) : (repBD s).1.1 ^ 4 = 1 := by
  revert s
  decide +kernel

theorem pow_repDB (s : Fin 2) : (repDB s).1.1 ^ 4 = 1 := by
  revert s
  decide +kernel

theorem pow_repDD (s₀ s₁ : Fin 2) : (repDD s₀ s₁).1.1 ^ 4 = 1 := by
  revert s₀ s₁
  decide +kernel

theorem simple_repBD (s : Fin 2) : IsSimple (repBD s) ∧ HasLoop (repBD s) := by
  unfold IsSimple HasLoop QED.Lepton.Proof.HM.OnOpen
  simp only [QED.TwoLoop.NestedVP.sameCycle_iff_of_pow (by norm_num : 0 < 4) (pow_repBD s)]
  revert s
  decide +kernel

theorem simple_repDB (s : Fin 2) : IsSimple (repDB s) ∧ HasLoop (repDB s) := by
  unfold IsSimple HasLoop QED.Lepton.Proof.HM.OnOpen
  simp only [QED.TwoLoop.NestedVP.sameCycle_iff_of_pow (by norm_num : 0 < 4) (pow_repDB s)]
  revert s
  decide +kernel

theorem simple_repDD (s₀ s₁ : Fin 2) : IsSimple (repDD s₀ s₁) ∧ ¬ HasLoop (repDD s₀ s₁) := by
  unfold IsSimple HasLoop QED.Lepton.Proof.HM.OnOpen
  simp only [QED.TwoLoop.NestedVP.sameCycle_iff_of_pow (by norm_num : 0 < 4) (pow_repDD s₀ s₁)]
  revert s₀ s₁
  decide +kernel

/-! ### The bubble–bubble representative -/

section BubbleBubble

variable {F : Type} (Φ : Flavors F)

/-- The flavouring with the open line of flavour `openLine`, the bubble `5 ⇄ 6` of flavour `a`
and the bubble `3 ⇄ 4` of flavour `b`. -/
def flavBBF (a b : F) : Flavoring Φ kBB :=
  ⟨fun t => if 5 ≤ t.1.val then a else if 3 ≤ t.1.val then b else Φ.openLine,
    fun _ h => absurd rfl h⟩

theorem flavBBF_apply (a b : F) : (flavBBF Φ a b).1 (fv kBB 0) = Φ.openLine ∧
    (flavBBF Φ a b).1 (fv kBB 1) = Φ.openLine ∧ (flavBBF Φ a b).1 (fv kBB 2) = Φ.openLine ∧
    (flavBBF Φ a b).1 (fv kBB 3) = b ∧ (flavBBF Φ a b).1 (fv kBB 4) = b ∧
    (flavBBF Φ a b).1 (fv kBB 5) = a ∧ (flavBBF Φ a b).1 (fv kBB 6) = a := by
  simp [flavBBF, fv]

/-- The loop of a field of `repBB`: `0` for the open line, `1` and `2` for the bubbles. -/
def classBB : Fin 1 ⊕ Wick.FermionVertex kBB → Fin 3 :=
  Sum.elim (fun _ => 0) fun t => if 5 ≤ t.1.val then 1 else if 3 ≤ t.1.val then 2 else 0

theorem classBB_apply : ∀ x, classBB (repBB.1.1 x) = classBB x := by decide +kernel

theorem fermionFlavor_flavBBF (a b : F) (x : Fin 1 ⊕ Wick.FermionVertex kBB) :
    fermionFlavor Φ (flavBBF Φ a b) x = ![Φ.openLine, a, b] (classBB x) := by
  rcases x with i | t
  · rfl
  · change (if 5 ≤ t.1.val then a else if 3 ≤ t.1.val then b else Φ.openLine) =
      ![Φ.openLine, a, b] (if 5 ≤ t.1.val then 1 else if 3 ≤ t.1.val then 2 else 0)
    split_ifs <;> rfl

theorem preserves_flavBBF (a b : F) : Preserves Φ repBB (flavBBF Φ a b) := fun x => by
  rw [fermionFlavor_flavBBF, fermionFlavor_flavBBF, classBB_apply]

theorem preserves_iff_flavBBF (φ : Flavoring Φ kBB) :
    Preserves Φ repBB φ ↔ φ = flavBBF Φ (φ.1 (fv kBB 5)) (φ.1 (fv kBB 3)) := by
  refine ⟨fun hφ => ?_, fun h => h ▸ preserves_flavBBF _ _ _⟩
  obtain ⟨s0, s1, s2, s3, s4, s6⟩ := fermionPerm_repBB
  have h0 := hφ (.inr (fv kBB 0))
  have h1 := hφ (.inr (fv kBB 1))
  have h3 := hφ (.inl 0)
  have h4 := hφ (.inr (fv kBB 4))
  have h6 := hφ (.inr (fv kBB 6))
  rw [s0] at h0
  rw [s1] at h1
  rw [s3] at h3
  rw [s4] at h4
  rw [s6] at h6
  simp only [fermionFlavor] at h0 h1 h3 h4 h6
  obtain ⟨f0, f1, f2, f3, f4, f5, f6⟩ := flavBBF_apply Φ (φ.1 (fv kBB 5)) (φ.1 (fv kBB 3))
  apply Subtype.ext
  funext t
  obtain ⟨j, hj⟩ := t
  fin_cases j
  · exact h0.symm.trans f0.symm
  · exact (h1.symm.trans h0.symm).trans f1.symm
  · exact h3.trans f2.symm
  · exact f3.symm
  · exact h4.symm.trans f4.symm
  · exact f5.symm
  · exact h6.symm.trans f6.symm

theorem sum_preserves_flavBBF [Fintype F] [DecidableEq F] {M : Type*} [AddCommMonoid M]
    [DecidablePred (Preserves Φ repBB)] (G : Flavoring Φ kBB → M) :
    ∑ φ ∈ (Finset.univ : Finset (Flavoring Φ kBB)).filter (Preserves Φ repBB), G φ =
      ∑ a, ∑ b, G (flavBBF Φ a b) := by
  rw [← Fintype.sum_prod_type']
  exact Finset.sum_nbij' (fun φ => (φ.1 (fv kBB 5), φ.1 (fv kBB 3)))
    (fun x => flavBBF Φ x.1 x.2) (fun _ _ => Finset.mem_univ _)
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, preserves_flavBBF Φ x.1 x.2⟩)
    (fun φ hφ => ((preserves_iff_flavBBF Φ φ).mp (Finset.mem_filter.mp hφ).2).symm)
    (fun x _ => Prod.ext (flavBBF_apply Φ x.1 x.2).2.2.2.2.2.1 (flavBBF_apply Φ x.1 x.2).2.2.2.1)
    (fun φ hφ => by rw [← (preserves_iff_flavBBF Φ φ).mp (Finset.mem_filter.mp hφ).2])

theorem fermionFlavor_out_flavBBF {φ : Flavoring Φ kBB} (hφ : Preserves Φ repBB φ)
    {x : Fin 1 ⊕ Wick.FermionVertex kBB} {q : QED.WickModel.ClosedLoop repBB}
    (hq : q.1 = Quotient.mk _ x) : fermionFlavor Φ φ q.1.out = fermionFlavor Φ φ x := by
  have h : (Quotient.mk _ q.1.out : Quotient (Equiv.Perm.SameCycle.setoid repBB.1.1)) =
      Quotient.mk _ x := by rw [Quotient.out_eq, hq]
  exact QED.Lepton.Proof.HM.fermionFlavor_eq_of_sameCycle Φ hφ (Quotient.exact h)

open scoped Classical in
theorem loopWeight_flavBBF (a b : F) :
    loopWeight Φ repBB (flavBBF Φ a b) = Φ.coeff a * Φ.coeff b := by
  rw [loopWeight, Fintype.prod_eq_mul loop56 loop34 loop56_ne_loop34 fun q hq =>
    absurd (eq_loop56_or_loop34 q) (not_or.mpr hq)]
  rw [fermionFlavor_out_flavBBF Φ (preserves_flavBBF Φ a b) (x := .inr (fv kBB 5)) rfl,
    fermionFlavor_out_flavBBF Φ (preserves_flavBBF Φ a b) (x := .inr (fv kBB 3)) rfl]
  simp only [fermionFlavor, (flavBBF_apply Φ a b).2.2.2.2.2.1, (flavBBF_apply Φ a b).2.2.2.1]

end BubbleBubble

/-- The three flavours of the masses `m, M, M'`. -/
def triF (m M M' : ℝ) : Flavors (Fin 3) := ⟨![m, M, M'], fun _ => 1, 0⟩

theorem isQuad_repBB (B : Params) (pIn kIn : Fin 1 → Fin 4 → ℝ)
    (k : QED.WickModel.Line repBB → Fin 4 → ℝ) (α β μ : Fin 1 → Fin 4) :
    IsQuad B repBB pIn kIn k α β μ := by
  classical
  refine ⟨fun M M' => contractionAmplitude₂ { B with δ₃ := 1 } (triF B.m M M') repBB
    (flavBBF (triF B.m M M') 1 2) pIn kIn k α β μ, fun F _ _ Φ hΦ => ?_⟩
  unfold regulatedAmplitude₂ loopBil
  rw [sum_preserves_flavBBF]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hc : ctCount kBB = 0 := by decide
  rw [loopWeight_flavBBF, contractionAmplitude₂_δ₃, hc, pow_zero, one_mul, Complex.real_smul]
  refine congrArg₂ _ rfl ?_
  refine QED.Lepton.Proof.HM.contractionAmplitude₂_congr Φ _ _ _ _ _ (fun f => ?_) pIn kIn k
    α β μ
  obtain ⟨t, ht⟩ := f
  change Φ.mass (if 5 ≤ t.1.val then a else if 3 ≤ t.1.val then b else Φ.openLine) =
    ![B.m, Φ.mass a, Φ.mass b] (if 5 ≤ t.1.val then 2 - 1 + 0 else
      if 3 ≤ t.1.val then 2 else 0)
  split_ifs <;> first | rfl | exact hΦ

end QED.TotalProof.LeptonB

end
