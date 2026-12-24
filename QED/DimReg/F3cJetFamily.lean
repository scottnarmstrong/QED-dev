/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.F3cJetSymbol
public import QED.DimReg.LineFaceCheck

/-!
# Lee–Pomeransky families with numerators, by jets on a face

A `JetFamily N K` is a line family `F` in `N` variables whose polynomial is the restriction of a
polynomial `P` in `K` variables to a face `g`. The variables off the face are numerators: they
occur only with nonpositive powers `n_b = -k`, where `(1/Γ(s)) ∫₀^∞ x^(s-1) f` continues to
`(-1)^k f^(k)(0)`. So the integral of the `K`-variable family at such a label is an integral over
the face of derivatives of `P ^ (-d/2)`, a finite combination of integrals of `F`.

* `JetFamily.jetVal n d`: this combination of the continued values `F.val`, with a derivative in
  every variable of negative power; `JetFamily.jetIline`: the same along the line of labels.
* `JetFamily.jetT`: the functional `m ↦ (1/∏Γ(ν)) ∫ x^(ν-1) (derivatives of m)` on symbols, with
  the rules `jetT_X_mul` (multiplication by `x_a` raises `ν_a`) and `eventually_jetT_jetDer`
  (`∂_a` lowers `ν_a`), the same for all `K` variables.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory MvPolynomial QED.DimReg QED.DimReg.Sector
open QED.DimReg.ThreeLoop
open QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe halfPlane zero_mem_halfPlane poch Irr analyticAt_poch
  inv_Gamma_eq_poch eventually_re_gt eventuallyEq_nhdsNE_of_atRe)

namespace QED.DimReg.F3cJet

variable {N K : ℕ}

/-- A linear functional on symbols given by its values on the monomials. -/
noncomputable def jetLin (f : (Option (Fin K) →₀ ℕ) → ℂ) : JetSym K →ₗ[ℂ] ℂ :=
  (basisMonomials (Option (Fin K)) ℂ).constr ℂ f

theorem jetLin_monomial (f : (Option (Fin K) →₀ ℕ) → ℂ) (α : Option (Fin K) →₀ ℕ) (c : ℂ) :
    jetLin f (monomial α c) = c * f α := by
  have h := (basisMonomials (Option (Fin K)) ℂ).constr_basis ℂ f α
  rw [coe_basisMonomials] at h
  rw [show (monomial α c : JetSym K) = c • monomial α 1 by simp [smul_monomial], map_smul,
    smul_eq_mul]
  exact congrArg (c * ·) h

theorem jetLin_apply (f : (Option (Fin K) →₀ ℕ) → ℂ) (m : JetSym K) :
    jetLin f m = ∑ α ∈ m.support, m.coeff α * f α := by
  conv_lhs => rw [← support_sum_monomial_coeff m]
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ => jetLin_monomial f α _

theorem jetEv_apply (P : MvPolynomial (Fin K) ℂ) (z : ℂ) (y : Fin K → ℂ) (m : JetSym K) :
    jetEv P z y m = ∑ α ∈ m.support, m.coeff α *
      (fallC (-z) (α none) * (eval y P) ^ (-z - (α none : ℂ)) * ∏ b, y b ^ α (some b)) :=
  jetLin_apply _ m

/-- A line family `F` in `N` variables, whose polynomial is the restriction of the polynomial
`P` in `K` variables to the face `g`. -/
structure JetFamily (N K : ℕ) where
  /-- The family of the face. -/
  F : LineFamily N
  /-- The variables of the face. -/
  g : Fin N ↪ Fin K
  /-- The polynomial in all the variables. -/
  P : MvPolynomial (Fin K) ℂ
  face : ∀ x : Fin N → ℝ,
    eval (fun k => (mellinZeroExtend g x k : ℂ)) P = ((F.S.G.eval x : ℝ) : ℂ)
  deg : ∀ α ∈ P.support, ∑ b, α b ≤ F.Lp

namespace JetFamily

open LineFamily (natZ)

variable (A : JetFamily N K)

/-- The exponents of a monomial on the face. -/
def faceExp (α : Option (Fin K) →₀ ℕ) (i : Fin N) : ℕ := α (some (A.g i))

/-- The monomial does not contain the variables off the face. -/
def OnFace (α : Option (Fin K) →₀ ℕ) : Prop := ∀ b ∉ Set.range A.g, α (some b) = 0

/-- The order of the derivative in each variable at the label `n`. -/
def negPart (n : Fin K → ℤ) (b : Fin K) : ℕ := (-n b).toNat

/-- The positive part of the label on the face. -/
def posFace (n : Fin K → ℤ) (i : Fin N) : ℤ := max (n (A.g i)) 0

open Classical in
/-- **The integral at a label with nonpositive powers off the face**: with `k = n⁻`, the
combination of the values of `F` at the labels `n⁺ + α` in dimension `d + 2j` over the monomials
`x ^ α s ^ j` of the symbol of `(-∂)^k P ^ (-d/2)`, with the ratios of the normalizations. -/
noncomputable def jetVal (n : Fin K → ℤ) (d : ℂ) : ℂ :=
  (-1) ^ (∑ b, negPart n b) * jetLin (fun α => if A.OnFace α then
    (-1) ^ α none * poch (A.F.Lp * d / 2 - ∑ b, (n b : ℂ))
        (A.F.Lp * α none - (∑ b, α (some b) + ∑ b, negPart n b)) *
      (∏ i, poch (A.posFace n i : ℂ) (A.faceExp α i)) *
      A.F.val (A.posFace n + natZ (A.faceExp α)) (d + 2 * α none) else 0)
    (jetPow A.P (negPart n) 1)

open Classical in
/-- The same combination along the line `λ ↦ (n + λ w, d + 2 h λ)`, with `w = 0` off the
face. -/
noncomputable def jetIline (n : Fin K → ℤ) (d l : ℂ) : ℂ :=
  (-1) ^ (∑ b, negPart n b) * jetLin (fun α => if A.OnFace α then
    (-1) ^ α none * poch (A.F.Lp * lineD A.F.h d l / 2 - (∑ b, (n b : ℂ) + ∑ i, A.F.w i * l))
        (A.F.Lp * α none - (∑ b, α (some b) + ∑ b, negPart n b)) *
      (∏ i, poch (lineNu A.F.w (A.posFace n) l i) (A.faceExp α i)) *
      A.F.Iline (A.posFace n + natZ (A.faceExp α)) (d + 2 * α none) l else 0)
    (jetPow A.P (negPart n) 1)

/-- At a nonnegative label the value is that of the face family. -/
theorem jetVal_of_nonneg {n : Fin K → ℤ} (hn : ∀ b, 0 ≤ n b) (d : ℂ) :
    A.jetVal n d = A.F.val (n ∘ A.g) d := by
  have hk : negPart n = 0 := by
    funext b
    have := hn b
    simp only [negPart, Pi.zero_apply]
    omega
  have hp : A.posFace n = n ∘ A.g := by
    funext i
    exact max_eq_left (hn _)
  have h1 : (1 : JetSym K) = monomial 0 1 := rfl
  rw [jetVal, hk, hp, jetPow_zero, Module.End.one_apply, h1, jetLin_monomial,
    ite_eq_left (show A.OnFace 0 from fun _ _ => rfl)]
  have hz : A.faceExp 0 = 0 := rfl
  simp [hz, LineFamily.natZ_zero, poch]

theorem tendsto_jetIline (n : Fin K → ℤ) {d : ℂ} (hd : Irr d) :
    Tendsto (A.jetIline n d) (𝓝[≠] 0) (𝓝 (A.jetVal n d)) := by
  unfold jetIline jetVal
  simp only [jetLin_apply]
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun α _ => Tendsto.const_mul _ ?_)
  by_cases hα : A.OnFace α
  · simp only [hα, ite_true]
    refine Tendsto.mul (Tendsto.mul (Tendsto.mul tendsto_const_nhds ?_) ?_)
      (A.F.tendsto_Iline _ (irr_add_two_mul hd _))
    · have : AnalyticAt ℂ (fun l => poch (A.F.Lp * lineD A.F.h d l / 2 -
          (∑ b, (n b : ℂ) + ∑ i, A.F.w i * l))
          (A.F.Lp * α none - (∑ b, α (some b) + ∑ b, negPart n b))) 0 :=
        analyticAt_poch (by unfold lineD; fun_prop) _
      simpa [lineD] using this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · have : AnalyticAt ℂ (fun l => ∏ i, poch (lineNu A.F.w (A.posFace n) l i)
          (A.faceExp α i)) 0 :=
        Finset.analyticAt_fun_prod _ fun i _ => analyticAt_poch (by unfold lineNu; fun_prop) _
      simpa [lineNu] using this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · simp only [hα, ite_false]
    exact tendsto_const_nhds

theorem meromorphicOn_jetIline (n : Fin K → ℤ) (d : ℂ) :
    MeromorphicOn (A.jetIline n d) halfPlane := by
  intro l hl
  unfold jetIline
  simp only [jetLin_apply]
  refine (MeromorphicAt.const _ _).fun_mul (MeromorphicAt.fun_sum fun α _ =>
    (MeromorphicAt.const _ _).fun_mul ?_)
  by_cases hα : A.OnFace α
  · simp only [hα, ite_true]
    refine (((MeromorphicAt.const _ _).fun_mul ?_).fun_mul ?_).fun_mul
      (A.F.meromorphicOn_Iline _ _ l hl)
    · exact (analyticAt_poch (by unfold lineD; fun_prop) _).meromorphicAt
    · exact (Finset.analyticAt_fun_prod _ fun i _ =>
        analyticAt_poch (by unfold lineNu; fun_prop) _).meromorphicAt
  · simp only [hα, ite_false]
    exact MeromorphicAt.const _ _

/-- **Transfer to the values.** A linear relation with entire coefficients that holds along the
lines for `re λ` large holds for the values at `λ = 0`. -/
theorem jetVal_relation {β : Type*} (L : List β) (a : β → ℂ → ℂ)
    (ha : ∀ t ∈ L, Differentiable ℂ (a t)) (n : β → Fin K → ℤ) {d : ℂ} (hd : Irr d)
    (h : ∀ᶠ l in atRe, (L.map fun t => a t l * A.jetIline (n t) d l).sum = 0) :
    (L.map fun t => a t 0 * A.jetVal (n t) d).sum = 0 := by
  have hm : MeromorphicOn (fun l => (L.map fun t => a t l * A.jetIline (n t) d l).sum)
      halfPlane := TwoLoopSESector.meromorphicOn_list_sum L fun t ht l hl =>
    ((ha t ht).analyticAt l).meromorphicAt.fun_mul (A.meromorphicOn_jetIline _ _ l hl)
  have h0 := eventuallyEq_nhdsNE_of_atRe hm (fun z _ => analyticAt_const.meromorphicAt) h
    zero_mem_halfPlane
  have hT := TwoLoopSESector.tendsto_list_sum L (f := fun t l => a t l * A.jetIline (n t) d l)
    (v := fun t => a t 0 * A.jetVal (n t) d) fun t ht =>
      ((ha t ht).continuous.tendsto 0 |>.mono_left nhdsWithin_le_nhds).mul
        (A.tendsto_jetIline (n t) hd)
  exact tendsto_nhds_unique (hT.congr' h0) tendsto_const_nhds

end JetFamily

end QED.DimReg.F3cJet
