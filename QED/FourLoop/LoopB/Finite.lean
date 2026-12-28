/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.HolFinite
public import QED.FourLoop.LoopB.Limits
public import QED.FourLoop.LoopB.Passage
import QED.FourLoop.SetThree.Num.SectorSlope

/-!
# Groups with a closed electron loop: the functions are bounded near `d = 4`

The passage to `d = 4` needs that each function `fam S k` is bounded near `(4, x₀)` for each
`x₀ > 0`. A certificate shows this only where its leading coefficient does not vanish. The
coefficients of the negative powers of `d - 4` are analytic in `x`, so the other points need no
proof of their own.

* `finite_of_outside`: it is enough that the functions are bounded for `d → 4` at each fixed `x`
  outside a finite set;
* `isBigO_conv`: a combination of labels that pass the check `packConv` is bounded;
* `Cert.Ok.tendsto_at`: one certificate at a point where its leading coefficient does not vanish;
* `Cert.Ok.isBigO`: **one certificate gives the bound at every `x₀ > 0`**, if its leading
  coefficient is not the zero polynomial and the row is bounded outside a finite set.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Filter Topology Set Matrix Asymptotics
open QED.DimReg QED.Algebra.RowCert QED.FourLoop.Passage
open QED.FourLoop.SetThree.Num (toFour toFour_dims irr_of_dims)
open QED.FourLoop.LoopB.Families (OpFree packPole_at zeroLab_eq seedsOk seedsOk_spec
  ext_side ext_poly ext_conv prob baseTable)

variable {N : ℕ}

private theorem toFour_le : toFour ≤ 𝓝 4 := nhdsWithin_le_nhds

private theorem toFour_ne : ∀ᶠ d : ℝ in toFour, d ≠ 4 := toFour_dims.mono fun _ hd => hd.1.ne'

/-- **A combination of labels, divided by a power of `d - 4`, is bounded near each `(4, x₀)`** if
it is bounded for `d → 4` at each fixed `x > 0` outside a finite set. -/
theorem isBigO_side {b : Side} (hS : seedsOk b = true) (κ : ℕ) {B : Set ℝ} (hB : B.Finite)
    (hb : ∀ x : ℝ, 0 < x → x ∉ B → (fun d : ℝ =>
      (sideVal (lab d x) x ((d : ℂ) - 4) b).re / (d - 4) ^ κ) =O[toFour] fun _ => (1 : ℝ))
    {x₀ : ℝ} (hx₀ : 0 < x₀) : (fun p : ℝ × ℝ =>
      (sideVal (lab p.1 p.2) p.2 ((p.1 : ℂ) - 4) b).re / (p.1 - 4) ^ κ) =O[toFour ×ˢ 𝓝 x₀]
        fun _ => (1 : ℝ) := by
  let F (p : ℝ × ℝ) : ℂ :=
    (((sideVal (lab p.1 p.2) p.2 ((p.1 : ℂ) - 4) b).re / (p.1 - 4) ^ κ : ℝ) : ℂ)
  have hF : Ext toFour x₀ (4 + κ) F := by
    obtain ⟨G, hG, h1⟩ := (ext_side (l := toFour) (S := b) (fun u hu => by
      obtain ⟨k, hk⟩ := seedsOk_spec hS u hu
      exact ⟨hk.fam ▸ k.2, hk.num⟩) toFour_le (toFour_dims.mono fun d hd => irr_of_dims hd) hx₀).re
    refine ⟨G, hG, ?_⟩
    filter_upwards [h1, tendsto_fst.eventually toFour_ne] with x h3 h5
    have h0 : (x.1 : ℂ) - 4 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h5)
    rw [← h3]
    simp only [F]
    push_cast
    rw [pow_add, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero κ h0)]
    rfl
  exact Complex.isBigO_ofReal_left.1 (hF.isBigO_of_finite toFour_le toFour_ne hx₀ hB
    fun x hx hxB => Complex.isBigO_ofReal_left.2 (hb x hx hxB))

/-- **The functions are bounded near each `(4, x₀)`** if each of them is bounded for `d → 4` at
each fixed `x > 0` outside a finite set. This is the field `finite` of `Solved`. -/
theorem finite_of_outside {S : Fin N → Side} {k : Fin N → ℕ} (hS : ∀ i, seedsOk (S i) = true)
    {B : Fin N → Set ℝ} (hB : ∀ i, (B i).Finite)
    (hb : ∀ i, ∀ x : ℝ, 0 < x → x ∉ B i →
      (fun d : ℝ => fam S k d x i) =O[toFour] fun _ => (1 : ℝ)) :
    ∀ i, ∀ x₀ : ℝ, 0 < x₀ →
      (fun p : ℝ × ℝ => fam S k p.1 p.2 i) =O[toFour ×ˢ 𝓝 x₀] fun _ => (1 : ℝ) :=
  fun i _ hx₀ => isBigO_side (hS i) (k i) (hB i) (hb i) hx₀

/-- **A combination of labels that pass the check `packConv` is bounded.** -/
theorem isBigO_conv {S : Fin N → Side} {k : Fin N → ℕ} {i : Fin N} (hk : k i = 0)
    (hS : ∀ u ∈ S i, u.1 / 16 ^ 14 < 8 ∧ prob.packConv 14 baseTable u.1 = true)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    (fun p : ℝ × ℝ => fam S k p.1 p.2 i) =O[toFour ×ˢ 𝓝 x₀] fun _ => (1 : ℝ) := by
  have h : Ext toFour x₀ 0 fun p : ℝ × ℝ =>
      sideVal (lab p.1 p.2) p.2 ((p.1 : ℂ) - 4) (S i) :=
    Ext.list_sum (S i) fun u hu => (ext_poly u.2 x₀).mul_left (ext_conv (hS u hu).1 (hS u hu).2
      toFour_le (toFour_dims.mono fun d hd => irr_of_dims hd) hx₀)
  have h1 := Complex.isBigO_ofReal_left.1 (h.re.isBigO_one toFour_le)
  refine (h1.trans (isBigO_const_const _ one_ne_zero _)).congr_left fun p => ?_
  rw [fam, hk, pow_zero, div_one]

/-! ### Certificates -/

/-- **One certificate at a point `x₀ > 0`**: the combination `b`, divided by `(d - 4) ^ κ`, is a row
applied to the functions, up to a small remainder. No limit of the row is used. -/
theorem Cert.Ok.tendsto_at {C : Cert N} {S : Fin N → Side} {b : Side} {κ : ℕ} (h : C.Ok S b κ)
    (hA : C.tab.All (OpFree C.P)) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (h0 : ((C.P.pol C.g₀).coeff C.ρ).eval₂ (Int.castRingHom ℂ) (x₀ : ℂ) ≠ 0) (k : Fin N → ℕ) :
    Tendsto (fun d : ℝ => (sideVal (lab d x₀) x₀ ((d : ℂ) - 4) b).re / (d - 4) ^ κ -
      C.coeff k κ d x₀ ⬝ᵥ fam S k d x₀) toFour (𝓝 0) := by
  have hpos : ∀ᶠ d : ℝ in toFour, 0 < d - 4 := toFour_dims.mono fun d hd => sub_pos.2 hd.1
  have h2 := (h.combOk (hA.imp fun _ _ h => h.1)).tendsto (l := toFour)
    (I := fun d => lab d x₀) (x := fun _ => (x₀ : ℂ)) (y := fun d : ℝ => (d : ℂ) - 4)
    (x₀ := (x₀ : ℂ))
    (toFour_dims.mono fun d hd => Tab.sound (hA.imp fun _ _ h => h.2.2 _ _ (irr_of_dims hd)
      (zero_lt_four.trans hd.1) hx₀) fun L hL hz =>
        zeroLab_eq (irr_of_dims hd) (zero_lt_four.trans hd.1) hx₀ hL hz)
    tendsto_const_nhds ((tendsto_y x₀).comp tendsto_single)
    (hpos.mono fun d hd => by exact_mod_cast hd.ne')
    (fun L hL => by
      obtain ⟨h3, h4⟩ := remLab_of_remS (Tab.seeds (hA.imp fun _ _ h => h.2.1)) h.labs hL
      exact packPole_at h3 h4 nhdsWithin_le_nhds (toFour_dims.mono fun d hd => irr_of_dims hd)
        hx₀) h0
  have h3 := (Complex.continuous_re.tendsto 0).comp h2
  rw [Complex.zero_re] at h3
  refine h3.congr' ?_
  filter_upwards [hpos] with d h4
  exact re_relation C S k b κ h4.ne' x₀

/-- A polynomial that is not zero has finitely many real zeros. -/
private theorem finite_zeros {p : Polynomial ℤ} (hp : p ≠ 0) :
    {x : ℝ | p.eval₂ (Int.castRingHom ℂ) (x : ℂ) = 0}.Finite := by
  have h1 : p.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hp
  refine ((Polynomial.finite_setOfPred_isRoot h1).preimage
    Complex.ofReal_injective.injOn).subset fun x hx => ?_
  exact (Polynomial.eval_map _ _).trans hx

/-- **One certificate gives the bound at every `x₀ > 0`.** The leading coefficient of the common
denominator is not the zero polynomial; its zeros do no harm. The functions `fam S k` on the right
are bounded, and the row is bounded for `d → 4` at each fixed `x` outside a finite set. With
`b = S' i` and `κ = k' i` the conclusion is the field `finite` for the function `i` of `S'`. -/
theorem Cert.Ok.isBigO {C : Cert N} {S : Fin N → Side} {k : Fin N → ℕ} {b : Side} {κ : ℕ}
    (h : C.Ok S b κ) (hA : C.tab.All (OpFree C.P)) (hS : seedsOk b = true)
    (h0 : (C.P.pol C.g₀).coeff C.ρ ≠ 0) {B : Set ℝ} (hB : B.Finite)
    (hF : ∀ j, ∀ x : ℝ, 0 < x → x ∉ B →
      (fun d : ℝ => fam S k d x j) =O[toFour] fun _ => (1 : ℝ))
    (hc : ∀ j, ∀ x : ℝ, 0 < x → x ∉ B →
      (fun d : ℝ => C.coeff k κ d x j) =O[toFour] fun _ => (1 : ℝ)) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    (fun p : ℝ × ℝ => (sideVal (lab p.1 p.2) p.2 ((p.1 : ℂ) - 4) b).re / (p.1 - 4) ^ κ)
      =O[toFour ×ˢ 𝓝 x₀] fun _ => (1 : ℝ) := by
  refine isBigO_side hS κ (hB.union (finite_zeros h0)) (fun x hx hxB => ?_) hx₀
  have h1 := (h.tendsto_at hA hx (fun h => hxB (.inr h)) k).isBigO_one ℝ
  have h2 : (fun d : ℝ => C.coeff k κ d x ⬝ᵥ fam S k d x) =O[toFour] fun _ => (1 : ℝ) := by
    have h3 (j : Fin N) : (fun d : ℝ => C.coeff k κ d x j * fam S k d x j) =O[toFour]
        fun _ => (1 : ℝ) := by
      simpa using (hc j x hx fun h => hxB (.inl h)).mul (hF j x hx fun h => hxB (.inl h))
    refine (IsBigO.sum (s := Finset.univ) fun j _ => h3 j).congr_left fun d => ?_
    simp only [Finset.sum_apply, dotProduct]
  exact (h1.add h2).congr_left fun d => sub_add_cancel _ _

/-- A bound near `(4, x₀)` contains the bound at the fixed point `x₀`. -/
theorem isBigO_at {f : ℝ → ℝ → ℝ} {x₀ : ℝ}
    (h : (fun p : ℝ × ℝ => f p.1 p.2) =O[toFour ×ˢ 𝓝 x₀] fun _ => (1 : ℝ)) :
    (fun d => f d x₀) =O[toFour] fun _ => (1 : ℝ) :=
  h.comp_tendsto (k := fun d => (d, x₀)) tendsto_single

end QED.FourLoop.LoopB.Passage

end
