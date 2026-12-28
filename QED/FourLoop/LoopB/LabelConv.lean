/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.ChangeCert
public import QED.FourLoop.LoopB.LabelTemplates

/-!
# Certificates whose labels converge at `d = 4`

A reduction modulo `(d - 4) ^ E` leaves a remainder, `(d - 4) ^ E` times a combination of labels. If
all these labels are bounded near `d = 4`, the remainder tends to zero for `E = 1`. No order is
needed against poles of the labels, and the certificate has only the numbers at `d = 4`.

The labels of the remainder are in the lists of the check by labels. A term which is missing in the
lists has the exact coefficient zero. So a divergent label with a coefficient which is divisible by
`d - 4` is in the lists, and the test of convergence sees it.

* `convLab`: the test of one label, by power counting;
* `ReducesIn.of_convRun`: the labels of the remainder converge, if `convRun` accepts the lists;
* `Cert.OkConv`: the conditions on one certificate, with `ρ + κ < E`;
* `Cert.OkConv.small`, `Cert.OkConv.tendsto_one`: a combination of labels is a row on the
  functions, up to a small remainder, for every mass and at `x = 1`;
* `system_of_conv`: **the functions satisfy a system** with a small remainder.
-/

@[expose] public section

namespace QED.FourLoop.LoopB

open Filter Topology Set Matrix Asymptotics
open QED.Algebra.RowCert QED.FourLoop.Passage
open QED.Algebra.RowCert.ByLabel (Labs R20 convRun)
open QED.FourLoop.SetThree.Num (Dims toFour toFour_dims toFour_pos irr_of_dims Near Small)
open QED.FourLoop.LoopB.Families (prob baseTable slopeSide seedsOk OpFree OpOne sys labsOk
  labsOk_sound fitsAt_of Lab zeroLab_eq ext_conv hasDerivAt_sideVal)

/-- **The test of the convergence of a label** at `d = 4`: the family exists, and the power counting
holds for all sets of lines. -/
def Families.convLab (κ : Nat) : Bool :=
  Nat.blt (κ / 16 ^ 14) 8 && prob.packConv 14 baseTable κ

theorem Families.convLab_spec {κ : ℕ} (h : Families.convLab κ = true) :
    κ / 16 ^ 14 < 8 ∧ prob.packConv 14 baseTable κ = true := by
  rw [Families.convLab, Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, h.2⟩

/-- **The labels of the remainder pass the test `t`**, if it is run over all lists of labels. -/
theorem _root_.QED.Algebra.RowCert.ReducesIn.of_convRun {P : QED.Algebra.RowCert.Box} {S : Sys}
    {l : ℕ → List (ℕ × Side)} {m K : ℕ} {ls : ℕ → List Labs} {t : ℕ → Bool}
    (h : ReducesIn P S (fun L => RemS S l m L ∧ Listed R20 K ls L) l m)
    (conv : ∀ i < K, convRun t (ls i) = true) : ReducesIn P S (fun L => t L = true) l m :=
  h.mono fun _ ⟨_, i, hi, hL⟩ => convRun_sound (conv i hi) hL

namespace Passage

variable {N : ℕ} {bad : Finset ℝ}

/-- **The conditions of one certificate with convergent labels**, for the combination `b`, the
functions `S`, and a relation that is divided by `(d - 4) ^ κ` afterwards. -/
structure Cert.OkConv (C : Cert N) (S : Fin N → Side) (b : Side) (κ : ℕ) : Prop where
  checks : ReducesIn C.P (sys C.tab) (fun L => Families.convLab L = true) C.blocks C.m
  splitB : ((List.range C.m).flatMap C.bp).Perm b
  splitS : ∀ j, ((List.range C.m).flatMap fun i => C.Sp i j).Perm (S (C.σ j))
  labs : ∀ i < C.m, labsOk (C.blocks i) = true
  low : C.P.low C.ρ C.g₀ = true
  order : C.ρ + κ < C.P.E

/-- A label that passes the test is bounded near `d = 4`. -/
theorem isBigO_convLab {L : ℕ} (h : Families.convLab L = true) {x₀ : ℝ} (h0 : 0 < x₀) :
    (fun p : ℝ × ℝ => lab p.1 p.2 L) =O[toFour ×ˢ 𝓝 x₀]
      fun p => (((p.1 : ℂ) - 4))⁻¹ ^ 0 := by
  obtain ⟨h1, h2⟩ := Families.convLab_spec h
  simp only [pow_zero]
  exact (ext_conv h1 h2 (l := toFour) nhdsWithin_le_nhds
    (toFour_dims.mono fun d hd => irr_of_dims hd) h0).isBigO_one nhdsWithin_le_nhds

theorem isBigO_convLab_one {L : ℕ} (h : Families.convLab L = true) :
    (fun d : ℝ => lab d 1 L) =O[toFour] fun d => (((d : ℂ) - 4))⁻¹ ^ 0 :=
  (isBigO_convLab h one_pos).comp_tendsto (k := fun d : ℝ => (d, (1 : ℝ))) tendsto_single

/-- **One certificate for every mass**: the combination `b`, divided by `(d - 4) ^ κ`, is a row
applied to the functions, up to a small remainder. -/
theorem Cert.OkConv.small {C : Cert N} {S : Fin N → Side} {b : Side} {κ : ℕ}
    (h : C.OkConv S b κ) (hA : C.tab.All (OpFree C.P)) (lead : ∀ x : ℝ, 0 < x → x ∉ bad →
      ((C.P.pol C.g₀).coeff C.ρ).eval₂ (Int.castRingHom ℂ) (x : ℂ) ≠ 0) (k : Fin N → ℕ) :
    Small bad fun d x => (sideVal (lab d x) x ((d : ℂ) - 4) b).re / (d - 4) ^ κ -
      C.coeff k κ d x ⬝ᵥ fam S k d x := by
  intro x₀ h0 h1
  have hpos := toFour_pos x₀
  have h2 := tendsto_of_reducesIn (P := C.P) (Q := sys C.tab) (G := Lab) (g₀ := C.g₀) (b := b)
    (g := C.g) (S := fun j => S (C.σ j)) (bp := C.bp) (Sp := C.Sp) (m := C.m) (ρ := C.ρ) (κ := κ)
    (p := 0) (l := toFour ×ˢ 𝓝 x₀)
    (I := fun p => lab p.1 p.2) (x := fun p => (p.2 : ℂ)) (y := fun p => (p.1 : ℂ) - 4)
    (x₀ := (x₀ : ℂ)) h.checks (fitsAt_of (hA.imp fun _ _ h => h.1)) h.splitB h.splitS
    (fun i hi _ hc _ hu => labsOk_sound (h.labs i hi) hc hu) h.low h.order (by
      filter_upwards [toFour_dims.prod_mk (lt_mem_nhds h0)] with p hp
      exact Tab.sound (hA.imp fun _ _ h => h.2.2 _ _ (irr_of_dims hp.1)
        (zero_lt_four.trans hp.1.1) hp.2) fun L hL hz =>
          zeroLab_eq (irr_of_dims hp.1) (zero_lt_four.trans hp.1.1) hp.2 hL hz)
    ((Complex.continuous_ofReal.tendsto x₀).comp tendsto_snd) (tendsto_y x₀)
    (hpos.mono fun p hp => by exact_mod_cast hp.ne')
    (fun L hL => isBigO_convLab hL h0) (lead x₀ h0 h1)
  have h3 := (Complex.continuous_re.tendsto 0).comp h2
  rw [Complex.zero_re] at h3
  refine h3.congr' ?_
  filter_upwards [hpos] with p hp
  exact re_relation C S k b κ hp.ne' p.2

/-- **One certificate at `x = 1`.** -/
theorem Cert.OkConv.tendsto_one {C : Cert N} {S : Fin N → Side} {b : Side} {κ : ℕ}
    (h : C.OkConv S b κ) (hA : C.tab.All (OpOne C.P))
    (lead : ((C.P.pol C.g₀).coeff C.ρ).eval₂ (Int.castRingHom ℂ) 1 ≠ 0) (k : Fin N → ℕ) :
    Tendsto (fun d : ℝ => (sideVal (lab d 1) 1 ((d : ℂ) - 4) b).re / (d - 4) ^ κ -
      C.coeff k κ d 1 ⬝ᵥ fam S k d 1) toFour (𝓝 0) := by
  have hpos : ∀ᶠ d : ℝ in toFour, 0 < d - 4 := toFour_dims.mono fun d hd => sub_pos.2 hd.1
  have h2 := tendsto_of_reducesIn (P := C.P) (Q := sys C.tab) (G := Lab) (g₀ := C.g₀) (b := b)
    (g := C.g) (S := fun j => S (C.σ j)) (bp := C.bp) (Sp := C.Sp) (m := C.m) (ρ := C.ρ) (κ := κ)
    (p := 0) (l := toFour)
    (I := fun d => lab d 1) (x := fun _ => 1) (y := fun d : ℝ => (d : ℂ) - 4)
    (x₀ := 1) h.checks (fitsAt_of (hA.imp fun _ _ h => h.1)) h.splitB h.splitS
    (fun i hi _ hc _ hu => labsOk_sound (h.labs i hi) hc hu) h.low h.order
    (toFour_dims.mono fun d hd => Tab.sound (hA.imp fun _ _ h => h.2.2 _ (irr_of_dims hd)
      (zero_lt_four.trans hd.1)) fun L hL hz =>
        zeroLab_eq (irr_of_dims hd) (zero_lt_four.trans hd.1) one_pos hL hz)
    tendsto_const_nhds ((tendsto_y 1).comp tendsto_single)
    (hpos.mono fun d hd => by exact_mod_cast hd.ne')
    (fun L hL => isBigO_convLab_one hL) lead
  have h3 := (Complex.continuous_re.tendsto 0).comp h2
  rw [Complex.zero_re] at h3
  refine h3.congr' ?_
  filter_upwards [hpos] with d h4
  have h5 := re_relation C S k b κ h4.ne' 1
  simp only [Complex.ofReal_one] at h5
  exact h5

/-- **The functions satisfy a system with a small remainder**, from certificates whose labels
converge. Only the limit `A` of the matrix at `d = 4` occurs, so the coefficients of the
certificates are used only at `d = 4`. -/
theorem system_of_conv {D : Red N} (seeds : ∀ i, seedsOk (D.S i) = true)
    (tab : ∀ i, (D.row i).tab.All (OpFree (D.row i).P))
    (lead : ∀ i, ∀ x : ℝ, 0 < x → x ∉ D.bad →
      (((D.row i).P.pol (D.row i).g₀).coeff (D.row i).ρ).eval₂ (Int.castRingHom ℂ) (x : ℂ) ≠ 0)
    (hr : ∀ i, (D.row i).OkConv D.S (slopeSide (D.S i)) (D.k i))
    {A : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, ∀ x₀, 0 < x₀ → x₀ ∉ D.bad →
      Tendsto (fun p : ℝ × ℝ => D.sys p.1 p.2 i j) (toFour ×ˢ 𝓝 x₀) (𝓝 (A x₀ i j)))
    (hc : ∀ i j, ∀ x₀, 0 < x₀ → x₀ ∉ D.bad → ContinuousAt (fun x => A x i j) x₀) :
    SystemTo (fam D.S D.k) D.rem D.sys (fun _ => A) (fun _ => 0) D.bad where
  deriv := Near.of_forall fun d hd x hx => by
    refine hasDerivAt_pi.2 fun i => ?_
    refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_sideVal (irr_of_dims hd) (zero_lt_four.trans hd.1) hx ((d : ℂ) - 4)
        (seeds i))).div_const ((d - 4) ^ D.k i)).congr_deriv ?_
    simp [mulVec, dotProduct, Red.sys, Red.rem]
  rest i := by
    refine ((hr i).small (tab i) (lead i) D.k).congr fun x₀ _ _ =>
      Eventually.of_forall fun q => ?_
    simp only [pow_zero, div_one]
    rfl
  matrix i j n hn x₀ h0 h1 := by
    obtain rfl := Nat.le_zero.1 hn
    exact hA i j x₀ h0 h1
  cont i j _ _ x₀ h0 h1 := hc i j x₀ h0 h1

end Passage

end QED.FourLoop.LoopB
