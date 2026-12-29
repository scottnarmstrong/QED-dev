/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtTotalIndep
public import QED.FourLoop.SetThree.WardGamma
public import QED.Wick.Classification
public import QED.Wick.ClassificationSmall
public import QED.FourLoop.GroupV.Link.Entries

/-!
# The first two levels of the Ward identity
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop QED.Graded QED.GradedProof
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.SetESplit
open Filter Topology Matrix
open scoped Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The irreducible self-energy graphs with one open line. -/
private abbrev openSelfSel : Shares.Selection 1 0 := fun C _ => IsOnePI C ∧ IsOpenSelfEnergy C

/-- The irreducible vertex graphs with one open line. -/
private abbrev openVertexSel : Shares.Selection 1 1 :=
  fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C

/-- If every vertex carries a fermion and reaches the external line, it lies on that line. -/
private theorem open_of_reaches {N na : ℕ} {κ : Fin N → Wick.VertexKind}
    {C : Contraction 1 na κ} (h : QED.Lepton.Proof.Reaches C)
    (hk : ∀ t, κ t ≠ .photonCt) :
    ∀ t : Fin N, ∃ v : Wick.FermionVertex κ, v.1 = t ∧ C.1.1.SameCycle (.inl 0) (.inr v) := by
  intro t
  obtain ⟨i, hi⟩ := h ⟨t, hk t⟩
  rw [Subsingleton.elim i 0] at hi
  exact ⟨⟨t, hk t⟩, rfl, hi⟩

/-- At order two the 1PI self-energy consists of open-line terms. -/
private theorem open_self_order_two {N : ℕ} {κ : Fin N → Wick.VertexKind}
    {C : Contraction 1 0 κ} {g : Grading κ}
    (hg : gradedOrder κ g = 2) (hC : IsOnePI C) : IsOpenSelfEnergy C := by
  have hbase : ∑ t, (κ t).order = 2 := by
    have hle : ∑ t, (κ t).order ≤ 2 := by unfold gradedOrder at hg; omega
    exact le_antisymm hle (Nat.le_of_not_gt fun h => not_isOnePI_selfEnergy_of_lt h C hC)
  apply open_of_reaches (QED.Lepton.Proof.reaches_of_one_zero (by rw [hbase]; decide) C hC)
  intro t
  rcases gauge_or_fermionCt_of_selfEnergy hbase C hC t with h | h <;> rw [h] <;> decide

/-- Through order three a 1PI vertex has no photon counterterm. -/
private theorem vertex_small_no_photon_ct {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (hκ : ∑ t, (κ t).order ≤ 3) (C : Contraction 1 1 κ) (hC : IsOnePI C) :
    ∀ t, κ t ≠ .photonCt := by
  have hN := le_three_of_sum_order_le hκ
  obtain rfl | rfl | rfl | rfl : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 := by omega
  · intro t
    exact t.elim0
  · intro t ht
    have he : κ = oneVertex .photonCt := funext fun j => (congrArg κ (Subsingleton.elim j t)).trans
        ht
    subst κ
    exact not_isOnePI_of_isEmpty_fermionVertex C hC
  · obtain ⟨C', rfl⟩ := (contractionEquiv κ).surjective C
    exact (Wick.not_isOnePI_of_fin_two κ hκ C' (isOnePI_contractionEquiv_iff.mp hC)).elim
  · rw [Wick.eq_gauge3_of_sum_order_le hκ]
    exact fun _ => Wick.VertexKind.noConfusion

/-- At order three the 1PI vertex consists of open-line terms. -/
private theorem open_vertex_order_three {N : ℕ} {κ : Fin N → Wick.VertexKind}
    {C : Contraction 1 1 κ} {g : Grading κ}
    (hg : gradedOrder κ g = 3) (hC : IsOnePI C) : ThreeLoop.IsOpenLineOnly C := by
  have hκ : ∑ t, (κ t).order ≤ 3 := by unfold gradedOrder at hg; omega
  exact open_of_reaches (reaches_of_one_one hκ C hC) (vertex_small_no_photon_ct hκ C hC)

/-- Selections agreeing on a graded order have the same selected part there. -/
private theorem selectedPart_eq_of_order {nf na K : ℕ} (S T : Shares.Selection nf na)
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → (S C g ↔ T C g))
    (P : Params) (X : Ct) (po pi : Fin nf → Momentum) (q : Fin na → Momentum)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    selectedPart P (flavors P) X nf na S K po pi q a b μ =
      selectedPart P (flavors P) X nf na T K po pi q a b μ := by
  unfold selectedPart
  refine Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g hg => ?_)
  rw [Finset.filter_congr fun C _ => h C g (Finset.mem_filter.mp hg).2]

/-- The physical open-line flavour is the electron. -/
private theorem flavors_openLine (P : Params) : (flavors P).openLine = electron := rfl

/-- The open self-energy agrees with the full self-energy at the first order. -/
private theorem self_first_piece (P : Params) (X : Ct) (p : Momentum) (a b : Fin 4) :
    selfEnergySelPart P (flavors P) X openSelfSel electron 1 p a b =
      selfEnergyPart P (flavors P) X electron 1 p a b := by
  exact congrArg ((1 / Complex.I) * ·) (selectedPart_eq_of_order openSelfSel
    (fun C _ => IsOnePI C) (fun C g hg => ⟨And.left, fun hc => ⟨hc, open_self_order_two hg hc⟩⟩)
    P X ![p] ![p] ![] ![a] ![b] ![])

/-- The open vertex agrees with the full vertex at the first order. -/
private theorem vertex_first_piece (P : Params) (X : Ct) (p : Momentum) (μ : Fin 4) :
    familyVertex P (flavors P) X openVertexSel 3 p p μ =
      vertexPart P (flavors P) X electron 1 p p μ := by
  refine Matrix.ext fun a b => congrArg ((1 / Complex.I) * ·)
    (selectedPart_eq_of_order openVertexSel (fun C _ => IsOnePI C)
      (fun C g hg => ⟨And.left, fun hc => ⟨hc, open_vertex_order_three hg hc⟩⟩)
      P X (fun _ => p) (fun _ => p) (fun _ => p - p) (fun _ => a) (fun _ => b) (fun _ => μ))

/-- The first selected shell equations coincide with the full first-order conditions. -/
private theorem shell_first {P : Params} {X : Ct}
    (h : IsOnShellSelAt P (flavors P) X openSelfSel electron 1 ∧
      IsChargeNormalizedSelAt P (flavors P) X openVertexSel electron 1) :
    IsOnShellAt P (flavors P) X electron 1 ∧
      IsChargeNormalizedAt P (flavors P) X electron 1 := by
  obtain ⟨r, hr, A, B, hl, hvalue, hderiv⟩ := h.1
  refine ⟨⟨r, hr, A, B, fun p hp a b => ?_, hvalue, hderiv⟩, ?_⟩
  · exact (hl p hp a b).congr fun ε => self_first_piece {P with ε} X p a b
  · intro p hp hp0 μ u w hu hw
    exact (h.2 p hp hp0 μ u w hu hw).congr fun ε =>
      congrArg (fun V : Matrix (Fin 4) (Fin 4) ℂ => w ⬝ᵥ (V *ᵥ u))
        (vertex_first_piece {P with ε} X p μ)

/-- The first shell conditions fix the open electron's three level-zero entries. -/
private theorem open_first_coeffs {P : Params} {X : Ct} (hp : Physical P)
    (hS : IsOnShellAt P (flavors P) X electron 1)
    (hV : IsChargeNormalizedAt P (flavors P) X electron 1) :
    X.d₁ electron 0 = X.d₂ electron 0 ∧
      P.e ^ 2 * X.d₂ electron 0 = onShellδ₂ P ∧ P.e ^ 2 * X.dm electron 0 = onShellδm P := by
  have hw := QED.GradedProof.d₁_eq_d₂_zero' P (flavors P) X electron hp.he hp.hm hp.hγ hp.hΛ hS hV
  let Q : Params := { P with δ₂ := P.e ^ 2 * X.d₂ electron 0, δm := P.e ^ 2 * X.dm electron 0 }
  have hs : IsElectronOnShell Q hp.hm hp.hγ hp.hΛ :=
    (isOnShellAt_one_iff' P (flavors P) X electron hp.hm hp.hγ hp.hΛ).mp hS
  exact ⟨hw, (QED.TwoLoop.Ward.isElectronOnShell_iff Q hp.hm hp.hγ hp.hΛ).mp hs⟩

/-- With matching level-zero entries the two order-four shell conditions fix level one. -/
private theorem open_second_unique {P : Params} {X E : Ct} (hp : Physical P)
    (h0 : ∀ ε : ℝ, QED.ChainProof.SetECtProj.SameOpenLine
      {P with ε} {P with ε} (flavors P) (flavors P) E X)
    (hX : IsOnShellSelAt P (flavors P) X openSelfSel electron 2 ∧
      IsChargeNormalizedSelAt P (flavors P) X openVertexSel electron 2)
    (hE : IsOnShellSelAt P (flavors P) E openSelfSel electron 2 ∧
      IsChargeNormalizedSelAt P (flavors P) E openVertexSel electron 2) :
    X.d₁ electron 1 = E.d₁ electron 1 ∧ X.d₂ electron 1 = E.d₂ electron 1 := by
  have self_reading {Y : Ct} (hY : IsOnShellSelAt P (flavors P) Y openSelfSel electron 2)
      (hy : ∀ ε : ℝ, QED.ChainProof.SetECtProj.SameOpenLine
        {P with ε} {P with ε} (flavors P) (flavors P) E Y) :
      IsShellZero P.m fun ε p a b => ∑ i, innerSE {P with ε} (flavors P) E i p a b -
        treeMat P.m (P.e ^ 4 * Y.d₂ electron 1) (P.e ^ 4 * Y.dm electron 1) p a b := by
    have hz : IsShellZero P.m fun ε p a b =>
      selfEnergySelPart {P with ε} (flavors P) Y selSENoLoop electron 2 p a b := hY
    refine hz.congr fun p a b => Eventually.of_forall fun ε => ?_
    refine (selfEnergySelPart_noLoop {P with ε} (flavors P) Y p a b).trans ?_
    simp only [QED.ChainProof.SetECtProj.innerSE_congr_openLine (hy ε), GEx2.seTree, treeMat,
      flavors_openLine]
    rfl
  have charge_reading {Y : Ct}
      (hY : IsChargeNormalizedSelAt P (flavors P) Y openVertexSel electron 2)
      (hy : ∀ ε : ℝ, QED.ChainProof.SetECtProj.SameOpenLine
        {P with ε} {P with ε} (flavors P) (flavors P) E Y) :
      IsChargeZero P.m fun ε p μ => (∑ i, ∑ j, innerVtx {P with ε} (flavors P) E i j p p μ) +
        ((P.e ^ 5 * Y.d₁ electron 1 : ℝ) : ℂ) • Dirac.gamma μ := by
    have hz : IsChargeZero P.m fun ε p μ =>
      familyVertex {P with ε} (flavors P) Y selVNoLoop 5 p p μ := hY
    refine hz.congr fun p μ => Eventually.of_forall fun ε => ?_
    rw [familyVertex_noLoop]
    simp only [QED.ChainProof.SetECtProj.innerVtx_congr_openLine (hy ε), vtxTree, flavors_openLine]
  have he₀ (ε : ℝ) : QED.ChainProof.SetECtProj.SameOpenLine
      {P with ε} {P with ε} (flavors P) (flavors P) E E :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hs := (self_reading hX.1 h0).tree_unique hp.hm (self_reading hE.1 he₀)
  have hv := (charge_reading hX.2 h0).tree_unique hp.hm (charge_reading hE.2 he₀)
  exact ⟨mul_left_cancel₀ (pow_ne_zero 5 hp.he) hv, mul_left_cancel₀ (pow_ne_zero 4 hp.he) hs.1⟩

/-- **`δ₁ = δ₂` at the first two levels** follows from the conditions on the counterterms at the
first two orders. -/
theorem hasLowerWard_of_conditions : HasLowerWardOfConditions := by
  intro P X hp hj
  have ⟨hXS, hXV⟩ := shell_first (hj 1 le_rfl (by decide))
  have hx := open_first_coeffs hp hXS hXV
  intro k hk
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact hx.1
  obtain ⟨D, hD⟩ := hp.toRegulated.lower_exists
  let s := (dressedLineShare P D).1
  let E := ThreeLoop.noLoopRemainder D s
  have hf1 := (hD.2 1 le_rfl (by decide)).1 electron rfl
  have hf2 := (hD.2 2 (by decide) le_rfl).1 electron rfl
  have hd := open_first_coeffs hp hf1.1 hf1.2
  have hd₂ := mul_left_cancel₀ (pow_ne_zero 2 hp.he) (hx.2.1.trans hd.2.1.symm)
  have hdm := mul_left_cancel₀ (pow_ne_zero 2 hp.he) (hx.2.2.trans hd.2.2.symm)
  have hd₁ := hx.1.trans (hd₂.trans hd.1.symm)
  have hE : IsOnShellSelAt P (flavors P) E openSelfSel electron 2 ∧
      IsChargeNormalizedSelAt P (flavors P) E openVertexSel electron 2 :=
    noLoop_onShell P (flavors P) D hp.hm
      (RPi4.leptonFlavors_sum_coeff P noHeavy hp.ha fun j => j.elim0)
      (RPi4.leptonFlavors_sum_coeff_mass P noHeavy hp.hb fun j => j.elim0)
      hf2.1 hf2.2 (SetThree.Ward.share_onShell hp hD)
  have h0 (ε : ℝ) : QED.ChainProof.SetECtProj.SameOpenLine
      {P with ε} {P with ε} (flavors P) (flavors P) E X :=
    ⟨rfl, rfl, rfl, rfl, rfl,
      by simpa [E, ThreeLoop.noLoopRemainder, Counterterms.withLevel, flavors_openLine] using hd₁,
      by simpa [E, ThreeLoop.noLoopRemainder, Counterterms.withLevel, flavors_openLine] using hd₂,
      by simpa [E, ThreeLoop.noLoopRemainder, Counterterms.withLevel, flavors_openLine] using hdm⟩
  obtain ⟨h₁, h₂⟩ := open_second_unique hp h0 (hj 2 (by decide) (by decide)) hE
  exact h₁.trans ((SetThree.Ward.ward_levels hp hD 1 le_rfl).trans h₂.symm)

end

end QED.FourLoop.GroupV.Link
