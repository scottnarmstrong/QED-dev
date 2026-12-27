/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.ShareBridgeC
public import QED.FourLoop.Groups.LevelOneValue
public import QED.FourLoop.Shares.Families
public import QED.ChainProof.SetALinkSum
public import QED.Frozen.ThreeLoop.JointEnergyFirstIntegrableSetA

/-!
# The split of the counterterms between the groups I(c) and I(d)

Each of the six insertions has one counterterm vertex, so its integrand is additive in the
coefficients of this vertex. For `ε > 0` and Pauli–Villars conditions on the regulators the integral
is additive too: with every level lowered by one these are graphs of the three-loop set (a), whose
integrands are integrable (`QED.ThreeLoop.jointEnergyFirstIntegrable_setA`).

So the insertions at a share `σ` and the insertions at the rest of the counterterms of `D` add up to
the insertions at `D` (`dressedLoop_transfer`). Group I(c) with the insertions at `σ`, and the
graphs with the label I(d) at the rest, have the same sum as the graphs with the labels I(c) and
I(d) at `D` (`isSetIc_transfer`).
-/

@[expose] public section

open Complex QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink QED.ChainPilot
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}
  {P : Params} {D : Ct}

/-! ### The six graphs -/

/-- A raised row with the label I(d) has one counterterm vertex and is in the three-loop set (a). -/
theorem raised_rowsC_single : ∀ n : Fin 10, ∀ E ∈ (only roster .Id).rows n.val, Raised E.row.grad →
    (∀ s t : Graded.CtVertex E.row.kinds, s = t) ∧ Shares.TestVertexA E.row.rep := by
  decide +kernel

/-- **Each insertion has one counterterm vertex**, and without the levels it is a graph of the
three-loop set (a). -/
theorem IsDressedLoopInsertion.single (h : IsDressedLoopInsertion C g)
    (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    (∀ s t : Graded.CtVertex κ, s = t) ∧ ThreeLoop.IsSetA C := by
  obtain ⟨hl, hr⟩ := (lookup_eq_Id_iff hg hi).mpr h
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ := row_of_lookup hi (by decide) hl
  obtain ⟨h₁, h₂⟩ := raised_rowsC_single ⟨N, size_lt E.degree⟩ E hE ((raised_relabel π hκ _).mp hr)
  refine ⟨fun s t => ?_, ChainProof.SetALink.isSetA_relabelK π hκ ((Shares.test_vertexA _).mpr h₂)⟩
  obtain ⟨s, rfl⟩ := (ctMap π hκ).surjective s
  obtain ⟨t, rfl⟩ := (ctMap π hκ).surjective t
  rw [h₁ s t]

/-! ### Lowering the levels by one -/

/-- The counterterms `D` with every level lowered by one, times `e²`. -/
def lowered (P : Params) (D : Ct) : Ct where
  d₁ f n := P.e ^ 2 * D.d₁ f (n + 1)
  d₂ f n := P.e ^ 2 * D.d₂ f (n + 1)
  dm f n := P.e ^ 2 * D.dm f (n + 1)
  d₃ n := P.e ^ 2 * D.d₃ (n + 1)

theorem regulatedAmplitude_lowered {nf na : ℕ} (A : Ct) (C : Contraction nf na κ)
    (hg : ∀ t, 1 ≤ g t) (pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin na → Fin 4 → ℝ)
    (k : Line C → Fin 4 → ℝ) (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    Graded.regulatedAmplitude P (flavors P) A C g pIn kIn k αOut βIn μ =
      Graded.regulatedAmplitude P (flavors P) (lowered P A) C (fun t => g t - 1) pIn kIn k
        αOut βIn μ := by
  unfold Graded.regulatedAmplitude
  refine Finset.sum_congr rfl fun φ _ => congrArg (_ * ·) ?_
  unfold Graded.contractionAmplitude
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun lor _ => ?_
  congr 3
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases h : κ t = .gauge
  · exact GradedProof.vertexFactor_of_gauge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (hg ⟨t, h⟩)
    simp only [dite_eq_right h, hn, Nat.add_sub_cancel, lowered, ← mul_assoc, ← pow_add]
    rfl

theorem gradedOrder_lowered {K : ℕ} (hg : Graded.gradedOrder κ g = K + 2) (h₁ : ∀ t, 1 ≤ g t)
    (t₀ : Graded.CtVertex κ) (hs : ∀ t : Graded.CtVertex κ, t = t₀) :
    Graded.gradedOrder κ (fun t => g t - 1) = K := by
  have hu : (Finset.univ : Finset (Graded.CtVertex κ)) = {t₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun t _ => hs t⟩
  unfold Graded.gradedOrder at hg ⊢
  rw [hu, Finset.sum_singleton] at hg ⊢
  have := h₁ t₀
  dsimp only
  omega

/-! ### Additivity -/

/-- The level-`1` electron coefficients and the level-`2` photon coefficient of `A` are the sums of
those of `B` and `E`. -/
structure SplitShare (A B E : Ct) : Prop where
  d₁ : ∀ f, A.d₁ f 1 = B.d₁ f 1 + E.d₁ f 1
  d₂ : ∀ f, A.d₂ f 1 = B.d₂ f 1 + E.d₂ f 1
  dm : ∀ f, A.dm f 1 = B.dm f 1 + E.dm f 1
  d₃ : A.d₃ 2 = B.d₃ 2 + E.d₃ 2

theorem withPhotonShare_split (D : Ct) (σ τ : (ℝ × ℝ × ℝ) × ℝ) :
    SplitShare (withPhotonShare D (σ + τ)) (withPhotonShare D σ) (withPhotonShare D τ) := by
  constructor <;> intros <;> simp [withPhotonShare, Graded.Counterterms.withLevel]

theorem regulatedAmplitude_splitShare {nf na : ℕ} {A B E : Ct} (hs : SplitShare A B E)
    (C : Contraction nf na κ)
    (t₀ : Graded.CtVertex κ) (hu : ∀ t : Graded.CtVertex κ, t = t₀)
    (ht : (κ t₀.1 ≠ .photonCt ∧ g t₀ = 1) ∨ (κ t₀.1 = .photonCt ∧ g t₀ = 2))
    (pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin na → Fin 4 → ℝ) (k : Line C → Fin 4 → ℝ)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    Graded.regulatedAmplitude P (flavors P) A C g pIn kIn k αOut βIn μ =
      Graded.regulatedAmplitude P (flavors P) B C g pIn kIn k αOut βIn μ +
        Graded.regulatedAmplitude P (flavors P) E C g pIn kIn k αOut βIn μ := by
  classical
  unfold Graded.regulatedAmplitude
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← mul_add]
  refine congrArg (_ * ·) ?_
  unfold Graded.contractionAmplitude
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun lor _ => ?_
  rw [← mul_add, ← add_mul, ← add_mul]
  congr 3
  have rest (X : Ct) := Finset.prod_congr (s₁ := Finset.univ.erase t₀.1) rfl fun t ht' =>
    GradedProof.vertexFactor_of_gauge P.e
      (P.e ^ (2 * ((if h : κ t = .gauge then 0 else g ⟨t, h⟩) + 1)) *
        X.d₁ (if h : κ t = .photonCt then (flavors P).openLine else φ ⟨t, h⟩)
          (if h : κ t = .gauge then 0 else g ⟨t, h⟩))
      (P.e ^ (2 * ((if h : κ t = .gauge then 0 else g ⟨t, h⟩) + 1)) *
        X.d₂ (if h : κ t = .photonCt then (flavors P).openLine else φ ⟨t, h⟩)
          (if h : κ t = .gauge then 0 else g ⟨t, h⟩))
      (P.e ^ (2 * ((if h : κ t = .gauge then 0 else g ⟨t, h⟩) + 1)) *
        X.dm (if h : κ t = .photonCt then (flavors P).openLine else φ ⟨t, h⟩)
          (if h : κ t = .gauge then 0 else g ⟨t, h⟩))
      (P.e ^ (2 * ((if h : κ t = .gauge then 0 else g ⟨t, h⟩) + 1)) *
        X.d₃ (if h : κ t = .gauge then 0 else g ⟨t, h⟩))
      ((flavors P).mass (if h : κ t = .photonCt then (flavors P).openLine else φ ⟨t, h⟩))
      0 0 0 0 0 α β lor (psiMomentum₂ C pIn k) (photonMomentum₂ C kIn k) t
      (not_not.mp fun h => Finset.ne_of_mem_erase ht' (congrArg Subtype.val (hu ⟨t, h⟩)))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀.1),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀.1),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀.1), rest A, rest B, rest E, ← add_mul]
  refine congrArg (· * _) ?_
  simp only [dite_eq_right t₀.2, Subtype.coe_eta]
  rcases ht with ⟨hk, ht⟩ | ⟨hk, ht⟩
  · simp only [ht, hs.d₁, hs.d₂, hs.dm]
    unfold Wick.vertexFactor
    split
    · exact absurd (by assumption) t₀.2
    · push_cast
      ring
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    · exact absurd (by assumption) hk
  · simp only [ht, hs.d₃]
    unfold Wick.vertexFactor
    split
    · exact absurd (by assumption) t₀.2
    · exact absurd (hk.symm.trans (by assumption)) (by decide)
    · exact absurd (hk.symm.trans (by assumption)) (by decide)
    · push_cast
      ring

/-- The level-`1` electron coefficients are the same for every flavour. -/
def SharedOne (D : Ct) : Prop :=
  ∀ f, D.d₁ f 1 = D.d₁ electron 1 ∧ D.d₂ f 1 = D.d₂ electron 1 ∧ D.dm f 1 = D.dm electron 1

theorem withPhotonShare_shared (D : Ct) (σ : (ℝ × ℝ × ℝ) × ℝ) : SharedOne (withPhotonShare D σ) :=
  fun f => by simp [withPhotonShare, Graded.Counterterms.withLevel]

/-- The value of an insertion is additive in its counterterms, for `ε > 0`. -/
theorem contractionValue_splitShare (hp : Regulated P) (hε : 0 < P.ε) {A B E : Ct}
    (hs : SplitShare A B E) (hB : SharedOne B) (hE : SharedOne E)
    (h : IsDressedLoopInsertion C g) (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C)
    (p' p : Momentum) (i j μ : Fin 1 → Fin 4) :
    Graded.contractionValue P (flavors P) A C g (fun _ => p') (fun _ => p) (fun _ => p' - p) i j μ =
      Graded.contractionValue P (flavors P) B C g (fun _ => p') (fun _ => p) (fun _ => p' - p)
          i j μ +
        Graded.contractionValue P (flavors P) E C g (fun _ => p') (fun _ => p) (fun _ => p' - p)
          i j μ := by
  obtain ⟨hu, hC⟩ := h.single hg hi
  have hct := h.counterterm hg hi
  have h₁ (t) : 1 ≤ g t := by rcases hct t with h | h <;> omega
  obtain ⟨_, _, _, _, -, -, -, -, -, -, t₀, -, -⟩ := h
  have hb₁ := QED.GradedProof.RPi4.leptonFlavors_blockPV₁ P
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hp.ha (fun ℓ => ℓ.elim0)
  have hb₂ := QED.GradedProof.RPi4.leptonFlavors_blockPV₂ P
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hp.hb (fun ℓ => ℓ.elim0)
  have hint (X : Ct) (hX : SharedOne X) := by
    have := ThreeLoop.jointEnergyFirstIntegrable_setA P (flavors P) (lowered P X) Graded.leptonRep
      hε QED.GradedProof.RPi4.leptonRep_idem hb₁ hb₂
      (fun f => by
        obtain ⟨a, b, c⟩ := hX f
        simp only [lowered, rep_eq, a, b, c, and_self])
      (fun t => g t - 1) (gradedOrder_lowered hg h₁ t₀ fun t => hu t t₀) C hC (fun _ => p')
      (fun _ => p) (fun _ => p' - p) (add_sub_cancel p p').symm i j μ
    simpa only [← regulatedAmplitude_lowered X C h₁] using this
  simp only [Graded.contractionValue, mul_add,
    regulatedAmplitude_splitShare hs C t₀ (fun t => hu t t₀) (hct t₀)]
  exact TwoLoop.ClassLimit.jointEnergyFirstIntegral_add (hint B hB) (hint E hE)

/-- **The sum of the six insertions is additive in the counterterms**, for `ε > 0`. -/
theorem dressedLoop_split (hp : Regulated P) {A B E : Ct} (hs : SplitShare A B E)
    (hB : SharedOne B) (hE : SharedOne E) (p' p : Momentum) {ε : ℝ} (hε : 0 < ε) :
    shapeAmplitude (fun C g => IsDressedLoopInsertion C g) P A p' p ε =
      shapeAmplitude (fun C g => IsDressedLoopInsertion C g) P B p' p ε +
        shapeAmplitude (fun C g => IsDressedLoopInsertion C g) P E p' p ε := by
  classical
  have hp' : Regulated { P with ε } := ⟨hp.he, hp.hm, hp.hγ, hp.hΛ, hp.h₁, hp.h₂, hp.ha, hp.hb⟩
  funext μ
  ext i j
  simp only [shapeAmplitude, Graded.familyVertex, Pi.add_apply, Matrix.add_apply, Matrix.of_apply,
    Graded.selectedPart]
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun κ _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C hC => ?_
  obtain ⟨hi, h⟩ := (Finset.mem_filter.mp hC).2
  rw [← mul_add]
  exact congrArg _ (contractionValue_splitShare (P := { P with ε }) hp' hε hs hB hE h
    (Finset.mem_filter.mp hg).2 hi p' p _ _ _)

/-! ### The transfer between the groups I(c) and I(d) -/

/-- **All of the counterterms that the insertions read**: the level-`1` electron coefficients and
the level-`2` photon coefficient of `D`. -/
def wholeShare (D : Ct) : (ℝ × ℝ × ℝ) × ℝ :=
  ((D.d₁ electron 1, D.d₂ electron 1, D.dm electron 1), D.d₃ 2)

theorem withPhotonShare_whole (h : SharedOne D) : withPhotonShare D (wholeShare D) = D := by
  have h₁ (f n) : (withPhotonShare D (wholeShare D)).d₁ f n = D.d₁ f n := by
    by_cases hn : n = 1
    · simp [withPhotonShare, wholeShare, Graded.Counterterms.withLevel, hn, (h f).1]
    · by_cases hm : n = 2 <;>
        simp [withPhotonShare, Graded.Counterterms.withLevel, hn, hm]
  have h₂ (f n) : (withPhotonShare D (wholeShare D)).d₂ f n = D.d₂ f n := by
    by_cases hn : n = 1
    · simp [withPhotonShare, wholeShare, Graded.Counterterms.withLevel, hn, (h f).2.1]
    · by_cases hm : n = 2 <;>
        simp [withPhotonShare, Graded.Counterterms.withLevel, hn, hm]
  have hm (f n) : (withPhotonShare D (wholeShare D)).dm f n = D.dm f n := by
    by_cases hn : n = 1
    · simp [withPhotonShare, wholeShare, Graded.Counterterms.withLevel, hn, (h f).2.2]
    · by_cases hm : n = 2 <;>
        simp [withPhotonShare, Graded.Counterterms.withLevel, hn, hm]
  have h₃ (n) : (withPhotonShare D (wholeShare D)).d₃ n = D.d₃ n := by
    by_cases hn : n = 1
    · simp [withPhotonShare, Graded.Counterterms.withLevel, hn]
    · by_cases hm : n = 2 <;>
        simp [withPhotonShare, wholeShare, Graded.Counterterms.withLevel, hn, hm]
  cases D
  exact congr (congr (congr (congrArg Graded.Counterterms.mk (funext₂ h₁)) (funext₂ h₂))
    (funext₂ hm)) (funext h₃)

/-- **The insertions at the share `σ` and at the rest add up to the insertions at `D`**, for
counterterms `D` renormalized through order `e⁴`, every `σ` and `ε > 0`. -/
theorem dressedLoop_transfer (hp : Regulated P) (hd : lower P D) (σ : (ℝ × ℝ × ℝ) × ℝ)
    (p' p : Momentum) {ε : ℝ} (hε : 0 < ε) :
    shapeAmplitude (fun C g => IsDressedLoopInsertion C g) P (withPhotonShare D σ) p' p ε +
        shapeAmplitude (fun C g => IsDressedLoopInsertion C g) P
          (withPhotonShare D (wholeShare D - σ)) p' p ε =
      shapeAmplitude (fun C g => IsDressedLoopInsertion C g) P D p' p ε := by
  have hD : SharedOne D := fun f =>
    (ChainPilot.Marked.Coil.Panel.Solitary.compatible hd).shared f 1 one_lt_two
  have h := withPhotonShare_split D σ (wholeShare D - σ)
  rw [add_sub_cancel, withPhotonShare_whole hD] at h
  exact (dressedLoop_split hp h (withPhotonShare_shared D _) (withPhotonShare_shared D _)
    p' p hε).symm

/-- **The split between I(c) and I(d) loses nothing and counts nothing twice.** Group I(c) with the
six insertions at the share `σ`, plus all graphs with the label I(d) at the rest of the
counterterms, is the sum of all graphs with the labels I(c) and I(d) at `D`. -/
theorem isSetIc_transfer (hp : Regulated P) (hd : lower P D) (σ : (ℝ × ℝ × ℝ) × ℝ)
    (p' p : Momentum) {ε : ℝ} (hε : 0 < ε) :
    shapeAmplitude (fun C g => IsSetIc C g ∨ IsDressedLoopInsertion C g) P (withPhotonShare D σ)
          p' p ε +
        raw (lookup roster) .Id P (withPhotonShare D (wholeShare D - σ)) p' p ε =
      raw (lookup roster) .Ic P D p' p ε + raw (lookup roster) .Id P D p' p ε := by
  have hD : SharedOne D := fun f =>
    (ChainPilot.Marked.Coil.Panel.Solitary.compatible hd).shared f 1 one_lt_two
  have h₁ := dressedLoop_eq_raw_sub P D (wholeShare D - σ) p' p ε
  have h₂ := dressedLoop_eq_raw_sub P D (wholeShare D) p' p ε
  rw [withPhotonShare_whole hD] at h₂
  rw [family_isSetIc_or_insertion, raw_Ic, eq_add_of_sub_eq h₂.symm, eq_add_of_sub_eq h₁.symm,
    ← dressedLoop_transfer hp hd σ p' p hε]
  abel

end QED.FourLoop

end
