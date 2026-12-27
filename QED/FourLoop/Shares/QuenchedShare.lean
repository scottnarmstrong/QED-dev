/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.TransferC
public import QED.FourLoop.Shares.PhotonShare
public import QED.FourLoop.Shares.QuenchedRows

/-!
# The counterterm share of the vacuum polarization with a single closed loop

At `ε > 0` the vacuum polarization of order `e⁶` is the sum of the dressed fourth-order polarization
with its insertions at the share `σ`, and of the polarization with a single closed loop at the rest
of the counterterms (`photon_transfer`): the graphs with odd closed loops cancel, and the insertions
are additive in their counterterms. It follows that `IsQuenchedVPShareOnShell` has exactly one
solution, and that the solution is the rest `wholeShare D - σ` if `D` is renormalized through order
`e⁶`.
-/

@[expose] public section
namespace QED.FourLoop.Shares
noncomputable section
open MeasureTheory Filter Topology Complex
open QED.Graded QED.GradedProof QED.GradedProof.GEx2
open QED.WickModel (Params Contraction IsOnePI fermionSign)
open QED.Numerical.Level QED.OrderNine QED.PowerCounting QED.ChainPilot.KS
open QED.ChainPilot.Marked.Coil.Panel (Solitary.portion)

/-- The graphs with a single closed loop, or a `photonCt` alone. -/
abbrev QuenchedSel : Selection 0 2 := fun C _ => IsOnePI C ∧ IsQuenchedPolarization C

variable {P : Params} {D : Ct}

/-! ### Splitting a selection -/

section Split
variable {F : Type} [Fintype F] [DecidableEq F] {nf na K : ℕ} {S S₁ S₂ : Selection nf na}

/-- If the graphs `S` of order `K` are the disjoint union of `S₁` and `S₂`, their sum is the sum of
the two parts. -/
theorem selectedPart_or
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → (S C g ↔ S₁ C g ∨ S₂ C g) ∧ ¬ (S₁ C g ∧ S₂ C g))
    (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (po pi : Fin nf → Fin 4 → ℝ)
    (q : Fin na → Fin 4 → ℝ) (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    selectedPart P Φ D nf na S K po pi q a b μ =
      selectedPart P Φ D nf na S₁ K po pi q a b μ +
        selectedPart P Φ D nf na S₂ K po pi q a b μ := by
  classical
  unfold selectedPart
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g hg => ?_)
  have ho := (Finset.mem_filter.mp hg).2
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact (h C g ho).1
  · exact Finset.disjoint_left.mpr fun C h₁ h₂ =>
      (h C g ho).2 ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩

/-- If every graph of the selection has the same value at `A` and at `B`, so has the sum. -/
theorem selectedPart_congr {P : Params} {Φ : Lepton.Flavors F} {A B : Counterterms F}
    {po pi : Fin nf → Fin 4 → ℝ} {q : Fin na → Fin 4 → ℝ} {a b : Fin nf → Fin 4}
    {μ : Fin na → Fin 4}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → S C g → contractionValue P Φ A C g po pi q a b μ =
        contractionValue P Φ B C g po pi q a b μ) :
    selectedPart P Φ A nf na S K po pi q a b μ = selectedPart P Φ B nf na S K po pi q a b μ := by
  classical
  unfold selectedPart
  exact Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun C hC => congrArg _
      (h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hC).2))

/-- If every graph of the selection is additive in the counterterms, so is the sum. -/
theorem selectedPart_add {P : Params} {Φ : Lepton.Flavors F} {A B E : Counterterms F}
    {po pi : Fin nf → Fin 4 → ℝ} {q : Fin na → Fin 4 → ℝ} {a b : Fin nf → Fin 4}
    {μ : Fin na → Fin 4}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → S C g → contractionValue P Φ A C g po pi q a b μ =
        contractionValue P Φ B C g po pi q a b μ + contractionValue P Φ E C g po pi q a b μ) :
    selectedPart P Φ A nf na S K po pi q a b μ =
      selectedPart P Φ B nf na S K po pi q a b μ + selectedPart P Φ E nf na S K po pi q a b μ := by
  classical
  unfold selectedPart
  simp only [← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun C hC => congrArg _
      (h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hC).2))

/-- The graphs with an odd closed loop cancel in pairs, for all counterterms and every `ε`. -/
theorem odd_zero (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (k : Fin 4 → ℝ)
    (μ ν : Fin 4) :
    selectedPart P Φ D 0 2 (fun C _ => IsOnePI C ∧ CyclePilot.HasOddCycle C) 6 ![] ![] ![k, -k]
      ![] ![] ![μ, ν] = 0 := by
  classical
  unfold selectedPart
  refine Finset.sum_eq_zero fun n _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun κ _ =>
    Finset.sum_eq_zero fun g _ => ?_)
  refine (Finset.sum_congr ?_ fun _ _ => rfl).trans
    (CyclePilot.sum_furry_revOne P Φ D g ![] ![] ![k, -k] (by simp) ![] ![] ![μ, ν])
  ext C
  simp only [Finset.mem_filter]

end Split

/-- **The vacuum polarization of order `e⁶` is the dressed fourth-order polarization plus the
polarization with a single closed loop**, for all counterterms and every `ε`. -/
theorem full_split (P : Params) (D : Ct) (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    vacuumPolarizationPart P (flavors P) D 3 k μ ν =
      vacuumPolarizationSelPart P (flavors P) D DressedSel 3 k μ ν +
        vacuumPolarizationSelPart P (flavors P) D QuenchedSel 3 k μ ν := by
  have h₁ := selectedPart_or (S := fun C _ => IsOnePI C)
    (S₁ := fun C _ => IsOnePI C ∧ CyclePilot.HasOddCycle C)
    (S₂ := fun C _ => IsOnePI C ∧ ¬ CyclePilot.HasOddCycle C) (K := 6)
    (fun C g _ => ⟨by tauto, by tauto⟩) P (flavors P) D ![] ![] ![k, -k] ![] ![] ![μ, ν]
  have h₂ := selectedPart_or (S := fun C _ => IsOnePI C ∧ ¬ CyclePilot.HasOddCycle C)
    (S₁ := DressedSel) (S₂ := QuenchedSel) (K := 6)
    (fun C g hg => by
      constructor
      · constructor
        · rintro ⟨hi, h⟩
          exact ((polarization_kind hi hg).1.mp h).imp (And.intro hi) (And.intro hi)
        · rintro (⟨hi, h⟩ | ⟨hi, h⟩)
          exacts [⟨hi, (polarization_kind hi hg).1.mpr (.inl h)⟩,
            ⟨hi, (polarization_kind hi hg).1.mpr (.inr h)⟩]
      · rintro ⟨⟨hi, h⟩, _, h'⟩
        exact (polarization_kind hi hg).2 ⟨h, h'⟩)
    P (flavors P) D ![] ![] ![k, -k] ![] ![] ![μ, ν]
  rw [odd_zero, zero_add] at h₁
  unfold vacuumPolarizationSelPart
  rw [← mul_add]
  exact congrArg _ (h₁.trans h₂)

/-! ### The insertions are additive -/

/-- The single loops whose counterterms have level `0`. -/
abbrev LowSel : Selection 0 2 := fun C g =>
  (IsOnePI C ∧ IsQuenchedPolarization C) ∧ ¬ Raised g

theorem quenched_split (P : Params) (D : Ct) (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    vacuumPolarizationSelPart P (flavors P) D QuenchedSel 3 k μ ν =
      vacuumPolarizationSelPart P (flavors P) D LowSel 3 k μ ν +
        vacuumPolarizationSelPart P (flavors P) D InsertionSel 3 k μ ν := by
  unfold vacuumPolarizationSelPart
  rw [← mul_add]
  refine congrArg _ (selectedPart_or (fun C g _ => ?_) P (flavors P) D _ _ _ _ _ _)
  change ((IsOnePI C ∧ IsQuenchedPolarization C) ↔ ((IsOnePI C ∧ IsQuenchedPolarization C) ∧
    ¬ Raised g) ∨ (IsOnePI C ∧ IsQuenchedPolarization C ∧ Raised g)) ∧
    ¬ (((IsOnePI C ∧ IsQuenchedPolarization C) ∧ ¬ Raised g) ∧
      IsOnePI C ∧ IsQuenchedPolarization C ∧ Raised g)
  tauto

theorem low_congr {A B : Ct} (h : Agree A B 1) (P : Params) (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    vacuumPolarizationSelPart P (flavors P) A LowSel 3 k μ ν =
      vacuumPolarizationSelPart P (flavors P) B LowSel 3 k μ ν := by
  unfold vacuumPolarizationSelPart
  exact congrArg _ (selectedPart_congr fun C g _ hC => row_low _ _ A B C _ _ _ _ _ _ h g fun t =>
    Nat.lt_one_iff.mpr (Nat.eq_zero_of_not_pos fun ht => hC.2 ⟨t, ht⟩))

/-- One insertion is additive in its counterterms, for `ε > 0`. -/
theorem insertion_value_split (hp : Regulated P) {A B E : Ct} (hs : SplitShare A B E)
    (hB : SharedOne B) (hE : SharedOne E) {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction 0 2 κ) (g : Grading κ) (hg : gradedOrder κ g = 6) (h : InsertionSel C g)
    (k : Fin 4 → ℝ) (μ ν : Fin 4) {ε : ℝ} (hε : 0 < ε) :
    contractionValue { P with ε } (flavors P) A C g ![] ![] ![k, -k] ![] ![] ![μ, ν] =
      contractionValue { P with ε } (flavors P) B C g ![] ![] ![k, -k] ![] ![] ![μ, ν] +
        contractionValue { P with ε } (flavors P) E C g ![] ![] ![k, -k] ![] ![] ![μ, ν] := by
  have hb₁ := RPi4.leptonFlavors_blockPV₁ P (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hp.ha
    (fun ℓ => ℓ.elim0)
  have hb₂ := RPi4.leptonFlavors_blockPV₂ P (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hp.hb
    (fun ℓ => ℓ.elim0)
  have hm : ∀ f, P.m ≤ (flavors P).mass f :=
    RPi4.le_leptonFlavors_mass P _ hp.h₁ hp.h₂ (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0)
      fun ℓ => ℓ.elim0
  have hk := insertion_kind h.1 hg h.2
  obtain ⟨t₀, -⟩ := id h.2.2
  have h₁ (t) : 1 ≤ g t := by rcases (hk t t).2 with h | h <;> omega
  have ho := gradedOrder_lowered (K := 4) hg h₁ t₀ fun t => (hk t t₀).1
  have hint (X : Ct) (hX : SharedOne X) := by
    have := (VP2.vacuumPolarizationPart_two_existsUnique' P (flavors P)
      (QED.FourLoop.lowered { P with ε } X) leptonRep
      P.m hp.hm hm hp.hγ hp.hΛ RPi4.leptonRep_idem hb₁ hb₂ (fun f => by
        obtain ⟨a, b, c⟩ := hX f
        simp only [QED.FourLoop.lowered, rep_eq, a, b, c, and_self])).1 ε hε N κ
        (fun t => g t - 1) ho C h.1 k μ ν
    have he := regulatedAmplitude_lowered (P := { P with ε }) X C h₁
    change ∀ _ _ _ _ _ _, regulatedAmplitude { P with ε } (flavors P) X C g _ _ _ _ _ _ =
      regulatedAmplitude { P with ε } (flavors P) _ C _ _ _ _ _ _ _ at he
    simpa only [← he] using this
  have hs' := regulatedAmplitude_splitShare (P := { P with ε }) hs C t₀ (fun t => (hk t t₀).1)
    (hk t₀ t₀).2
  change ∀ _ _ _ _ _ _, regulatedAmplitude { P with ε } (flavors P) A C g _ _ _ _ _ _ =
    regulatedAmplitude { P with ε } (flavors P) B C g _ _ _ _ _ _ +
      regulatedAmplitude { P with ε } (flavors P) E C g _ _ _ _ _ _ at hs'
  simp only [contractionValue, mul_add, hs']
  exact TwoLoop.ClassLimit.jointEnergyFirstIntegral_add (hint B hB) (hint E hE)

/-- **The insertions into the vacuum polarization are additive in their counterterms**, for
`ε > 0`. -/
theorem insertion_split (hp : Regulated P) {A B E : Ct} (hs : SplitShare A B E)
    (hB : SharedOne B) (hE : SharedOne E) (k : Fin 4 → ℝ) (μ ν : Fin 4) {ε : ℝ} (hε : 0 < ε) :
    vacuumPolarizationSelPart { P with ε } (flavors P) A InsertionSel 3 k μ ν =
      vacuumPolarizationSelPart { P with ε } (flavors P) B InsertionSel 3 k μ ν +
        vacuumPolarizationSelPart { P with ε } (flavors P) E InsertionSel 3 k μ ν := by
  unfold vacuumPolarizationSelPart
  rw [← mul_add]
  exact congrArg _ (selectedPart_add fun C g hg h =>
    insertion_value_split hp hs hB hE C g hg h k μ ν hε)

/-- **The split of the vacuum polarization of order `e⁶` between the groups I(c) and I(d)**, for
`ε > 0` and every `σ`: the dressed fourth-order polarization with its insertions at `σ`, plus the
polarization with a single closed loop at the rest of the counterterms of `D`, is the whole vacuum
polarization at `D`. -/
theorem photon_transfer (hp : Regulated P) (hd : lower P D) (σ : (ℝ × ℝ × ℝ) × ℝ)
    (k : Fin 4 → ℝ) (μ ν : Fin 4) {ε : ℝ} (hε : 0 < ε) :
    vacuumPolarizationPart { P with ε } (flavors P) D 3 k μ ν =
      vacuumPolarizationSelPart { P with ε } (flavors P) (withPhotonShare D σ) PhotonSel 3 k μ ν +
        vacuumPolarizationSelPart { P with ε } (flavors P)
          (withPhotonShare D (wholeShare D - σ)) QuenchedSel 3 k μ ν := by
  have hD : SharedOne D := fun f =>
    (ChainPilot.Marked.Coil.Panel.Solitary.compatible hd).shared f 1 one_lt_two
  have h := withPhotonShare_split D σ (wholeShare D - σ)
  rw [add_sub_cancel, withPhotonShare_whole hD] at h
  have h₁ := insertion_split hp h (withPhotonShare_shared D _) (withPhotonShare_shared D _) k μ ν hε
  have h₂ := full_split { P with ε } D k μ ν
  have h₃ := quenched_split { P with ε } D k μ ν
  have h₄ := quenched_split { P with ε } (withPhotonShare D (wholeShare D - σ)) k μ ν
  have h₅ := photon_split { P with ε } (withPhotonShare D σ) k μ ν
  have h₆ := dressed_congr (withPhotonShare_agree D σ) { P with ε } k μ ν
  have h₇ := low_congr (withPhotonShare_agree D (wholeShare D - σ)) { P with ε } k μ ν
  change vacuumPolarizationPart { P with ε } (flavors { P with ε }) D 3 k μ ν =
    vacuumPolarizationSelPart { P with ε } (flavors { P with ε }) _ PhotonSel 3 k μ ν +
      vacuumPolarizationSelPart { P with ε } (flavors { P with ε }) _ QuenchedSel 3 k μ ν
  change vacuumPolarizationSelPart { P with ε } (flavors { P with ε }) _ InsertionSel 3 k μ ν =
    vacuumPolarizationSelPart { P with ε } (flavors { P with ε }) _ InsertionSel 3 k μ ν +
      vacuumPolarizationSelPart { P with ε } (flavors { P with ε }) _ InsertionSel 3 k μ ν at h₁
  rw [h₂, h₃, h₄, h₅, h₆, h₇, h₁]
  ring

/-! ### Existence and uniqueness -/

theorem quenched_proper : Proper QuenchedSel :=
  ⟨fun _ _ h => h.1, fun _ _ h h₁ =>
    ⟨h, fun s t => .inl (by subst h₁; exact Subsingleton.elim _ _)⟩⟩

/-- Among counterterms that agree below level `2`, the polarization with a single closed loop
depends only on the level-`2` photon counterterm. -/
theorem quenched_shift {A B : Ct} (h : Agree A B 2) (P : Params) (k : Fin 4 → ℝ)
    (hk : Minkowski.dot k k = 0) (μ ν : Fin 4) :
    vacuumPolarizationSelPart P (flavors P) A QuenchedSel 3 k μ ν =
      vacuumPolarizationSelPart P (flavors P) B QuenchedSel 3 k μ ν +
        ((P.e ^ 6 * (A.d₃ 2 - B.d₃ 2) * (k μ * k ν) : ℝ) : ℂ) := by
  have h₁ := difference quenched_proper (j := 0) (by decide) trees_photon P (flavors P) h
    ![] ![] ![k, -k] ![] ![] ![μ, ν]
  have h₂ := photon_plus P (flavors P) _ _ (k := 1) h k μ ν
  simp only [vacuumPolarizationPart, GEx2.vpT, hk, Nat.reduceAdd, Nat.reduceMul] at h₂
  have h₄ := congrArg (fun z => (1 / I) * z) h₁
  simp only [mul_sub, Nat.add_zero] at h₄
  simp only [vacuumPolarizationSelPart]
  push_cast at h₂ ⊢
  linear_combination h₄ + h₂

theorem withPhotonShare_agree_two {A B : Ct} (h : Agree A B 2) (t : ℝ × ℝ × ℝ) (a b : ℝ) :
    Agree (withPhotonShare A (t, a)) (withPhotonShare B (t, b)) 2 := by
  constructor
  · intro f j hj
    obtain ⟨h₁, h₂, h₃⟩ := h.1 f j hj
    by_cases hj' : j = 1 <;>
      simp [withPhotonShare, Counterterms.withLevel, hj', hj.ne, h₁, h₂, h₃]
  · intro j hj
    have := h.2 j hj
    by_cases hj' : j = 1
    · subst hj'
      simp [withPhotonShare, Counterterms.withLevel, this]
    · simp [withPhotonShare, Counterterms.withLevel, hj', hj.ne, this]

/-- The two parts of the condition, with the known electron share. -/
theorem quenched_iff (hp : Physical P) (hd : lower P D) (τ : (ℝ × ℝ × ℝ) × ℝ) :
    IsQuenchedVPShareOnShell P (flavors P) D τ ↔
      τ.1 = (wholeShare D).1 - triple (Solitary.portion P) ∧
        LightReading P (flavors P) (withPhotonShare D τ) QuenchedSel 0 := by
  have h0 : LightReading P (flavors P) (withPhotonShare D τ) QuenchedSel 0 ↔
      IsPhotonOnShellSelAt P (flavors P) (withPhotonShare D τ) QuenchedSel 3 := by
    simp only [LightReading, IsPhotonOnShellSelAt, zero_mul, Complex.ofReal_zero]
  rw [h0, IsQuenchedVPShareOnShell]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨s, hs, h⟩
    rwa [(isVPShareOnShell_iff_portion hp hd s).mp hs] at h
  · exact fun h => ⟨_, (isVPShareOnShell_iff_portion hp hd _).mpr rfl, h⟩

/-- The photon part is determined by the electron part. -/
theorem quenched_reading_unique (hp : Physical P) {A B : Ct} (h : Agree A B 2)
    {t : ℝ × ℝ × ℝ} {a b : ℝ}
    (hA : LightReading P (flavors P) (withPhotonShare A (t, a)) QuenchedSel 0) :
    LightReading P (flavors P) (withPhotonShare B (t, b)) QuenchedSel 0 ↔ b = a := by
  have h₂ (B : Ct) (x : ℝ) : (withPhotonShare B (t, x)).d₃ 2 = x := by
    simp [withPhotonShare, Counterterms.withLevel]
  have hB : LightReading P (flavors P) (withPhotonShare B (t, b)) QuenchedSel
      (0 + P.e ^ 6 * (b - a)) := by
    intro k hk μ ν
    have h' := (hA k hk μ ν).add
      (tendsto_const_nhds (x := ((P.e ^ 6 * (b - a) * (k μ * k ν) : ℝ) : ℂ)))
    rw [← ofReal_add, ← add_mul] at h'
    refine h'.congr fun ε => ?_
    have := quenched_shift (withPhotonShare_agree_two (below_symm h) t b a) { P with ε } k hk μ ν
    rw [h₂, h₂] at this
    exact this.symm
  constructor
  · intro h
    have := light_unique hB h
    have he : P.e ^ 6 ≠ 0 := pow_ne_zero _ hp.he
    rw [zero_add] at this
    linarith [(mul_eq_zero.mp this).resolve_left he]
  · rintro rfl
    simpa using hB

/-- The rest of the counterterms after the share of group I(c) satisfies the photon condition of the
polarization with a single closed loop, if `D` is renormalized through order `e⁶`. -/
theorem rest_reading (hp : Physical P) (hD : through P D) {σ : (ℝ × ℝ × ℝ) × ℝ}
    (hσ : IsDressedVPShareOnShell P (flavors P) D σ) :
    LightReading P (flavors P) (withPhotonShare D (wholeShare D - σ)) QuenchedSel 0 := by
  intro k hk μ ν
  have h₁ := (hD.2 3 (by decide) le_rfl).2 k hk μ ν
  have h₂ := hσ.2 k hk μ ν
  have h := h₁.sub h₂
  rw [sub_zero] at h
  rw [zero_mul, ofReal_zero]
  refine h.congr' (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  exact sub_eq_of_eq_add' (photon_transfer hp.toRegulated hD.lower σ k μ ν hε)

/-- **The counterterm share of group I(d) exists and is unique**, at admissible regulators and for
every choice of counterterms renormalized through order `e⁴`. -/
theorem existsUnique_isQuenchedVPShareOnShell (hp : Physical P) (hd : lower P D) :
    ∃! τ : (ℝ × ℝ × ℝ) × ℝ, IsQuenchedVPShareOnShell P (flavors P) D τ := by
  obtain ⟨E, hE⟩ := Origin.exists_through hp.toRegulated
  have ha : Agree E D 2 := hp.toRegulated.agree hE.lower hd
  obtain ⟨w, hw⟩ := existsUnique_isDressedVPShareOnShell hp hE.lower
  have hr := rest_reading hp hE ((hw _).mpr rfl)
  have ht : (wholeShare E).1 = (wholeShare D).1 := by
    obtain ⟨a, b, c⟩ := ha.1 electron 1 one_lt_two
    simp only [wholeShare, a, b, c]
  refine ⟨((wholeShare D).1 - triple (Solitary.portion P), (wholeShare E).2 - w), ?_, ?_⟩
  · refine (quenched_iff hp hd _).mpr ⟨rfl, ?_⟩
    rw [← ht]
    exact (quenched_reading_unique hp ha hr).mpr rfl
  · rintro ⟨t, b⟩ h
    obtain ⟨rfl, h⟩ := (quenched_iff hp hd _).mp h
    refine Prod.ext rfl ?_
    rw [← ht] at h
    exact (quenched_reading_unique hp ha hr).mp h

/-- **The two definitions of the share of group I(d) agree**: if `D` is renormalized through order
`e⁶` and `σ` is the share of group I(c), the solution of `IsQuenchedVPShareOnShell` is the rest of
the level-`1` electron counterterms and of the level-`2` photon counterterm of `D`. -/
theorem isQuenchedVPShareOnShell_iff_rest (hp : Physical P) (hD : through P D)
    {σ : (ℝ × ℝ × ℝ) × ℝ} (hσ : IsDressedVPShareOnShell P (flavors P) D σ)
    (τ : (ℝ × ℝ × ℝ) × ℝ) :
    IsQuenchedVPShareOnShell P (flavors P) D τ ↔ τ = wholeShare D - σ := by
  have h : IsQuenchedVPShareOnShell P (flavors P) D (wholeShare D - σ) :=
    (quenched_iff hp hD.lower _).mpr
      ⟨congrArg ((wholeShare D).1 - ·) ((isVPShareOnShell_iff_portion hp hD.lower _).mp hσ.1),
        rest_reading hp hD hσ⟩
  exact ⟨fun h' => (existsUnique_isQuenchedVPShareOnShell hp hD.lower).unique h' h, fun e => e ▸ h⟩

end
end QED.FourLoop.Shares
end
