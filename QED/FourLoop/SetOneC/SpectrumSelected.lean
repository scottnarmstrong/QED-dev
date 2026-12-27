/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.SpectrumMeet
public import QED.FourLoop.Shares.LightReadings
public import QED.GradedProof.VP2Weights

/-!
# The spectral representation of a selection of photon two-point graphs

A selected part of the vacuum polarization is a finite sum of graphs, so it has a spectral
representation if each of its graphs has one. The graph with a single photon counterterm is a
constant times `k² g^{μν} - k^μ k^ν` and is treated directly. The result holds for every selection
of one-particle irreducible graphs; the dressed polarization is one example.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.Graded QED.PowerCounting
open Complex (I)
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion (Current HasSpectrum Pair Series gap)

namespace QED.FourLoop.DressedLoop

noncomputable section

variable {X : Params} {n : ℕ}

/-! ### Linear combinations -/

theorem HasSpectrum.congr {A B : Current} (h : HasSpectrum X n A)
    (e : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k, B ε k = A ε k) : HasSpectrum X n B := by
  obtain ⟨U, hU⟩ := h
  exact ⟨U, fun ε hε h1 k => (e ε hε h1 k).trans (hU ε hε h1 k)⟩

theorem HasSpectrum.zero : HasSpectrum X n fun _ _ _ _ => 0 := by
  refine ⟨Pair.zero _ n, fun ε _ _ k => ?_⟩
  funext u v
  simp [gap, Pair.tensor_apply, Pair.zero]

theorem HasSpectrum.const_mul {A : Current} (h : HasSpectrum X n A) (c : ℂ) :
    HasSpectrum X n fun ε k u v => c * A ε k u v := by
  obtain ⟨U, hU⟩ := h
  refine ⟨U.times c, fun ε hε h1 k => ?_⟩
  funext u v
  change c * A ε k u v = _
  rw [hU ε hε h1 k]
  simp only [gap, Pair.tensor_apply, Pair.times]
  ring

theorem HasSpectrum.sum {ι : Type*} (S : Finset ι) (A : ι → Current)
    (h : ∀ i ∈ S, HasSpectrum X n (A i)) : HasSpectrum X n fun ε k u v => ∑ i ∈ S, A i ε k u v := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using HasSpectrum.zero
  | insert i S hi ih =>
    have h1 := (h i (Finset.mem_insert_self i S)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine HasSpectrum.congr h1 fun ε _ _ k => ?_
    funext u v
    simp only [Finset.sum_insert hi, Pi.add_apply]

/-! ### The photon counterterm -/

/-- A constant times the transverse tensor has a spectral representation. -/
theorem hasSpectrum_transverse (c : ℂ) : HasSpectrum X 1 fun _ k μ ν =>
    c * ((Minkowski.dot k k * Minkowski.metric μ ν - k μ * k ν : ℝ) : ℂ) := by
  refine ⟨⟨fun _ s => c * ((s : ℂ) * 1), fun _ _ => c * 1,
    ((Series.one (n := 1)).shift).times c, (Series.one (n := 1)).times c⟩, fun ε _ _ k => ?_⟩
  funext u v
  simp only [gap, Pair.tensor_apply]
  push_cast
  ring

/-- **The graphs with one vertex** are photon counterterms, and their value is a constant times the
transverse tensor. -/
theorem hasSpectrum_oneVertex (E : Ct) {κ : Fin 1 → Wick.VertexKind} (C : Contraction 0 2 κ)
    (g : Grading κ) (hC : IsOnePI C) : HasSpectrum X 1 (graphCurrent X E C g) := by
  obtain ⟨j, rfl⟩ : ∃ j, κ = oneVertex j := ⟨κ 0, eq_oneVertex κ⟩
  obtain rfl := GradedProof.VP2.eq_photonCt_of_isOnePI C hC
  let t₀ : CtVertex (oneVertex .photonCt) := ⟨0, by simp [oneVertex]⟩
  let δ : ℝ := X.e ^ (2 * (g t₀ + 1)) * E.d₃ (g t₀)
  let Q (ε : ℝ) : Params := { X with ε, δ₃ := δ, m := (flavors X).mass (flavors X).openLine }
  have hR : Lepton.Proof.Reaches C := fun t => (t.2 (by simp [oneVertex])).elim
  have hv (ε : ℝ) (k : Fin 4 → ℝ) (μ ν : Fin 4) : graphCurrent X E C g ε k μ ν =
      WickModel.contractionValue (Q ε) C ![] ![] ![k, -k] ![] ![] ![μ, ν] := by
    rw [graphCurrent, GradedProof.contractionValue_eq_of_grading { X with ε } (Q ε) (flavors X) E C
      (GradedProof.ctReaches_of_reaches hR) g rfl rfl rfl rfl
      (fun t h => absurd h (by simp [oneVertex])) (fun t h => absurd h (by simp [oneVertex]))
      (fun t _ => by
        rw [show t = t₀ from Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)]),
      GradedProof.lepton_contractionValue₂_eq_of_reaches (Q ε) (flavors X) rfl C hR,
      TwoLoop.contractionValue₂_eq_contractionValue_of_loopCount_le_one (Q ε) _
        (TwoLoop.LoopBound.loopCount_le_one_of_order (K := 2) (by decide) (by norm_num) _ hC)]
  refine HasSpectrum.congr (hasSpectrum_transverse (-(I / 2) * δ)) fun ε _ _ k => ?_
  have hdot : Minkowski.dot (-k) (-k) = Minkowski.dot k k := by simp [Minkowski.dot]
  funext μ ν
  rw [hv]
  rcases (isOnePI_iff_polarizationTree C).1 hC with rfl | rfl <;>
  · rw [contractionValue_polarizationTree]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hdot,
      Pi.neg_apply, neg_mul_neg, Q]
    push_cast
    ring

/-! ### Selections of graphs -/

/-- **A selected part of the vacuum polarization has a spectral representation** if each of its
graphs has one. -/
theorem hasSpectrum_selected (E : Ct) (Sel : Shares.Selection 0 2) (m : ℕ)
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 0 2 κ) (g : Grading κ),
      Sel C g → gradedOrder κ g = 2 * m → HasSpectrum X n (graphCurrent X E C g)) :
    HasSpectrum X n fun ε => vacuumPolarizationSelPart { X with ε } (flavors X) E Sel m := by
  classical
  unfold vacuumPolarizationSelPart selectedPart
  refine HasSpectrum.const_mul (HasSpectrum.sum _ _ fun N _ => HasSpectrum.const_mul
    (HasSpectrum.sum _ _ fun κ _ => HasSpectrum.sum _ _ fun g hg =>
      HasSpectrum.sum _ _ fun C hC => HasSpectrum.const_mul ?_ _) _) _
  exact h C g (Finset.mem_filter.1 hC).2 (Finset.mem_filter.1 hg).2

/-- **Every selection of one-particle irreducible graphs of order `e⁶`** has a spectral
representation, from the statement for one graph with at least two vertices. The electron
counterterms of the levels `0` and `1` are the same for all flavours; the photon counterterms are
arbitrary. -/
theorem hasSpectrum_irreducible (hG : GraphSpectrumStatement) (hX : Physical X) {E : Ct}
    (hE : Uniform (flavors X) E 2) (Sel : Shares.Selection 0 2)
    (hS : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 0 2 κ) (g : Grading κ),
      Sel C g → IsOnePI C) :
    HasSpectrum X 1 fun ε => vacuumPolarizationSelPart { X with ε } (flavors X) E Sel 3 := by
  refine hasSpectrum_selected E Sel 3 fun {N κ} C g hC hg => ?_
  have hi := hS C g hC
  match N, κ, C, g, hg, hi with
  | 0, _, C, _, _, hi =>
    rcases e : C.1.2 (.inl 0) with i | s
    · exact absurd e (hi.1.2 0 i)
    · exact s.1.elim0
  | 1, _, C, g, _, hi => exact hasSpectrum_oneVertex E C g hi
  | N + 2, _, C, g, hg, hi =>
    exact hG X E C g hX hi (by omega) hg (Shares.light_sources hE hi hg)

/-- The electron counterterms at a photon share are the same for all flavours. -/
theorem uniform_withPhotonShare {D : Ct} (hD : lower X D) (σ : (ℝ × ℝ × ℝ) × ℝ) :
    Uniform (flavors X) (withPhotonShare D σ) 2 := by
  intro x j hj
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · simpa [withPhotonShare, Counterterms.withLevel] using uniform hD (flavors X) x 0 hj
  · simp [withPhotonShare, Counterterms.withLevel]

/-- The form for a polarization at a photon share, as in the groups I(c) and I(d). -/
theorem hasSpectrum_share (hG : GraphSpectrumStatement) (hX : Physical X) {D : Ct}
    (hD : lower X D) (σ : (ℝ × ℝ × ℝ) × ℝ) (Sel : Shares.Selection 0 2)
    (hS : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 0 2 κ) (g : Grading κ),
      Sel C g → IsOnePI C) :
    HasSpectrum X 1 fun ε =>
      vacuumPolarizationSelPart { X with ε } (flavors X) (withPhotonShare D σ) Sel 3 :=
  hasSpectrum_irreducible hG hX (uniform_withPhotonShare hD σ) Sel hS

/-- **The dressed polarization has a spectral representation**, from the statement for one graph. -/
theorem spectrumStatement_of_graph (hG : GraphSpectrumStatement) : SpectrumStatement :=
  fun X D hX hD => hasSpectrum_share hG hX hD (dressedShare X D) _ fun _ _ h => h.1

end

end QED.FourLoop.DressedLoop

end
