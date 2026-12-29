/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilVal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Gaussian loop integrals of four photons on an electron line

Four photons are attached to an electron line. The photon `i` has the Schwinger parameter `t i > 0`,
and each electron propagator that carries photon momenta (a *gap*) has a parameter `u j > 0`. A
`Layout` says which photons are open over which gap. After the Gaussian integral over the photon
momenta one has, with the vectors `L.gapVec j` with entries `0` and `1`,

* `L.gram t u = diag t + ∑ j, u j • gapVec j (gapVec j)ᵀ`, a `4 × 4` matrix;
* `L.source u = ∑ j, u j • gapVec j` and the exponent `sourceᵀ gram⁻¹ source`;
* `L.kernel w d t z`: one Wick contraction `w` in dimension `d`, times the measure of the gaps in
  logarithmic variables `z`.

The variables `z` are centred at the natural size of each gap (`L.gapScale`), which is set by the
shortest photon over it. The definitions after that compare sizes on a logarithmic scale: for a
height `a`, the photons with `t i < exp (-2 a)` and the gaps that are short to the same degree.
-/

@[expose] public section

open QED.DimReg.DilVal MeasureTheory Set
open scoped Classical

namespace QED.FourLoop.ProperTime

noncomputable section

/-- The labels of the four photons. -/
abbrev Photon := Fin 4

/-- A set of photons. -/
abbrev PhotonSet := Finset Photon

/-- A real number for each photon: the Schwinger parameters, or a vector of loop momenta
coefficients. -/
abbrev Times := Photon → ℝ

/-- **The order of the photon ends and the gaps along an electron line.** -/
structure Layout where
  /-- The number of electron propagators that carry a photon momentum. -/
  gapCount : ℕ
  gapCount_le : gapCount ≤ 9
  /-- The positions of the two ends of each photon. -/
  endPos : (Photon ⊕ Photon) ↪ ℕ
  endPos_lt : ∀ i, endPos (.inl i) < endPos (.inr i)
  /-- The positions of the gaps. -/
  gapPos : Fin gapCount ↪ ℕ
  mem_range_gapPos : ∀ a, a ∈ range gapPos ↔ ∃ i, endPos (.inl i) ≤ a ∧ a < endPos (.inr i)

namespace Layout

/-- The Gaussian variables: the photons and the gaps. -/
abbrev Slot (L : Layout) := Photon ⊕ Fin L.gapCount

/-- A logarithmic variable for each gap. -/
abbrev GapVars (L : Layout) := Fin L.gapCount → ℝ

variable (L : Layout)

/-! ### The Gaussian form -/

/-- The photons that are open over the gap `j`. -/
def active (j : Fin L.gapCount) : PhotonSet :=
  Finset.univ.filter fun i => L.endPos (.inl i) ≤ L.gapPos j ∧ L.gapPos j < L.endPos (.inr i)

/-- The momentum of the gap `j` as a combination of the photon momenta. -/
def gapVec (j : Fin L.gapCount) : Times := fun i => if i ∈ L.active j then 1 else 0

/-- The unit vector of a photon. -/
def axis (i : Photon) : Times := Pi.single i 1

/-- The momentum of a photon or a gap. -/
def slotVec : L.Slot → Times := Sum.elim axis L.gapVec

/-- The parameter of a photon or a gap. -/
def slotWeight (t : Times) (u : L.GapVars) : L.Slot → ℝ := Sum.elim t u

/-- The matrix of the Gaussian form. -/
def gram (t : Times) (u : L.GapVars) :=
  ∑ a, L.slotWeight t u a • Matrix.vecMulVec (L.slotVec a) (L.slotVec a)

/-- The linear term, which comes from the external momentum. -/
def source (u : L.GapVars) : Times := ∑ j, u j • L.gapVec j

/-- The bilinear form of the inverse matrix. -/
def invForm (t : Times) (u : L.GapVars) (v w : Times) : ℝ :=
  dotProduct v ((L.gram t u)⁻¹.mulVec w)

/-- The exponent after the Gaussian integral. -/
def exponent (t : Times) (u : L.GapVars) := L.invForm t u (L.source u) (L.source u)

/-- The `4 × 4` minor of three slots together with the gap `j`. -/
def minor (J : Fin 3 → L.Slot) (j : Fin L.gapCount) :=
  (Matrix.of (Fin.cons (L.gapVec j) (L.slotVec ∘ J)) : Matrix Photon Photon ℝ).det

/-! ### The natural size of a gap -/

/-- The square root of the smallest parameter of a photon over the gap `j`. -/
def gapLength (t : Times) (j : Fin L.gapCount) : ℝ :=
  sInf ((fun i => Real.sqrt (t i)) '' (L.active j : Set Photon))

/-- The size of the parameter of the gap `j` at which its integral is concentrated. -/
def gapScale (t : Times) (j : Fin L.gapCount) :=
  (min 1 (L.gapLength t j)) ^ 2 * max 1 (L.gapLength t j)

/-- The parameters of the gaps in logarithmic variables around their natural size. -/
def gapTimes (t : Times) (z : L.GapVars) : L.GapVars :=
  fun j => L.gapScale t j * Real.exp (2 * z j)

/-! ### Short photons and gaps -/

/-- A slot in one of the two given sets. -/
def IsFast (h : PhotonSet) (f : Finset (Fin L.gapCount)) : L.Slot → Prop :=
  Sum.elim (· ∈ h) (· ∈ f)

/-- The span of the other slots. -/
def slowSpan (h : PhotonSet) (f : Finset (Fin L.gapCount)) :=
  Submodule.span ℝ (L.slotVec '' {a | ¬ L.IsFast h f a})

/-- The number of directions outside `slowSpan`. -/
def fastDim (h : PhotonSet) (f : Finset (Fin L.gapCount)) : ℕ :=
  4 - Module.finrank ℝ (L.slowSpan h f)

/-- The gaps outside `slowSpan`. -/
def fastGaps (h : PhotonSet) (f : Finset (Fin L.gapCount)) :=
  Finset.univ.filter fun j => L.gapVec j ∉ L.slowSpan h f

/-- The gaps under at least one photon of `h`. -/
def coveredGaps (h : PhotonSet) :=
  Finset.univ.filter fun j => (L.active j ∩ h).Nonempty

/-- The entry `(j, k)` of the inverse form has a term of the largest possible size. -/
def IsLeadingPair (h : PhotonSet) (f : Finset (Fin L.gapCount)) (j k : Fin L.gapCount) :=
  ∃ J : Fin 3 → L.Slot, L.minor J j * L.minor J k ≠ 0 ∧
    (Finset.univ.filter fun i => L.IsFast h f (J i)).card + 1 = L.fastDim h f

/-- The size of a photon on the logarithmic scale, `0` for `t i ≥ 1`. -/
def photonHeight (t : Times) (i : Photon) := max 0 (-Real.log (t i) / 2)

/-- The parameter of a gap relative to the length of its shortest photon, if that is above `1`. -/
def relTime (t : Times) (u : L.GapVars) (j : Fin L.gapCount) := u j / max 1 (L.gapLength t j)

/-- The photons that are shorter than the height `a`. -/
def photonsAbove (t : Times) (a : ℝ) : PhotonSet := Finset.univ.filter fun i => a < photonHeight t i

/-- The gaps that are shorter than the height `a`. -/
def gapsAbove (t : Times) (u : L.GapVars) (a : ℝ) :=
  Finset.univ.filter fun j => a < -Real.log (L.relTime t u j) / 2

/-- The number of short photons minus the number of short directions, at the height `a`. -/
def cost (t : Times) (u : L.GapVars) (a : ℝ) : ℝ :=
  ((photonsAbove t a).card : ℝ) - L.fastDim (photonsAbove t a) (L.gapsAbove t u a)

/-- `1` at the heights where the short gaps are not those under the short photons, else `0`. -/
def mismatch (t : Times) (u : L.GapVars) (a : ℝ) : ℝ :=
  if L.gapsAbove t u a = L.coveredGaps (photonsAbove t a) then 0 else 1

/-! ### The integrand -/

/-- **One Wick contraction** of the momenta in the numerators: some gaps are contracted in pairs,
some take the mean value of their momentum. Signs and factors are not included. -/
structure WickTerm where
  /-- The number of pairs. -/
  pairCount : ℕ
  /-- The two gaps of each pair; no gap occurs twice. -/
  ends : (Fin pairCount × Bool) ↪ Fin L.gapCount
  /-- The gaps that take the mean value. -/
  means : Finset (Fin L.gapCount)
  ends_notMem : ∀ a, ends a ∉ means

/-- The product of the contractions. -/
def moment (w : L.WickTerm) (t : Times) (u : L.GapVars) :=
  (∏ k, L.invForm t u (L.gapVec (w.ends (k, false))) (L.gapVec (w.ends (k, true)))) *
    ∏ j ∈ w.means, L.invForm t u (L.gapVec j) (L.source u)

/-- **The integrand** of one Wick contraction in dimension `d`: for the measure `∏ dtᵢ / tᵢ` of the
photons, and with the measure of the gaps in logarithmic variables. -/
def kernel (w : L.WickTerm) (d : ℝ) (t : Times) (z : L.GapVars) : ℂ :=
  let u := L.gapTimes t z
  (((∏ i, t i) * (∏ j, 2 * u j) * (L.gram t u).det ^ (-d / 2) *
    Real.exp (-L.exponent t u) * L.moment w t u : ℝ) : ℂ)

/-! ### Elementary properties -/

variable {L}

/-- At least one photon is open over each gap. -/
theorem active_nonempty (j : Fin L.gapCount) : (L.active j).Nonempty := by
  obtain ⟨i, hi⟩ := (L.mem_range_gapPos (L.gapPos j)).mp ⟨j, rfl⟩
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

/-- The length of a gap is that of the shortest photon over it. -/
theorem exists_gapLength_eq_sqrt (t : Times) (j : Fin L.gapCount) :
    ∃ i ∈ L.active j, L.gapLength t j = Real.sqrt (t i) ∧
      ∀ k ∈ L.active j, Real.sqrt (t i) ≤ Real.sqrt (t k) := by
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image (L.active j) (fun i => Real.sqrt (t i))
    (active_nonempty j)
  refine ⟨i, hi, ?_, hm⟩
  exact (IsLeast.csInf_eq ⟨⟨i, hi, rfl⟩, by rintro _ ⟨k, hk, rfl⟩; exact hm k hk⟩)

/-- A gap is covered by `s` if a photon of `s` is open over it. -/
theorem mem_coveredGaps_iff {j : Fin L.gapCount} {s : PhotonSet} :
    j ∈ L.coveredGaps s ↔ ∃ k ∈ L.active j, k ∈ s := by
  simp [Layout.coveredGaps, Finset.Nonempty]

end Layout

/-- The dimensions in which all bounds are uniform. -/
def dimBand : Set ℝ := Icc 4 (4 + 1/16)

/-- **A finite sum of Gaussian loop integrals**: for each dimension of the band and all positive
parameters, `F d t` is a sum of integrals of kernels with coefficients that are continuous in the
dimension. -/
def IsGaussianSum (F : ℝ → Times → ℂ) : Prop := ∃ n : ℕ, ∃ L : Fin n → Layout,
  ∃ w : (i : Fin n) → (L i).WickTerm, ∃ a : Fin n → ℝ → ℂ,
    (∀ i, ContinuousOn (a i) dimBand) ∧
    ∀ t ∈ orth Photon, (∀ i d, d ∈ dimBand → Integrable ((L i).kernel (w i) d t)) ∧
    ∀ d ∈ dimBand, F d t = ∑ i, a i d * ∫ z, (L i).kernel (w i) d t z

end

end QED.FourLoop.ProperTime

end
