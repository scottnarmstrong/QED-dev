/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDom
public import QED.ChainProof.SetECrossMaj
public import QED.ThreeLoopE.SetEF3cSharp
public import QED.ThreeLoopE.SetEF3jSharpDom
public import QED.ThreeLoopE.SetEThmRF3hTree
public import QED.ThreeLoopE.SetEThmRJ1
public import QED.ThreeLoopE.SetEThmRY2b
import QED.ThreeLoopE.SetEF3aDom
import QED.ThreeLoopE.SetEF3dDom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The majorant of the dominated density from a finite sum

`CrossSum` is the form of the right side of the fixed-photon identity: the mean over the photon
names of a finite sum of subtracted densities, integrated over their electron parameters, and of
products of functions of the same kind with one and two photons, or with one photon each.

`crossDominated_of_sum`: if `crossB ct d` is such a sum for irrational `d ∈ (4, 4 + r)`, and every
density in it is dominated near `d = 4` in all its parameters, then the field `dom` of
`SetECrossDom.CrossDominated ct` holds. The identity is a hypothesis here.
-/

@[expose] public section

open MeasureTheory Filter Topology
open QED.DimReg.DilVal QED.ThreeLoopE.SetESep
open QED.DimReg.TwoLoopSESector (Irr)
open QED.ChainProof.SetECrossDom

open QED.ThreeLoopE

namespace QED.ChainProof.SetECrossMaj

/-- A coefficient times a density integrated over its `q` electron parameters, as a function of the
`p` photon parameters. In the density the photon parameters come first. -/
structure ETerm (p : ℕ) where
  /-- The number of electron parameters. -/
  q : ℕ
  /-- The coefficient. -/
  c : ℂ → ℂ
  /-- The density in all parameters. -/
  f : ℂ → (Fin (p + q) → ℝ) → ℂ

/-- The value of a term at the photon parameters `a`. -/
noncomputable def ETerm.val {p : ℕ} (T : ETerm p) (d : ℂ) (a : Fin p → ℝ) : ℂ :=
  T.c d * partInt (T.f d) a

/-- The coefficient is continuous at `d = 4`, and the density has near `d = 4` one integrable
majorant in all parameters. -/
def ETerm.Dom {p : ℕ} (T : ETerm p) : Prop :=
  ContinuousAt T.c 4 ∧ ∃ N ∈ 𝓝 (4 : ℂ), SepDom volume (orth (Fin (p + T.q))) N T.f

/-- **The form of the finite sum**: subtracted densities with three photons, products of a term
with one photon and a term with two, and products of three terms with one photon. -/
structure CrossSum where
  /-- The subtracted densities of the families. -/
  three : List (ETerm 3)
  /-- The products; the first factor has the photon `0`, the second the photons `1`, `2`. -/
  prod : List (ETerm 1 × ETerm 2)
  /-- The products of three factors, with the photons `0`, `1`, `2`. -/
  triple : List (ETerm 1 × ETerm 1 × ETerm 1) := []

/-- The value of the sum: the mean over the photon names. -/
noncomputable def CrossSum.val (S : CrossSum) (d : ℂ) : (Fin 3 → ℝ) → ℂ := photonSym fun a =>
  (S.three.map fun T => T.val d a).sum +
    (S.prod.map fun T => T.1.val d (a ∘ Fin.castAdd 2) * T.2.val d (a ∘ Fin.natAdd 1)).sum +
    (S.triple.map fun T => T.1.val d (a ∘ Fin.castAdd 2) *
      (T.2.1.val d ((a ∘ Fin.natAdd 1) ∘ Fin.castAdd 1) *
        T.2.2.val d ((a ∘ Fin.natAdd 1) ∘ Fin.natAdd 1))).sum

/-- Every density of the sum is dominated. -/
def CrossSum.Dom (S : CrossSum) : Prop :=
  (∀ T ∈ S.three, T.Dom) ∧ (∀ T ∈ S.prod, T.1.Dom ∧ T.2.Dom) ∧
    ∀ T ∈ S.triple, T.1.Dom ∧ T.2.1.Dom ∧ T.2.2.Dom

theorem ETerm.Dom.phDom {p : ℕ} {T : ETerm p} (h : T.Dom) : PhDom T.val := by
  obtain ⟨hc, N, hN, h⟩ := h
  exact (PhDom.of_sepDom hN h).coeff hc

/-- **The mean over the photon names** keeps the majorant. -/
theorem PhDom.photonSym {g : ℂ → (Fin 3 → ℝ) → ℂ} (h : PhDom g) :
    PhDom fun d => photonSym (g d) := by
  have h1 := PhDom.list Finset.univ.toList (fun (s : Equiv.Perm (Fin 3)) d a => g d (a ∘ s))
    fun s _ => h.perm s
  simp only [Finset.sum_map_toList] at h1
  exact h1.coeff (c := fun _ => 1 / 6) continuousAt_const

/-- **The finite sum has one integrable majorant.** -/
theorem CrossSum.Dom.phDom {S : CrossSum} (h : S.Dom) : PhDom S.val :=
  PhDom.photonSym (((PhDom.list S.three _ fun T hT => (h.1 T hT).phDom).add
    (PhDom.list S.prod _ fun T hT => (h.2.1 T hT).1.phDom.prod (h.2.1 T hT).2.phDom)).add
      (PhDom.list S.triple _ fun T hT => (h.2.2 T hT).1.phDom.prod
        ((h.2.2 T hT).2.1.phDom.prod (h.2.2 T hT).2.2.phDom)))

/-- **The field `dom` of `CrossDominated`** from the identity with a finite sum of dominated
densities. The identity `hS` is needed at almost every `a` only, for all `d` at once. -/
theorem crossB_dom_of_sum {ct : ℂ → (Fin 3 → ℝ) → ℂ} {S : CrossSum} (h : S.Dom)
    (hS : ∃ r > 0, ∀ᵐ a ∂volume.restrict (orth (Fin 3)), ∀ d : ℝ, Irr (d : ℂ) → 4 < d →
      d < 4 + r → crossB ct d a = S.val d a) :
    ∃ r > 0, ∃ Q : (Fin 3 → ℝ) → ℝ, IntegrableOn Q (orth (Fin 3)) ∧
      ∀ᵐ a ∂volume.restrict (orth (Fin 3)), ∀ d : ℝ, Irr (d : ℂ) → 4 < d → d < 4 + r →
        ‖crossB ct d a‖ ≤ Q a := by
  obtain ⟨r, hr, Q, hQ, b⟩ := h.phDom
  obtain ⟨s, hs, e⟩ := hS
  refine ⟨min r s, lt_min hr hs, Q, hQ, ?_⟩
  filter_upwards [b, e] with a b e d hd h1 h2
  have h3 := min_le_left r s
  have h4 := min_le_right r s
  rw [e d hd h1 (by linarith)]
  exact b d h1 (by linarith)

/-- **`CrossDominated` from the finite sum** and the convergence `B_d → B_4` almost everywhere. -/
theorem crossDominated_of_sum {ct : ℂ → (Fin 3 → ℝ) → ℂ} {S : CrossSum} (h : S.Dom)
    (hS : ∃ r > 0, ∀ d : ℝ, Irr (d : ℂ) → 4 < d → d < 4 + r → ∀ a ∈ orth (Fin 3),
      crossB ct d a = S.val d a)
    (hc : ∀ᵐ a ∂volume.restrict (orth (Fin 3)), Tendsto (fun ε : ℂ => crossB ct (4 - 2 * ε) a)
      QED.DimReg.irrNearNeg (𝓝 (crossB ct 4 a))) : CrossDominated ct where
  dom := by
    obtain ⟨r, hr, e⟩ := hS
    exact crossB_dom_of_sum h ⟨r, hr, (ae_restrict_mem measurableSet_orth).mono
      fun a ha d hd h1 h2 => e d hd h1 h2 a ha⟩
  cont := hc

/-! ### Dominated terms from the landed bounds -/

/-- A term from a domination on the set of positive parameters. -/
theorem ETerm.dom_of_pos {p : ℕ} {T : ETerm p} (hc : ContinuousAt T.c 4) {N : Set ℂ}
    (hN : N ∈ 𝓝 (4 : ℂ)) (h : SepDom volume {α : Fin (p + T.q) → ℝ | ∀ i, 0 < α i} N T.f) :
    T.Dom := by
  have e : orth (Fin (p + T.q)) = {α | ∀ i, 0 < α i} := Set.ext fun _ => mem_orth
  exact ⟨hc, N, hN, e ▸ h⟩

/-- A term from a bound by the majorant of Theorem R. -/
theorem ETerm.dom_of_pMaj {p : ℕ} {T : ETerm p} (hc : ContinuousAt T.c 4) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℂ, ‖d - 4‖ ≤ ρ → ∀ α : Fin (p + T.q) → ℝ,
      (∀ i, 0 < α i) → ‖T.f d α‖ ≤ K * QED.ThreeLoopE.SetEPC.pMaj δ α) : T.Dom :=
  ⟨hc, _, Metric.closedBall_mem_nhds _ hρ, sepDom_of_pMaj hδ h⟩

section Terms

variable {c : ℂ → ℂ} (hc : ContinuousAt c 4)
include hc

/-- The subtracted density of f3a. -/
theorem dom_f3a : (⟨5, c, SetEF3a.aSharp⟩ : ETerm 3).Dom :=
  ETerm.dom_of_pos hc (Metric.closedBall_mem_nhds _ (by norm_num)) SetEF3a.aSharp_dominated

/-- The subtracted density of f3c. -/
theorem dom_f3c : (⟨5, c, SetEF3c.cSharp⟩ : ETerm 3).Dom :=
  ETerm.dom_of_pos hc (Metric.closedBall_mem_nhds _ (by norm_num)) SetEF3c.cSharp_dominated

/-- The subtracted density of f3d. -/
theorem dom_f3d : (⟨5, c, SetEF3d.dSharp⟩ : ETerm 3).Dom :=
  ETerm.dom_of_pos hc (Metric.closedBall_mem_nhds _ (by norm_num)) SetEF3d.dSharp_dominated

/-- The subtracted density of f3j. -/
theorem dom_f3j : (⟨3, c, SetEF3j.jSharp⟩ : ETerm 3).Dom := by
  obtain ⟨δ, hδ, g, hg, b⟩ := SetEF3j.jSharp_dominated
  exact ETerm.dom_of_pos hc (Metric.ball_mem_nhds _ hδ)
    ⟨g, hg, fun d hd α hα => b d (mem_ball_iff_norm.1 hd) α hα⟩

/-- The data of f3h for Theorem R. -/
theorem dom_f3h : (⟨3, c, SetEF3h.R.data.dens⟩ : ETerm 3).Dom :=
  ETerm.dom_of_pMaj hc (by norm_num) (by norm_num) SetEF3h.R.data_le

/-- The data of `j₁` for Theorem R. -/
theorem dom_j1 : (⟨1, c, ThmR.J1.data.dens⟩ : ETerm 1).Dom :=
  ETerm.dom_of_pMaj hc (by norm_num) (by norm_num) ThmR.J1.dominated

/-- The data of `y₂` on f2b for Theorem R. -/
theorem dom_y2b : (⟨2, c, ThmR.Y2b.data.dens⟩ : ETerm 2).Dom :=
  ETerm.dom_of_pMaj hc (by norm_num) (by norm_num) ThmR.Y2b.dominated

end Terms

end QED.ChainProof.SetECrossMaj
