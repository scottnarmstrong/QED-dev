/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.NearCone
public import QED.FourLoop.Roster.FeedReadings
public import QED.GradedProof.SE2Decomp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The vacuum-polarization graphs of order `e⁶` with vertex counterterms or counterterms of level one

`extraRows Pi.table` lists the 21 graphs of the vacuum polarization of order `e⁶` that are not in
`mainRows Pi.table`. Each has a single fermion loop, so their sum splits into one sum for each
lepton (`extra_split`), and for a single lepton it is a combination of vacuum polarizations of order
`e⁴`. Hence on the light cone the sum has a limit `w p^μ p^ν` (`extra_limit`).
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.Graded QED.PowerCounting
open QED.TwoLoop QED.Numerical.Level
open QED.Minkowski (dot)
open QED.OrderNine QED.OrderNine.Campaign.Source QED.OrderNine.Campaign.Source.Reduction
open QED.OrderNine.VertexReduction (Common)
open QED.GradedProof

namespace QED.LeptonFamilies

noncomputable section

/-! ### One lepton -/

/-- The regulated sum of the 21 graphs, for any family of leptons. -/
def extraPart {F : Type} [Fintype F] [DecidableEq F] (P : Params) (Φ : Lepton.Flavors F)
    (D : Counterterms F) (ε : ℝ) (p : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  (1 / Complex.I) * ((extraRows Pi.table).map fun r => Table.value {P with ε} Φ (cleared D 2)
    ![] ![] ![p, -p] ![] ![] ![μ, ν] r.2).sum

variable {P : Params} {D : Ct}

theorem common_cleared (hD : BlockedBelow D leptonRep 2) : Common (cleared D 2) 3 := by
  intro f j hj
  have h := (hD.cleared f j hj).1
  rwa [rep_eq] at h

theorem ordinary_allowed (hD : BlockedBelow D leptonRep 2) :
    Allowed (ordinary P.e (cleared D 2)) := by
  intro f
  obtain ⟨_, hf, hm⟩ := hD f 0 (by decide)
  simp [ordinary, patch, OrderNine.Campaign.Charge.Change.patch, cleared, replaceAt,
    Counterterms.withLevel, hf, hm]

theorem shifted_allowed (m : ℕ) (hD : BlockedBelow D leptonRep 2) :
    Allowed (shifted m P.e (cleared D 2)) := by
  intro f
  obtain ⟨h₀, _, _⟩ := hD f 0 (by decide)
  obtain ⟨h₁, hf, hm⟩ := hD f 1 (by decide)
  simp [shifted, patch, OrderNine.Campaign.Charge.Change.patch, cleared, replaceAt,
    Counterterms.withLevel, h₀, h₁, hf, hm]

theorem extraPart_eq_blend (hD : BlockedBelow D leptonRep 2) :
    extraPart P (OrderNine.flavors P) D = blend P D 2 (pi2 P) := by
  funext ε p μ ν
  have h := cost {P with ε} (OrderNine.flavors P) (cleared D 2) (photonArgs p μ ν)
    Reduction.pi (common_cleared hD)
  have hh := distribute {P with ε} (OrderNine.flavors P) (cleared D 2) 2 0
    (twoSum {P with ε} (OrderNine.flavors P) off (photonArgs p μ ν) PiTwo.table)
    (twoSum {P with ε} (OrderNine.flavors P) (ordinary P.e (cleared D 2)) (photonArgs p μ ν)
      PiTwo.table)
    (twoSum {P with ε} (OrderNine.flavors P) (shifted 2 P.e (cleared D 2)) (photonArgs p μ ν)
      PiTwo.table)
  rw [zero_add, mul_zero, zero_add] at hh
  exact (congrArg ((1 / Complex.I) * ·) h).trans hh

/-- For a single lepton the 21 graphs have a limit `w p^μ p^ν` on the light cone. -/
theorem extra_one (hp : Regulated P) (hD : BlockedBelow D leptonRep 2) :
    ∃ w, B (extraPart P (OrderNine.flavors P) D) w := by
  rw [extraPart_eq_blend hD]
  obtain ⟨a, ha⟩ := two_light hp _ off_ok
  obtain ⟨b, hb⟩ := two_light hp _ (ordinary_allowed (P := P) hD)
  obtain ⟨c, hc⟩ := two_light hp _ (shifted_allowed (P := P) 2 hD)
  exact ⟨_, photon.add (photon.add (photon.scale _ ha) (photon.scale _ hb)) hc⟩

/-! ### Several leptons -/

variable {n : ℕ}

/-- The parameters of the theory with the one lepton `b`: `none` is the electron and `some ℓ` the
heavy lepton `ℓ`. -/
def own (P : Params) (H : Fin n → Lepton.HeavyLepton) : Option (Fin n) → Params
  | none => P
  | some ℓ =>
    { P with m := (H ℓ).m, M₁ := (H ℓ).M₁, M₂ := (H ℓ).M₂, c₁ := (H ℓ).c₁, c₂ := (H ℓ).c₂ }

/-- The flavours of the full theory, sorted by lepton. -/
def sorted : Option (Fin n) × Fields ≃ Fin 3 ⊕ Fin n × Fin 3 where
  toFun
    | (none, .inl i) => .inl i
    | (some ℓ, .inl i) => .inr (ℓ, i)
    | (_, .inr j) => j.1.elim0
  invFun
    | .inl i => (none, .inl i)
    | .inr (ℓ, i) => (some ℓ, .inl i)
  left_inv := by
    rintro ⟨_ | ℓ, i | j⟩
    · rfl
    · exact j.1.elim0
    · rfl
    · exact j.1.elim0
  right_inv := by
    rintro (i | ⟨ℓ, i⟩) <;> rfl

/-- The counterterms of the lepton `b`. -/
def share (D : Counterterms (Fin 3 ⊕ Fin n × Fin 3)) (b : Option (Fin n)) : Ct :=
  pulled D fun x => sorted (b, x)

variable {H : Fin n → Lepton.HeavyLepton} {E : Counterterms (Fin 3 ⊕ Fin n × Fin 3)}

theorem mass_sorted (b : Option (Fin n)) (x : Fields) :
    (Lepton.leptonFlavors P H).mass (sorted (b, x)) = (OrderNine.flavors (own P H b)).mass x := by
  rcases b with _ | ℓ <;> rcases x with i | j
  · rfl
  · exact j.1.elim0
  · fin_cases i <;> rfl
  · exact j.1.elim0

theorem coeff_sorted (b : Option (Fin n)) (x : Fields) :
    (Lepton.leptonFlavors P H).coeff (sorted (b, x)) = (OrderNine.flavors (own P H b)).coeff x := by
  rcases b with _ | ℓ <;> rcases x with i | j
  · rfl
  · exact j.1.elim0
  · fin_cases i <;> rfl
  · exact j.1.elim0

theorem rep_sorted (b : Option (Fin n)) (x : Fields) :
    leptonRep (sorted (b, x)) = sorted (b, leptonRep x) := by
  rcases b with _ | ℓ <;> rcases x with i | j
  · rfl
  · exact j.1.elim0
  · rfl
  · exact j.1.elim0

theorem share_blocked {l : ℕ} (hD : BlockedBelow E leptonRep l) (b : Option (Fin n)) :
    BlockedBelow (share E b) leptonRep l := by
  intro x k hk
  have h := hD (sorted (b, x)) k hk
  rw [rep_sorted] at h
  exact h

theorem share_cleared (b : Option (Fin n)) (l : ℕ) :
    pulled (cleared E l) (fun x => sorted (b, x)) = cleared (share E b) l := by
  rcases b with _ | ℓ <;> rfl

theorem amplitude_own (b : Option (Fin n)) (ε : ℝ) (D : Ct) {na N : ℕ}
    {κ : Fin N → Wick.VertexKind} (C : Contraction 0 na κ) (g : Grading κ)
    (pIn : Fin 0 → Fin 4 → ℝ) (kIn : Fin na → Fin 4 → ℝ) (k : Line C → Fin 4 → ℝ)
    (αOut βIn : Fin 0 → Fin 4) (μ : Fin na → Fin 4) :
    Graded.regulatedAmplitude {P with ε} (OrderNine.flavors (own P H b)) D C g pIn kIn k
        αOut βIn μ =
      Graded.regulatedAmplitude {own P H b with ε} (OrderNine.flavors (own P H b)) D C g
        pIn kIn k αOut βIn μ := by
  rcases b with _ | ℓ <;> rfl

/-- Each of the 21 graphs has a single fermion loop. -/
theorem extra_oneLoop : ∀ r ∈ extraRows Pi.table, OnOneLoop r.2.rep := by decide +kernel

theorem regulated_own (hA : Admissible P (Lepton.leptonFlavors P H) leptonRep) (he : P.e ≠ 0)
    (hM₁ : P.m < P.M₁) (hM₂ : P.m < P.M₂) (hH : ∀ ℓ, 0 < (H ℓ).m)
    (hH₁ : ∀ ℓ, (H ℓ).m < (H ℓ).M₁) (hH₂ : ∀ ℓ, (H ℓ).m < (H ℓ).M₂)
    (h0 : 1 + P.c₁ + P.c₂ = 0) (h2 : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0)
    (hH0 : ∀ ℓ, 1 + (H ℓ).c₁ + (H ℓ).c₂ = 0)
    (hH2 : ∀ ℓ, (H ℓ).m ^ 2 + (H ℓ).c₁ * (H ℓ).M₁ ^ 2 + (H ℓ).c₂ * (H ℓ).M₂ ^ 2 = 0)
    (b : Option (Fin n)) : Regulated (own P H b) := by
  rcases b with _ | ℓ
  · exact ⟨he, hA.electron_pos, hA.photon_pos, hA.cutoff_pos, hM₁, hM₂, h0, h2⟩
  · exact ⟨he, hH ℓ, hA.photon_pos, hA.cutoff_pos, hH₁ ℓ, hH₂ ℓ, hH0 ℓ, hH2 ℓ⟩

theorem admissible_one (hp : Regulated P) : Admissible P (OrderNine.flavors P) leptonRep :=
  admissible_leptonFlavors hp.hm hp.hγ hp.hΛ hp.h₁ hp.h₂ (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0) hp.ha hp.hb (fun j => j.elim0) (fun j => j.elim0)

theorem value_split (hp : ∀ b, Regulated (own P H b)) (hD : BlockedBelow E leptonRep 2)
    {r : Row 0 2 6} (hr : r ∈ extraRows Pi.table) {ε : ℝ} (hε : 0 < ε) {p : Fin 4 → ℝ}
    (hn : dot p p = 0) (μ ν : Fin 4) :
    Table.value {P with ε} (Lepton.leptonFlavors P H) (cleared E 2) ![] ![] ![p, -p] ![] ![]
      ![μ, ν] r.2 =
    ∑ b, Table.value {own P H b with ε} (OrderNine.flavors (own P H b)) (cleared (share E b) 2)
      ![] ![] ![p, -p] ![] ![] ![μ, ν] r.2 := by
  unfold Table.value
  rw [← Finset.mul_sum]
  congr 1
  have hi (b : Option (Fin n)) : jointEnergyFirstIntegrable (loopCount r.2.rep)
      (VertexReduction.density {own P H b with ε} (OrderNine.flavors (own P H b))
        (cleared (share E b) 2) r.2.rep r.2.grad ![] ![] ![p, -p] ![] ![] ![μ, ν]) := by
    obtain ⟨G, hG⟩ := photon_passage (admissible_one (hp b)) r.2.irreducible
      (((share_blocked hD b).cleared).blocked (C := r.2.rep) (Φ := OrderNine.flavors (own P H b))
        (by rw [r.2.degree]; decide)) (p := p)
      (by rw [hn]; exact neg_neg_of_pos (sq_pos_of_pos (radius_pos (hp b)))) μ ν
    exact (hG.real ε hε).1
  have hs := QED.GradedProof.SE2.jointEnergyFirstIntegral_sum Finset.univ (fun _ => (1 : ℂ)) _
    fun b _ => hi b
  simp only [one_mul] at hs
  refine Eq.trans ?_ hs
  unfold Graded.contractionValue
  congr 1
  funext ℓ
  rw [regulatedAmplitude_split (e := sorted) (Ψ := fun b => OrderNine.flavors (own P H b))
    (extra_oneLoop r hr) mass_sorted coeff_sorted, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [share_cleared, amplitude_own]
  rfl

theorem extra_split (hp : ∀ b, Regulated (own P H b)) (hD : BlockedBelow E leptonRep 2)
    {ε : ℝ} (hε : 0 < ε) {p : Fin 4 → ℝ} (hn : dot p p = 0) (μ ν : Fin 4) :
    extraPart P (Lepton.leptonFlavors P H) E ε p μ ν =
      ∑ b, extraPart (own P H b) (OrderNine.flavors (own P H b)) (share E b) ε p μ ν := by
  unfold extraPart
  rw [← Finset.mul_sum, List.map_congr_left fun r hr => value_split hp hD hr hε hn μ ν]
  congr 1
  generalize extraRows Pi.table = L
  induction L with
  | nil => simp
  | cons r L ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- **On the light cone the 21 graphs have a limit `w p^μ p^ν`, for any number of leptons.** In
particular the limit at `p = 0` is zero. -/
theorem extra_limit (hp : ∀ b, Regulated (own P H b)) (hD : BlockedBelow E leptonRep 2) :
    ∃ w, B (extraPart P (Lepton.leptonFlavors P H) E) w := by
  choose w hw using fun b => extra_one (hp b) (share_blocked hD b)
  refine ⟨∑ b, w b, fun p hn μ ν => ?_⟩
  have h := tendsto_finsetSum Finset.univ fun b _ => hw b p hn μ ν
  have he : (((∑ b, w b) * (p μ * p ν) : ℝ) : ℂ) = ∑ b, ((w b * (p μ * p ν) : ℝ) : ℂ) := by
    rw [Finset.sum_mul, Complex.ofReal_sum]
  rw [he]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (extra_split hp hD hε hn μ ν).symm

end

end QED.LeptonFamilies

end
