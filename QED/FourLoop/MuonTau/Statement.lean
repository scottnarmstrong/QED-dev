module

public import QED.Frozen.FourLoop.MuonTau.IsSingle
public import QED.Frozen.FourLoop.MuonTau.IsMixed
public import QED.Frozen.ThreeLoop.IsOrderSevenPauliLimit

-- Comparison predicates and non-vacuity checks.
public import QED.Frozen.FourLoop.IsOrderNineLimit
public import QED.Frozen.FourLoop.IsOrderNineShareLimit
import QED.Frozen.Lepton.ExistsHeavyLeptonRegulators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open QED.WickModel (Params Contraction IsOnePI)

namespace QED.FourLoop.MuonTau

/-!
The definitions `Family`, `Family.select`, `IsGroupLimit`, `IsSingle` and `IsMixed` and the thirteen
theorems are frozen in `QED/Frozen/FourLoop/MuonTau`. For each fixed ratio (pair), the witness `A`
is common to all charges and mass scales. Testing every real `B` by an equivalence asserts existence
(`B := A`) and excludes competing values even outside the interval. Single-species rows quantify over
their entire axis of the rectangle. The theorems are proved together, as the fields of `Statements`.
-/

/-! ### Sanity checks, independent of the theorems -/

namespace Checks

/-- At n = 0, for any candidate A, these are precisely the four frozen
electron predicates. The right hand side spells out the selections anew. -/
theorem electron_iff (G : Family) (A : ℝ) :
    (∀ P₀ : Params, P₀.e ≠ 0 → 0 < P₀.m → IsGroupLimit G P₀ ![] A) ↔
    match G with
    | .Ia => IsOrderNineLimit (fun C _ => VPChain.IsVPChain 3 C) A
    | .Ib => IsOrderNineLimit (fun C g => IsSetIb C g) A
    | .IIa => IsOrderNineShareLimit (fun C g => IsSetIIa C g ∨ IsLevelTwoInsertion C g)
        (fun P D s => Shares.IsTwoLoopVPShareOnShell P (electronFlavors P) D s) A
    | .IIc => IsOrderNineShareLimit (fun C g => IsSetIIc C g ∨ IsLevelTwoInsertion C g)
        (fun P D s => Shares.IsVPChainTwoShareOnShell P (electronFlavors P) D s) A := by
  have empty (P : Params) (H : Fin 0 → Lepton.HeavyLepton) :
      Lepton.leptonFlavors P H = electronFlavors P :=
    congrArg (Lepton.leptonFlavors P) (Subsingleton.elim H Fin.elim0)
  cases G <;> simp only [IsGroupLimit, empty, Fin.forall_fin_zero, forall_const] <;> rfl

/-- The electron and a block with identical masses and regulators have
identical masses and weights entry by entry. The open line stays an electron. -/
theorem equal_blocks (P : Params) {n : ℕ} (ℓ : Fin n) (i : Fin 3) :
    let Φ := Lepton.leptonFlavors P
      (fun _ : Fin n => ⟨P.m, P.M₁, P.M₂, P.c₁, P.c₂⟩)
    Φ.openLine = .inl 0 ∧ Φ.mass (.inr (ℓ, i)) = Φ.mass (.inl i) ∧
      Φ.coeff (.inr (ℓ, i)) = Φ.coeff (.inl i) := by
  exact ⟨rfl, rfl, rfl⟩

/-- A term of weight x whose expanded subgraphs use the indicated heavy
species contributes exactly once to the corresponding column. -/
theorem support (μ τ : Prop) [Decidable μ] [Decidable τ] (x : ℝ) :
    let E := if ¬μ ∧ ¬τ then x else 0
    let M := if ¬τ then x else 0
    let T := if ¬μ then x else 0
    M - E = (if μ ∧ ¬τ then x else 0) ∧
    T - E = (if τ ∧ ¬μ then x else 0) ∧
    x - M - T + E = (if μ ∧ τ then x else 0) := by
  by_cases hμ : μ <;> by_cases hτ : τ <;> simp [hμ, hτ]

/-- Algebra of the three columns for any fixed four group values. -/
theorem columns (E M T U : ℝ) :
    (M - E) + (T - E) + (U - M - T + E) = U - E := by ring

/-- Ordered physical loop labels, 0 for e, 1 for μ, 2 for τ.
Return the counts for μ alone, τ alone and both, in that order. -/
def counts (k : ℕ) : ℕ × ℕ × ℕ :=
  let words := (Finset.univ : Finset (Fin k → Fin 3))
  let has := fun (w : Fin k → Fin 3) (f : Fin 3) => ∃ i, w i = f
  ((words.filter fun w => has w 1 ∧ ¬has w 2).card,
   (words.filter fun w => has w 2 ∧ ¬has w 1).card,
   (words.filter fun w => has w 1 ∧ has w 2).card)

/-- Enumeration per bare graph, in increasing number of cycles. -/
theorem per_graph :
    counts 1 = (1, 1, 0) ∧ counts 2 = (3, 3, 2) ∧ counts 3 = (7, 7, 12) := by
  decide +kernel

/-- Weight the enumerated words by the frozen bare diagram counts in
the order I(a), I(b), II(a), II(c). -/
theorem assignments :
    1 • counts 3 + 6 • counts 2 + 36 • counts 1 + 12 • counts 2 = (97, 97, 48) ∧
    97 + 97 + 48 = (242 : ℕ) := by
  rw [per_graph.1, per_graph.2.1, per_graph.2.2]
  decide

/-- Equal-mass multiplicities at the label-sum level. E denotes the
electron value of the entire group, already summed over bare shapes. -/
theorem equal_mass_factors (E : ℝ) :
    let C := fun (k r : ℕ) => ∑ _ : Fin k → Fin r, E
    let single := fun k => C k 2 - C k 1
    let both := fun k => C k 3 - C k 2 - C k 2 + C k 1
    single 3 = 7 * E ∧ both 3 = 12 * E ∧
    single 2 = 3 * E ∧ both 2 = 2 * E ∧
    single 1 = E ∧ both 1 = 0 := by
  simp
  repeat' first | constructor | ring

/-- Every pair in the measured rectangle is realized at each electron mass. -/
theorem physical_masses {m yμ yτ : ℝ} (hm : 0 < m)
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ mμ mτ : ℝ, m < mμ ∧ m < mτ ∧ m / mμ = yμ ∧ m / mτ = yτ := by
  have heavier {y : ℝ} (hy : 0 < y) (hy' : y < 1) : m < m / y :=
    (lt_div_iff₀ hy).2 (mul_lt_of_lt_one_right hm hy')
  exact ⟨m / yμ, m / yτ,
    heavier (lt_of_lt_of_le (by norm_num) hμ.1) (lt_of_le_of_lt hμ.2 (by norm_num)),
    heavier (lt_of_lt_of_le (by norm_num) hτ.1) (lt_of_le_of_lt hτ.2 (by norm_num)),
    div_div_cancel₀ hm.ne', div_div_cancel₀ hm.ne'⟩

/-- One PV block above any common threshold. The imported theorem also
supplies the independent arrays for the heavy blocks. -/
theorem pv_pair (m RM : ℝ) :
    ∃ M₁ M₂ c₁ c₂ : ℝ, m < M₁ ∧ m < M₂ ∧ RM < M₁ ∧ RM < M₂ ∧
       1 + c₁ + c₂ = 0 ∧ m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 := by
  obtain ⟨a, b, c, d, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    Lepton.exists_heavyLepton_regulators (fun _ : Fin 1 => m) RM
  exact ⟨a 0, b 0, c 0, d 0, h₁ 0, h₂ 0, h₃ 0, h₄ 0, h₅ 0, h₆ 0⟩

/-- Every positive transfer window contains a future on-shell pair. -/
theorem transfer {m q₀ : ℝ} (hm : 0 < m) (hq : 0 < q₀) :
    ∃ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -m ^ 2 ∧ Minkowski.dot p p = -m ^ 2 ∧
      0 < p' 0 ∧ 0 < p 0 ∧ 0 < Minkowski.dot (p' - p) (p' - p) ∧
      Minkowski.dot (p' - p) (p' - p) < q₀ := by
  let t := Real.sqrt (q₀ / 8)
  let E := Real.sqrt (m ^ 2 + t ^ 2)
  have ht : t ^ 2 = q₀ / 8 := Real.sq_sqrt (by positivity)
  have hE : E ^ 2 = m ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hp : 0 < E := by unfold E; positivity
  refine ⟨![E, t, 0, 0], ![E, -t, 0, 0], ?_, ?_, hp, hp, ?_, ?_⟩ <;>
    simp only [Minkowski.dot_eq, Pi.sub_apply, Matrix.cons_val] <;> nlinarith

end Checks

end QED.FourLoop.MuonTau
end
