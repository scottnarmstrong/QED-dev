module

public import QED.Frozen.ThreeLoop.IsOrderSevenPauliLimit
public import QED.Frozen.FourLoop.IsSetIb
public import QED.Frozen.FourLoop.IsSetIIa
public import QED.Frozen.FourLoop.IsSetIIc
public import QED.Frozen.FourLoop.IsLevelTwoInsertion
public import QED.Frozen.FourLoop.IsTwoLoopVPShareOnShell
public import QED.Frozen.FourLoop.IsVPChainTwoShareOnShell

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

/-- The four groups in this subtotal. -/
inductive Family where
  | Ia | Ib | IIa | IIc

/-- The frozen selections, including the five open-line insertions in each group II
sum. Their level-two triples are fixed separately below. -/
def Family.select (G : Family) {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  IsOnePI C ∧
    match G with
    | .Ia  => VPChain.IsVPChain 3 C
    | .Ib  => IsSetIb C g
    | .IIa => IsSetIIa C g ∨ IsLevelTwoInsertion C g
    | .IIc => IsSetIIc C g ∨ IsLevelTwoInsertion C g

/-- At fixed charge and masses, A is the coefficient of (α/π)^4 for the whole
group in the theory with heavy mass vector mH. Each occurrence includes the
electron. The two group-II shares use the same flavours as the vertex. -/
def IsGroupLimit (G : Family) {n : ℕ} (P₀ : Params) (mH : Fin n → ℝ) (A : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∀ MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ, (∀ ℓ, mH ℓ < MH₁ ℓ) → (∀ ℓ, mH ℓ < MH₂ ℓ) →
        (∀ ℓ, RM < MH₁ ℓ) → (∀ ℓ, RM < MH₂ ℓ) → (∀ ℓ, 1 + cH₁ ℓ + cH₂ ℓ = 0) →
        (∀ ℓ, mH ℓ ^ 2 + cH₁ ℓ * MH₁ ℓ ^ 2 + cH₂ ℓ * MH₂ ℓ ^ 2 = 0) →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        ∀ P : Params, P = { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ } →
        let Φ := Lepton.leptonFlavors P fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩
        (∃ D, Graded.IsRenormalizedThrough P Φ D Graded.leptonRep 2) ∧
        ∀ D, Graded.IsRenormalizedThrough P Φ D Graded.leptonRep 2 →
          let test (D' : Graded.Counterterms (Fin 3 ⊕ Fin n × Fin 3)) : Prop :=
            ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
              Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
              0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
              (∃ V, Graded.IsFamilyVertexLimit P Φ D' G.select 9 p' p V) ∧
              ∀ V, Graded.IsFamilyVertexLimit P Φ D' G.select 9 p' p V →
                (∃ F : ℂ × ℂ, OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
                ∀ F : ℂ × ℂ, OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                  ‖256 * (Real.pi : ℂ) ^ 8 * F.2 / (P₀.e : ℂ) ^ 8 - (A : ℂ)‖ < η
          let withShare (S : ℝ × ℝ × ℝ → Prop) : Prop :=
            (∃ s, S s) ∧ ∀ s, S s → test (D.withLevel 2 (fun _ => s) (D.d₃ 2))
          match G with
          | .Ia | .Ib => test D
          | .IIa => withShare (Shares.IsTwoLoopVPShareOnShell P Φ D)
          | .IIc => withShare (Shares.IsVPChainTwoShareOnShell P Φ D)

/-- At least one loop of h, with electrons allowed and no other heavy species.
Both on-shell limits are required, including the one with no heavy leptons. -/
def IsSingle (G : Family) (P₀ : Params) (mh A : ℝ) : Prop :=
  ∃ E H : ℝ, IsGroupLimit G P₀ ![] E ∧ IsGroupLimit G P₀ ![mh] H ∧ A = H - E

/-- At least one muon and at least one tau loop. Recompute the counterterms
and, where applicable, the share in each of the four theories. -/
def IsMixed (G : Family) (P₀ : Params) (mμ mτ A : ℝ) : Prop :=
  ∃ E M T U : ℝ,
    IsGroupLimit G P₀ ![] E ∧ IsGroupLimit G P₀ ![mμ] M ∧
    IsGroupLimit G P₀ ![mτ] T ∧ IsGroupLimit G P₀ ![mμ, mτ] U ∧
    A = U - M - T + E

/-!
For each fixed ratio (pair), the witness A is common to all charges and mass
scales. Testing every real B by an equivalence asserts existence (B := A)
and excludes competing values even outside the interval. Single-species
rows quantify over their entire axis of the rectangle.

The nonzero output intervals have rational endpoints for
review. The target widths round up the widths from ../values/values.py box.
All widths are full widths in coefficient units unless otherwise marked.
No proposed bound is an input to another statement.
-/

/-
These are the thirteen theorem signatures. Their propositions are compiled
as the fields of Statements in Targets. The construction in Assembly takes
the remaining proof obligations as explicit arguments.

/-! ### I(a) -/

-- Width ≤ 2.1e-14.
theorem Ia_muon {yμ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181) :
    ∃ A ∈ Set.Ioo (2.264474347e-7 : ℝ) 2.264474556e-7,
      ∀ (P₀ : Params) (mμ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ →
        ∀ B : ℝ, IsSingle .Ia P₀ mμ B ↔ B = A

-- Width ≤ 2.2e-13.
theorem Ia_tau {yτ : ℝ}
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (8.0232e-10 : ℝ) 8.0254e-10,
      ∀ (P₀ : Params) (mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mτ = yτ →
        ∀ B : ℝ, IsSingle .Ia P₀ mτ B ↔ B = A

-- Width ≤ 3.2e-16.
theorem Ia_both {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (1.199341e-12 : ℝ) 1.199660e-12,
      ∀ (P₀ : Params) (mμ mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ → P₀.m / mτ = yτ →
        ∀ B : ℝ, IsMixed .Ia P₀ mμ mτ B ↔ B = A

/-! ### I(b) -/

-- Width ≤ 1.6e-13.
theorem Ib_muon {yμ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181) :
    ∃ A ∈ Set.Ioo (0.00000170415318 : ℝ) 0.00000170415334,
      ∀ (P₀ : Params) (mμ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ →
        ∀ B : ℝ, IsSingle .Ib P₀ mμ B ↔ B = A

-- Width ≤ 1.6e-12.
theorem Ib_tau {yτ : ℝ}
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (6.02822e-9 : ℝ) 6.02982e-9,
      ∀ (P₀ : Params) (mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mτ = yτ →
        ∀ B : ℝ, IsSingle .Ib P₀ mτ B ↔ B = A

-- Width ≤ 3.8e-16.
theorem Ib_both {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (1.40972e-12 : ℝ) 1.41010e-12,
      ∀ (P₀ : Params) (mμ mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ → P₀.m / mτ = yτ →
        ∀ B : ℝ, IsMixed .Ib P₀ mμ mτ B ↔ B = A

/-! ### II(a) -/

-- Width ≤ 7.2e-12.
theorem IIa_muon {yμ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181) :
    ∃ A ∈ Set.Ioo (-0.00008645051961 : ℝ) (-0.00008645051242),
      ∀ (P₀ : Params) (mμ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ →
        ∀ B : ℝ, IsSingle .IIa P₀ mμ B ↔ B = A

-- Width ≤ 1.2e-10.
theorem IIa_tau {yτ : ℝ}
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (-4.56716e-7 : ℝ) (-4.56600e-7),
      ∀ (P₀ : Params) (mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mτ = yτ →
        ∀ B : ℝ, IsSingle .IIa P₀ mτ B ↔ B = A

-- Exact singleton [0, 0]. One closed cycle cannot carry both species.
theorem IIa_both {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∀ (P₀ : Params) (mμ mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ → P₀.m / mτ = yτ →
      ∀ B : ℝ, IsMixed .IIa P₀ mμ mτ B ↔ B = 0

/-! ### II(c) -/

-- Width ≤ 7.3e-12.
theorem IIc_muon {yμ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181) :
    ∃ A ∈ Set.Ioo (-0.00009510125070 : ℝ) (-0.00009510124343),
      ∀ (P₀ : Params) (mμ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ →
        ∀ B : ℝ, IsSingle .IIc P₀ mμ B ↔ B = A

-- Width ≤ 1.7e-10.
theorem IIc_tau {yτ : ℝ}
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (-7.17758e-7 : ℝ) (-7.17588e-7),
      ∀ (P₀ : Params) (mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mτ = yτ →
        ∀ B : ℝ, IsSingle .IIc P₀ mτ B ↔ B = A

-- Width ≤ 2.4e-11.
theorem IIc_both {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (-1.18849e-7 : ℝ) (-1.18825e-7),
      ∀ (P₀ : Params) (mμ mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ → P₀.m / mτ = yτ →
        ∀ B : ℝ, IsMixed .IIc P₀ mμ mτ B ↔ B = A

/-! ### Signed subtotal and optional three-loop comparison -/

/-- Signed subtotal in units of the electron anomaly. Apply the conversion
at each inverse coupling in the frozen one-loop CODATA 2022 interval, including
137.035999177. The model coefficients are normalized at arbitrary nonzero e.
Width ≤ 1e-20 in a_e. -/
theorem subtotal_ae {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∀ aInv ∈ Set.Icc (137.035999156 : ℝ) 137.035999198,
      ∃ Δ ∈ Set.Ioo (-5.266460e-15 : ℝ) (-5.266450e-15),
        ∀ (P₀ : Params) (mμ mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ → P₀.m / mτ = yτ →
          ∀ d : ℝ, (∃ μOnly τOnly both : Family → ℝ,
            (∀ G, IsSingle G P₀ mμ (μOnly G) ∧ IsSingle G P₀ mτ (τOnly G) ∧
              IsMixed G P₀ mμ mτ (both G)) ∧
            let row := fun G => μOnly G + τOnly G + both G
            d = (1 / (aInv * Real.pi)) ^ 4 *
              (row .Ia + row .Ib + row .IIa + row .IIc)) ↔ d = Δ
-/

/-! ### Sanity checks, independent of the draft theorems -/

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
