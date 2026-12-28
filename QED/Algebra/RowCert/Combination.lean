/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Limit
public import QED.Algebra.RowCert.Reduces
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# Certificates by rows for combinations of values

A certificate whose blocks are a combination `b` of labels and combinations `S i`, each with the
number of a polynomial. The combinations may be divided among the pieces of the certificate.

* `CombOk`: the conditions; the first one, `Reduces`, is what the finite checks of the rows prove;
* `CombOk.tendsto`: if the common denominator has at `y = 0` a zero of the order `ρ`, the values
  have there a pole of the order `p` at most, and `ρ + κ + p < E`, then `b / y ^ κ` is the
  combination of the `S i / y ^ κ`, up to a term that tends to zero.
-/

@[expose] public section

namespace QED.Algebra.RowCert

open Filter Topology Asymptotics Polynomial

variable {Ω : Type*} {l : Filter Ω} {I : Ω → ℕ → ℂ} {x y : Ω → ℂ} {N : ℕ}

/-- The blocks of one piece of a certificate. -/
def blocksOf (g₀ : ℕ) (b : Side) (g : Fin N → ℕ) (S : Fin N → Side) : List (ℕ × Side) :=
  (g₀, b) :: List.ofFn fun i => (g i, S i)

theorem sidesVal_blocksOf (P : Box) (I : ℕ → ℂ) (x y : ℂ) (g₀ : ℕ) (b : Side)
    (g : Fin N → ℕ) (S : Fin N → Side) : sidesVal P I x y (blocksOf g₀ b g S) =
      ev x y (P.pol g₀) * sideVal I x y b + ∑ i, ev x y (P.pol (g i)) * sideVal I x y (S i) := by
  simp only [sidesVal, blocksOf, List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn]
  rfl

/-- A combination that is divided among the pieces, in any order. -/
theorem sum_sideVal {I : ℕ → ℂ} {x y : ℂ} {b : Side} {f : ℕ → Side} {m : ℕ}
    (h : ((List.range m).flatMap f).Perm b) :
    ∑ i ∈ Finset.range m, sideVal I x y (f i) = sideVal I x y b := by
  have h1 : sideVal I x y b = sideVal I x y ((List.range m).flatMap f) :=
    ((h.map _).sum_eq).symm
  rw [h1]
  clear h h1
  induction m with
  | zero => simp [sideVal]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.flatMap_append]
    simp [sideVal]

/-- **The conditions of one certificate.** `checks` is what the finite checks of the rows prove,
for example by `Checks.reduces`; the other conditions are finite checks. `ρ` is the order of the
zero of the common denominator at `d = 4`, and `κ` the power of `d - 4` by which the relation is
divided afterwards. -/
structure CombOk (P : Box) (Q : Sys) (G : ℕ → Prop) (g₀ : ℕ) (b : Side)
    (g : Fin N → ℕ) (S : Fin N → Side) (bp : ℕ → Side) (Sp : ℕ → Fin N → Side)
    (m ρ κ p : ℕ) : Prop where
  checks : Reduces P Q (fun i => blocksOf g₀ (bp i) g (Sp i)) m
  fits : Q.FitsAt P G
  splitB : ((List.range m).flatMap bp).Perm b
  splitS : ∀ j, ((List.range m).flatMap fun i => Sp i j).Perm (S j)
  blocks : ∀ i < m, ∀ c ∈ blocksOf g₀ (bp i) g (Sp i), ∀ u ∈ c.2, G u.1
  low : P.low ρ g₀ = true
  order : ρ + κ + p < P.E

/-- **One relation with a small remainder**, for a remainder whose labels satisfy `C`. The bound
`y ^ (-p)` is needed only for these labels. If they are bounded, `p = 0`, and the reduction is
needed only up to an order larger than `ρ + κ`. -/
theorem tendsto_of_reducesIn {P : Box} {Q : Sys} {G C : ℕ → Prop} {g₀ : ℕ} {b : Side}
    {g : Fin N → ℕ} {S : Fin N → Side} {bp : ℕ → Side} {Sp : ℕ → Fin N → Side} {m : ℕ}
    {ρ κ p : ℕ} (checks : ReducesIn P Q C (fun i => blocksOf g₀ (bp i) g (Sp i)) m)
    (fits : Q.FitsAt P G) (splitB : ((List.range m).flatMap bp).Perm b)
    (splitS : ∀ j, ((List.range m).flatMap fun i => Sp i j).Perm (S j))
    (blocks : ∀ i < m, ∀ c ∈ blocksOf g₀ (bp i) g (Sp i), ∀ u ∈ c.2, G u.1)
    (low : P.low ρ g₀ = true) (order : ρ + κ + p < P.E)
    (hS : ∀ᶠ ω in l, Q.Sound G (I ω) (x ω) (y ω)) {x₀ : ℂ} (hx : Tendsto x l (𝓝 x₀))
    (hy : Tendsto y l (𝓝 0)) (h0 : ∀ᶠ ω in l, y ω ≠ 0)
    (hp : ∀ L, C L → (fun ω => I ω L) =O[l] fun ω => (y ω)⁻¹ ^ p)
    (hq : ((P.pol g₀).coeff ρ).eval₂ (Int.castRingHom ℂ) x₀ ≠ 0) :
    Tendsto (fun ω => (sideVal (I ω) (x ω) (y ω) b + ∑ i, ev (x ω) (y ω) (P.pol (g i)) /
      ev (x ω) (y ω) (P.pol g₀) * sideVal (I ω) (x ω) (y ω) (S i)) / y ω ^ κ) l (𝓝 0) := by
  obtain ⟨f, h1, h2⟩ := checks G fits blocks
  have hev (ω : Ω) : ev (x ω) (y ω) (P.pol g₀ * X ^ κ) = ev (x ω) (y ω) (P.pol g₀) * y ω ^ κ := by
    rw [map_mul, map_pow, show ev (x ω) (y ω) X = y ω from ev_py _ _]
  have hne : ∀ᶠ ω in l, ev (x ω) (y ω) (P.pol g₀) ≠ 0 := by
    filter_upwards [(pow_isBigO_ev (P.low_sound low) hq hx hy).eq_zero_imp, h0] with ω h3 h4 h5
    exact pow_ne_zero ρ h4 (h3 h5)
  have key := tendsto_sub_div (I := I) (f := f) (q := P.pol g₀ * X ^ κ) (r := ρ + κ) (p := p)
    (E := P.E) (w := fun ω => sideVal (I ω) (x ω) (y ω) b / y ω ^ κ)
    (S := fun ω => -∑ i, ev (x ω) (y ω) (P.pol (g i)) * sideVal (I ω) (x ω) (y ω) (S i))
    (fun j hj => by
      rw [coeff_mul_X_pow']
      split_ifs with h3
      · exact P.low_sound low _ (by omega)
      · rfl) (by rwa [coeff_mul_X_pow]) order hx hy h0
    (fun M hM => hp M (h1 M hM)) (by
      filter_upwards [hS, h0] with ω h3 h4
      have h5 := h2 _ _ _ h3
      have h6 : ∑ i ∈ Finset.range m, sidesVal P (I ω) (x ω) (y ω) (blocksOf g₀ (bp i) g (Sp i)) =
          ev (x ω) (y ω) (P.pol g₀) * sideVal (I ω) (x ω) (y ω) b +
            ∑ j, ev (x ω) (y ω) (P.pol (g j)) * sideVal (I ω) (x ω) (y ω) (S j) := by
        simp only [sidesVal_blocksOf, Finset.sum_add_distrib]
        rw [← Finset.mul_sum, sum_sideVal splitB, Finset.sum_comm]
        simp only [← Finset.mul_sum, sum_sideVal (splitS _)]
      rw [h6] at h5
      rw [← h5, hev]
      field_simp
      ring)
  refine key.congr' ?_
  filter_upwards [h0, hne] with ω h3 h4
  rw [hev, add_div, neg_div, sub_neg_eq_add, Finset.sum_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

/-- **One relation with a small remainder**: `b / y ^ κ` is a combination of the functions
`S i / y ^ κ`, up to a remainder that tends to zero. -/
theorem CombOk.tendsto {P : Box} {Q : Sys} {G : ℕ → Prop} {g₀ : ℕ} {b : Side}
    {g : Fin N → ℕ} {S : Fin N → Side} {bp : ℕ → Side} {Sp : ℕ → Fin N → Side} {m : ℕ}
    {ρ κ p : ℕ} (h : CombOk P Q G g₀ b g S bp Sp m ρ κ p)
    (hS : ∀ᶠ ω in l, Q.Sound G (I ω) (x ω) (y ω)) {x₀ : ℂ} (hx : Tendsto x l (𝓝 x₀))
    (hy : Tendsto y l (𝓝 0)) (h0 : ∀ᶠ ω in l, y ω ≠ 0)
    (hp : ∀ L, RemS Q (fun i => blocksOf g₀ (bp i) g (Sp i)) m L →
      (fun ω => I ω L) =O[l] fun ω => (y ω)⁻¹ ^ p)
    (hq : ((P.pol g₀).coeff ρ).eval₂ (Int.castRingHom ℂ) x₀ ≠ 0) :
    Tendsto (fun ω => (sideVal (I ω) (x ω) (y ω) b + ∑ i, ev (x ω) (y ω) (P.pol (g i)) /
      ev (x ω) (y ω) (P.pol g₀) * sideVal (I ω) (x ω) (y ω) (S i)) / y ω ^ κ) l (𝓝 0) :=
  tendsto_of_reducesIn h.checks h.fits h.splitB h.splitS h.blocks h.low h.order hS hx hy h0 hp hq

end QED.Algebra.RowCert
