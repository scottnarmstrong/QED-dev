/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowEndLimit
public import QED.FourLoop.Passage.RowJump
public import QED.FourLoop.Passage.RowStoredEnds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two ends of a row with a bounded residual

The first leg of a row begins at the centre `C / Q` of its blocks, and the last leg ends at
infinity. The residual of the row is bounded, so its product with the functions has a limit at both
ends (`Legs.exists_right`, `Legs.exists_atTop`). The tests of this file give the values of the
limits. A function may be a constant plus a function with a rate, and the logarithms in front of
the constants are not tested.

* `FinCon`, `FarCon`: the finite conditions of the first and of the last leg;
* `FinCon.limit`, `FarCon.limit`: the limits, if they exist;
* `Stored.limit_first`, `Stored.limit_last`: the same for a stored row;
* `Stored.abs_sub_le_ends`: **the comparison of both ends**: the two sums of the constants with
  their weights differ at most by the sum of the errors.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset Matrix Filter Topology

noncomputable section

variable {S : List Col} {N C R Q M d : ℕ} {Xs : List Further} {σ τ : ℕ → Size} {con : ℕ → Bool}

/-- The conditions of the first end, for the blocks `Bs` of the first leg, which have the same
centre and radius. The functions with `con j = true` have a constant term. -/
structure FinCon (Bs : List (Block × EndData)) (S : List Col) (N C R Q M d : ℕ)
    (Xs : List Further) (σ τ : ℕ → Size) (con : ℕ → Bool) : Prop where
  ok : ∀ B ∈ Bs, B.1.FinOk S (fun _ : Fin N => 0) ∧ B.1.L.C = C ∧ B.1.L.R = R ∧ B.1.L.Q = Q
  deg : furtherDeg Xs d = true
  test : ∀ B ∈ Bs, (B.1.finEnd B.2.den B.2.w B.2.coef).test (fun l => cvFin C R Q l d) Xs σ τ N M 0
    (Q ^ d) = true
  cons : ∀ B ∈ Bs, (B.1.finEnd B.2.den B.2.w B.2.coef).conTest σ con (M + 0) N = true
  first : ∃ m₁ m₂, sumTest S m₁ m₂ = true ∧ ∀ B ∈ Bs, B.1.finFirst S m₁
    ((B.1.finEnd B.2.den B.2.w B.2.coef).tgtC (fun l => cvFin C R Q l d) Xs σ con (M + 0)
      (Q ^ d)) = true

/-- The conditions at infinity, for the blocks `Bs` of the last leg. -/
structure FarCon (Bs : List ((Block × ℕ) × EndData)) (S : List Col) (N R Q M d : ℕ)
    (Xs : List Further) (σ τ : ℕ → Size) (con : ℕ → Bool) : Prop where
  ok : ∀ B ∈ Bs, B.1.1.FarOk S (fun _ : Fin N => 0) ∧ B.1.1.L.R = R ∧ B.1.1.L.Q = Q
  deg : furtherDeg Xs d = true
  test : ∀ B ∈ Bs, (B.1.1.farEnd B.2.den B.2.w B.2.coef).test (fun l => cvFar R Q l d) Xs σ τ N M d
    (R ^ d) = true
  cons : ∀ B ∈ Bs, (B.1.1.farEnd B.2.den B.2.w B.2.coef).conTest σ con (M + d) N = true
  first : ∃ m₁ m₂, sumTest S m₁ m₂ = true ∧ ∀ B ∈ Bs, B.1.1.farFirst S m₁
    ((B.1.1.farEnd B.2.den B.2.w B.2.coef).tgtC (fun l => cvFar R Q l d) Xs σ con (M + d)
      (R ^ d)) = true

/-- The weight of the constant `j` at the first point. -/
def finCon (Bs : List (Block × EndData)) (C R Q M d : ℕ) (Xs : List Further) (σ : ℕ → Size)
    (con : ℕ → Bool) (j : ℕ) : ℚ :=
  endCon (Bs.map fun B => B.1.finEnd B.2.den B.2.w B.2.coef) (fun l => cvFin C R Q l d) Xs σ con
    (M + 0) (Q ^ d) j

/-- The weight of the constant `j` at infinity. -/
def farCon (Bs : List ((Block × ℕ) × EndData)) (R Q M d : ℕ) (Xs : List Further) (σ : ℕ → Size)
    (con : ℕ → Bool) (j : ℕ) : ℚ :=
  endCon (Bs.map fun B => B.1.1.farEnd B.2.den B.2.w B.2.coef) (fun l => cvFar R Q l d) Xs σ con
    (M + d) (R ^ d) j

/-- **The limit of the row at the centre of its first leg**, if it exists. The functions, without
the constants, and the further rows have the sizes `σ` and `τ` in the variable `z` of the leg. -/
theorem FinCon.limit {Bs : List (Block × EndData)} (h : FinCon Bs S N C R Q M d Xs σ τ con)
    (hR : 0 < R) (hQ : 0 < Q) {G : ℝ → Fin N → ℝ} {H : ℝ → Fin Xs.length → ℝ} {c : Fin N → ℝ}
    (hH : ∀ᶠ x in 𝓝[>] (C / Q : ℝ), ∀ e, evp Xs[e].1 x * H x e =
      ∑ j : Fin N, evp (Xs[e].get j) x * G x j)
    (hG : ∀ j : Fin N, (σ j).Holds
      (fun z => G ((C + R * z) / Q) j - if con j then c j else 0) 0)
    (hH' : ∀ e : Fin Xs.length, (τ e).Holds (fun z => H ((C + R * z) / Q) e) 0) {L : ℝ}
    (hL : Tendsto (fun x => ∑ j, finRow (Bs.map Prod.fst) S (fun _ => 0) x ⟨j, 0⟩ * G x j)
      (𝓝[>] (C / Q : ℝ)) (𝓝 L)) :
    L = ∑ j : Fin N, (finCon Bs C R Q M d Xs σ con j : ℝ) * if con j then c j else 0 := by
  obtain ⟨m₁, m₂, hS, h1⟩ := h.first
  have hx := tendsto_fin_point C hR hQ
  have hp : ∀ B ∈ finBlocks Bs S, ∀ j < N, ∀ t < B.1.T, ∀ i < (B.1.tgtC (fun l => cvFin C R Q l d)
      Xs σ con (M + 0) (Q ^ d) j t).length, (B.2 j t).coeff i =
        (B.1.tgtC (fun l => cvFin C R Q l d) Xs σ con (M + 0) (Q ^ d) j t).getD i 0 := by
    refine List.forall_mem_map.2 fun B hB j hj t ht i hi => ?_
    exact (h.ok B hB).1.coeff_first hS (h1 B hB) hj ht hi
  have key := limit_row_end (conv_fin (C := C) (R := R) hQ d) (Bs := finBlocks Bs S) (M := M)
    (τ := τ) (N := N) (List.forall_mem_map.2 h.test) h.deg (List.forall_mem_map.2 h.cons) hp
    (.of_forall fun z j => finRow_blocks h.ok z j) (hx.eventually hH) hG hH' (hL.comp hx)
  rwa [finBlocks_fst] at key

/-- **The limit of the row at infinity**, if it exists. The functions, without the constants, and
the further rows have the sizes `σ` and `τ` in the variable `z` of the leg. -/
theorem FarCon.limit {Bs : List ((Block × ℕ) × EndData)} (h : FarCon Bs S N R Q M d Xs σ τ con)
    (hR : 0 < R) (hQ : 0 < Q) {G : ℝ → Fin N → ℝ} {H : ℝ → Fin Xs.length → ℝ} {c : Fin N → ℝ}
    (hH : ∀ᶠ x in atTop, ∀ e, evp Xs[e].1 x * H x e =
      ∑ j : Fin N, evp (Xs[e].get j) x * G x j)
    (hG : ∀ j : Fin N, (σ j).Holds (fun z => G (Q / (R * z)) j - if con j then c j else 0) 0)
    (hH' : ∀ e : Fin Xs.length, (τ e).Holds (fun z => H (Q / (R * z)) e) 0) {L : ℝ}
    (hL : Tendsto (fun x => ∑ j, farRow (Bs.map Prod.fst) S (fun _ => 0) x ⟨j, 0⟩ * G x j) atTop
      (𝓝 L)) :
    L = ∑ j : Fin N, (farCon Bs R Q M d Xs σ con j : ℝ) * if con j then c j else 0 := by
  obtain ⟨m₁, m₂, hS, h1⟩ := h.first
  have hx := tendsto_far_point hR hQ
  have hp : ∀ B ∈ farBlocks Bs S, ∀ j < N, ∀ t < B.1.T, ∀ i < (B.1.tgtC (fun l => cvFar R Q l d)
      Xs σ con (M + d) (R ^ d) j t).length, (B.2 j t).coeff i =
        (B.1.tgtC (fun l => cvFar R Q l d) Xs σ con (M + d) (R ^ d) j t).getD i 0 := by
    refine List.forall_mem_map.2 fun B hB j hj t ht i hi => ?_
    exact (h.ok B hB).1.coeff_first hS (h1 B hB) hj ht hi
  have hl : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ j : Fin N, farRow (Bs.map Prod.fst) S (fun _ => 0)
      (Q / (R * z)) ⟨j, 0⟩ = ((farBlocks Bs S).map fun B => B.1.row B.2 z j).sum := by
    filter_upwards [self_mem_nhdsWithin] with z hz j
    exact farRow_blocks h.ok hz j
  have key := limit_row_end (conv_far (Q := Q) hR d) (Bs := farBlocks Bs S) (M := M)
    (τ := τ) (N := N) (List.forall_mem_map.2 h.test) h.deg (List.forall_mem_map.2 h.cons) hp hl
    (hx.eventually hH) hG hH' (hL.comp hx)
  rwa [farBlocks_fst] at key

/-! ### A stored row -/

namespace Stored

variable {D : Stored} {G : ℝ → Fin N → ℝ} {H : ℝ → Fin Xs.length → ℝ} {c : Fin N → ℝ} {L : ℝ}

/-- **The limit of a stored row at the first point**, if it exists. -/
theorem limit_first (hK : 0 < D.K) {Es : List EndData} (hE : (D.leg 0).length = Es.length)
    (hp : D.pt 0 = (C, Q)) (hR : 0 < R) (hQ : 0 < Q)
    (h : FinCon ((D.leg 0).zip Es) D.sys N C R Q M d Xs σ τ con)
    (hH : ∀ᶠ x in 𝓝[>] (C / Q : ℝ), ∀ e, evp Xs[e].1 x * H x e =
      ∑ j : Fin N, evp (Xs[e].get j) x * G x j)
    (hG : ∀ j : Fin N, (σ j).Holds
      (fun z => G ((C + R * z) / Q) j - if con j then c j else 0) 0)
    (hH' : ∀ e : Fin Xs.length, (τ e).Holds (fun z => H ((C + R * z) / Q) e) 0)
    (hL : Tendsto (fun x => (D.row N).lam 0 x ⬝ᵥ fun s => G x s.1) (𝓝[>] (D.row N).p 0) (𝓝 L)) :
    L = ∑ j : Fin N, (finCon ((D.leg 0).zip Es) C R Q M d Xs σ con j : ℝ) *
      if con j then c j else 0 := by
  refine h.limit hR hQ hH hG hH' ?_
  rw [List.map_fst_zip hE.le]
  rw [p_eq, hp, lam_fin hK] at hL
  simpa only [dot_ord] using hL

/-- **The limit of a stored row at infinity**, if it exists. -/
theorem limit_last {Es : List EndData} (hE : D.far.length = Es.length) (hR : 0 < R)
    (hQ : 0 < Q) (h : FarCon ((D.far.map Prod.fst).zip Es) D.sys N R Q M d Xs σ τ con)
    (hH : ∀ᶠ x in atTop, ∀ e, evp Xs[e].1 x * H x e =
      ∑ j : Fin N, evp (Xs[e].get j) x * G x j)
    (hG : ∀ j : Fin N, (σ j).Holds (fun z => G (Q / (R * z)) j - if con j then c j else 0) 0)
    (hH' : ∀ e : Fin Xs.length, (τ e).Holds (fun z => H (Q / (R * z)) e) 0)
    (hL : Tendsto (fun x => (D.row N).lam D.K x ⬝ᵥ fun s => G x s.1) atTop (𝓝 L)) :
    L = ∑ j : Fin N, (farCon ((D.far.map Prod.fst).zip Es) R Q M d Xs σ con j : ℝ) *
      if con j then c j else 0 := by
  refine h.limit hR hQ hH hG hH' ?_
  rw [List.map_fst_zip (by rw [List.length_map]; exact hE.le)]
  rw [lam_far] at hL
  simpa only [dot_ord] using hL

/-- **The comparison of both ends.** The functions are a solution with the bounds of the row. At
the first point they are constants `c` plus functions with the sizes `σ`, at infinity constants
`c'` plus functions with the sizes `σ'`. Then the two sums of the constants with their weights
differ at most by the sum of the errors of the row. -/
theorem abs_sub_le_ends {ε : ℚ} (hD : Checked (D.row N) (eqE D.sys) (eqM D.sys))
    (hε : decide (D.totalQ N ≤ ε) = true) (hS : Solution (eqE D.sys) (eqM D.sys)
      fun x (s : Ord fun _ : Fin N => 0) => G x s.1)
    (hB : (D.row N).Bounded fun x (s : Ord fun _ : Fin N => 0) => G x s.1)
    -- the first point
    (hK : 0 < D.K) {Es : List EndData} (hE : (D.leg 0).length = Es.length)
    (hp : D.pt 0 = (C, Q)) (hR : 0 < R) (hQ : 0 < Q)
    (h : FinCon ((D.leg 0).zip Es) D.sys N C R Q M d Xs σ τ con)
    (hH : ∀ᶠ x in 𝓝[>] (C / Q : ℝ), ∀ e, evp Xs[e].1 x * H x e =
      ∑ j : Fin N, evp (Xs[e].get j) x * G x j)
    (hG : ∀ j : Fin N, (σ j).Holds
      (fun z => G ((C + R * z) / Q) j - if con j then c j else 0) 0)
    (hH₀ : ∀ e : Fin Xs.length, (τ e).Holds (fun z => H ((C + R * z) / Q) e) 0)
    -- infinity
    {R' Q' M' d' : ℕ} {Xs' : List Further} {σ' τ' : ℕ → Size} {con' : ℕ → Bool} {c' : Fin N → ℝ}
    {H' : ℝ → Fin Xs'.length → ℝ} {Es' : List EndData} (hE' : D.far.length = Es'.length)
    (hR' : 0 < R') (hQ' : 0 < Q')
    (h' : FarCon ((D.far.map Prod.fst).zip Es') D.sys N R' Q' M' d' Xs' σ' τ' con')
    (hH' : ∀ᶠ x in atTop, ∀ e, evp Xs'[e].1 x * H' x e =
      ∑ j : Fin N, evp (Xs'[e].get j) x * G x j)
    (hG' : ∀ j : Fin N, (σ' j).Holds
      (fun z => G (Q' / (R' * z)) j - if con' j then c' j else 0) 0)
    (hH₁ : ∀ e : Fin Xs'.length, (τ' e).Holds (fun z => H' (Q' / (R' * z)) e) 0) :
    |(∑ j : Fin N, (finCon ((D.leg 0).zip Es) C R Q M d Xs σ con j : ℝ) *
        if con j then c j else 0) -
      ∑ j : Fin N, (farCon ((D.far.map Prod.fst).zip Es') R' Q' M' d' Xs' σ' con' j : ℝ) *
        if con' j then c' j else 0| ≤ ε := by
  have hl : Legs (D.row N) (eqE D.sys) (eqM D.sys) :=
    ⟨hD.pos, hD.last, hD.mono, hD.reg, hD.deriv, hD.residual, hD.far⟩
  obtain ⟨L, hL⟩ := hl.exists_right hS hB (Nat.zero_le _)
  obtain ⟨L', hL'⟩ := hl.exists_atTop hS hB
  rw [← limit_first hK hE hp hR hQ h hH hG hH₀ hL, ← limit_last hE' hR' hQ' h' hH' hG' hH₁ hL']
  exact (abs_sub_le_of_ends hD hS hB hL hL').trans (totalLegs_le hε)

end Stored

/-! ### An example

The row of `LabExample` at zero: `1 / x` for `F₀` and `-2` for `F₁`. The test needs a rate: here
`F₀` and `F₁` minus its constant are `O (x ^ 2)`. The limit is `-2` times the constant. -/

namespace ConExample

open LabExample EndExample

/-- The tests at zero; the function `1` has a constant term. -/
def runFin (E : EndData) (σ : ℕ → Size) : Bool :=
  let B := blk₀.finEnd E.den E.w E.coef
  B.test (fun l => cvFin 0 1 1 l 2) [] σ (fun _ => .bd 0 1) 2 0 0 1 &&
    B.conTest σ (Nat.beq 1) 0 2 &&
      blk₀.finFirst sys 1 (B.tgtC (fun l => cvFin 0 1 1 l 2) [] σ (Nat.beq 1) 0 1)

/-- The weight of the constant at zero. -/
def val (E : EndData) (σ : ℕ → Size) : ℚ :=
  (blk₀.finEnd E.den E.w E.coef).conVal (fun l => cvFin 0 1 1 l 2) [] σ (Nat.beq 1) 0 1 1

example : runFin ⟨1, [], [(1, -2)]⟩ (fun _ => .bd 2 1) = true := by decide +kernel
example : val ⟨1, [], [(1, -2)]⟩ (fun _ => .bd 2 1) = -2 := by decide +kernel
example : runFin ⟨1, [], [(1, 2)]⟩ (fun _ => .bd 2 1) = false := by decide +kernel
example : runFin ⟨1, [], [(1, -2)]⟩ (fun _ => .bd 0 1) = false := by decide +kernel
example : runFin ⟨1, [], [(1, -2)]⟩ (fun _ => .lim 0) = false := by decide +kernel

end ConExample

end

end QED.FourLoop.Passage.Leg
