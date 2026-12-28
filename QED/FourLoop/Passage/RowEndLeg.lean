/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegHead
public import QED.FourLoop.Passage.RowLegLabelStart
public import QED.FourLoop.Passage.RowEndTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The row at the two ends of its path

The first leg of a row may begin at the centre `C / Q` of its blocks, for example at `0`, and the
last leg ends at infinity. At both ends the functions have only bounds or limits, and some
combinations of them, the further rows, are known better. The tests of `RowEndTest` compare the
first coefficients of the stored row with those of the multiples of the further rows.

The variable `z → 0` is that of the leg: `x = (C + R z) / Q` at the centre of the first leg, and
`x = Q / (R z)` at infinity. The further rows are polynomials in `x`. In a block with the numbers
`P`, `s`, `a` the weight of the further row `e` is
`(den * 2 ^ P)⁻¹ * z ^ (o - M) * ∑ t, z ^ (-a) * √z ^ s * log z ^ t * u t`, where `(o, u)` is the
entry `e` of the list `w` and `u t` is a polynomial in `z`.

* `cvFin`, `cvFar`: the polynomials of the further rows in the variable `z`;
* `EndData`: the stored numbers of a block, `FinEnd`, `FarEnd`: the conditions at the two ends;
* `FinEnd.tendsto`, `FarEnd.tendsto`: **the limit of the row at an end**;
* `Size.holds_fin`, `Size.holds_far`, `Size.holds_fin_lim`, `Size.holds_far_lim`: the sizes of the
  functions from bounds and limits in the variable `x`.

The file ends with a small example with two functions.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset Filter Topology Matrix
open QED.Quadrature.ComplexPanel (bindN bindN_eq)

noncomputable section

variable {N : ℕ} {S : List Col} {B : Block} {m₁ m₂ : ℕ}

/-! ### The variable of the leg -/

/-- A polynomial in `(C + R z) / Q`, times `Q ^ d`. -/
def cvFin (C R Q : ℕ) (l : List ℤ) : ℕ → List ℤ :=
  List.rec (motive := fun _ => ℕ → List ℤ) (fun _ => []) (fun c _ ih d =>
    addL [Int.mul c (Int.ofNat (Nat.pow Q d))]
      (mulL [Int.ofNat C, Int.ofNat R] (ih (Nat.sub d 1)))) l

/-- A polynomial in `Q / (R z)`, times `(R z) ^ d`. -/
def cvFar (R Q : ℕ) (l : List ℤ) : ℕ → List ℤ :=
  List.rec (motive := fun _ => ℕ → List ℤ) (fun _ => []) (fun c _ ih d =>
    addL (shiftL d [Int.mul c (Int.ofNat (Nat.pow R d))])
      (smulL (Int.ofNat Q) (ih (Nat.sub d 1)))) l

theorem aeval_cvFin {C R Q : ℕ} (hQ : 0 < Q) (z : ℝ) : ∀ (l : List ℤ) (d : ℕ), l.length ≤ d + 1 →
    aeval z (polL (cvFin C R Q l d)) = Q ^ d * evp l ((C + R * z) / Q)
  | [], d, _ => by simp [cvFin, evp]
  | c :: l, d, h => by
    have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    change aeval z (polL (addL [c * ((Q ^ d : ℕ) : ℤ)]
      (mulL [(C : ℤ), (R : ℤ)] (cvFin C R Q l (d - 1))))) = _
    rw [polL_addL, polL_mulL, evp_cons]
    rcases l with _ | ⟨c', l⟩
    · simp [cvFin, evp, mul_comm]
    · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp at h; omega⟩
      rw [Nat.add_sub_cancel, map_add, map_mul,
        aeval_cvFin hQ z (c' :: l) d (by simpa using h)]
      simp only [polL_cons, polL_nil, mul_zero, add_zero, map_add, map_mul, aeval_X, eq_intCast,
        map_intCast]
      push_cast
      field_simp
      ring

theorem aeval_cvFar {R Q : ℕ} (hR : 0 < R) {z : ℝ} (hz : 0 < z) : ∀ (l : List ℤ) (d : ℕ),
    l.length ≤ d + 1 → aeval z (polL (cvFar R Q l d)) = (R * z) ^ d * evp l (Q / (R * z))
  | [], d, _ => by simp [cvFar, evp]
  | c :: l, d, h => by
    have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
    change aeval z (polL (addL (shiftL d [c * ((R ^ d : ℕ) : ℤ)])
      (smulL (Q : ℤ) (cvFar R Q l (d - 1))))) = _
    rw [polL_addL, polL_smulL, polL_shiftL, evp_cons]
    rcases l with _ | ⟨c', l⟩
    · simp [cvFar, evp, mul_pow]; ring
    · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp at h; omega⟩
      rw [Nat.add_sub_cancel, map_add, map_mul (aeval z) (Polynomial.C _),
        aeval_cvFar hR hz (c' :: l) d (by simpa using h)]
      simp only [polL_cons, polL_nil, mul_zero, add_zero, map_mul, map_pow, aeval_X, eq_intCast,
        map_intCast]
      push_cast
      field_simp
      ring

theorem conv_fin {C R Q : ℕ} (hQ : 0 < Q) (d : ℕ) :
    Conv (fun l => cvFin C R Q l d) d (Q ^ d) 0 fun z => (C + R * z) / Q where
  pos := Nat.pow_pos hQ
  eq l hl z _ := by
    have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    rw [aeval_cvFin hQ z l d hl]
    push_cast
    rw [neg_zero, Real.rpow_zero]
    field_simp

theorem conv_far {R Q : ℕ} (hR : 0 < R) (d : ℕ) :
    Conv (fun l => cvFar R Q l d) d (R ^ d) d fun z => Q / (R * z) where
  pos := Nat.pow_pos hR
  eq l hl z hz := by
    have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
    rw [aeval_cvFar hR hz l d hl, Real.rpow_neg hz.le, Real.rpow_natCast, mul_pow]
    push_cast
    field_simp

/-! ### A block of a leg -/

/-- A block of the first leg, at its centre, with the weights of the further rows. -/
def Block.finEnd (B : Block) (den : ℕ) (w : List Weight) (r : ℕ → ℤ) : EndBlock :=
  ⟨B.s, B.a, B.L.es.length, B.P, fun _ => 0, fun _ => 1, fun _ => Nat.pow B.L.Q B.L.D, den, w, r⟩

/-- A block of the last leg, with the weights of the further rows. -/
def Block.farEnd (B : Block) (den : ℕ) (w : List Weight) (r : ℕ → ℤ) : EndBlock :=
  ⟨B.s, B.a, B.L.es.length, B.P, fun j => (B.L.U.get j).a, fun j => Nat.pow B.L.R (B.L.U.get j).a,
    fun j => Nat.pow B.L.Q (Nat.add B.L.D (B.L.U.get j).a), den, w, r⟩

/-- **The test of the first coefficients** of a block at the centre of a leg at finite `x`. -/
def Block.finFirst (B : Block) (S : List Col) (m₁ : ℕ) (tgt : ℕ → ℕ → List ℤ) : Bool :=
  bindN (Nat.add B.L.C (Nat.mul B.L.R (Nat.pow 2 B.L.w))) fun X =>
  lowTest S B.L m₁ (Nat.pow (Nat.max (Nat.add B.L.C B.L.R) B.L.Q) B.L.D)
    (fun k => Nat.mul (Nat.pow X k) (Nat.pow B.L.Q (Nat.sub B.L.D k))) fun j t _ => tgt j t

/-- **The test of the first coefficients** of a block at infinity. -/
def Block.farFirst (B : Block) (S : List Col) (m₁ : ℕ) (tgt : ℕ → ℕ → List ℤ) : Bool :=
  bindN (Nat.mul B.L.R (Nat.pow 2 B.L.w)) fun X =>
  lowTest S B.L m₁ (Nat.pow (Nat.max B.L.R B.L.Q) B.L.D)
    (fun k => Nat.mul (Nat.pow X (Nat.sub B.L.D k)) (Nat.pow B.L.Q k)) fun j t _ => tgt j t

/-- The polynomials of the first leg. -/
def Block.finPol (B : Block) (S : List Col) (j t : ℕ) : ℤ[X] :=
  rowPol (finGeo B.L) B.L.wide B.L.u (S.getD j default) j t 0

variable {tgt : ℕ → ℕ → List ℤ}

theorem Block.FinOk.coeff_first (h : B.FinOk S fun _ : Fin N => 0) (hS : sumTest S m₁ m₂ = true)
    (ht : B.finFirst S m₁ tgt = true) {j : ℕ} (hj : j < N) {t : ℕ} (h1 : t < B.L.es.length)
    {i : ℕ} (hi : i < (tgt j t).length) : (B.finPol S j t).coeff i = (tgt j t).getD i 0 := by
  rw [Block.finFirst, bindN_eq] at ht
  exact h.lowTest_sound hS ht ⟨⟨j, hj⟩, 0⟩ h1 hi

theorem Block.FarOk.coeff_first (h : B.FarOk S fun _ : Fin N => 0) (hS : sumTest S m₁ m₂ = true)
    (ht : B.farFirst S m₁ tgt = true) {j : ℕ} (hj : j < N) {t : ℕ} (h1 : t < B.L.es.length)
    {i : ℕ} (hi : i < (tgt j t).length) : (B.farPol S j t 0).coeff i = (tgt j t).getD i 0 := by
  rw [Block.farFirst, bindN_eq] at ht
  have hy : MulLe (C (B.L.R : ℤ) * X) B.L.R := by simpa using (MulLe.C (B.L.R : ℤ)).mul MulLe.X
  refine lowTest_sound (G := farGeo B.L) rfl (fun k _ => ?_) (fun k hk => ?_) hS ht j
    (hj.trans_le h.len) t h1 0 (by have := h.ord ⟨j, hj⟩; simp at this; omega) i hi
  · simp [farGeo]
  · refine ((hy.pow (B.L.D - k)).mul (MulLe.C ((B.L.Q : ℤ) ^ k))).mono ?_
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    calc _ ≤ max B.L.R B.L.Q ^ (B.L.D - k) * max B.L.R B.L.Q ^ k := by
          gcongr
          exacts [le_max_left _ _, le_max_right _ _]
      _ = max B.L.R B.L.Q ^ B.L.D := by rw [← pow_add, Nat.sub_add_cancel hk]
      _ = _ := rfl

variable {den : ℕ} {w : List Weight} {r : ℕ → ℤ}

theorem Block.FinOk.row_end (h : B.FinOk S fun _ : Fin N => 0) (z : ℝ) (j : Fin N) :
    B.row S (fun _ : Fin N => 0) ((B.L.C + B.L.R * z) / B.L.Q) ⟨j, 0⟩ =
      (B.finEnd den w r).row (B.finPol S) z j := by
  have hQ : (B.L.Q : ℝ) ≠ 0 := by exact_mod_cast h.Q_pos.ne'
  have hR : (B.L.R : ℝ) ≠ 0 := by exact_mod_cast h.R_pos.ne'
  have hz : B.L.z ((B.L.C + B.L.R * z) / B.L.Q) = z := by rw [LegData.z]; field_simp; ring
  rw [h.row_eq, hz, EndBlock.row]
  simp only [Block.finEnd, Nat.pow_eq, Nat.cast_pow, Nat.cast_one, pow_zero, mul_one]
  rw [mul_inv, one_div]
  rfl

theorem Block.FarOk.row_end (h : B.FarOk S fun _ : Fin N => 0) {z : ℝ} (hz : 0 < z) (j : Fin N) :
    B.farRow S (fun _ : Fin N => 0) (B.L.Q / (B.L.R * z)) ⟨j, 0⟩ =
      (B.farEnd den w r).row (fun j t => B.farPol S j t 0) z j := by
  have hQ : (0 : ℝ) < B.L.Q := by exact_mod_cast h.Q_pos
  have hR : (0 : ℝ) < B.L.R := by exact_mod_cast h.R_pos
  have hy : B.L.y (B.L.Q / (B.L.R * z)) = z := by rw [LegData.y]; field_simp
  rw [h.farRow_eq (by positivity), hy, EndBlock.row]
  simp only [Block.farEnd, Nat.pow_eq, Nat.add_eq, Nat.cast_pow, div_pow, mul_pow, pow_add]
  push_cast
  field_simp
  rfl

/-! ### The two ends of a row -/

/-- The data of one block of the first or the last leg. -/
structure EndData where
  /-- the common denominator of the weights of the further rows -/
  den : ℕ
  /-- the weights of the further rows -/
  w : List Weight
  /-- the coefficients of the row that give the limit, for the functions with a limit -/
  cf : List (ℕ × ℤ)

/-- The coefficient for the function `j`. -/
def EndData.coef (E : EndData) (j : ℕ) : ℤ :=
  List.rec 0 (fun p _ ih => bif Nat.beq p.1 j then p.2 else ih) E.cf

/-- The conditions of the first end, for the blocks `Bs` of the first leg, which have the same
centre and radius. -/
structure FinEnd (Bs : List (Block × EndData)) (S : List Col) (N C R Q M d : ℕ)
    (Xs : List Further) (σ τ : ℕ → Size) : Prop where
  ok : ∀ B ∈ Bs, B.1.FinOk S (fun _ : Fin N => 0) ∧ B.1.L.C = C ∧ B.1.L.R = R ∧ B.1.L.Q = Q
  deg : furtherDeg Xs d = true
  test : ∀ B ∈ Bs, (B.1.finEnd B.2.den B.2.w B.2.coef).test (fun l => cvFin C R Q l d) Xs σ τ N M 0
    (Q ^ d) = true
  first : ∃ m₁ m₂, sumTest S m₁ m₂ = true ∧ ∀ B ∈ Bs, B.1.finFirst S m₁
    ((B.1.finEnd B.2.den B.2.w B.2.coef).tgt (fun l => cvFin C R Q l d) Xs σ (M + 0) (Q ^ d)) = true

/-- The conditions at infinity, for the blocks `Bs` of the last leg. -/
structure FarEnd (Bs : List ((Block × ℕ) × EndData)) (S : List Col) (N R Q M d : ℕ)
    (Xs : List Further) (σ τ : ℕ → Size) : Prop where
  ok : ∀ B ∈ Bs, B.1.1.FarOk S (fun _ : Fin N => 0) ∧ B.1.1.L.R = R ∧ B.1.1.L.Q = Q
  deg : furtherDeg Xs d = true
  test : ∀ B ∈ Bs, (B.1.1.farEnd B.2.den B.2.w B.2.coef).test (fun l => cvFar R Q l d) Xs σ τ N M d
    (R ^ d) = true
  first : ∃ m₁ m₂, sumTest S m₁ m₂ = true ∧ ∀ B ∈ Bs, B.1.1.farFirst S m₁
    ((B.1.1.farEnd B.2.den B.2.w B.2.coef).tgt (fun l => cvFar R Q l d) Xs σ (M + d) (R ^ d)) = true

section

variable {C R Q M d : ℕ} {Xs : List Further} {σ τ : ℕ → Size}

/-- The blocks at the centre of the first leg, with their polynomials. -/
def finBlocks (Bs : List (Block × EndData)) (S : List Col) : List (EndBlock × (ℕ → ℕ → ℤ[X])) :=
  Bs.map fun B => (B.1.finEnd B.2.den B.2.w B.2.coef, B.1.finPol S)

/-- The blocks at infinity, with their polynomials. -/
def farBlocks (Bs : List ((Block × ℕ) × EndData)) (S : List Col) :
    List (EndBlock × (ℕ → ℕ → ℤ[X])) :=
  Bs.map fun B => (B.1.1.farEnd B.2.den B.2.w B.2.coef, fun j t => B.1.1.farPol S j t 0)

theorem finBlocks_fst (Bs : List (Block × EndData)) : (finBlocks Bs S).map Prod.fst =
    Bs.map fun B => B.1.finEnd B.2.den B.2.w B.2.coef := by
  rw [finBlocks, List.map_map]; rfl

theorem farBlocks_fst (Bs : List ((Block × ℕ) × EndData)) : (farBlocks Bs S).map Prod.fst =
    Bs.map fun B => B.1.1.farEnd B.2.den B.2.w B.2.coef := by
  rw [farBlocks, List.map_map]; rfl

theorem finRow_blocks {Bs : List (Block × EndData)} (h : ∀ B ∈ Bs,
    B.1.FinOk S (fun _ : Fin N => 0) ∧ B.1.L.C = C ∧ B.1.L.R = R ∧ B.1.L.Q = Q) (z : ℝ)
    (j : Fin N) : finRow (Bs.map Prod.fst) S (fun _ => 0) ((C + R * z) / Q) ⟨j, 0⟩ =
      ((finBlocks Bs S).map fun B => B.1.row B.2 z j).sum := by
  induction Bs with
  | nil => simp [finRow, finBlocks]
  | cons B Bs ih =>
    obtain ⟨⟨h3, h4, h5, h6⟩, h7⟩ := List.forall_mem_cons.1 h
    have h8 := h3.row_end (den := B.2.den) (w := B.2.w) (r := B.2.coef) z j
    rw [h4, h5, h6] at h8
    have h9 := ih h7
    simp only [finRow, finBlocks, List.map_cons, List.sum_cons, Pi.add_apply] at h9 ⊢
    rw [h9, h8]

theorem farRow_blocks {Bs : List ((Block × ℕ) × EndData)} (h : ∀ B ∈ Bs,
    B.1.1.FarOk S (fun _ : Fin N => 0) ∧ B.1.1.L.R = R ∧ B.1.1.L.Q = Q) {z : ℝ} (hz : 0 < z)
    (j : Fin N) : farRow (Bs.map Prod.fst) S (fun _ => 0) (Q / (R * z)) ⟨j, 0⟩ =
      ((farBlocks Bs S).map fun B => B.1.row B.2 z j).sum := by
  induction Bs with
  | nil => simp [farRow, farBlocks]
  | cons B Bs ih =>
    obtain ⟨⟨h3, h5, h6⟩, h7⟩ := List.forall_mem_cons.1 h
    have h8 := h3.row_end (den := B.2.den) (w := B.2.w) (r := B.2.coef) hz j
    rw [h5, h6] at h8
    have h9 := ih h7
    simp only [farRow, farBlocks, List.map_cons, List.sum_cons, Pi.add_apply] at h9 ⊢
    rw [h9, h8]

theorem tendsto_far_point (hR : 0 < R) (hQ : 0 < Q) :
    Tendsto (fun z : ℝ => Q / (R * z)) (𝓝[>] 0) atTop := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h2 : Tendsto (fun z : ℝ => (Q / R : ℝ) * z⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
  refine h2.congr fun z => ?_
  rw [← div_div, div_eq_mul_inv _ z]

theorem tendsto_fin_point (C : ℕ) (hR : 0 < R) (hQ : 0 < Q) :
    Tendsto (fun z : ℝ => (C + R * z) / Q) (𝓝[>] 0) (𝓝[>] (C / Q : ℝ)) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun z : ℝ => (C + R * z) / Q := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz : 0 < z := hz
    exact Set.mem_Ioi.2 ((div_lt_div_iff_of_pos_right hQ').2 (by nlinarith))

/-- **The limit of the row at the centre of its first leg**, from the right. The functions `G j`
and the further rows `H e` have the sizes `σ` and `τ` in the variable `z` of the leg. -/
theorem FinEnd.tendsto {Bs : List (Block × EndData)} (h : FinEnd Bs S N C R Q M d Xs σ τ)
    (hR : 0 < R) (hQ : 0 < Q) {G : ℝ → Fin N → ℝ} {H : ℝ → Fin Xs.length → ℝ} {c : Fin N → ℝ}
    {b : Fin Xs.length → ℝ}
    (hH : ∀ᶠ x in 𝓝[>] (C / Q : ℝ), ∀ e, evp Xs[e].1 x * H x e =
      ∑ j : Fin N, evp (Xs[e].get j) x * G x j)
    (hG : ∀ j : Fin N, (σ j).Holds (fun z => G ((C + R * z) / Q) j) (c j))
    (hH' : ∀ e : Fin Xs.length, (τ e).Holds (fun z => H ((C + R * z) / Q) e) (b e)) :
    Tendsto (fun x => ∑ j, finRow (Bs.map Prod.fst) S (fun _ => 0) x ⟨j, 0⟩ * G x j)
      (𝓝[>] (C / Q : ℝ)) (𝓝 (∑ j : Fin N,
        (endFun (Bs.map fun B => B.1.finEnd B.2.den B.2.w B.2.coef)
        (fun l => cvFin C R Q l d) Xs σ M (Q ^ d) j : ℝ) * c j + ∑ e : Fin Xs.length,
          (endRow (Bs.map fun B => B.1.finEnd B.2.den B.2.w B.2.coef) (fun l => cvFin C R Q l d) Xs
            τ M (Q ^ d) e : ℝ) * b e)) := by
  obtain ⟨m₁, m₂, hS, h1⟩ := h.first
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hx := tendsto_fin_point C hR hQ
  have hy : Tendsto (fun x : ℝ => (Q * x - C) / R) (𝓝[>] (C / Q : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Continuous fun x : ℝ => (Q * x - C) / R := by fun_prop
      have h3 := (h2.tendsto (C / Q : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (C / Q : ℝ)))
      rwa [mul_div_cancel₀ _ hQ'.ne', sub_self, zero_div] at h3
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx : C / Q < x := hx
      rw [div_lt_iff₀ hQ'] at hx
      exact Set.mem_Ioi.2 (div_pos (by linarith) hR')
  have hp : ∀ B ∈ finBlocks Bs S, ∀ j < N, ∀ t < B.1.T, ∀ i < (B.1.tgt (fun l => cvFin C R Q l d) Xs
      σ (M + 0) (Q ^ d) j t).length, (B.2 j t).coeff i =
        (B.1.tgt (fun l => cvFin C R Q l d) Xs σ (M + 0) (Q ^ d) j t).getD i 0 := by
    refine List.forall_mem_map.2 fun B hB j hj t ht i hi => ?_
    exact (h.ok B hB).1.coeff_first hS (h1 B hB) hj ht hi
  have key := tendsto_row_end (conv_fin (C := C) (R := R) hQ d) (Bs := finBlocks Bs S) (M := M)
    (τ := τ) (N := N) (List.forall_mem_map.2 h.test) h.deg hp
    (.of_forall fun z j => finRow_blocks h.ok z j) (hx.eventually hH) hG hH'
  rw [finBlocks_fst, Nat.add_zero] at key
  refine (key.comp hy).congr fun x => ?_
  have h3 : (C + R * ((Q * x - C) / R)) / Q = x := by field_simp; ring
  simp only [Function.comp_apply, h3]

/-- **The limit of the row at infinity.** The functions `G j` and the further rows `H e` have the
sizes `σ` and `τ` in the variable `z` of the leg. -/
theorem FarEnd.tendsto {Bs : List ((Block × ℕ) × EndData)} (h : FarEnd Bs S N R Q M d Xs σ τ)
    (hR : 0 < R) (hQ : 0 < Q) {G : ℝ → Fin N → ℝ} {H : ℝ → Fin Xs.length → ℝ} {c : Fin N → ℝ}
    {b : Fin Xs.length → ℝ}
    (hH : ∀ᶠ x in atTop, ∀ e, evp Xs[e].1 x * H x e =
      ∑ j : Fin N, evp (Xs[e].get j) x * G x j)
    (hG : ∀ j : Fin N, (σ j).Holds (fun z => G (Q / (R * z)) j) (c j))
    (hH' : ∀ e : Fin Xs.length, (τ e).Holds (fun z => H (Q / (R * z)) e) (b e)) :
    Tendsto (fun x => ∑ j, farRow (Bs.map Prod.fst) S (fun _ => 0) x ⟨j, 0⟩ * G x j) atTop
      (𝓝 (∑ j : Fin N, (endFun (Bs.map fun B => B.1.1.farEnd B.2.den B.2.w B.2.coef)
        (fun l => cvFar R Q l d) Xs σ (M + d) (R ^ d) j : ℝ) * c j + ∑ e : Fin Xs.length,
          (endRow (Bs.map fun B => B.1.1.farEnd B.2.den B.2.w B.2.coef) (fun l => cvFar R Q l d) Xs
            τ (M + d) (R ^ d) e : ℝ) * b e)) := by
  obtain ⟨m₁, m₂, hS, h1⟩ := h.first
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hx := tendsto_far_point hR hQ
  have hy : Tendsto (fun x : ℝ => Q / (R * x)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hR')
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact Set.mem_Ioi.2 (by positivity)
  have hp : ∀ B ∈ farBlocks Bs S, ∀ j < N, ∀ t < B.1.T, ∀ i < (B.1.tgt (fun l => cvFar R Q l d) Xs
      σ (M + d) (R ^ d) j t).length, (B.2 j t).coeff i =
        (B.1.tgt (fun l => cvFar R Q l d) Xs σ (M + d) (R ^ d) j t).getD i 0 := by
    refine List.forall_mem_map.2 fun B hB j hj t ht i hi => ?_
    exact (h.ok B hB).1.coeff_first hS (h1 B hB) hj ht hi
  have hl : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ j : Fin N, farRow (Bs.map Prod.fst) S (fun _ => 0)
      (Q / (R * z)) ⟨j, 0⟩ = ((farBlocks Bs S).map fun B => B.1.row B.2 z j).sum := by
    filter_upwards [self_mem_nhdsWithin] with z hz j
    exact farRow_blocks h.ok hz j
  have key := tendsto_row_end (conv_far (Q := Q) hR d) (Bs := farBlocks Bs S) (M := M)
    (τ := τ) (N := N) (List.forall_mem_map.2 h.test) h.deg hp hl (hx.eventually hH) hG hH'
  rw [farBlocks_fst] at key
  refine (key.comp hy).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx0
  have h3 : (Q : ℝ) / (R * (Q / (R * x))) = x := by field_simp
  simp only [Function.comp_apply, h3]

end

/-! ### Sizes in the variable of the system -/

theorem Size.holds_bd_of_le {g f : ℝ → ℝ} {p : ℤ} {q : ℕ} {K : ℝ} (hq : 0 < q) (hK : 0 < K)
    (hf : ∃ C, ∀ᶠ z in 𝓝[>] (0 : ℝ), |g z| ≤ C * f z ^ ((p : ℝ) / q))
    (h : ∀ᶠ z in 𝓝[>] (0 : ℝ), f z = K * z) (c : ℝ) : (Size.bd p q).Holds g c := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨hq, C * K ^ ((p : ℝ) / q), ?_⟩
  filter_upwards [hC, h, self_mem_nhdsWithin] with z h1 h2 h3
  have h3 : 0 < z := h3
  rw [h2, Real.mul_rpow hK.le h3.le] at h1
  rwa [mul_assoc]

/-- A bound `|g x| ≤ K x ^ (-p / q)` at infinity. -/
theorem Size.holds_far {g : ℝ → ℝ} {p : ℤ} {q R Q : ℕ} (hq : 0 < q) (hR : 0 < R) (hQ : 0 < Q)
    (h : ∃ K, ∀ᶠ x in atTop, |g x| ≤ K * x ^ (-((p : ℝ) / q))) (c : ℝ) :
    (Size.bd p q).Holds (fun z => g (Q / (R * z))) c := by
  obtain ⟨K, hK⟩ := h
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  refine Size.holds_bd_of_le (f := fun z => (R / Q : ℝ) * z) (K := R / Q) hq (by positivity)
    ⟨K, ?_⟩ (.of_forall fun _ => rfl) c
  filter_upwards [(tendsto_far_point hR hQ).eventually hK, self_mem_nhdsWithin] with z h1 h2
  have h2 : 0 < z := h2
  refine h1.trans_eq ?_
  rw [show (Q / (R * z) : ℝ) = ((R / Q : ℝ) * z)⁻¹ by field_simp,
    Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]

/-- A limit of `g x * x ^ k` at infinity. -/
theorem Size.holds_far_lim {g : ℝ → ℝ} {k : ℤ} {R Q : ℕ} (hR : 0 < R) (hQ : 0 < Q) {c : ℝ}
    (h : Tendsto (fun x => g x * x ^ k) atTop (𝓝 c)) :
    (Size.lim k).Holds (fun z => g (Q / (R * z))) (c * (R / Q) ^ k) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  refine ((h.comp (tendsto_far_point hR hQ)).mul_const ((R / Q : ℝ) ^ k)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z h2
  have h2 : 0 < z := h2
  rw [Function.comp_apply, mul_assoc, ← mul_zpow, Real.rpow_neg h2.le, Real.rpow_intCast,
    ← _root_.inv_zpow]
  congr 2
  field_simp

/-- A bound `|g x| ≤ K (x - C / Q) ^ (p / q)` at the centre of the first leg. -/
theorem Size.holds_fin {g : ℝ → ℝ} {p : ℤ} {q C R Q : ℕ} (hq : 0 < q) (hR : 0 < R) (hQ : 0 < Q)
    (h : ∃ K, ∀ᶠ x in 𝓝[>] (C / Q : ℝ), |g x| ≤ K * (x - C / Q) ^ ((p : ℝ) / q)) (c : ℝ) :
    (Size.bd p q).Holds (fun z => g ((C + R * z) / Q)) c := by
  obtain ⟨K, hK⟩ := h
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  exact Size.holds_bd_of_le (f := fun z => (C + R * z) / Q - C / Q) (K := R / Q) hq
    (by positivity) ⟨K, (tendsto_fin_point C hR hQ).eventually hK⟩
    (.of_forall fun z => by field_simp; ring) c

/-- A limit of `g x * (x - C / Q) ^ (-k)` at the centre of the first leg. -/
theorem Size.holds_fin_lim {g : ℝ → ℝ} {k : ℤ} {C R Q : ℕ} (hR : 0 < R) (hQ : 0 < Q) {c : ℝ}
    (h : Tendsto (fun x => g x * (x - C / Q) ^ (-k)) (𝓝[>] (C / Q : ℝ)) (𝓝 c)) :
    (Size.lim k).Holds (fun z => g ((C + R * z) / Q)) (c * (R / Q) ^ k) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  refine ((h.comp (tendsto_fin_point C hR hQ)).mul_const ((R / Q : ℝ) ^ k)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z h2
  have h2 : 0 < z := h2
  rw [Function.comp_apply, mul_assoc, Real.rpow_neg h2.le, Real.rpow_intCast, _root_.zpow_neg,
    show ((C + R * z) / Q - C / Q : ℝ) = R / Q * z by field_simp; ring, mul_zpow]
  have h3 : (R / Q : ℝ) ^ k ≠ 0 := zpow_ne_zero _ (by positivity)
  field_simp

/-! ### An example

The equations and the row at infinity are those of `LabExample`: `x * F₀' = -F₀` and
`x ^ 2 * F₁' = F₀ - 2 * x * F₁`, with the row `x` for `F₀` and `-2 * x ^ 2` for `F₁`. At zero the
row is `1 / x` for `F₀` and `-2` for `F₁`. The further row is the derivative `F₁'`; with the weights
`x` and `1 / x` nothing is left of the row. -/

namespace EndExample

open LabExample

/-- The block at zero. -/
def blk₀ : Block := { blk with
  L := { blk.L with U := .node 1 (.leaf ⟨0, 3, [0], 1, 130⟩) (.leaf ⟨0, 3, [0], 1, 127⟩) } }

/-- The derivative of `F₁`. -/
def der : Further := ([0, 0, 1], [(0, [1]), (1, [0, -2])])

/-- The tests at infinity. -/
def runFar (Xs : List Further) (E : EndData) (σ τ : ℕ → Size) : Bool :=
  (blk.farEnd E.den E.w E.coef).test (fun l => cvFar 1 1 l 2) Xs σ τ 2 0 2 1 &&
    blk.farFirst sys 1 ((blk.farEnd E.den E.w E.coef).tgt (fun l => cvFar 1 1 l 2) Xs σ 2 1)

/-- The tests at zero. -/
def runFin (Xs : List Further) (E : EndData) (σ τ : ℕ → Size) : Bool :=
  (blk₀.finEnd E.den E.w E.coef).test (fun l => cvFin 0 1 1 l 2) Xs σ τ 2 0 0 1 &&
    blk₀.finFirst sys 1 ((blk₀.finEnd E.den E.w E.coef).tgt (fun l => cvFin 0 1 1 l 2) Xs σ 0 1)

/-- The block at zero, with a square root. -/
def blk₁ : Block := { blk₀ with s := 1 }

/-- The tests at zero for the block with a square root, without further rows. -/
def runRoot (σ : ℕ → Size) : Bool :=
  (blk₁.finEnd 1 [] fun _ => 0).test (fun l => cvFin 0 1 1 l 2) [] σ (fun _ => .bd 0 1) 2 0 0 1 &&
    blk₁.finFirst sys 1 ((blk₁.finEnd 1 [] fun _ => 0).tgt (fun l => cvFin 0 1 1 l 2) [] σ 0 1)

/-- One further row, with the weight `c / den` times a power of the variable. -/
def one (den : ℕ) (c : ℤ) : EndData := ⟨den, [(1, [[c]])], []⟩

example : runFar [der] (one 1 1) (fun _ => .bd 0 1) (fun _ => .bd 4 1) = true := by decide +kernel
example : runFar [der] (one 3 3) (fun _ => .bd 0 1) (fun _ => .bd 4 1) = true := by decide +kernel
example : runFar [der] (one 1 1) (fun _ => .bd 0 1) (fun _ => .bd 3 1) = false := by decide +kernel
example : runFar [der] (one 1 2) (fun _ => .bd 0 1) (fun _ => .bd 4 1) = false := by decide +kernel
example : runFar [der] (one 3 1) (fun _ => .bd 0 1) (fun _ => .bd 4 1) = false := by decide +kernel
example : runFar [] ⟨1, [], [(0, 1), (1, -2)]⟩ (fun j => .lim (j + 1))
    (fun _ => .bd 0 1) = true := by
  decide +kernel
example : runFar [] ⟨1, [], [(0, 1), (1, 2)]⟩ (fun j => .lim (j + 1))
    (fun _ => .bd 0 1) = false := by
  decide +kernel
example : runFar [] ⟨1, [], [(0, 1), (1, -2)]⟩ (fun _ => .lim 1) (fun _ => .bd 0 1) = false := by
  decide +kernel

example : runFin [der] (one 1 1) (fun _ => .bd 0 1) (fun _ => .bd 0 1) = true := by decide +kernel
example : runFin [der] (one 1 1) (fun _ => .bd 0 1) (fun _ => .bd (-1) 1) = false := by
  decide +kernel
example : runFin [der] (one 1 (-1)) (fun _ => .bd 0 1) (fun _ => .bd 0 1) = false := by
  decide +kernel
example : runFin [] ⟨1, [], [(0, 1), (1, -2)]⟩ (fun j => .lim (1 - j))
    (fun _ => .bd 0 1) = true := by
  decide +kernel
example : runFin [] ⟨1, [], [(0, 2), (1, -2)]⟩ (fun j => .lim (1 - j))
    (fun _ => .bd 0 1) = false := by
  decide +kernel

example : runRoot (fun j => .lim (1 - j)) = true := by decide +kernel
example : runRoot (fun _ => .lim 0) = false := by decide +kernel

end EndExample

end

end QED.FourLoop.Passage.Leg
