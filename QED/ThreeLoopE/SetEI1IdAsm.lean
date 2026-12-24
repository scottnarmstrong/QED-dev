/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1IdAe
public import QED.ThreeLoopE.SetEI1IdURow

/-!
# `I1H7` from the bridges of the 29 terms and the sum of their rows

* `I1IdBridge v R`: the value `v` of a term is the sum of its rows `R` in the common table, almost
  everywhere. `I1IdBridge.of_point` takes a bridge at fixed parameters.
* `I1IdBridges d6`: the bridges of all 29 terms; `d6` is the value of `T(12,13;6)` with its sign.
* `I1IdGtSum`, `I1IdLtSum`: the sum of all rows is the table `WB1` in the chart. `.of_point` takes
  the identity at fixed `s`, `g`, `u`.
* `i1H7_of_rows`: `I1H7 i1TabWB1` from these, **conditional** on them.
-/

public section

open MeasureTheory QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE

/-- The rows of all terms, in the order of `idURow`. -/
@[expose] def i1IdRowAll : List (ℕ × MwordTable.Input) :=
  i1IdRowN86 ++ i1IdRowN82 ++ i1IdRowN84 ++ i1IdRowN91 ++ i1IdRowN97 ++ i1IdRowN93 ++ i1IdRowN95
  ++ i1IdRowN122 ++ i1IdRowN127 ++ i1IdRowN123 ++ i1IdRowN126 ++ i1IdRowN134 ++ i1IdRowN137 ++
  i1IdRowN135 ++ i1IdRowN136 ++ i1IdRowD10122 ++ i1IdRowD11134 ++ i1IdRowD12136 ++ i1IdRowD11101
  ++ i1IdRowD12103 ++ i1IdRowD12137 ++ i1IdRowD11135 ++ i1IdRowR8122 ++ i1IdRowR8114 ++
  i1IdRowR8126 ++ i1IdRowR1191 ++ i1IdRowR1293 ++ i1IdRowR1195 ++ i1IdRowR1297

/-- The packed rows are these rows. -/
theorem idURow_eq :
    @Eq (List IdRowT) (idURow.map fun r => (r.1, r.2.toInput idUW1)) i1IdRowAll := by
  simp only [idURow, i1IdRowAll, List.map_append]
  rw [idRN86_eq, idRN82_eq, idRN84_eq, idRN91_eq, idRN97_eq, idRN93_eq, idRN95_eq, idRN122_eq,
    idRN127_eq, idRN123_eq, idRN126_eq, idRN134_eq, idRN137_eq, idRN135_eq, idRN136_eq,
    idRD10122_eq, idRD11134_eq, idRD12136_eq, idRD11101_eq, idRD12103_eq, idRD12137_eq,
    idRD11135_eq, idRR8122_eq, idRR8114_eq, idRR8126_eq, idRR1191_eq, idRR1293_eq,
    idRR1195_eq, idRR1297_eq]

theorem i1IdSum_append (L : List ℝ) (h D k m u : ℝ) (R R' : List (ℕ × MwordTable.Input)) :
    i1IdSum L h D k m u (R ++ R') = i1IdSum L h D k m u R + i1IdSum L h D k m u R' := by
  simp [i1IdSum]

/-- The sum of rows at the parameters `c = (h, D, k)`. -/
@[expose] noncomputable def i1IdAt (c : ℝ × ℝ × ℝ) (u : ℝ) (R : List (ℕ × MwordTable.Input)) : ℝ :=
  i1IdSum (i1IdL c.1 c.2.1 c.2.2 √(c.2.2 * (c.2.1 + c.2.2))) c.1 c.2.1 c.2.2
    √(c.2.2 * (c.2.1 + c.2.2)) u R

/-! ### The bridges -/

/-- **The value `v` is the sum of the rows `R`**, for almost every `(p, q)` and `u`. -/
@[expose] def I1IdBridge (v : ℝ → ℝ → ℝ → ℝ → ℝ) (R : List (ℕ × MwordTable.Input)) : Prop :=
  ∀ᵐ x ∂i1fDlog2, ∀ᵐ u ∂dlogMeasure,
    v (i1BTri x.1 x.2).1 (i1BTri x.1 x.2).2.1 (i1BTri x.1 x.2).2.2 u = i1IdAt (i1BTri x.1 x.2) u R

/-- **From a bridge at fixed parameters.** All conditions that hold almost everywhere are given; `Z`
is a further finite set of values of `u`. -/
theorem I1IdBridge.of_point {v : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {R : List (ℕ × MwordTable.Input)}
    (Z : ℝ → ℝ → ℝ → Finset ℝ)
    (H : ∀ {h D k m u : ℝ}, I1IdDom h D k m → I1IdGen h D k → I1BGen h D k u →
      u ∉ i1IdL h D k m → u ∉ Z h D k →
        v h D k m u = i1IdSum (i1IdL h D k m) h D k m u R) :
    I1IdBridge (fun h D k u => v h D k √(k * (D + k)) u) R := by
  filter_upwards [i1Id_ae] with x ⟨h, D, k, e, hE, hP, hu⟩
  have hZ : ∀ᵐ u ∂dlogMeasure, ∀ r ∈ Z h D k, u ≠ r :=
    (ae_ball_iff (Finset.countable_toSet _)).2 fun r _ => i1B_ae_ne r
  filter_upwards [hu, hZ] with u ⟨hG, hL⟩ hz
  rw [e]
  exact H hP hE hG hL fun hm => hz u hm rfl

theorem I1IdBridge.add {v v' : ℝ → ℝ → ℝ → ℝ → ℝ} {R R' : List (ℕ × MwordTable.Input)}
    (H : I1IdBridge v R) (H' : I1IdBridge v' R') :
    I1IdBridge (fun h D k u => v h D k u + v' h D k u) (R ++ R') := by
  filter_upwards [H, H'] with x hx hx'
  filter_upwards [hx, hx'] with u hu hu'
  rw [hu, hu', i1IdAt, i1IdAt, i1IdAt, i1IdSum_append]

/-- **The bridges of the 29 terms.** The values are those of `i1BVal29`, with their signs. -/
structure I1IdBridges (d6 : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  /-- The term `N86`. -/
  n86 : I1IdBridge (fun h D k u => i1BValN86 h D k √(k * (D + k)) u) i1IdRowN86
  /-- The term `N82`. -/
  n82 : I1IdBridge i1BValN82 i1IdRowN82
  /-- The term `N84`. -/
  n84 : I1IdBridge i1BValN84 i1IdRowN84
  /-- The term `N91`. -/
  n91 : I1IdBridge (i1BValN9 0) i1IdRowN91
  /-- The term `N97`. -/
  n97 : I1IdBridge (i1BValN9 2) i1IdRowN97
  /-- The term `N93`. -/
  n93 : I1IdBridge (fun h D k u => -i1BValN9 1 h D k u) i1IdRowN93
  /-- The term `N95`. -/
  n95 : I1IdBridge i1BValN95 i1IdRowN95
  /-- The term `N122`. -/
  n122 : I1IdBridge i1BValN122 i1IdRowN122
  /-- The term `N127`. -/
  n127 : I1IdBridge i1BValN127 i1IdRowN127
  /-- The term `N123`. -/
  n123 : I1IdBridge i1BValN123 i1IdRowN123
  /-- The term `N126`. -/
  n126 : I1IdBridge (fun h D k u => i1BValN126 h D k √(k * (D + k)) u) i1IdRowN126
  /-- The term `N134`. -/
  n134 : I1IdBridge i1BValN134 i1IdRowN134
  /-- The term `N137`. -/
  n137 : I1IdBridge i1BValN137 i1IdRowN137
  /-- The term `N135`. -/
  n135 : I1IdBridge i1BValN135 i1IdRowN135
  /-- The term `N136`. -/
  n136 : I1IdBridge (fun h D k u => i1BValN136 h D k √(k * (D + k)) u) i1IdRowN136
  /-- The term `T10122`. -/
  d2 : I1IdBridge i1BValG2 i1IdRowD10122
  /-- The term `T11134`. -/
  d4 : I1IdBridge i1BValG4 i1IdRowD11134
  /-- The term `T12136`. -/
  d6 : I1IdBridge d6 i1IdRowD12136
  /-- The term `T11101`. -/
  d1 : I1IdBridge i1BValP1 i1IdRowD11101
  /-- The term `T12103`. -/
  d3 : I1IdBridge i1BValP3 i1IdRowD12103
  /-- The term `T12137`. -/
  d7 : I1IdBridge i1BValG7 i1IdRowD12137
  /-- The term `T11135`. -/
  d5 : I1IdBridge i1BValG5 i1IdRowD11135
  /-- The term `R8122`. -/
  r2 : I1IdBridge i1BValR8122 i1IdRowR8122
  /-- The term `R8114`. -/
  r4 : I1IdBridge i1BValR8114 i1IdRowR8114
  /-- The term `R8126`. -/
  r6 : I1IdBridge (fun h D k u => i1BValR8126 h D k √(k * (D + k)) u) i1IdRowR8126
  /-- The term `R1191`. -/
  r1 : I1IdBridge i1BValR1191 i1IdRowR1191
  /-- The term `R1293`. -/
  r3 : I1IdBridge i1BValR1293 i1IdRowR1293
  /-- The term `R1195`. -/
  r5 : I1IdBridge i1BValR1195 i1IdRowR1195
  /-- The term `R1297`. -/
  r7 : I1IdBridge i1BValR1297 i1IdRowR1297

/-- The sum of the 29 values is the sum of all rows. -/
theorem I1IdBridges.sum {d6 : ℝ → ℝ → ℝ → ℝ → ℝ} (H : I1IdBridges d6) :
    I1IdBridge (i1BVal29 d6) i1IdRowAll := by
  have h1 :=
    H.n86 |>.add H.n82 |>.add H.n84 |>.add H.n91 |>.add H.n97 |>.add H.n93 |>.add H.n95
    |>.add H.n122 |>.add H.n127 |>.add H.n123 |>.add H.n126 |>.add H.n134 |>.add H.n137
    |>.add H.n135 |>.add H.n136 |>.add H.d2 |>.add H.d4 |>.add H.d6 |>.add H.d1 |>.add H.d3
    |>.add H.d7 |>.add H.d5 |>.add H.r2 |>.add H.r4 |>.add H.r6 |>.add H.r1 |>.add H.r3
    |>.add H.r5 |>.add H.r7
  filter_upwards [h1] with x hx
  filter_upwards [hx] with u hu
  refine Eq.trans ?_ hu
  simp only [i1BVal29]
  ring

/-! ### The sum of the rows -/

/-- **The sum of all rows is the table `WB1` in the chart `gt`**, almost everywhere. -/
@[expose] def I1IdGtSum : Prop := ∀ᵐ x ∂i1fDlog2, x.2 < x.1 → ∀ᵐ u ∂dlogMeasure,
  i1IdAt (i1BTri x.1 x.2) u i1IdRowAll = i1B1Gt x.2 (i1WB2Par ((1 + x.1) / (1 + x.2))) u

/-- **The sum of all rows is the table `WB1` in the chart `lt`**, almost everywhere. -/
@[expose] def I1IdLtSum : Prop := ∀ᵐ x ∂i1fDlog2, x.1 < x.2 → ∀ᵐ u ∂dlogMeasure,
  i1IdAt (i1BTri x.1 x.2) u i1IdRowAll =
    i1B1Lt (x.1 * ((1 + x.2) / (1 + x.1))) (i1WB2Par ((1 + x.2) / (1 + x.1))) u

/-- From the identity at fixed `s`, `g`, `u`, chart `gt`. -/
theorem I1IdGtSum.of_point (H : ∀ {s g u : ℝ}, 0 < s → 0 < g → 0 < u →
    I1IdDom (s * (1 + g) ^ 2 + 2 * g + 1) (-(2 * g + 1)) ((1 + g) ^ 2) ((1 + g) * g) →
    I1IdGen (s * (1 + g) ^ 2 + 2 * g + 1) (-(2 * g + 1)) ((1 + g) ^ 2) →
    u ∉ i1IdL (s * (1 + g) ^ 2 + 2 * g + 1) (-(2 * g + 1)) ((1 + g) ^ 2) ((1 + g) * g) →
    i1IdSum (i1IdL (s * (1 + g) ^ 2 + 2 * g + 1) (-(2 * g + 1)) ((1 + g) ^ 2) ((1 + g) * g))
      (s * (1 + g) ^ 2 + 2 * g + 1) (-(2 * g + 1)) ((1 + g) ^ 2) ((1 + g) * g) u i1IdRowAll =
        i1B1Gt s g u) : I1IdGtSum := by
  filter_upwards [i1Id_ae, i1B_ae_pq] with x ⟨h, D, k, e, hE, hP, hu⟩ ⟨_, hq, _, _⟩ hlt
  obtain ⟨hg, e', em⟩ := i1BTri_gt hq hlt
  rw [e'] at e ⊢
  obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e
  rw [em] at hP hu
  filter_upwards [hu] with u ⟨hG, hL⟩
  simp only [i1IdAt, em]
  exact H hq hg hG.hu hP hE hL

/-- From the identity at fixed `s`, `g`, `u`, chart `lt`. -/
theorem I1IdLtSum.of_point (H : ∀ {s g u : ℝ}, 0 < s → 0 < g → 0 < u →
    I1IdDom (s * g ^ 2) (2 * g + 1) (g ^ 2) ((1 + g) * g) →
    I1IdGen (s * g ^ 2) (2 * g + 1) (g ^ 2) →
    u ∉ i1IdL (s * g ^ 2) (2 * g + 1) (g ^ 2) ((1 + g) * g) →
    i1IdSum (i1IdL (s * g ^ 2) (2 * g + 1) (g ^ 2) ((1 + g) * g)) (s * g ^ 2) (2 * g + 1) (g ^ 2)
      ((1 + g) * g) u i1IdRowAll = i1B1Lt s g u) : I1IdLtSum := by
  filter_upwards [i1Id_ae, i1B_ae_pq] with x ⟨h, D, k, e, hE, hP, hu⟩ ⟨hp, hq, _, _⟩ hlt
  obtain ⟨hg, e', em⟩ := i1BTri_lt hp hlt
  rw [e'] at e ⊢
  obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e
  rw [em] at hP hu
  filter_upwards [hu] with u ⟨hG, hL⟩
  simp only [i1IdAt, em]
  exact H (by positivity) hg hG.hu hP hE hL

/-! ### The assembly -/

variable {d6 : ℝ → ℝ → ℝ → ℝ → ℝ}

/-- The identity of the sum of the 29 values with the table `i1TabWB1`. -/
theorem i1H7Table_of_rows (H : I1IdBridges d6) (hgt : I1IdGtSum) (hlt : I1IdLtSum) :
    I1H7Table (i1BVal29 d6) := by
  filter_upwards [H.sum, hgt, hlt, i1B_ae_pq] with x hx hxg hxl ⟨_, _, hne, _⟩
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [hx, hxl h] with u h1 h2
    rw [h1, h2, i1TabWB1, ite_eq_right h.not_gt]
  · filter_upwards [hx, hxg h] with u h1 h2
    rw [h1, h2, i1TabWB1, ite_eq_left h]

/-- **`I1H7` for the table `i1TabWB1`**, conditional on the value of `T(12,13;6)`, the bridges of
the 29 terms, and the sum of the rows in the two charts. -/
theorem i1H7_of_rows (hd6 : I1H7Term (fun y => -i1BTD 12 13 6 y) d6) (H : I1IdBridges d6)
    (hgt : I1IdGtSum) (hlt : I1IdLtSum) : I1H7 i1TabWB1 :=
  i1H7_of_open hd6 (i1H7Table_of_rows H hgt hlt)

end QED.ThreeLoopE
