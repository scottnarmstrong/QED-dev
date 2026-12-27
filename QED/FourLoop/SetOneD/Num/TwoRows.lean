/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Rel.TwoCerts
public import QED.FourLoop.SetOneD.Num.TwoProd
public import QED.FourLoop.SetOneD.Num.WordNone

/-!
# The loops with at most one photon as combinations of master integrals

`row_eq`: the sums of the loops with one photon and one mass insertion, with two mass insertions and
with one mass insertion, times a polynomial `rowQ`, are combinations `rowE` of labels with three
loop momenta at the momentum `s`. The labels are packed labels of `Rel.sectors`.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num.TwoLoop

open QED.FourLoop.QuenchedLoop.Num.OneLoop

noncomputable section

/-! ### The rows -/

/-- The denominator of the row of the words with one photon and one mass insertion. -/
def rowQ1 : List (ℕ × ℕ × ℤ) := [(1, 1, 138240), (1, 2, 69120), (1, 3, 8640), (2, 1, -73728), (2,
  2, -36864), (2, 3, -4608), (3, 1, 9216), (3, 2, 4608), (3, 3, 576)]

/-- The coefficient of `up4` in the row of the words with one photon and one mass insertion. -/
def rowP1_4 : List (ℕ × ℕ × ℤ) := [(0, 1, 835584), (0, 2, 417792), (0, 3, 52224), (1, 0, -430080),
  (1, 1, -3908864), (1, 2, -1910272), (1, 3, -237824), (2, 0, 1280256), (2, 1, 7811840), (2, 2,
  3788608), (2, 3, 471104), (3, 0, -1680768), (3, 1, -8880064), (3, 2, -4303376), (3, 3, -535216),
  (4, 0, 1274304), (4, 1, 6397600), (4, 2, 3106328), (4, 3, 386656), (5, 0, -610464), (5, 1,
  -3063072), (5, 2, -1491180), (5, 3, -185808), (6, 0, 188736), (6, 1, 988968), (6, 2, 482742),
  (6, 3, 60216), (7, 0, -36576), (7, 1, -212824), (7, 2, -104192), (7, 3, -13009), (8, 0, 4032),
  (8, 1, 29224), (8, 2, 14366), (8, 3, 1795), (9, 0, -192), (9, 1, -2312), (9, 2, -1144), (9, 3,
  -143), (10, 1, 80), (10, 2, 40), (10, 3, 5)]

/-- The coefficient of `up5` in the row of the words with one photon and one mass insertion. -/
def rowP1_5 : List (ℕ × ℕ × ℤ) := [(1, 0, 921600), (1, 1, 414720), (1, 2, 46080), (2, 0,
  -2403840), (2, 1, -1067904), (2, 2, -116736), (3, 0, 2636544), (3, 1, 1164672), (3, 2, 126384),
  (4, 0, -1573248), (4, 1, -697056), (4, 2, -75936), (5, 0, 550464), (5, 1, 247104), (5, 2,
  27372), (6, 0, -112704), (6, 1, -51840), (6, 2, -5916), (7, 0, 12480), (7, 1, 5952), (7, 2,
  708), (8, 0, -576), (8, 1, -288), (8, 2, -36)]

/-- The coefficient of `up6` in the row of the words with one photon and one mass insertion. -/
def rowP1_6 : List (ℕ × ℕ × ℤ) := [(1, 0, -1505280), (1, 1, -806400), (1, 2, -138240), (1, 3,
  -7680), (2, 0, 3311616), (2, 1, 1735680), (2, 2, 290688), (2, 3, 15936), (3, 0, -2959872), (3,
  1, -1534080), (3, 2, -253248), (3, 3, -13680), (4, 0, 1370112), (4, 1, 712320), (4, 2, 117408),
  (4, 3, 6240), (5, 0, -344832), (5, 1, -182976), (5, 2, -30576), (5, 3, -1596), (6, 0, 44544),
  (6, 1, 24576), (6, 2, 4224), (6, 3, 216), (7, 0, -2304), (7, 1, -1344), (7, 2, -240), (7, 3,
  -12)]

/-- The coefficient of `up7` in the row of the words with one photon and one mass insertion. -/
def rowP1_7 : List (ℕ × ℕ × ℤ) := [(1, 0, -107520), (1, 1, 552960), (1, 2, 138240), (1, 3, 7680),
  (2, 0, 79104), (2, 1, -1635072), (2, 2, -371328), (2, 3, -19776), (3, 0, 165120), (3, 1,
  2067456), (3, 2, 429216), (3, 3, 21648), (4, 0, -266688), (4, 1, -1459392), (4, 2, -278736), (4,
  3, -13080), (5, 0, 157632), (5, 1, 628416), (5, 2, 111048), (5, 3, 4716), (6, 0, -46272), (6, 1,
  -168768), (6, 2, -27684), (6, 3, -1014), (7, 0, 6720), (7, 1, 27552), (7, 2, 4188), (7, 3, 120),
  (8, 0, -384), (8, 1, -2496), (8, 2, -348), (8, 3, -6), (9, 1, 96), (9, 2, 12)]

/-- The coefficient of `up8` in the row of the words with one photon and one mass insertion. -/
def rowP1_8 : List (ℕ × ℕ × ℤ) := [(1, 0, 92160), (1, 1, 668160), (1, 2, 126720), (2, 0, -141312),
  (2, 1, -1577472), (2, 2, -295104), (3, 0, 78336), (3, 1, 1548288), (3, 2, 291072), (4, 0,
  -18432), (4, 1, -821184), (4, 2, -158064), (5, 0, 1536), (5, 1, 254976), (5, 2, 51168), (6, 1,
  -46464), (6, 2, -9888), (7, 1, 4608), (7, 2, 1056), (8, 1, -192), (8, 2, -48)]

/-- The row of the words with one photon and one mass insertion. -/
def rowE1 : List (ℕ × List (ℕ × ℕ × ℤ)) := [(27487790967, rowP1_4), (233646225271, rowP1_5),
  (233646229367, rowP1_6), (371085178743, rowP1_7), (1264438441847, rowP1_8)]

/-- The denominator of the row of two mass insertions. -/
def rowQ2 : List (ℕ × ℕ × ℤ) := [(0, 1, 9216), (0, 2, 4608), (0, 3, 576)]

/-- The coefficient of `up4` in the row of two mass insertions. -/
def rowP2_4 : List (ℕ × ℕ × ℤ) := [(0, 0, -24576), (0, 1, -31744), (0, 2, -20480), (0, 3, -2560),
  (1, 0, 86016), (1, 1, 113664), (1, 2, 70656), (1, 3, 8832), (2, 0, -124416), (2, 1, -170432),
  (2, 2, -101632), (2, 3, -12704), (3, 0, 96768), (3, 1, 140256), (3, 2, 80064), (3, 3, 10008),
  (4, 0, -43776), (4, 1, -69360), (4, 2, -37920), (4, 3, -4740), (5, 0, 11520), (5, 1, 21096), (5,
  2, 11088), (5, 3, 1386), (6, 0, -1632), (6, 1, -3848), (6, 2, -1960), (6, 3, -245), (7, 0, 96),
  (7, 1, 384), (7, 2, 192), (7, 3, 24), (8, 1, -16), (8, 2, -8), (8, 3, -1)]

/-- The coefficient of `up7` in the row of two mass insertions. -/
def rowP2_7 : List (ℕ × ℕ × ℤ) := [(0, 0, 24576), (0, 1, 39936), (0, 2, -3072), (1, 0, -73728),
  (1, 1, -124416), (1, 2, 8448), (2, 0, 87552), (2, 1, 156864), (2, 2, -9024), (3, 0, -52992), (3,
  1, -104448), (3, 2, 4848), (4, 0, 17280), (4, 1, 39792), (4, 2, -1392), (5, 0, -2880), (5, 1,
  -8688), (5, 2, 204), (6, 0, 192), (6, 1, 1008), (6, 2, -12), (7, 1, -48)]

/-- The row of two mass insertions. -/
def rowE2 : List (ℕ × List (ℕ × ℕ × ℤ)) := [(27487790967, rowP2_4), (371085178743, rowP2_7)]

/-- The denominator of the row of one mass insertion. -/
def rowQ3 : List (ℕ × ℕ × ℤ) := [(0, 1, 1152), (0, 2, 288)]

/-- The coefficient of `up4` in the row of one mass insertion. -/
def rowP3_4 : List (ℕ × ℕ × ℤ) := [(0, 0, 3072), (0, 1, 2048), (0, 2, 512), (1, 0, -9216), (1, 1,
  -6656), (1, 2, -1664), (2, 0, 10944), (2, 1, 8832), (2, 2, 2208), (3, 0, -6624), (3, 1, -6240),
  (3, 2, -1560), (4, 0, 2160), (4, 1, 2544), (4, 2, 636), (5, 0, -360), (5, 1, -600), (5, 2,
  -150), (6, 0, 24), (6, 1, 76), (6, 2, 19), (7, 1, -4), (7, 2, -1)]

/-- The coefficient of `up7` in the row of one mass insertion. -/
def rowP3_7 : List (ℕ × ℕ × ℤ) := [(0, 0, -3072), (0, 1, -3072), (1, 0, 7680), (1, 1, 8448), (2,
  0, -7104), (2, 1, -9024), (3, 0, 3072), (3, 1, 4848), (4, 0, -624), (4, 1, -1392), (5, 0, 48),
  (5, 1, 204), (6, 1, -12)]

/-- The row of one mass insertion. -/
def rowE3 : List (ℕ × List (ℕ × ℕ × ℤ)) := [(27487790967, rowP3_4), (371085178743, rowP3_7)]

/-- The denominators of the rows. -/
def rowQ : Fin 4 → List (ℕ × ℕ × ℤ) := ![[], rowQ1, rowQ2, rowQ3]

/-- The rows. The row `0`, of the loops with two photons, is not given here. -/
def rowE : Fin 4 → List (ℕ × List (ℕ × ℕ × ℤ)) := ![[], rowE1, rowE2, rowE3]

/-! ### Values of labels -/

variable {d s : ℝ}

theorem combOf_append (Ss : List Sector) (r : Bool) (E E' : List (ℕ × List (ℕ × ℕ × ℤ))) :
    (Rel.combOf Ss r (E ++ E')).val d s =
      (Rel.combOf Ss r E).val d s + (Rel.combOf Ss r E').val d s := by
  simp [Rel.combOf, Comb.val]

theorem combOf_nil (Ss : List Sector) (r : Bool) : (Rel.combOf Ss r []).val d s = 0 := rfl

theorem combOf_cons {Ss : List Sector} {r : Bool} {κ : ℕ} {p : List (ℕ × ℕ × ℤ)}
    {E : List (ℕ × List (ℕ × ℕ × ℤ))} (l : Label) (h : Rel.unpack Ss κ = l)
    (h0 : 2 ^ Rel.deg l = 1) : (Rel.combOf Ss r ((κ, p) :: E)).val d s =
      evL p d s * (⟨l, r⟩ : Point).val d s + (Rel.combOf Ss r E).val d s := by
  have h1 : (2 : ℝ) ^ Rel.deg l = 1 := by exact_mod_cast h0
  simp [Rel.combOf, Comb.val, h, h1]

theorem tad_one (hd : d ∈ Dims) : tadFactor 1 d * ((d - 2) * (d - 4)) = 4 := by
  have h1 : d - 2 ≠ 0 := by have := hd.1; intro h; linarith
  have h2 : d - 4 ≠ 0 := by have := hd.2.1; intro h; linarith
  have e : Finset.Ico 1 3 = {1, 2} := rfl
  have h3 : (1 - d / 2) ≠ 0 := fun h => h1 (by linarith)
  have h4 : (2 - d / 2) ≠ 0 := fun h => h2 (by linarith)
  have h5 : tadFactor 1 d = 1 / ((1 - d / 2) * (2 - d / 2)) := by
    simp [tadFactor, e]
  rw [h5, one_div, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero h3 h4)]
  ring

/-- The value with a tadpole of power one, from the product. -/
theorem up_val {u l : Label} {r : Bool} {n : ℕ} (hn : n = 1) (h : Expands (fun _ _ => 0)
    [(fun _ _ => 1, ⟨u, r⟩), (fun d _ => -tadFactor n d, ⟨l, r⟩)]) (hd : d ∈ Dims) (hs : 0 < s) :
    (⟨l, r⟩ : Point).val d s = (d - 2) * (d - 4) / 4 * (⟨u, r⟩ : Point).val d s := by
  subst hn
  have h1 := h d hd s hs
  simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
  linear_combination (d - 2) * (d - 4) / 4 * h1 - (⟨l, r⟩ : Point).val d s / 4 * tad_one hd

/-- Two tadpoles with their only scalar product. -/
def restLabel (n : ℕ) : Label :=
  ⟨⟨2, [(1, [0, 1, 0]), (1, [1, 0, 0])], [(0, 1)]⟩, [1, n], [0]⟩

/-- Two tadpoles with all scalar products. -/
def twoTad (n : ℕ) : Label :=
  ⟨⟨2, [(1, [0, 1, 0]), (1, [1, 0, 0])], [(0, 1), (0, 2), (1, 2)]⟩, [1, n], [0, 0, 0]⟩

theorem full_tad : Full 2 [(1, [0, 1, 0]), (1, [1, 0, 0])] :=
  full_of_prob (k := 4) (by decide)
    (S := ⟨2, [(1, [0, 1, 0]), (1, [1, 0, 0])], [(0, 1), (0, 2), (1, 2)]⟩) (by decide +kernel)

theorem ok_tad : (⟨2, [(1, [0, 1, 0]), (1, [1, 0, 0])], [(0, 1)]⟩ : Sector).ok = true ∧
    (⟨2, [(1, [0, 1, 0]), (1, [1, 0, 0])], [(0, 1), (0, 2), (1, 2)]⟩ : Sector).ok = true ∧
    (⟨2, [(1, [0, 1, 0]), (1, [1, 0, 0])], [(0, 1), (0, 2), (1, 2)]⟩ : Sector).still = true ∧
    (⟨2, [(1, [0, 1, 0]), (1, [1, 0, 0])], [(0, 1)]⟩ : Sector).pairs [0] = [] ∧
    (⟨2, [(1, [0, 1, 0]), (1, [1, 0, 0])], [(0, 1), (0, 2), (1, 2)]⟩ : Sector).pairs [0, 0, 0] =
      [] := by decide +kernel

theorem rest_val (n : ℕ) (d s : ℝ) : (⟨restLabel n, true⟩ : Point).val d s =
    (⟨twoTad n, true⟩ : Point).val d s := by
  have h (t : ℝ) := val_dots (den := [1, n]) (n₁ := [0]) (n₂ := [0, 0, 0]) ok_tad.1 ok_tad.2.1
    rfl rfl (ok_tad.2.2.2.1.trans ok_tad.2.2.2.2.symm) full_tad d t
  simp only [Point.val, restLabel, twoTad, h]

theorem still_val (n : ℕ) (d s : ℝ) : (⟨twoTad n, true⟩ : Point).val d s =
    (⟨twoTad n, false⟩ : Point).val d s := by
  have h := val_still (l := twoTad n) ok_tad.2.1 ok_tad.2.2.1 rfl ok_tad.2.2.2.2 full_tad d s
  simp only [Point.val, h, ite_true, Bool.false_eq_true, ite_false]

/-! ### The certificates -/

/-- The certificate of the words at the momentum `s`. -/
theorem words_s (hd : d ∈ Dims) (hs : 0 < s) :
    0 = 8 * evL RelTwoWords.Q0 d s * total labelsS d s false / loopGamma d ^ 2 +
      (Rel.combOf RelTwoWords.sectors false RelTwoWords.E0).val d s := by
  have hp := packAll_sound RelTwoWords.pack0
  have hE : ∀ p ∈ packed RelTwoWords.sectors RelTwoWords.Q0 labelsS RelTwoWords.keys0 ++
      RelTwoWords.E0, Rel.Proper RelTwoWords.sectors p.1 := by
    intro p h
    rcases List.mem_append.1 h with h | h
    · exact packed_proper hp p h
    · revert p; decide +kernel
  have h := RelTwoWords.relation_of_check hE RelTwoWords.C0 d hd s hs
  rwa [combOf_append, packed_val hp (L := 2) loops_labels.1] at h

/-- The certificate of the words at rest. -/
theorem words_zero (hd : d ∈ Dims) (hs : 0 < s) :
    0 = 8 * evL RelTwoRest.Q0 d s * total labelsZero d s true / loopGamma d ^ 2 +
      (Rel.combOf RelTwoRest.sectors true RelTwoRest.E0).val d s := by
  have hp := packAll_sound RelTwoRest.pack0
  have hE : ∀ p ∈ packed RelTwoRest.sectors RelTwoRest.Q0 labelsZero RelTwoRest.keys0 ++
      RelTwoRest.E0, Rel.Proper RelTwoRest.sectors p.1 := by
    intro p h
    rcases List.mem_append.1 h with h | h
    · exact packed_proper hp p h
    · revert p; decide +kernel
  have h := RelTwoRest.relation_of_check hE RelTwoRest.C0 d hd s hs
  rwa [combOf_append, packed_val hp (L := 2) loops_labels.2.1] at h

/-- The certificate of the derivatives of the words at rest. -/
theorem words_one (hd : d ∈ Dims) (hs : 0 < s) :
    0 = 8 * evL RelTwoRest.Q1 d s * total labelsOne d s true / loopGamma d ^ 2 +
      (Rel.combOf RelTwoRest.sectors true RelTwoRest.E1).val d s := by
  have hp := packAll_sound RelTwoRest.pack1
  have hE : ∀ p ∈ packed RelTwoRest.sectors RelTwoRest.Q1 labelsOne RelTwoRest.keys1 ++
      RelTwoRest.E1, Rel.Proper RelTwoRest.sectors p.1 := by
    intro p h
    rcases List.mem_append.1 h with h | h
    · exact packed_proper hp p h
    · revert p; decide +kernel
  have h := RelTwoRest.relation_of_check hE RelTwoRest.C1 d hd s hs
  rwa [combOf_append, packed_val hp (L := 2) loops_labels.2.2] at h

/-! ### The rows of the reduction -/

/-- The value of the label `u` at the momentum `s`. -/
abbrev at' (u : Label) (d s : ℝ) : ℝ := (⟨u, false⟩ : Point).val d s

theorem dims_ne (hd : d ∈ Dims) : d ≠ 0 ∧ d - 2 ≠ 0 ∧ d - 3 ≠ 0 ∧ d - 4 ≠ 0 ∧ d - 5 ≠ 0 := by
  have h1 := hd.1
  have h2 := hd.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

/-- **The row of the words with one photon and one mass insertion.** -/
theorem row_one (hd : d ∈ Dims) (hs : 0 < s) :
    evL rowQ1 d s * photonOne oneTableD (only · 0) d s =
      (Rel.combOf Rel.sectors false rowE1).val d s := by
  obtain ⟨d0, d2, d3, d4, d5⟩ := dims_ne hd
  have s0 := hs.ne'
  have s2 : s + 2 ≠ 0 := by positivity
  have s4 : s + 4 ≠ 0 := by positivity
  have h0 := photonOne_total hd hs
  have h1 := words_s hd hs
  have h2 := words_zero hd hs
  have h3 := words_one hd hs
  rw [RelTwoWords.E0, combOf_cons low6 rfl rfl, combOf_cons low8 rfl rfl, combOf_cons low7 rfl rfl,
    combOf_cons low5 rfl rfl, combOf_cons low4 rfl rfl, combOf_nil, up_val rfl prod6 hd hs,
    up_val rfl prod8 hd hs, up_val rfl prod7 hd hs, up_val rfl prod5 hd hs,
    up_val rfl (prod4 false) hd hs] at h1
  rw [RelTwoRest.E0, combOf_nil] at h2
  rw [RelTwoRest.E1, combOf_cons (restLabel 1) rfl rfl, combOf_nil, rest_val, still_val,
    show twoTad 1 = low4 from rfl, up_val rfl (prod4 false) hd hs] at h3
  rw [rowE1, combOf_cons up4 rfl rfl, combOf_cons up5 rfl rfl, combOf_cons up6 rfl rfl,
    combOf_cons up7 rfl rfl, combOf_cons up8 rfl rfl, combOf_nil]
  rw [sub_div, sub_div, mul_div_assoc] at h0
  rw [mul_div_assoc] at h1 h2 h3
  generalize total labelsS d s false / loopGamma d ^ 2 = tS at *
  generalize total labelsZero d s true / loopGamma d ^ 2 = t0 at *
  generalize total labelsOne d s true / loopGamma d ^ 2 = t1 at *
  generalize photonOne oneTableD (only · 0) d s = P at *
  generalize (⟨up4, false⟩ : Point).val d s = y4 at *
  generalize (⟨up5, false⟩ : Point).val d s = y5 at *
  generalize (⟨up6, false⟩ : Point).val d s = y6 at *
  generalize (⟨up7, false⟩ : Point).val d s = y7 at *
  generalize (⟨up8, false⟩ : Point).val d s = y8 at *
  simp only [evL_cons, evL_nil, RelTwoWords.Q0, RelTwoRest.Q0, RelTwoRest.Q1, rowQ1, rowP1_4,
    rowP1_5, rowP1_6, rowP1_7, rowP1_8] at *
  push_cast at *
  have h0' : 24 * d * s * P = 2 * d * tS - 2 * d * t0 - s * t1 := by
    field_simp at h0
    linear_combination h0
  have hK : s * (s + 2) * (d - 4) ≠ 0 := by positivity
  refine mul_left_cancel₀ hK ?_
  linear_combination (24 * (d - 5) * (d - 3) * (d - 4) * (s + 4) ^ 2 * s * (s + 2)) * h0' -
    6 * d * (d - 5) * h1 +
    2 * d * (24 * (d - 5) * (d - 3) * (d - 4) * (s + 4) ^ 2 * s * (s + 2)) / 8 * h2 -
    s ^ 2 * (s + 2) * (d - 3) * (d - 4) * (s + 4) ^ 2 * h3

/-- The certificates of the labels with higher powers. -/
theorem powers_two (hd : d ∈ Dims) (hs : 0 < s) :
    0 = (Rel.combOf RelTwoWords.sectors false RelTwoWords.E1).val d s ∧
    0 = (Rel.combOf RelTwoWords.sectors false RelTwoWords.E2).val d s ∧
    0 = (Rel.combOf RelTwoRest.sectors true RelTwoRest.E2).val d s :=
  ⟨RelTwoWords.relation_of_check (by decide +kernel) RelTwoWords.C1 d hd s hs,
    RelTwoWords.relation_of_check (by decide +kernel) RelTwoWords.C2 d hd s hs,
    RelTwoRest.relation_of_check (by decide +kernel) RelTwoRest.C2 d hd s hs⟩

/-- **The labels with one loop momentum** as combinations of labels with three. -/
theorem none_vals (hd : d ∈ Dims) (hs : 0 < s) :
    (bubbleAt 1 1).val d s = ((d - 2) * (d - 4) / 4) ^ 2 * at' up7 d s ∧
    2 * (s + 4) * (bubbleAt 1 2).val d s = -((d - 2) * (d - 4) / 4) ^ 2 *
      (2 * (d - 3) * at' up7 d s + (d - 2) * at' up4 d s) ∧
    s * (s + 4) ^ 2 * (bubbleAt 2 2).val d s = ((d - 2) * (d - 4) / 4) ^ 2 *
      (((d - 3) * (d - 6) * s - 4 * (d - 3)) * at' up7 d s +
        (-2 * d ^ 2 + 10 * d - 12 - (d - 2) * s) * at' up4 d s) ∧
    8 * (tadpoleAt 3).val d s =
      ((d - 2) * (d - 4) / 4) ^ 2 * ((d - 2) * (d - 4)) * at' up4 d s := by
  have s0 := hs.ne'
  obtain ⟨h1, h2, h3⟩ := powers_two hd hs
  have x7 := up_val rfl prod7 hd hs
  have x4 := up_val rfl (prod4 false) hd hs
  have b11 := up_val rfl prod0 hd hs
  have b12 := up_val rfl prod1 hd hs
  have b22 := up_val rfl prod2 hd hs
  have b3 := up_val rfl (prod3 true) hd hs
  rw [show up0 = low7 from rfl, x7] at b11
  rw [show up3 = twoTad 3 from rfl] at b3
  rw [RelTwoWords.E1, combOf_cons up1 rfl rfl, combOf_cons low7 rfl rfl, combOf_cons low4 rfl rfl,
    combOf_nil, x7, x4] at h1
  rw [RelTwoWords.E2, combOf_cons up2 rfl rfl, combOf_cons low7 rfl rfl, combOf_cons low4 rfl rfl,
    combOf_nil, x7, x4] at h2
  rw [RelTwoRest.E2, combOf_cons (restLabel 3) rfl rfl, combOf_cons (restLabel 1) rfl rfl,
    combOf_nil, rest_val, rest_val, still_val 1, show twoTad 1 = low4 from rfl, x4] at h3
  rw [show bubbleAt 1 1 = ⟨low0, false⟩ from rfl, show bubbleAt 1 2 = ⟨low1, false⟩ from rfl,
    show bubbleAt 2 2 = ⟨low2, false⟩ from rfl, show tadpoleAt 3 = ⟨low3, true⟩ from rfl,
    b11, b12, b22, b3]
  generalize (⟨up1, false⟩ : Point).val d s = u1 at *
  generalize (⟨up2, false⟩ : Point).val d s = u2 at *
  generalize (⟨twoTad 3, true⟩ : Point).val d s = u3 at *
  simp only [at']
  generalize (⟨up4, false⟩ : Point).val d s = y4 at *
  generalize (⟨up7, false⟩ : Point).val d s = y7 at *
  simp only [evL_cons, evL_nil] at h1 h2 h3
  push_cast at h1 h2 h3
  refine ⟨by ring, ?_, ?_, ?_⟩
  · refine mul_left_cancel₀ s0 ?_
    linear_combination -((d - 2) * (d - 4) / 4) / 2 * h1
  · linear_combination ((d - 2) * (d - 4) / 4) / 2 * h2
  · linear_combination -((d - 2) * (d - 4) / 4) / 2 * h3

/-- **The row of the loop with two mass insertions.** -/
theorem row_two (hd : d ∈ Dims) (hs : 0 < s) : evL rowQ2 d s * insertTwo d s =
    (Rel.combOf Rel.sectors false rowE2).val d s := by
  have s0 := hs.ne'
  obtain ⟨h1, h2, h3, h4⟩ := none_vals hd hs
  have h := wordNone.2 d hd s hs
  simp only [combTwo, Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  have h' : 9 * s * insertTwo d s = 3 * (d - 1) * (4 - d) * (bubbleAt 1 1).val d s -
      12 * (d - 1) * (bubbleAt 1 2).val d s - 12 * s * (d - 1) * (bubbleAt 2 2).val d s +
      2 * s * (d - 1) * (5 - d) * (tadpoleAt 3).val d s := by
    rw [h]
    field_simp
    ring
  rw [rowE2, combOf_cons up4 rfl rfl, combOf_cons up7 rfl rfl, combOf_nil]
  simp only [evL_cons, evL_nil, rowQ2, rowP2_4, rowP2_7, at'] at *
  push_cast
  linear_combination 64 * (s + 4) ^ 2 * h' + 192 * (s + 4) ^ 2 * (d - 1) * (4 - d) * h1 -
    384 * (s + 4) * (d - 1) * h2 - 768 * (d - 1) * h3 +
    16 * s * (s + 4) ^ 2 * (d - 1) * (5 - d) * h4

/-- **The row of the loop with one mass insertion.** -/
theorem row_three (hd : d ∈ Dims) (hs : 0 < s) : evL rowQ3 d s * insertOne d s =
    (Rel.combOf Rel.sectors false rowE3).val d s := by
  have s0 := hs.ne'
  obtain ⟨h1, h2, h3, h4⟩ := none_vals hd hs
  have h := wordNone.1 d hd s hs
  simp only [combOne, Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  have h' : 9 * s * insertOne d s = 6 * (d - 1) * (4 - d) * (bubbleAt 1 1).val d s -
      24 * (d - 1) * (bubbleAt 1 2).val d s - 4 * s * (d - 1) * (tadpoleAt 3).val d s := by
    rw [h]
    field_simp
    ring
  rw [rowE3, combOf_cons up4 rfl rfl, combOf_cons up7 rfl rfl, combOf_nil]
  simp only [evL_cons, evL_nil, rowQ3, rowP3_4, rowP3_7, at'] at *
  push_cast
  linear_combination 32 * (s + 4) * h' + 192 * (s + 4) * (d - 1) * (4 - d) * h1 -
    384 * (d - 1) * h2 - 16 * s * (s + 4) * (d - 1) * h4

/-- **The loops with at most one photon as combinations of labels with three loop momenta.** The
row `0`, of the loops with two photons, is not part of the statement. -/
theorem row_eq : ∀ w : Fin 4, w ≠ 0 → ∀ d ∈ Dims, ∀ s, 0 < s →
    evL (rowQ w) d s * bareLoop oneTableD d s w = (Rel.combOf Rel.sectors false (rowE w)).val d s
  | 0, h, _, _, _, _ => absurd rfl h
  | 1, _, _, hd, _, hs => row_one hd hs
  | 2, _, _, hd, _, hs => row_two hd hs
  | 3, _, _, hd, _, hs => row_three hd hs

/-- The packed labels of the rows belong to the sectors. -/
theorem row_proper : ∀ w, ∀ p ∈ rowE w, Rel.Proper Rel.sectors p.1 := by decide +kernel

end

end QED.FourLoop.QuenchedLoop.Num.TwoLoop
