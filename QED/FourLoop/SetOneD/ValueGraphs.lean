/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ValueSum

/-!
# The graphs of the polarization as integrals over photon parameters

At spacelike momentum the 15 graphs without counterterm (`bare_value`) and the graphs with one or
two mass insertions (`two_value`, `one_value`, `twice_value`) are integrals of `loopTensorAt` over
the parameters of the inner photons, for every polarization of the external photons.
-/

@[expose] public section
open QED.WickModel QED.ChainProof.SetALinkV
open QED.OrderNine.Campaign.Source
namespace QED.FourLoop.QuenchedLoop.Euclid
noncomputable section
open Complex MeasureTheory Set
open QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.Graded QED.OrderNine QED.Numerical.Level
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open QED.PowerCounting.Polarization.Book
open QED.FourLoop.DressedLoop.PolarizationValue QED.FourLoop.Turn
open QED.FourLoop.QuenchedLoop.Rows QED.FourLoop.Nested
open QED.ChainProof.SetANestedAt (spVec)
open QED.ChainPilot.KS (Physical)
open QED.GradedProof QED.GradedProof.VP2 QED.GradedProof.RPi4 QED.TwoLoop
open scoped QED.TwoLoop.Enumeration

variable {n : ℕ}

/-! ### The words of the graphs -/

theorem spells_mark_bare0_0 : Spells env_bare0 mark_bare0_0 1
    [.leg, .light 0, .light 0, .light 1, .light 1] := by
  constructor <;> decide +kernel

theorem spells_mark_bare0_1 : Spells env_bare0 mark_bare0_1 2
    [.light 0, .leg, .light 0, .light 1, .light 1] := by
  constructor <;> decide +kernel

theorem spells_mark_bare0_2 : Spells env_bare0 mark_bare0_2 3
    [.light 0, .light 0, .leg, .light 1, .light 1] := by
  constructor <;> decide +kernel

theorem spells_mark_bare0_3 : Spells env_bare0 mark_bare0_3 4
    [.light 0, .light 0, .light 1, .leg, .light 1] := by
  constructor <;> decide +kernel

theorem spells_mark_bare0_4 : Spells env_bare0 mark_bare0_4 5
    [.light 0, .light 0, .light 1, .light 1, .leg] := by
  constructor <;> decide +kernel

theorem spells_mark_bare1_0 : Spells env_bare1 mark_bare1_0 1
    [.leg, .light 0, .light 1, .light 0, .light 1] := by
  constructor <;> decide +kernel

theorem spells_mark_bare1_1 : Spells env_bare1 mark_bare1_1 2
    [.light 0, .leg, .light 1, .light 0, .light 1] := by
  constructor <;> decide +kernel

theorem spells_mark_bare1_2 : Spells env_bare1 mark_bare1_2 3
    [.light 0, .light 1, .leg, .light 0, .light 1] := by
  constructor <;> decide +kernel

theorem spells_mark_bare1_3 : Spells env_bare1 mark_bare1_3 4
    [.light 0, .light 1, .light 0, .leg, .light 1] := by
  constructor <;> decide +kernel

theorem spells_mark_bare1_4 : Spells env_bare1 mark_bare1_4 5
    [.light 0, .light 1, .light 0, .light 1, .leg] := by
  constructor <;> decide +kernel

theorem spells_mark_bare2_0 : Spells env_bare2 mark_bare2_0 1
    [.leg, .light 0, .light 1, .light 1, .light 0] := by
  constructor <;> decide +kernel

theorem spells_mark_bare2_1 : Spells env_bare2 mark_bare2_1 2
    [.light 0, .leg, .light 1, .light 1, .light 0] := by
  constructor <;> decide +kernel

theorem spells_mark_bare2_2 : Spells env_bare2 mark_bare2_2 3
    [.light 0, .light 1, .leg, .light 1, .light 0] := by
  constructor <;> decide +kernel

theorem spells_mark_bare2_3 : Spells env_bare2 mark_bare2_3 4
    [.light 0, .light 1, .light 1, .leg, .light 0] := by
  constructor <;> decide +kernel

theorem spells_mark_bare2_4 : Spells env_bare2 mark_bare2_4 5
    [.light 0, .light 1, .light 1, .light 0, .leg] := by
  constructor <;> decide +kernel

theorem spells_mark_kin1_0 : Spells env_single mark_kin1_0 1
    [.leg, .mass, .light 0, .light 0] := by
  constructor <;> decide +kernel

theorem spells_mark_kin1_1 : Spells env_single mark_kin1_1 2
    [.mass, .leg, .light 0, .light 0] := by
  constructor <;> decide +kernel

theorem spells_mark_kin1_2 : Spells env_single mark_kin1_2 3
    [.mass, .light 0, .leg, .light 0] := by
  constructor <;> decide +kernel

theorem spells_mark_kin1_3 : Spells env_single mark_kin1_3 4
    [.mass, .light 0, .light 0, .leg] := by
  constructor <;> decide +kernel

theorem spells_mark_kin2_0 : Spells env_single mark_kin2_0 1
    [.leg, .light 0, .mass, .light 0] := by
  constructor <;> decide +kernel

theorem spells_mark_kin2_1 : Spells env_single mark_kin2_1 2
    [.light 0, .leg, .mass, .light 0] := by
  constructor <;> decide +kernel

theorem spells_mark_kin2_2 : Spells env_single mark_kin2_2 3
    [.light 0, .mass, .leg, .light 0] := by
  constructor <;> decide +kernel

theorem spells_mark_kin2_3 : Spells env_single mark_kin2_3 4
    [.light 0, .mass, .light 0, .leg] := by
  constructor <;> decide +kernel

theorem spells_mark_kin3_0 : Spells env_single mark_kin3_0 1
    [.leg, .light 0, .light 0, .mass] := by
  constructor <;> decide +kernel

theorem spells_mark_kin3_1 : Spells env_single mark_kin3_1 2
    [.light 0, .leg, .light 0, .mass] := by
  constructor <;> decide +kernel

theorem spells_mark_kin3_2 : Spells env_single mark_kin3_2 3
    [.light 0, .light 0, .leg, .mass] := by
  constructor <;> decide +kernel

theorem spells_mark_kin3_3 : Spells env_single mark_kin3_3 4
    [.light 0, .light 0, .mass, .leg] := by
  constructor <;> decide +kernel

theorem spells_line_after : Spells loopEnv line_after 1
    [.leg, .mass] := by
  constructor <;> decide +kernel

theorem spells_line_before : Spells loopEnv line_before 2
    [.mass, .leg] := by
  constructor <;> decide +kernel

theorem spells_mark_one_0 : Spells loopEnv mark_one_0 1
    [.leg, .mass, .mass] := by
  constructor <;> decide +kernel

theorem spells_mark_one_1 : Spells loopEnv mark_one_1 2
    [.mass, .leg, .mass] := by
  constructor <;> decide +kernel

theorem spells_mark_one_2 : Spells loopEnv mark_one_2 3
    [.mass, .mass, .leg] := by
  constructor <;> decide +kernel

/-- The words of the 15 graphs, in the order of `bareSum`. -/
def bareWords : List (List (Letter 2)) :=
  [[.leg, .light 0, .light 0, .light 1, .light 1],
    [.leg, .light 0, .light 1, .light 0, .light 1],
    [.leg, .light 0, .light 1, .light 1, .light 0],
    [.light 0, .light 0, .leg, .light 1, .light 1],
    [.light 0, .light 0, .light 1, .light 1, .leg],
    [.light 0, .light 0, .light 1, .leg, .light 1],
    [.light 0, .leg, .light 0, .light 1, .light 1],
    [.light 0, .light 1, .light 0, .light 1, .leg],
    [.light 0, .light 1, .light 0, .leg, .light 1],
    [.light 0, .leg, .light 1, .light 1, .light 0],
    [.light 0, .leg, .light 1, .light 0, .light 1],
    [.light 0, .light 1, .light 1, .leg, .light 0],
    [.light 0, .light 1, .light 1, .light 0, .leg],
    [.light 0, .light 1, .leg, .light 1, .light 0],
    [.light 0, .light 1, .leg, .light 0, .light 1]]

theorem bare_words : loopWords 2 0 =
    (bareWords ++ bareWords.map (List.map (rename (Equiv.swap 0 1)))).toFinset ∧
      (bareWords ++ bareWords.map (List.map (rename (Equiv.swap 0 1)))).Nodup := by
  constructor <;> decide +kernel

/-- The words of the graphs with one photon and one insertion, in the order of `Rows.massTwo`. -/
def markWords : List (List (Letter 1)) :=
  [[.leg, .light 0, .light 0, .mass],
    [.leg, .light 0, .mass, .light 0],
    [.leg, .mass, .light 0, .light 0],
    [.light 0, .light 0, .leg, .mass],
    [.light 0, .light 0, .mass, .leg],
    [.light 0, .leg, .light 0, .mass],
    [.light 0, .leg, .mass, .light 0],
    [.light 0, .mass, .light 0, .leg],
    [.light 0, .mass, .leg, .light 0],
    [.mass, .leg, .light 0, .light 0],
    [.mass, .light 0, .light 0, .leg],
    [.mass, .light 0, .leg, .light 0]]

theorem mark_words : loopWords 1 1 = markWords.toFinset ∧ markWords.Nodup := by
  constructor <;> decide +kernel

/-- The words with one insertion and no photon. -/
def oneWords : List (List (Letter 0)) := [[.leg, .mass], [.mass, .leg]]

theorem one_words : loopWords 0 1 = oneWords.toFinset ∧ oneWords.Nodup := by
  constructor <;> decide +kernel

/-- The words with two insertions and no photon. -/
def twiceWords : List (List (Letter 0)) :=
  [[.leg, .mass, .mass], [.mass, .leg, .mass], [.mass, .mass, .leg]]

theorem twice_words : loopWords 0 2 = twiceWords.toFinset ∧ twiceWords.Nodup := by
  constructor <;> decide +kernel

/-! ### The graphs -/

variable (b : Fin 4) {X : Params} {κ : ℝ}

/-- The factor in front of the integral of a word with `n` photons and `r` insertions. -/
def graphUnit (X : Params) (n r : ℕ) : ℝ :=
  ((2 * Real.pi) ^ (4 * (n + 1)))⁻¹ * X.e ^ (2 * n + 2 + 2 * r) * X.m ^ 2

theorem row_value (hX : Regulated X) (hκ : 0 < κ) {N : ℕ} (R : Entry 0 2 6 N)
    (hg : gradedOrder R.kinds 0 ≤ 6) {B : Env n n 0 0} {w : Word n n}
    {Y : Layout R.rep n 0 0 w.length} (hv : Valid B w Y 0) (hn : R.loops = n+1) {p r : ℕ}
    (hx : Enters Y (before p)) {l : List (Letter n)} (h : Spells B w p l) (hl : l ∈ loopWords n r) :
    Integrable (unitGraph b X r κ l) ∧
      I * graphTerm X B w p (spVec (X.m ^ 2 * κ ^ 2)) b b =
        -(graphUnit X n r : ℂ) * ∫ z, unitGraph b X r κ l z := by
  exact graph_value b hX R.irreducible hg hv (R.counted.trans hn) hx h hl hκ

/-- The sum over a list of words without repetition. -/
theorem sum_words {m r : ℕ} {W : List (List (Letter m))} (h : loopWords m r = W.toFinset)
    (hd : W.Nodup) (f : List (Letter m) → ℂ) : ∑ l ∈ loopWords m r, f l = (W.map f).sum := by
  rw [h, List.sum_toFinset f hd]

/-- The sum over words with two photons, if a list contains one of each pair of words that differ
by the names of the photons. -/
theorem sum_pairs {W : List (List (Letter 2))} (h : loopWords 2 0 =
    (W ++ W.map (List.map (rename (Equiv.swap 0 1)))).toFinset ∧
      (W ++ W.map (List.map (rename (Equiv.swap 0 1)))).Nodup) (f : List (Letter 2) → ℂ)
    (hf : ∀ l ∈ W, f (l.map (rename (Equiv.swap 0 1))) = f l) :
    ∑ l ∈ loopWords 2 0, f l = 2 * (W.map f).sum := by
  have e : (W.map (List.map (rename (Equiv.swap 0 1)))).map f = W.map f := by
    rw [List.map_map]
    exact List.map_congr_left hf
  rw [sum_words h.1 h.2, List.map_append, List.sum_append, e, two_mul]

theorem bare_graphs (hX : Regulated X) (hκ : 0 < κ) :
    (∀ l ∈ bareWords, Integrable (unitGraph b X 0 κ l)) ∧
      I * bareSum X (spVec (X.m ^ 2 * κ ^ 2)) b b =
        -(graphUnit X 2 0 : ℂ) * (bareWords.map fun l => ∫ z, unitGraph b X 0 κ l z).sum := by
  have h046 := row_value b (r := 0) hX hκ itemP046 (by decide) validP046 rfl
    entersP046 spells_mark_bare0_0 (by decide +kernel)
  have h044 := row_value b (r := 0) hX hκ itemP044 (by decide) validP044 rfl
    entersP044 spells_mark_bare1_0 (by decide +kernel)
  have h045 := row_value b (r := 0) hX hκ itemP045 (by decide) validP045 rfl
    entersP045 spells_mark_bare2_0 (by decide +kernel)
  have h047 := row_value b (r := 0) hX hκ itemP047 (by decide) validP047 rfl
    entersP047 spells_mark_bare0_2 (by decide +kernel)
  have h048 := row_value b (r := 0) hX hκ itemP048 (by decide) validP048 rfl
    entersP048 spells_mark_bare0_4 (by decide +kernel)
  have h049 := row_value b (r := 0) hX hκ itemP049 (by decide) validP049 rfl
    entersP049 spells_mark_bare0_3 (by decide +kernel)
  have h050 := row_value b (r := 0) hX hκ itemP050 (by decide) validP050 rfl
    entersP050 spells_mark_bare0_1 (by decide +kernel)
  have h051 := row_value b (r := 0) hX hκ itemP051 (by decide) validP051 rfl
    entersP051 spells_mark_bare1_4 (by decide +kernel)
  have h052 := row_value b (r := 0) hX hκ itemP052 (by decide) validP052 rfl
    entersP052 spells_mark_bare1_3 (by decide +kernel)
  have h053 := row_value b (r := 0) hX hκ itemP053 (by decide) validP053 rfl
    entersP053 spells_mark_bare2_1 (by decide +kernel)
  have h055 := row_value b (r := 0) hX hκ itemP055 (by decide) validP055 rfl
    entersP055 spells_mark_bare1_1 (by decide +kernel)
  have h056 := row_value b (r := 0) hX hκ itemP056 (by decide) validP056 rfl
    entersP056 spells_mark_bare2_3 (by decide +kernel)
  have h057 := row_value b (r := 0) hX hκ itemP057 (by decide) validP057 rfl
    entersP057 spells_mark_bare2_4 (by decide +kernel)
  have h058 := row_value b (r := 0) hX hκ itemP058 (by decide) validP058 rfl
    entersP058 spells_mark_bare2_2 (by decide +kernel)
  have h060 := row_value b (r := 0) hX hκ itemP060 (by decide) validP060 rfl
    entersP060 spells_mark_bare1_2 (by decide +kernel)
  constructor
  · simp only [bareWords, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact
      ⟨h046.1, h044.1, h045.1, h047.1, h048.1, h049.1, h050.1, h051.1, h052.1, h053.1, h055.1,
      h056.1, h057.1, h058.1, h060.1⟩
  · simp only [bareWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bareSum]
    linear_combination
      h046.2 + h044.2 + h045.2 + h047.2 + h048.2 + h049.2 + h050.2 + h051.2 + h052.2 + h053.2 +
      h055.2 + h056.2 + h057.2 + h058.2 + h060.2

theorem mark_graphs (hX : Regulated X) (hκ : 0 < κ) :
    (∀ l ∈ markWords, Integrable (unitGraph b X 1 κ l)) ∧
      I * Rows.massTwo X (spVec (X.m ^ 2 * κ ^ 2)) b b =
        -(graphUnit X 1 1 : ℂ) * (markWords.map fun l => ∫ z, unitGraph b X 1 κ l z).sum := by
  have h016 := row_value b (r := 1) hX hκ itemP016 (by decide) validP016 rfl
    entersP016 spells_mark_kin3_0 (by decide +kernel)
  have h014 := row_value b (r := 1) hX hκ itemP014 (by decide) validP014 rfl
    entersP014 spells_mark_kin2_0 (by decide +kernel)
  have h018 := row_value b (r := 1) hX hκ itemP018 (by decide) validP018 rfl
    entersP018 spells_mark_kin1_0 (by decide +kernel)
  have h020 := row_value b (r := 1) hX hκ itemP020 (by decide) validP020 rfl
    entersP020 spells_mark_kin3_2 (by decide +kernel)
  have h021 := row_value b (r := 1) hX hκ itemP021 (by decide) validP021 rfl
    entersP021 spells_mark_kin3_3 (by decide +kernel)
  have h024 := row_value b (r := 1) hX hκ itemP024 (by decide) validP024 rfl
    entersP024 spells_mark_kin3_1 (by decide +kernel)
  have h026 := row_value b (r := 1) hX hκ itemP026 (by decide) validP026 rfl
    entersP026 spells_mark_kin2_1 (by decide +kernel)
  have h029 := row_value b (r := 1) hX hκ itemP029 (by decide) validP029 rfl
    entersP029 spells_mark_kin2_3 (by decide +kernel)
  have h030 := row_value b (r := 1) hX hκ itemP030 (by decide) validP030 rfl
    entersP030 spells_mark_kin2_2 (by decide +kernel)
  have h034 := row_value b (r := 1) hX hκ itemP034 (by decide) validP034 rfl
    entersP034 spells_mark_kin1_1 (by decide +kernel)
  have h036 := row_value b (r := 1) hX hκ itemP036 (by decide) validP036 rfl
    entersP036 spells_mark_kin1_3 (by decide +kernel)
  have h035 := row_value b (r := 1) hX hκ itemP035 (by decide) validP035 rfl
    entersP035 spells_mark_kin1_2 (by decide +kernel)
  constructor
  · simp only [markWords, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact
      ⟨h016.1, h014.1, h018.1, h020.1, h021.1, h024.1, h026.1, h029.1, h030.1, h034.1, h036.1,
      h035.1⟩
  · simp only [markWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rows.massTwo]
    linear_combination
      h016.2 + h014.2 + h018.2 + h020.2 + h021.2 + h024.2 + h026.2 + h029.2 + h030.2 + h034.2 +
      h036.2 + h035.2

theorem one_graphs (hX : Regulated X) (hκ : 0 < κ) :
    (∀ l ∈ oneWords, Integrable (unitGraph b X 1 κ l)) ∧
      I * Rows.massOne X (spVec (X.m ^ 2 * κ ^ 2)) b b =
        -(graphUnit X 0 1 : ℂ) * (oneWords.map fun l => ∫ z, unitGraph b X 1 κ l z).sum := by
  have h002 := row_value b (r := 1) hX hκ itemP002 (by decide) validP002 rfl
    entersP002 spells_line_after (by decide +kernel)
  have h006 := row_value b (r := 1) hX hκ itemP006 (by decide) validP006 rfl
    entersP006 spells_line_before (by decide +kernel)
  constructor
  · simp only [oneWords, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨h002.1, h006.1⟩
  · simp only [oneWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rows.massOne]
    linear_combination h002.2 + h006.2

theorem twice_graphs (hX : Regulated X) (hκ : 0 < κ) :
    (∀ l ∈ twiceWords, Integrable (unitGraph b X 2 κ l)) ∧
      I * massTwice X (spVec (X.m ^ 2 * κ ^ 2)) b b =
        -(graphUnit X 0 2 : ℂ) * (twiceWords.map fun l => ∫ z, unitGraph b X 2 κ l z).sum := by
  have h001 := row_value b (r := 2) hX hκ itemP001 (by decide) validP001 rfl
    entersP001 spells_mark_one_0 (by decide +kernel)
  have h003 := row_value b (r := 2) hX hκ itemP003 (by decide) validP003 rfl
    entersP003 spells_mark_one_1 (by decide +kernel)
  have h004 := row_value b (r := 2) hX hκ itemP004 (by decide) validP004 rfl
    entersP004 spells_mark_one_2 (by decide +kernel)
  constructor
  · simp only [twiceWords, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨h001.1, h003.1, h004.1⟩
  · simp only [twiceWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, massTwice]
    linear_combination h001.2 + h003.2 + h004.2

/-! ### The four sums as integrals over the photon parameters -/

/-- The coupling in units of the polarization, `α/π`. -/
def coupling (X : Params) : ℝ := X.e ^ 2 / (4 * Real.pi ^ 2)

/-- **The 15 graphs without counterterm.** -/
theorem bare_value (hX : Physical X) (hκ : 0 < κ) :
    IntegrableOn (fun t : ℝ × ℝ => pairWeight X t * loopTensorAt b X 2 0 ![t.1,t.2] κ) quadrant ∧
      (I * bareSum X (spVec (X.m ^ 2 * κ ^ 2)) b b).re = X.m ^ 2 * coupling X ^ 3 *
        ∫ t in quadrant, pairWeight X t * loopTensorAt b X 2 0 ![t.1,t.2] κ := by
  obtain ⟨hi, hs⟩ := bare_graphs b hX.toRegulated hκ
  have hr (l) (hl : l ∈ bareWords) := graph_rename b (Equiv.swap 0 1) X 0 κ l (hi l hl)
  have ha : ∀ l ∈ loopWords 2 0, Integrable (unitGraph b X 0 κ l) := by
    intro l hl
    rw [bare_words.1, List.mem_toFinset, List.mem_append, List.mem_map] at hl
    rcases hl with hl | ⟨l', hl, rfl⟩
    · exact hi l hl
    · exact (hr l' hl).1
  obtain ⟨hI, hv⟩ := pair_integral b hX 0 κ ha
  refine ⟨hI, ?_⟩
  rw [sum_pairs bare_words _ fun l hl => (hr l hl).2] at hv
  generalize (bareWords.map fun l => ∫ z, unitGraph b X 0 κ l z).sum = S at hs hv
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, re_ofReal_mul] at hv
  rw [hs, ← ofReal_neg, re_ofReal_mul]
  have hp := Real.pi_ne_zero
  rw [show S.re = -((4 * Real.pi ^ 2) ^ 3) * ∫ t in quadrant, pairWeight X t *
    loopTensorAt b X 2 0 ![t.1,t.2] κ by linear_combination hv / 2]
  rw [graphUnit, coupling]
  field_simp
  ring

/-- **The graphs with one inner photon and one mass insertion.** -/
theorem two_value (hX : Physical X) (hκ : 0 < κ) :
    IntegrableOn (fun a : ℝ => photonWeight X a * loopTensorAt b X 1 1 ![a] κ) (Ioi 0) ∧
      (I * Rows.massTwo X (spVec (X.m ^ 2 * κ ^ 2)) b b).re = X.m ^ 2 * coupling X ^ 2 * X.e ^ 2 *
        ∫ a in Ioi 0, photonWeight X a * loopTensorAt b X 1 1 ![a] κ := by
  obtain ⟨hi, hs⟩ := mark_graphs b hX.toRegulated hκ
  obtain ⟨hI, hv⟩ := single_integral b hX 1 κ fun l hl =>
    hi l (by rwa [mark_words.1, List.mem_toFinset] at hl)
  refine ⟨hI, ?_⟩
  rw [sum_words mark_words.1 mark_words.2] at hv
  rw [hs, ← ofReal_neg, re_ofReal_mul, hv, graphUnit, coupling]
  have hp := Real.pi_ne_zero
  field_simp
  ring

/-- **The one-loop graphs with one mass insertion.** -/
theorem one_value (hX : Regulated X) (hκ : 0 < κ) :
    (I * Rows.massOne X (spVec (X.m ^ 2 * κ ^ 2)) b b).re =
      X.m ^ 2 * coupling X * X.e ^ 2 * loopTensorAt b X 0 1 ![] κ := by
  obtain ⟨hi, hs⟩ := one_graphs b hX hκ
  have hv := plain_integral b 1 κ fun l hl =>
    hi l (by rwa [one_words.1, List.mem_toFinset] at hl)
  rw [sum_words one_words.1 one_words.2] at hv
  rw [hs, ← ofReal_neg, re_ofReal_mul, hv, graphUnit, coupling]
  have hp := Real.pi_ne_zero
  field_simp
  ring

/-- **The one-loop graphs with two mass insertions.** -/
theorem twice_value (hX : Regulated X) (hκ : 0 < κ) :
    (I * massTwice X (spVec (X.m ^ 2 * κ ^ 2)) b b).re =
      X.m ^ 2 * coupling X * X.e ^ 4 * loopTensorAt b X 0 2 ![] κ := by
  obtain ⟨hi, hs⟩ := twice_graphs b hX hκ
  have hv := plain_integral b 2 κ fun l hl =>
    hi l (by rwa [twice_words.1, List.mem_toFinset] at hl)
  rw [sum_words twice_words.1 twice_words.2] at hv
  rw [hs, ← ofReal_neg, re_ofReal_mul, hv, graphUnit, coupling]
  have hp := Real.pi_ne_zero
  field_simp
  ring

end
end QED.FourLoop.QuenchedLoop.Euclid
end
