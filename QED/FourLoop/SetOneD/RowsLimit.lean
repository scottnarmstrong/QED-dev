/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.RowsValue
public import QED.FourLoop.SetOneD.RowsLine
public import QED.FourLoop.SetOneC.PolarizationValueDressed
public import QED.FourLoop.SetOneC.FlavourSum

/-!
# The limit of the counterterm rows of the polarization with a single closed loop

Every row is taken to its limit `ε → 0⁺` by itself, at external energy below the electron mass
(`value_limit`). In the limit the vertex and kinetic counterterms cancel, because they are equal at
the levels `0` and `1`. What remains (`rows_limit`):

* the 15 graphs without counterterm, `bareSum`;
* the three two-loop graphs with one mass insertion on one of their four lines, `massTwo`;
* the one-loop graph with one mass insertion, `massOne`, and with two, `massTwice`.

The heavy copies in the sum over flavours carry the relative mass counterterm of the electron.
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
open QED.OrderNine.Campaign.Source
namespace QED.FourLoop.QuenchedLoop.Rows
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.Graded QED.OrderNine QED.Numerical.Level
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open QED.PowerCounting.Polarization.Book
open QED.FourLoop.DressedLoop.PolarizationValue
open QED.GradedProof QED.GradedProof.VP2 QED.GradedProof.RPi4
open scoped QED.TwoLoop.Enumeration

variable {P : Params} {D E : Ct} {k : Vec} {μ ν : Idx}

/-! ### The limits of single graphs -/

/-- The limit of a graph, in terms of its integrand on the contour. -/
def valueAt {t G : ℕ} (P : Params) (D : Ct) (B : Env t G 0 0) (w : Word t G) (p : ℕ) (k : Vec)
    (μ ν : Idx) : ℂ :=
  loopConst (t+1) * ∫ x, onContour P D B w (before p) k ![μ,ν] x

/-- The limit of a graph with the unit mass counterterm at each `fermionCt`. The photon `1` is at
the vertex number `p` of the loop. -/
def graphTerm {t G : ℕ} (P : Params) (B : Env t G 0 0) (w : Word t G) (p : ℕ) (k : Vec)
    (μ ν : Idx) : ℂ := valueAt P unitMass B w p k μ ν

/-- **The limit of a graph** whose counterterms have level `0`. -/
theorem value_limit (hp : Regulated P) (hu : Uniform (flavors P) D 3) {N : ℕ}
    {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ} (hc : IsOnePI C)
    (ho : gradedOrder κ 0 ≤ 6) {t G : ℕ} {B : Env t G 0 0} {w : Word t G}
    {X : Layout C G 0 0 w.length} (h : Valid B w X 0) (hn : loopCount C = t+1)
    (hl : 0 < w.length) {p : ℕ} (hx : Enters X (before p)) (hk : |k 0| < P.m) :
    Integrable (onContour P D B w (before p) k ![μ,ν]) ∧
      Tendsto (fun ε => val0 {P with ε} (flavors P) D k μ ν C) (𝓝[>] 0)
        (𝓝 (valueAt P D B w p k μ ν)) := by
  have hg := graph_limit (D := D) hp (.of_one hc (by decide))
    (sufficient (flavors P) D hu hc (.inr (by omega))) hn hl h (before_le p) hx hk ![μ,ν]
  refine ⟨hg.1, ?_⟩
  rw [valueAt, loopConst, mul_assoc]
  refine hg.2.congr fun ε => ?_
  have h1 : (0 : Fin 0 → Vec) = ![] := Subsingleton.elim _ _
  have h2 : (0 : Fin 0 → Idx) = ![] := Subsingleton.elim _ _
  rw [val0, h1, h2]

/-- The limit of a row whose counterterms have level `0`. -/
theorem row_limit_zero (hp : Regulated P) (hu : Uniform (flavors P) D 3) {N : ℕ}
    (r : Entry 0 2 6 N) (hg : ∀ i, r.grad i = 0) (hs : r.sign = -1) {t G : ℕ}
    {B : Env t G 0 0} {w : Word t G} {X : Layout r.rep G 0 0 w.length} (h : Valid B w X 0)
    (hn : r.loops = t+1) (hl : 0 < w.length) {p : ℕ} (hx : Enters X (before p))
    (hk : |k 0| < P.m) :
    Tendsto (fun ε => Shares.lightRow {P with ε} D k μ ν r) (𝓝[>] 0)
      (𝓝 (-valueAt P D B w p k μ ν)) := by
  have h0 : r.grad = 0 := funext hg
  have hd := r.degree
  rw [h0] at hd
  refine (value_limit (μ := μ) (ν := ν) hp hu r.irreducible hd.le h (r.counted.trans hn) hl hx
    hk).2.neg.congr fun ε => ?_
  rw [Shares.lightRow, r.actual, hs, h0, val0]
  simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_one_mul]
  rfl

theorem unitMass_uniform (P : Params) (n : ℕ) : Uniform (flavors P) unitMass n :=
  fun _ _ _ => ⟨rfl, rfl, rfl⟩

/-- The integrand of a graph without counterterm does not depend on the counterterms. -/
theorem contour_free {t G : ℕ} {B : Env t G 0 0} {w : Word t G} (hw : 0 < w.length)
    (hs : ∀ i, (w.get i).port.isSome) (D D' : Ct) (δ : Fin w.length → ℤ) (o : Fin 2 → Idx) :
    onContour P D B w δ k o = onContour P D' B w δ k o := by
  funext x
  rw [onContour, onContour, integrand_gather _ _ _ _ hw, integrand_gather _ _ _ _ hw]
  refine congrArg _ (funext fun f => funext fun y => ?_)
  unfold loopTrace
  refine congrArg (fun F => (chain w.length F).prod.trace) (funext fun i => ?_)
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hs i)
  have hr : rule B w (.inl i) = some q := hq
  simp only [packetAt, hr]
  rfl

theorem value_free {t G : ℕ} {B : Env t G 0 0} {w : Word t G} (hw : 0 < w.length)
    (hs : ∀ i, (w.get i).port.isSome) (D D' : Ct) (p : ℕ) :
    valueAt P D B w p k μ ν = valueAt P D' B w p k μ ν := by
  rw [valueAt, contour_free hw hs D D', valueAt]

/-! ### The terms that remain -/

/-- The 15 graphs without counterterm. -/
def bareSum (P : Params) (k : Vec) (μ ν : Idx) : ℂ :=
  graphTerm P env_bare0 mark_bare0_0 1 k μ ν +
  graphTerm P env_bare1 mark_bare1_0 1 k μ ν +
  graphTerm P env_bare2 mark_bare2_0 1 k μ ν +
  graphTerm P env_bare0 mark_bare0_2 3 k μ ν +
  graphTerm P env_bare0 mark_bare0_4 5 k μ ν +
  graphTerm P env_bare0 mark_bare0_3 4 k μ ν +
  graphTerm P env_bare0 mark_bare0_1 2 k μ ν +
  graphTerm P env_bare1 mark_bare1_4 5 k μ ν +
  graphTerm P env_bare1 mark_bare1_3 4 k μ ν +
  graphTerm P env_bare2 mark_bare2_1 2 k μ ν +
  graphTerm P env_bare1 mark_bare1_1 2 k μ ν +
  graphTerm P env_bare2 mark_bare2_3 4 k μ ν +
  graphTerm P env_bare2 mark_bare2_4 5 k μ ν +
  graphTerm P env_bare2 mark_bare2_2 3 k μ ν +
  graphTerm P env_bare1 mark_bare1_2 3 k μ ν

/-- The two-loop graphs with one mass insertion: three graphs, with four lines each. -/
def massTwo (P : Params) (k : Vec) (μ ν : Idx) : ℂ :=
  graphTerm P env_single mark_kin3_0 1 k μ ν +
  graphTerm P env_single mark_kin2_0 1 k μ ν +
  graphTerm P env_single mark_kin1_0 1 k μ ν +
  graphTerm P env_single mark_kin3_2 3 k μ ν +
  graphTerm P env_single mark_kin3_3 4 k μ ν +
  graphTerm P env_single mark_kin3_1 2 k μ ν +
  graphTerm P env_single mark_kin2_1 2 k μ ν +
  graphTerm P env_single mark_kin2_3 4 k μ ν +
  graphTerm P env_single mark_kin2_2 3 k μ ν +
  graphTerm P env_single mark_kin1_1 2 k μ ν +
  graphTerm P env_single mark_kin1_3 4 k μ ν +
  graphTerm P env_single mark_kin1_2 3 k μ ν

/-- The one-loop graph with one mass insertion. -/
def massOne (P : Params) (k : Vec) (μ ν : Idx) : ℂ :=
  graphTerm P loopEnv line_after 1 k μ ν + graphTerm P loopEnv line_before 2 k μ ν

/-- The one-loop graph with two mass insertions. -/
def massTwice (P : Params) (k : Vec) (μ ν : Idx) : ℂ :=
  graphTerm P loopEnv mark_one_0 1 k μ ν +
  graphTerm P loopEnv mark_one_1 2 k μ ν +
  graphTerm P loopEnv mark_one_2 3 k μ ν

theorem bare_limit (hp : Regulated P) (hu : Uniform (flavors P) D 3) (hk : |k 0| < P.m) :
    Tendsto (fun ε => (bareRows.map (Shares.lightRow {P with ε} D k μ ν)).sum) (𝓝[>] 0)
      (𝓝 (-bareSum P k μ ν)) := by
  have h {N : ℕ} (r : Entry 0 2 6 N) (hg : ∀ i, r.grad i = 0) (hs : r.sign = -1) {t G : ℕ}
      {B : Env t G 0 0} {w : Word t G} {X : Layout r.rep G 0 0 w.length} (h : Valid B w X 0)
      (hn : r.loops = t+1) (hl : 0 < w.length) {p : ℕ} (hx : Enters X (before p))
      (hw : ∀ i, (w.get i).port.isSome) :
      Tendsto (fun ε => Shares.lightRow {P with ε} D k μ ν r) (𝓝[>] 0)
        (𝓝 (-graphTerm P B w p k μ ν)) := by
    rw [graphTerm, ← value_free hl hw D]
    exact row_limit_zero hp hu r hg hs h hn hl hx hk
  have hP046 := h itemP046 (by decide +kernel) rfl validP046 rfl (by decide) entersP046 (by decide)
  have hP044 := h itemP044 (by decide +kernel) rfl validP044 rfl (by decide) entersP044 (by decide)
  have hP045 := h itemP045 (by decide +kernel) rfl validP045 rfl (by decide) entersP045 (by decide)
  have hP047 := h itemP047 (by decide +kernel) rfl validP047 rfl (by decide) entersP047 (by decide)
  have hP048 := h itemP048 (by decide +kernel) rfl validP048 rfl (by decide) entersP048 (by decide)
  have hP049 := h itemP049 (by decide +kernel) rfl validP049 rfl (by decide) entersP049 (by decide)
  have hP050 := h itemP050 (by decide +kernel) rfl validP050 rfl (by decide) entersP050 (by decide)
  have hP051 := h itemP051 (by decide +kernel) rfl validP051 rfl (by decide) entersP051 (by decide)
  have hP052 := h itemP052 (by decide +kernel) rfl validP052 rfl (by decide) entersP052 (by decide)
  have hP053 := h itemP053 (by decide +kernel) rfl validP053 rfl (by decide) entersP053 (by decide)
  have hP055 := h itemP055 (by decide +kernel) rfl validP055 rfl (by decide) entersP055 (by decide)
  have hP056 := h itemP056 (by decide +kernel) rfl validP056 rfl (by decide) entersP056 (by decide)
  have hP057 := h itemP057 (by decide +kernel) rfl validP057 rfl (by decide) entersP057 (by decide)
  have hP058 := h itemP058 (by decide +kernel) rfl validP058 rfl (by decide) entersP058 (by decide)
  have hP060 := h itemP060 (by decide +kernel) rfl validP060 rfl (by decide) entersP060 (by decide)
  simp only [bareRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have hs := hP046.add (hP044.add (hP045.add (hP047.add (hP048.add (hP049.add (hP050.add (hP051.add
    (hP052.add (hP053.add (hP055.add (hP056.add (hP057.add (hP058.add (hP060.add
    (tendsto_const_nhds (x := (0 : ℂ)))))))))))))))))
  convert hs using 2
  rw [bareSum]
  ring

/-! ### The two-loop graphs -/

/-- The three two-loop graphs. -/
def twoSum (P : Params) (D : Ct) (k : Vec) (μ ν : Idx) : ℂ :=
  valueAt P D env_single single_2 3 k μ ν + valueAt P D env_single single_1 2 k μ ν +
    valueAt P D env_single single_0 1 k μ ν

theorem value_split {t G : ℕ} {B : Env t G 0 0} {w u : Word t G} {p q : ℕ} {a b : ℂ}
    (h : ∀ x, onContour P D B w (before p) k ![μ,ν] x =
      a * onContour P D B u (before q) k ![μ,ν] x +
        b * onContour P unitMass B w (before p) k ![μ,ν] x)
    (h₁ : Integrable (onContour P D B u (before q) k ![μ,ν]))
    (h₂ : Integrable (onContour P unitMass B w (before p) k ![μ,ν])) :
    valueAt P D B w p k μ ν = a * valueAt P D B u q k μ ν + b * graphTerm P B w p k μ ν := by
  rw [graphTerm, valueAt, valueAt, valueAt, funext h,
    integral_add (h₁.const_mul a) (h₂.const_mul b), integral_const_mul, integral_const_mul]
  ring

theorem two_limits (hp : Regulated P) (hu : Uniform (flavors P) D 3) (hk : |k 0| < P.m) :
    (Integrable (onContour P D env_single single_2 (before 3) k ![μ,ν]) ∧
      Integrable (onContour P D env_single single_1 (before 2) k ![μ,ν]) ∧
        Integrable (onContour P D env_single single_0 (before 1) k ![μ,ν])) ∧
      Tendsto (fun ε => twoLoops {P with ε} D k μ ν) (𝓝[>] 0) (𝓝 (twoSum P D k μ ν)) := by
  have a := value_limit (μ := μ) (ν := ν) hp hu repVA_isOnePI (by decide +kernel) validVA
    loopCount_repVA (by decide) entersAtVA hk
  have b := value_limit (μ := μ) (ν := ν) hp hu repVB_isOnePI (by decide +kernel) validVB
    loopCount_repVB (by decide) entersAtVB hk
  have c := value_limit (μ := μ) (ν := ν) hp hu repVC_isOnePI (by decide +kernel) validVC
    loopCount_repVC (by decide) entersAtVC hk
  exact ⟨⟨a.1, b.1, c.1⟩, (a.2.add b.2).add c.2⟩

/-- **The twelve rows with one `fermionCt` on a two-loop graph.** -/
theorem line_limit (hp : Regulated P) (hu : Uniform (flavors P) D 3) (hD : Even D)
    (hk : |k 0| < P.m) :
    Tendsto (fun ε => (lineRows.map (Shares.lightRow {P with ε} D k μ ν)).sum) (𝓝[>] 0)
      (𝓝 (4 * lineShift P D * twoSum P D k μ ν - massShift D * massTwo P k μ ν)) := by
  have hm := DressedLoop.Flavour.mass_ge hp
  obtain ⟨⟨ia, ib, ic⟩, -⟩ := two_limits (μ := μ) (ν := ν) hp hu hk
  have h (r : Entry 0 2 6 5) (hg : ∀ i, r.grad i = 0) (hs : r.sign = -1)
      {w u : Word 1 1} {X : Layout r.rep 1 0 0 w.length} (h : Valid env_single w X 0)
      (hn : r.loops = 2) (hl : 0 < w.length) {p q : ℕ} (hx : Enters X (before p))
      (hw : ∀ x, onContour P D env_single w (before p) k ![μ,ν] x =
        -lineShift P D * onContour P D env_single u (before q) k ![μ,ν] x +
          massShift D * onContour P unitMass env_single w (before p) k ![μ,ν] x)
      (hi : Integrable (onContour P D env_single u (before q) k ![μ,ν])) :
      Tendsto (fun ε => Shares.lightRow {P with ε} D k μ ν r) (𝓝[>] 0)
        (𝓝 (-(-lineShift P D * valueAt P D env_single u q k μ ν +
          massShift D * graphTerm P env_single w p k μ ν))) := by
    have hd := r.degree
    rw [show r.grad = 0 from funext hg] at hd
    have hj := (value_limit (μ := μ) (ν := ν) hp (unitMass_uniform P 3) r.irreducible hd.le h
      (r.counted.trans hn) hl hx hk).1
    rw [← value_split hw hi hj]
    exact row_limit_zero hp hu r hg hs h hn hl hx hk
  have hP016 := h itemP016 (by decide +kernel) rfl validP016 rfl (by decide) entersP016
    (line_P016 hD hk hm) ic
  have hP014 := h itemP014 (by decide +kernel) rfl validP014 rfl (by decide) entersP014
    (line_P014 hD hk hm) ic
  have hP018 := h itemP018 (by decide +kernel) rfl validP018 rfl (by decide) entersP018
    (line_P018 hD hk hm) ic
  have hP020 := h itemP020 (by decide +kernel) rfl validP020 rfl (by decide) entersP020
    (line_P020 hD hk hm) ia
  have hP021 := h itemP021 (by decide +kernel) rfl validP021 rfl (by decide) entersP021
    (line_P021 hD hk hm) ia
  have hP024 := h itemP024 (by decide +kernel) rfl validP024 rfl (by decide) entersP024
    (line_P024 hD hk hm) ib
  have hP026 := h itemP026 (by decide +kernel) rfl validP026 rfl (by decide) entersP026
    (line_P026 hD hk hm) ib
  have hP029 := h itemP029 (by decide +kernel) rfl validP029 rfl (by decide) entersP029
    (line_P029 hD hk hm) ia
  have hP030 := h itemP030 (by decide +kernel) rfl validP030 rfl (by decide) entersP030
    (line_P030 hD hk hm) ib
  have hP034 := h itemP034 (by decide +kernel) rfl validP034 rfl (by decide) entersP034
    (line_P034 hD hk hm) ic
  have hP036 := h itemP036 (by decide +kernel) rfl validP036 rfl (by decide) entersP036
    (line_P036 hD hk hm) ia
  have hP035 := h itemP035 (by decide +kernel) rfl validP035 rfl (by decide) entersP035
    (line_P035 hD hk hm) ib
  simp only [lineRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have hs := hP016.add (hP014.add (hP018.add (hP020.add (hP021.add (hP024.add (hP026.add (hP029.add
    (hP030.add (hP034.add (hP036.add (hP035.add (tendsto_const_nhds (x := (0 : ℂ))))))))))))))
  convert hs using 2
  rw [massTwo, twoSum]
  ring

/-! ### The one-loop graphs -/

/-- The one-loop graph. -/
def oneSum (P : Params) (D : Ct) (k : Vec) (μ ν : Idx) : ℂ :=
  valueAt P D loopEnv loopWord 1 k μ ν

theorem one_limit (hp : Regulated P) (hu : Uniform (flavors P) D 3) (hk : |k 0| < P.m) :
    Integrable (onContour P D loopEnv loopWord (before 1) k ![μ,ν]) ∧
      Tendsto (fun ε => val0 {P with ε} (flavors P) D k μ ν loopGraph) (𝓝[>] 0)
        (𝓝 (oneSum P D k μ ν)) :=
  value_limit hp hu loopGraph_irreducible (by decide +kernel) loopPath_valid loopGraph_count
    (by decide) entersLoop hk

theorem line_loops_int (hp : Regulated P) (hk : |k 0| < P.m) :
    Integrable (onContour P unitMass loopEnv line_after (before 1) k ![μ,ν]) ∧
      Integrable (onContour P unitMass loopEnv line_before (before 2) k ![μ,ν]) :=
  ⟨(value_limit hp (unitMass_uniform P 3) itemP002.irreducible (by decide +kernel) validP002
    itemP002.counted (by decide) entersP002 hk).1,
  (value_limit hp (unitMass_uniform P 3) itemP006.irreducible (by decide +kernel) validP006
    itemP006.counted (by decide) entersP006 hk).1⟩

/-- **The one-loop graphs with one `fermionCt`.** -/
theorem line_loops_limit (hp : Regulated P) (hu : Uniform (flavors P) D 3) (hD : Even D)
    (hk : |k 0| < P.m) :
    Tendsto (fun ε => lineLoops {P with ε} D k μ ν) (𝓝[>] 0)
      (𝓝 (-(2 * lineShift P D * oneSum P D k μ ν) + massShift D * massOne P k μ ν)) := by
  have hm := DressedLoop.Flavour.mass_ge hp
  have ho := (one_limit (μ := μ) (ν := ν) hp hu hk).1
  obtain ⟨ia, ib⟩ := line_loops_int (μ := μ) (ν := ν) hp hk
  have a := (value_limit (μ := μ) (ν := ν) hp hu itemP002.irreducible (by decide +kernel) validP002
    itemP002.counted (by decide) entersP002 hk).2
  have b := (value_limit (μ := μ) (ν := ν) hp hu itemP006.irreducible (by decide +kernel) validP006
    itemP006.counted (by decide) entersP006 hk).2
  rw [value_split (line_loop_after hD hk hm) ho ia] at a
  rw [value_split (line_loop_before hD hk hm) ho ib] at b
  refine (a.add b).trans (le_of_eq (congrArg 𝓝 ?_))
  rw [massOne, oneSum]
  ring

theorem value_split_four {w u v v' : Word 0 0} {p q r r' : ℕ} {c₁ c₂ c₃ c₄ : ℂ}
    (h : ∀ x, onContour P D loopEnv w (before p) k ![μ,ν] x =
      c₁ * onContour P D loopEnv u (before q) k ![μ,ν] x +
        c₂ * onContour P unitMass loopEnv v (before r) k ![μ,ν] x +
        c₃ * onContour P unitMass loopEnv v' (before r') k ![μ,ν] x +
        c₄ * onContour P unitMass loopEnv w (before p) k ![μ,ν] x)
    (h₁ : Integrable (onContour P D loopEnv u (before q) k ![μ,ν]))
    (h₂ : Integrable (onContour P unitMass loopEnv v (before r) k ![μ,ν]))
    (h₃ : Integrable (onContour P unitMass loopEnv v' (before r') k ![μ,ν]))
    (h₄ : Integrable (onContour P unitMass loopEnv w (before p) k ![μ,ν])) :
    valueAt P D loopEnv w p k μ ν = c₁ * valueAt P D loopEnv u q k μ ν +
      c₂ * graphTerm P loopEnv v r k μ ν + c₃ * graphTerm P loopEnv v' r' k μ ν +
        c₄ * graphTerm P loopEnv w p k μ ν := by
  have e : ∫ x, onContour P D loopEnv w (before p) k ![μ,ν] x =
      c₁ * (∫ x, onContour P D loopEnv u (before q) k ![μ,ν] x) +
        c₂ * (∫ x, onContour P unitMass loopEnv v (before r) k ![μ,ν] x) +
        c₃ * (∫ x, onContour P unitMass loopEnv v' (before r') k ![μ,ν] x) +
        c₄ * ∫ x, onContour P unitMass loopEnv w (before p) k ![μ,ν] x := by
    have i₁ := h₁.const_mul c₁
    have i₂ := h₂.const_mul c₂
    have i₃ := h₃.const_mul c₃
    have i₄ := h₄.const_mul c₄
    have i₅ : Integrable fun x => c₁ * onContour P D loopEnv u (before q) k ![μ,ν] x +
        c₂ * onContour P unitMass loopEnv v (before r) k ![μ,ν] x := i₁.add i₂
    have i₆ : Integrable fun x => c₁ * onContour P D loopEnv u (before q) k ![μ,ν] x +
        c₂ * onContour P unitMass loopEnv v (before r) k ![μ,ν] x +
          c₃ * onContour P unitMass loopEnv v' (before r') k ![μ,ν] x := i₅.add i₃
    rw [funext h, integral_add i₆ i₄, integral_add i₅ i₃, integral_add i₁ i₂]
    simp only [integral_const_mul]
  simp only [graphTerm, valueAt, e]
  ring

/-- **The three rows with two `fermionCt` on the one-loop graph.** -/
theorem line_line_limit (hp : Regulated P) (hu : Uniform (flavors P) D 3) (hD : Even D)
    (hk : |k 0| < P.m) :
    Tendsto (fun ε => (lineLineRows.map (Shares.lightRow {P with ε} D k μ ν)).sum) (𝓝[>] 0)
      (𝓝 (-(3 * lineShift P D ^ 2 * oneSum P D k μ ν) +
        3 * (lineShift P D * massShift D) * massOne P k μ ν -
          massShift D ^ 2 * massTwice P k μ ν)) := by
  have hm := DressedLoop.Flavour.mass_ge hp
  have ho := (one_limit (μ := μ) (ν := ν) hp hu hk).1
  obtain ⟨ia, ib⟩ := line_loops_int (μ := μ) (ν := ν) hp hk
  have hU := unitMass_uniform P 3
  have i0 := (value_limit (μ := μ) (ν := ν) hp hU itemP001.irreducible (by decide +kernel)
    validP001 itemP001.counted (by decide) entersP001 hk).1
  have i1 := (value_limit (μ := μ) (ν := ν) hp hU itemP003.irreducible (by decide +kernel)
    validP003 itemP003.counted (by decide) entersP003 hk).1
  have i2 := (value_limit (μ := μ) (ν := ν) hp hU itemP004.irreducible (by decide +kernel)
    validP004 itemP004.counted (by decide) entersP004 hk).1
  have a := row_limit_zero (μ := μ) (ν := ν) hp hu itemP001 (by decide +kernel) rfl validP001 rfl
    (by decide) entersP001 hk
  have b := row_limit_zero (μ := μ) (ν := ν) hp hu itemP003 (by decide +kernel) rfl validP003 rfl
    (by decide) entersP003 hk
  have c := row_limit_zero (μ := μ) (ν := ν) hp hu itemP004 (by decide +kernel) rfl validP004 rfl
    (by decide) entersP004 hk
  rw [value_split_four (line_line_0 hD hk hm) ho ia ia i0] at a
  rw [value_split_four (line_line_1 hD hk hm) ho ia ib i1] at b
  rw [value_split_four (line_line_2 hD hk hm) ho ib ib i2] at c
  simp only [lineLineRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  convert a.add (b.add (c.add (tendsto_const_nhds (x := (0 : ℂ))))) using 2
  rw [massOne, massTwice, oneSum]
  ring

/-! ### All rows -/

/-- **The limit of the rows** at counterterms with equal vertex and kinetic parts at the levels `0`
and `1`, without the level-`2` photon counterterm. -/
theorem rows_limit (hp : Regulated P) (hu : Uniform (flavors P) (cleared E 2) 3)
    (h₀ : E.d₁ electron 0 = E.d₂ electron 0) (h₁ : E.d₁ electron 1 = E.d₂ electron 1)
    (hk : |k 0| < P.m) :
    Tendsto (fun ε => vacuumPolarizationSelPart {P with ε} (flavors P) (cleared E 2)
      Shares.QuenchedSel 3 k μ ν) (𝓝[>] 0)
      (𝓝 (I * (bareSum P k μ ν +
        ((E.dm electron 0 - E.d₂ electron 0 : ℝ) : ℂ) * massTwo P k μ ν +
        ((P.e ^ 2 * (E.dm electron 1 - E.d₂ electron 1 -
          E.d₂ electron 0 * (E.dm electron 0 - E.d₂ electron 0)) : ℝ) : ℂ) * massOne P k μ ν +
        ((E.dm electron 0 - E.d₂ electron 0 : ℝ) : ℂ) ^ 2 * massTwice P k μ ν))) := by
  set G := cleared E 2 with hG
  set F := Shares.lowered P.e E with hF
  have g₀ : G.d₁ electron 0 = G.d₂ electron 0 := by
    simpa [hG, cleared, replaceAt, Counterterms.withLevel] using h₀
  have g₁ : G.d₁ electron 1 = E.d₂ electron 1 := by
    simpa [hG, cleared, replaceAt, Counterterms.withLevel] using h₁
  have gd : G.d₂ electron 0 = E.d₂ electron 0 := by
    simp [hG, cleared, replaceAt, Counterterms.withLevel]
  have gm : G.dm electron 0 = E.dm electron 0 := by
    simp [hG, cleared, replaceAt, Counterterms.withLevel]
  have hE : Even G := fun f => (hu f 0 (by decide)).2
  have hu₁ (f : Fields) := hu f 1 (by decide)
  simp only [hG, cleared, replaceAt, Counterterms.withLevel, OfNat.one_ne_ofNat, ↓reduceIte] at hu₁
  have hUF : Uniform (flavors P) F 3 := fun f j _ => by
    obtain ⟨a, b, c⟩ := hu₁ f
    simp only [hF, Shares.lowered, a, b, c, and_self]
  have hF' : Even F := fun f => (hUF f 0 (by decide)).2
  have hC : OrderNine.VertexReduction.Common G 2 := fun f j hj => (hu f j (by omega)).1
  have t₁ := bare_limit (μ := μ) (ν := ν) hp hu hk
  have t₂ := line_limit (μ := μ) (ν := ν) hp hu hE hk
  have t₃ := (two_limits (μ := μ) (ν := ν) hp hu hk).2
  have t₄ := line_line_limit (μ := μ) (ν := ν) hp hu hE hk
  have t₅ := line_loops_limit (μ := μ) (ν := ν) hp hu hE hk
  have t₆ := (one_limit (μ := μ) (ν := ν) hp hu hk).2
  have t₇ := line_loops_limit (μ := μ) (ν := ν) hp hUF hF' hk
  let a : ℂ := ((P.e ^ 2 * G.d₁ electron 0 : ℝ) : ℂ)
  let b : ℂ := ((P.e ^ 4 * G.d₁ electron 1 : ℝ) : ℂ)
  have ht := ((((t₁.add (t₂.sub (t₃.const_mul (4 * a)))).add
    ((t₄.sub (t₅.const_mul (2 * a))).sub (t₆.const_mul (a ^ 2)))).sub
      (t₇.add (t₆.const_mul (2 * b)))).const_mul (1 / I))
  refine (ht.congr fun ε => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
  · exact (rows_value (P := {P with ε}) (E := E) (k := k) (μ := μ) (ν := ν) hC).symm
  · have hf : oneSum P F k μ ν = oneSum P G k μ ν :=
      value_free (by decide) (by decide) F G 1
    have a₀ : a = lineShift P G := by simp only [a, lineShift, g₀]
    have b₀ : b = lineShift P F := by
      simp only [b, lineShift, hF, Shares.lowered, g₁]
      push_cast
      ring
    have c₀ : massShift F = ((P.e ^ 2 * (E.dm electron 1 - E.d₂ electron 1) : ℝ) : ℂ) := by
      simp only [massShift, hF, Shares.lowered]
      push_cast
      ring
    rw [hf, a₀, b₀, c₀, one_div, inv_I]
    simp only [massShift, lineShift, gd, gm]
    push_cast
    ring

end
end QED.FourLoop.QuenchedLoop.Rows
end
