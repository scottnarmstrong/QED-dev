/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The function of a word at rest

At `s = 0` the lines of the loop that differ by the external momentum are equal. `core_zero` and
`core_slope` write the function `H 0` and its derivative `H' 0` as combinations of the densities of
the labels at rest (`WordData.restLabel`), at the sums of the parameters of equal lines.
-/

@[expose] public section

open Matrix QED.DimReg QED.DimReg.DilVal QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

open Sparse

noncomputable section

/-! ### The variables that occur -/

/-- Only the variables `0` to `11` occur. -/
def Low (p : Sparse) : Prop := ∀ m ∈ p, ∀ i ∈ m.2, i ≤ 11

namespace Low

variable {p q : Sparse}

theorem nil : Low [] := fun _ h => by simp at h

theorem append (hp : Low p) (hq : Low q) : Low (p ++ q) := fun m hm =>
  (List.mem_append.1 hm).elim (hp m) (hq m)

theorem mul (hp : Low p) (hq : Low q) : Low (Sparse.mul p q) := by
  intro m hm i hi
  simp only [Sparse.mul, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨a, ha, b, hb, rfl⟩ := hm
  exact (List.mem_append.1 hi).elim (hp a ha i) (hq b hb i)

theorem scale (n : ℤ) {v : List ℕ} (hv : ∀ i ∈ v, i ≤ 11) (hp : Low p) :
    Low (Sparse.scale n v p) := by
  intro m hm i hi
  unfold Sparse.scale at hm
  split at hm
  · simp at hm
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    exact (List.mem_append.1 hi).elim (hv i) (hp a ha i)

theorem diffMon {δ : ℕ → Sparse} (hδ : ∀ i, Low (δ i)) : ∀ {v : List ℕ}, (∀ i ∈ v, i ≤ 11) →
    Low (Num.diffMon δ v)
  | [], _ => nil
  | i :: v, h => by
    have h1 : ∀ j ∈ v, j ≤ 11 := fun j hj => h j (List.mem_cons_of_mem _ hj)
    refine append (mul (hδ i) fun m hm => ?_) (scale 1 (fun j hj => ?_) (diffMon hδ h1))
    · rw [List.mem_singleton] at hm
      subst hm
      exact h1
    · rw [List.mem_singleton] at hj
      exact hj ▸ h i List.mem_cons_self

theorem diffS {δ : ℕ → Sparse} (hδ : ∀ i, Low (δ i)) (hp : Low p) : Low (Num.diffS δ p) := by
  intro m hm
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 hm
  exact scale a.1 (v := []) (by simp) (diffMon hδ (hp a ha)) m h

theorem slope (hp : Low p) : Low (WordData.slope p) :=
  append (diffS (fun i => by
    split
    · intro m hm
      rw [List.mem_singleton] at hm
      subst hm
      simp
    · exact nil) hp) (scale _ (by simp) hp)

theorem atZero (hp : Low p) : Low (Sparse.atZero p) := fun m hm => hp m (List.mem_filter.1 hm).1

variable {L : ℕ} (hL : L ≤ 3)

include hL

theorem covV (a b : ℕ) : Low (Num.covV L a b) := by
  unfold Num.covV
  split
  · next h =>
    obtain ⟨ha, hb⟩ : a < 3 ∧ b < 3 := by omega
    intro m hm i hi
    rw [List.mem_singleton] at hm
    subst hm
    rw [List.mem_singleton] at hi
    subst hi
    interval_cases a <;> interval_cases b <;> simp [covIx]
  · exact nil

theorem meanV (a : ℕ) : Low (Num.meanV L a) := by
  unfold Num.meanV
  split
  all_goals
    intro m hm i hi
    rw [List.mem_singleton] at hm
    subst hm
    simp only [List.mem_singleton, List.not_mem_nil] at hi
  omega

theorem varD (a b i : ℕ) : Low (Num.varD L a b i) := by
  have hc (c e : ℕ) : Low (covD L a b c e) :=
    append (mul (covV hL _ _) (covV hL _ _)) (mul (covV hL _ _) (covV hL _ _))
  have hm (c : ℕ) : Low (meanD L a b c) :=
    append (mul (covV hL _ _) (meanV hL _)) (mul (covV hL _ _) (meanV hL _))
  unfold Num.varD
  split
  all_goals first
    | exact hc _ _
    | exact hm _
    | exact nil
    | exact scale _ (by simp) (mul (meanV hL _) (meanV hL _))

theorem wick : ∀ l : List (ℕ × ℕ), Low (Num.wick L l)
  | [] => fun m hm => by
    simp only [Num.wick, List.mem_singleton] at hm
    subst hm
    simp
  | p :: l => append (append (mul (scale _ (by simp) (covV hL _ _)) (wick l))
      (mul (scale _ (by simp) (mul (meanV hL _) (meanV hL _))) (wick l)))
      (diffS (varD hL _ _) (wick l))

end Low

/-! ### Equal lines -/

/-- A sum over the lines at rest, at the sums of the parameters. -/
theorem sum_merge {n m : ℕ} (g : Fin n → Fin m) (x : Fin n → ℝ) (c : ℕ → ℝ) :
    ∑ j ∈ Finset.range m, c j * pad 0 (merge g x) j =
      ∑ i ∈ Finset.range n, (if h : i < n then c (g ⟨i, h⟩) else 0) * pad 0 x i := by
  rw [Finset.sum_range, Finset.sum_range]
  simp only [pad, Fin.is_lt, dite_true, Fin.eta, merge, Finset.mul_sum, Finset.sum_filter, mul_ite,
    mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- **Two sectors with the same loop form** have the same function `gauss` at rest, and the same
entries of `covE`. -/
theorem block_congr {A B : Sector} (hL : B.loops = A.loops) {x y : ℕ → ℝ} (hx : A.Bare x)
    (hy : B.Bare y) (h : ∀ a b, a < A.loops → b < A.loops →
      val y (B.formX a b) = val x (A.formX a b))
    (hm : ∑ k ∈ Finset.range B.lines.length, ((B.lines.getD k (0, [])).1 : ℝ) * y k =
      ∑ k ∈ Finset.range A.lines.length, ((A.lines.getD k (0, [])).1 : ℝ) * x k) (d : ℝ) :
    (∀ a b, covN (Label.form B y) a b = covN (Label.form A x) a b) ∧
      (loopBlock (Label.form B y)).det = (loopBlock (Label.form A x)).det ∧
      Label.gauss B d 0 y = Label.gauss A d 0 x := by
  obtain ⟨L, la, da⟩ := A
  obtain ⟨L', lb, db⟩ := B
  dsimp only at hL
  subst hL
  have h1 : loopBlock (Label.form (⟨L', lb, db⟩ : Sector) y) =
      loopBlock (Label.form (⟨L', la, da⟩ : Sector) x) := by
    ext a b
    have h2 := h a b a.2 b.2
    have h3 := Sector.val_formX hx a.castSucc b.castSucc
    have h4 := Sector.val_formX hy a.castSucc b.castSucc
    exact h4.symm.trans (h2.trans h3)
  refine ⟨fun a b => ?_, by rw [h1], ?_⟩
  · unfold covN
    split
    · next hab =>
      have e1 := covE_castSucc (Label.form (⟨L', lb, db⟩ : Sector) y) ⟨a, hab.1⟩ ⟨b, hab.2⟩
      have e2 := covE_castSucc (Label.form (⟨L', la, da⟩ : Sector) x) ⟨a, hab.1⟩ ⟨b, hab.2⟩
      rw [h1] at e1
      exact e1.trans e2.symm
    · rfl
  · rw [Label.gauss_schur, Label.gauss_schur, h1, hm, zero_mul, zero_mul]

namespace WordData

variable {W : WordData} {d : ℝ}

theorem join_maps (h : W.linesOK = true) :
    W.join.length = W.loop.lines.length ∧ Maps W.join W.rest.lines.length := by
  simp only [linesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  exact ⟨h.1.2, fun j hj => (h.2 j (h.1.2 ▸ hj)).1.1⟩

/-- The line at rest of a line of the loop. -/
def joinMap (h : W.linesOK = true) (i : Fin W.loop.lines.length) : Fin W.rest.lines.length :=
  ⟨W.join.getD i 0, (join_maps h).2 i (by rw [(join_maps h).1]; exact i.2)⟩

/-- **The loop at rest** in the parameters of the lines at rest. -/
theorem rest_block (h : W.linesOK = true) (x : Fin W.loop.lines.length → ℝ) (d : ℝ) :
    let y := pad 0 (merge (joinMap h) x)
    (∀ a b, covN (Label.form W.rest y) a b = covN (Label.form W.loop (pad 0 x)) a b) ∧
      (loopBlock (Label.form W.rest y)).det = (loopBlock (Label.form W.loop (pad 0 x))).det ∧
      Label.gauss W.rest d 0 y = Label.gauss W.loop d 0 (pad 0 x) := by
  have h' := h
  simp only [linesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h'
  obtain ⟨⟨h1, -⟩, h3⟩ := h'
  refine block_congr h1 (pad_bare _ _) (pad_bare _ _) (fun a b ha hb => ?_) ?_ d
  · rw [Sector.formX, Sector.formX, val_range, val_range]
    simp only [val_scale, val_one, mul_one, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil]
    rw [sum_merge (joinMap h) x fun j => ((W.rest.row j a * W.rest.row j b : ℤ) : ℝ)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [dite_eq_left hi, (h3 i hi).2 a ha b hb]
    rfl
  · rw [sum_merge (joinMap h) x fun j => ((W.rest.lines.getD j (0, [])).1 : ℝ)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [dite_eq_left hi, (h3 i hi).1.2]
    rfl

/-! ### The polynomials at rest -/

/-- The variables of `env` at rest, and the parameters of the lines as the variables from `12`. -/
def restEnv (W : WordData) (d : ℝ) (x : Fin W.loop.lines.length → ℝ) (i : ℕ) : ℝ :=
  if i < 12 then env (Label.form W.loop (pad 0 x)) d 0 i else pad 0 x (i - 12)

theorem restEnv_low {p : Sparse} (hp : Low p) (x : Fin W.loop.lines.length → ℝ) :
    val (W.restEnv d x) p = val (env (Label.form W.loop (pad 0 x)) d 0) p :=
  val_congr fun m hm i hi => by
    rw [restEnv, ite_eq_left (Nat.lt_succ_of_le (hp m hm i hi))]

/-- The density of a label at rest without the weight of its lines. -/
def restG (W : WordData) (num : List ℕ) (d : ℝ) (y : Fin W.rest.lines.length → ℝ) : ℝ :=
  Label.gauss W.rest d 0 (pad 0 y) * (val (env (Label.form W.rest (pad 0 y)) d 0)
    (wick W.rest.loops (W.rest.pairs num)) / 2 ^ (W.rest.pairs num).length)

/-- The monomial of the parameters of the lines in a term at rest. -/
def rise (r : List ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ := ∏ i : Fin n, x i ^ r.getD i 0

theorem val_raise {r : List ℕ} (hr : r.length = W.loop.lines.length)
    (x : Fin W.loop.lines.length → ℝ) : ((raise r).map (W.restEnv d x)).prod = rise r x := by
  have h1 : ∀ l : List ℕ, ((l.flatMap fun i => List.replicate (r.getD i 0) (12 + i)).map
      (W.restEnv d x)).prod = (l.map fun i => pad 0 x i ^ r.getD i 0).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_replicate,
        List.prod_replicate, List.map_cons, List.prod_cons, restEnv, ite_eq_right (by omega),
        Nat.add_sub_cancel_left]
  rw [raise, h1, hr, rise, ← List.prod_ofFn, ← List.map_coe_finRange_eq_range, List.map_map,
    List.ofFn_eq_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [pad]

/-- The value of a term at rest. -/
theorem val_restMon (hR : W.linesOK = true)
    {t : List ℕ × List ℕ × Sparse} (ht : W.termOK t = true) (x : Fin W.loop.lines.length → ℝ) :
    Label.gauss W.loop d 0 (pad 0 x) * val (W.restEnv d x) (W.restMon t) / 16 =
      coefAt t.2.2 d 0 * (rise t.1 x * W.restG t.2.1 d (merge (joinMap hR) x)) := by
  simp only [termOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨h1, -⟩, h2⟩, -⟩, h3⟩, h4⟩ := ht
  obtain ⟨b1, -, b3⟩ := rest_block hR x d
  have e1 : val (W.restEnv d x) t.2.2 = coefAt t.2.2 d 0 :=
    val_congr fun m hm i hi => by rw [h3 m hm i hi]; rfl
  have hL : W.rest.loops = W.loop.loops := by
    simp only [linesOK, Bool.and_eq_true, decide_eq_true_eq] at hR
    exact hR.1.1
  have e2 : val (W.restEnv d x) (atZero (wick W.rest.loops (W.rest.pairs t.2.1))) =
      val (env (Label.form W.rest (pad 0 (merge (joinMap hR) x))) d 0)
        (wick W.rest.loops (W.rest.pairs t.2.1)) := by
    rw [← val_atZero (x := env (Label.form W.rest (pad 0 (merge (joinMap hR) x))) d 0) rfl]
    refine val_congr fun m hm i hi => ?_
    have h5 : i ≤ 5 ∨ i = 10 := h4 m hm i hi
    rw [restEnv, ite_eq_left (by omega)]
    rcases h5 with h5 | rfl
    · interval_cases i <;> exact (b1 _ _).symm
    · rfl
  rw [restMon, val_mul, val_scale, e1, e2, val_raise h1, restG, b3]
  have h5 := two_pow_div h2 (rise t.1 x * coefAt t.2.2 d 0)
    (val (env (Label.form W.rest (pad 0 (merge (joinMap hR) x))) d 0)
      (wick W.rest.loops (W.rest.pairs t.2.1)))
  linear_combination Label.gauss W.loop d 0 (pad 0 x) * h5

theorem low_labelPoly (h : W.shapeOK = true) {t : List ℕ × Sparse} (ht : t ∈ W.H) :
    Low (W.labelPoly t) :=
  Low.mul (Low.scale _ (by simp) fun m hm i hi => by
    rcases (shape_H h ht).2.2 m hm i hi with rfl | rfl <;> omega) (Low.wick (loops_le h) _)

/-- The factor of the weight of the lines in a term at rest. -/
def riseC (W : WordData) (r : List ℕ) : ℝ := ∏ i : Fin W.loop.lines.length,
  ((W.den.getD i 0 - 1 + r.getD i 0).factorial / (W.den.getD i 0 - 1).factorial : ℝ)

theorem weight_rise (r : List ℕ) (x : Fin W.loop.lines.length → ℝ) :
    weight (fun i : Fin W.loop.lines.length => W.den.getD i 0 - 1) x * rise r x =
      W.riseC r *
        weight (fun i : Fin W.loop.lines.length => W.den.getD i 0 - 1 + r.getD i 0) x := by
  rw [weight, weight, rise, riseC, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : ((W.den.getD i 0 - 1 + r.getD i 0).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((W.den.getD i 0 - 1).factorial : ℝ) ≠ 0 := by positivity
  rw [pow_add]
  field_simp

/-- A sum of terms at rest. -/
def restSum (W : WordData) (hR : W.linesOK = true) (l : List (List ℕ × List ℕ × Sparse)) (d : ℝ)
    (x : Fin W.loop.lines.length → ℝ) : ℝ := (l.map fun t => W.riseC t.1 * coefAt t.2.2 d 0 *
  (weight (fun i : Fin W.loop.lines.length => W.den.getD i 0 - 1 + t.1.getD i 0) x *
    W.restG t.2.1 d (merge (joinMap hR) x))).sum

theorem restSum_eq (hR : W.linesOK = true)
    {l : List (List ℕ × List ℕ × Sparse)} (hl : ∀ t ∈ l, W.termOK t = true)
    (x : Fin W.loop.lines.length → ℝ) : W.restSum hR l d x =
      weight (fun i : Fin W.loop.lines.length => W.den.getD i 0 - 1) x *
        (Label.gauss W.loop d 0 (pad 0 x) *
          (l.map fun t => val (W.restEnv d x) (W.restMon t)).sum / 16) := by
  induction l with
  | nil => simp [restSum]
  | cons t l ih =>
    have h1 := val_restMon (d := d) hR (hl t List.mem_cons_self) x
    have h2 := weight_rise (W := W) t.1 x
    have h3 := ih fun t' h' => hl t' (List.mem_cons_of_mem _ h')
    rw [restSum] at h3
    rw [restSum, List.map_cons, List.sum_cons, h3, List.map_cons, List.sum_cons]
    linear_combination -weight (fun i : Fin W.loop.lines.length => W.den.getD i 0 - 1) x * h1 -
      coefAt t.2.2 d 0 * W.restG t.2.1 d (merge (joinMap hR) x) * h2

/-- The sum of the two lists of a check. -/
theorem sum_two {A B : Type} {l : List A} {m : List B} {f : A → Sparse} {g : B → Sparse}
    (h : sameTotal (l.map Sum.inl ++ m.map Sum.inr)
      (Sum.elim f fun t => scale (-1) [] (g t)) [] = true) (e : ℕ → ℝ) :
    (l.map fun t => val e (f t)).sum = (m.map fun t => val e (g t)).sum := by
  have h3 := total_eq h e
  rw [val_total, List.map_append, List.sum_append, List.map_map, List.map_map, val_nil] at h3
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr] at h3
  have h4 (m : List B) : (m.map fun t => val e (scale (-1) [] (g t))).sum =
      -(m.map fun t => val e (g t)).sum := by
    induction m with
    | nil => simp
    | cons t m ih =>
      rw [List.map_cons, List.sum_cons, ih, val_scale]
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.prod_nil]
      push_cast
      ring
  rw [h4] at h3
  linarith

theorem rest_split (hR : W.restOK = true) : W.linesOK = true ∧
    (∀ t ∈ W.H₀, W.termOK t = true) ∧ ∀ t ∈ W.H₁, W.termOK t = true := by
  simpa only [restOK, Bool.and_eq_true, List.all_eq_true, and_assoc] using hR

/-- The identity between values that belongs to `zeroOK`. -/
def ZeroEq (W : WordData) : Prop := ∀ e : ℕ → ℝ,
  (W.H.map fun t => val e (atZero (W.labelPoly t))).sum =
    (W.H₀.map fun t => val e (W.restMon t)).sum

/-- The identity between values that belongs to `slopeOK`. -/
def SlopeEq (W : WordData) : Prop := ∀ e : ℕ → ℝ,
  (W.H.map fun t => val e (scale 2 [10] (subst W.envR (atZero (slope (W.labelPoly t)))))).sum =
    (W.H₁.map fun t => val e (W.restMon t)).sum

/-- **The function `H` at `s = 0`.** -/
theorem core_zero (h : W.shapeOK = true) (hR : W.restOK = true) (h0 : W.ZeroEq)
    (x : Fin W.loop.lines.length → ℝ) :
    weight (fun i : Fin W.loop.lines.length => W.den.getD i 0 - 1) x * W.core d x 0 =
      W.restSum (rest_split hR).1 W.H₀ d x := by
  rw [restSum_eq _ (rest_split hR).2.1, ← h0, core, val_total]
  congr 4
  refine List.map_congr_left fun t ht => ?_
  rw [restEnv_low (low_labelPoly h ht).atZero]
  exact (val_atZero rfl _).symm

theorem slope_total (l : List (List ℕ × Sparse)) (e : ℕ → ℝ) :
    val e (slope (total l W.labelPoly)) = (l.map fun t => val e (slope (W.labelPoly t))).sum := by
  induction l with
  | nil => simp [Sparse.total, slope, diffS, scale]
  | cons t l ih =>
    have e1 : total (t :: l) W.labelPoly = W.labelPoly t ++ total l W.labelPoly := rfl
    rw [e1, slope_append, ih, List.map_cons, List.sum_cons]

/-- **The derivative of `H` at `s = 0`.** -/
theorem core_slope (h : W.shapeOK = true) (hR : W.restOK = true) (h1 : W.SlopeEq)
    (x : Fin W.loop.lines.length → ℝ) : 2 * d *
      (weight (fun i : Fin W.loop.lines.length => W.den.getD i 0 - 1) x * W.core₁ d x 0) =
      W.restSum (rest_split hR).1 W.H₁ d x := by
  rw [restSum_eq _ (rest_split hR).2.2, ← h1, core₁, slope_total]
  have e1 : ∀ l : List (List ℕ × Sparse), (∀ t ∈ l, t ∈ W.H) →
      (l.map fun t => val (W.restEnv d x)
        (scale 2 [10] (subst W.envR (atZero (slope (W.labelPoly t)))))).sum = 2 * d *
      (l.map fun t => val (env (Label.form W.loop (pad 0 x)) d 0)
        (slope (W.labelPoly t))).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons t l ih =>
      intro hl
      have e2 : val (W.restEnv d x) (subst W.envR (atZero (slope (W.labelPoly t)))) =
          val (env (Label.form W.loop (pad 0 x)) d 0) (slope (W.labelPoly t)) := by
        rw [val_subst, ← val_atZero (x := env (Label.form W.loop (pad 0 x)) d 0) rfl]
        refine val_congr fun m hm i hi => ?_
        refine val_envR (loops_le h) (pad_bare _ _) d (fun i hi => ?_) rfl (fun i hi => ?_) rfl
          ((low_labelPoly h (hl t List.mem_cons_self)).slope.atZero m hm i hi)
        · rw [restEnv, ite_eq_left (by omega)]
        · rw [restEnv, ite_eq_right (by omega), Nat.add_sub_cancel_left]
      have e3 : W.restEnv d x 10 = d := rfl
      rw [List.map_cons, List.sum_cons, ih fun t' h' => hl t' (List.mem_cons_of_mem _ h'),
        val_scale, e2]
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.prod_cons, List.prod_nil, e3]
      push_cast
      ring
  rw [e1 W.H fun _ h => h]
  ring

/-- The label at rest of a term. -/
def restLabel (W : WordData) (t : List ℕ × List ℕ × Sparse) : Label :=
  ⟨W.rest, W.restDen t.1, t.2.1⟩

theorem restLabel_dens (h : W.shapeOK = true)
    {t : List ℕ × List ℕ × Sparse} (ht : W.termOK t = true) (d : ℝ)
    (y : Fin W.rest.lines.length → ℝ) (hU : (loopBlock (Label.form W.rest (pad 0 y))).det ≠ 0) :
    (W.restLabel t).dens d 0 y =
      weight (fun j : Fin W.rest.lines.length => (W.restDen t.1).getD j 0 - 1) y *
        W.restG t.2.1 d y := by
  simp only [termOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ht
  simp only [shapeOK, Bool.and_eq_true] at h
  exact label_dens (W.restLabel t) h.1.1.1.1.1.2 ht.1.1.2 d 0 y hU

end WordData

end

end QED.FourLoop.QuenchedLoop.Num
end
