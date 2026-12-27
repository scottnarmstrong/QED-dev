/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordTable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The density of a word and the densities of its labels

`WordData.core W d x s`: the density of the function `H` of the word, at the parameters `x` of the
lines.

* `core_taylor`: the integral of `(s - u) H'' u` is `H s - H 0 - s H' 0`.
* `core_labels`: `H s` times the weight of the lines is a combination of densities of labels.
* `core_zero`, `core_slope`: the same for `H 0` and `H' 0`, with the labels at rest.
-/

@[expose] public section

open Matrix QED.DimReg QED.DimReg.DilVal QED.FourLoop.QuenchedLoop.Electron
open scoped Interval

namespace QED.FourLoop.QuenchedLoop.Num

open Sparse

noncomputable section

/-! ### Derivatives in the external momentum -/

theorem val_slope (e : ℕ → ℝ) (p : Sparse) : val e (WordData.slope p) =
    val e (diffS (fun i => if i = 9 then [(1, [])] else []) p) - e 11 * val e p := by
  rw [WordData.slope, val_append, val_scale]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  push_cast
  ring

/-- A polynomial times the function `gauss` has again this form after a derivative in `s`. -/
theorem hasDerivAt_gauss_val (S : Sector) (d : ℝ) (x : ℕ → ℝ) (p : Sparse) (s : ℝ) :
    HasDerivAt (fun u => Label.gauss S d u x * val (env (Label.form S x) d u) p)
      (Label.gauss S d s x * val (env (Label.form S x) d s) (WordData.slope p)) s := by
  have h1 : HasDerivAt (fun u => Label.gauss S d u x)
      (-schur (Label.form S x) * Label.gauss S d s x) s := by
    simp only [Label.gauss_schur]
    refine (((hasDerivAt_id s).mul_const (schur (Label.form S x))).const_sub
      _ |>.exp.const_mul _).congr_deriv ?_
    simp only [id]
    ring
  have h2 := hasDerivAt_diffS (δ := fun i => if i = 9 then [(1, [])] else [])
    (e := fun u => env (Label.form S x) d u) (t := s) (c := 1) (fun i => ?_) p
  · refine (h1.mul h2).congr_deriv ?_
    rw [val_slope, show env (Label.form S x) d s 11 = schur (Label.form S x) from rfl]
    ring
  · by_cases hi : i = 9
    · subst hi
      simpa [val_cons, env] using hasDerivAt_id' s
    · have e : (fun u => env (Label.form S x) d u i) = fun _ => env (Label.form S x) d s i := by
        funext u
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 10 | 11 => rfl
        | 9 => exact absurd rfl hi
        | _ + 12 => rfl
      rw [e]
      simpa [hi] using hasDerivAt_const s (env (Label.form S x) d s i)

/-- Taylor's formula of order two with the rest as an integral. -/
theorem taylor_two {f f₁ f₂ f₃ : ℝ → ℝ} (h : ∀ u, HasDerivAt f (f₁ u) u)
    (h₁ : ∀ u, HasDerivAt f₁ (f₂ u) u) (h₂ : ∀ u, HasDerivAt f₂ (f₃ u) u) (s : ℝ) :
    ∫ u in (0 : ℝ)..s, (s - u) * f₂ u = f s - f 0 - s * f₁ 0 := by
  have h3 (u : ℝ) : HasDerivAt (fun u => f u + (s - u) * f₁ u) ((s - u) * f₂ u) u := by
    refine ((h u).add (((hasDerivAt_id u).const_sub s).mul (h₁ u))).congr_deriv ?_
    simp only [id]
    ring
  have h4 : Continuous fun u => (s - u) * f₂ u :=
    (continuous_const.sub continuous_id).mul
      (continuous_iff_continuousAt.2 fun u => (h₂ u).continuousAt)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h3 u) (h4.intervalIntegrable _ _)]
  ring

namespace WordData

variable (W : WordData) (d : ℝ)

/-- **The density of the function `H` of the word**, without the weight of the lines. -/
def core (x : Fin W.loop.lines.length → ℝ) (s : ℝ) : ℝ := Label.gauss W.loop d s (pad 0 x) *
  val (env (Label.form W.loop (pad 0 x)) d s) (total W.H W.labelPoly) / 16

/-- Its derivative in `s` at rest. -/
def core₁ (x : Fin W.loop.lines.length → ℝ) (s : ℝ) : ℝ := Label.gauss W.loop d s (pad 0 x) *
  val (env (Label.form W.loop (pad 0 x)) d s) (slope (total W.H W.labelPoly)) / 16

theorem slope_append (p q : Sparse) (e : ℕ → ℝ) :
    val e (slope (p ++ q)) = val e (slope p) + val e (slope q) := by
  simp only [val_slope, diffS, List.flatMap_append, val_append]
  ring

variable {W d} {S : QED.ThreeLoopE.ThmR.Data}

theorem scale_append (n : ℤ) (v : List ℕ) (p q : Sparse) :
    scale n v (p ++ q) = scale n v p ++ scale n v q := by
  unfold scale
  split <;> simp

theorem slope_slope_append (p q : Sparse) (e : ℕ → ℝ) :
    val e (slope (slope (p ++ q))) = val e (slope (slope p)) + val e (slope (slope q)) := by
  have h (r : Sparse) : val e (slope (slope r)) =
      val e (diffS (fun i => if i = 9 then [(1, [])] else [])
        (diffS (fun i => if i = 9 then [(1, [])] else []) r)) +
      val e (diffS (fun i => if i = 9 then [(1, [])] else []) (scale (-1) [11] r)) -
        e 11 * val e (slope r) := by
    rw [val_slope _ (slope r)]
    simp only [slope, diffS, List.flatMap_append, val_append]
  rw [h, h p, h q, slope_append, scale_append]
  simp only [diffS, List.flatMap_append, val_append]
  ring

theorem slope_slope_total (l : List (List ℕ × Sparse)) (e : ℕ → ℝ) :
    val e (slope (slope (total l W.labelPoly))) =
      (l.map fun t => val e (slope (slope (W.labelPoly t)))).sum := by
  induction l with
  | nil => simp [Sparse.total, slope, diffS, scale]
  | cons t l ih =>
    have e1 : total (t :: l) W.labelPoly = W.labelPoly t ++ total l W.labelPoly := rfl
    rw [e1, slope_slope_append, ih, List.map_cons, List.sum_cons]

/-- **The integral of the density of term 0** over the momentum. -/
theorem table_taylor (h : W.shapeOK = true) (hE : W.expOK S = true) (hA : W.AtomsOK S)
    (hN : W.NumEq S)
    {α : Fin W.line.length → ℝ} (hα : ∀ j, 0 < merge (toMap (line_maps hE)) α j) {s : ℝ}
    (hs : 0 < s) : s * pieceAt (only S 0) d s α =
      W.core d (merge (toMap (line_maps hE)) α) s - W.core d (merge (toMap (line_maps hE)) α) 0 -
        s * W.core₁ d (merge (toMap (line_maps hE)) α) 0 := by
  set X := merge (toMap (line_maps hE)) α with hX
  have d1 (p : Sparse) (u : ℝ) := (hasDerivAt_gauss_val W.loop d (pad 0 X) p u).div_const 16
  have h1 := taylor_two (f := W.core d X) (f₁ := W.core₁ d X) (d1 _) (d1 _) (d1 _) s
  rw [← h1, pieceAt]
  have h2 : ∫ u in (0 : ℝ)..s, (s - u) * ((only S 0).dens d (Fan.point α √u)).re =
      8 * ∫ u in (0 : ℝ)..s, (s - u) * (Label.gauss W.loop d u (pad 0 X) *
        val (env (Label.form W.loop (pad 0 X)) d u)
          (slope (slope (total W.H W.labelPoly))) / 16) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le hs.le] at hu
    rw [table_dens h hE hA hN hα √u d, Real.sq_sqrt hu.1.le, slope_slope_total]
    ring
  rw [h2]
  field_simp

/-! ### The densities of labels -/

end WordData

/-- The coefficients of the label data as functions of `d` and `s`. -/
def coefAt (c : Sparse) (d s : ℝ) : ℝ :=
  val (fun i => if i = 9 then s else if i = 10 then d else 0) c

theorem coefAt_env {c : Sparse} (h : ∀ m ∈ c, ∀ i ∈ m.2, i = 9 ∨ i = 10) {L : ℕ}
    (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (d s : ℝ) : val (env Q d s) c = coefAt c d s :=
  val_congr fun m hm i hi => by rcases h m hm i hi with rfl | rfl <;> simp [env]

/-- The density of a label, with the polynomial of its scalar products. -/
theorem label_dens (l : Label) (hS : l.sector.ok = true) (hn : l.num.length = l.sector.dots.length)
    (d s : ℝ) (x : Fin l.sector.lines.length → ℝ)
    (hU : (loopBlock (Label.form l.sector (pad 0 x))).det ≠ 0) :
    l.dens d s x = weight (fun i : Fin l.sector.lines.length => l.den.getD i 0 - 1) x *
      (Label.gauss l.sector d s (pad 0 x) *
        (val (env (Label.form l.sector (pad 0 x)) d s)
          (wick l.sector.loops (l.sector.pairs l.num)) / 2 ^ (l.sector.pairs l.num).length)) := by
  set ix : List ℕ := (List.range l.num.length).flatMap fun k => List.replicate (l.num.getD k 0) k
  have e1 : l.slots = ix.map (l.sector.lines.length + ·) := by
    simp only [Label.slots, ix, List.map_flatMap, List.map_replicate]
  have e2 : l.sector.pairs l.num = ix.map fun j => l.sector.dots.getD j (0, 0) := by
    simp only [Sector.pairs, ix, List.map_flatMap, List.map_replicate]
  have h1 : ∀ j ∈ ix, j < l.sector.dots.length := by
    intro j hj
    simp only [ix, List.mem_flatMap, List.mem_range, List.mem_replicate] at hj
    obtain ⟨k, hk, -, rfl⟩ := hj
    omega
  have h2 := Label.lower_gauss (d := d) (s := s) hS h1 hU
  rw [Label.dens, e1, e2, List.length_map]
  exact congrArg _ h2

namespace WordData

variable {W : WordData} {d s : ℝ}

/-- The label of a term of `H`. -/
def labelAt (W : WordData) (num : List ℕ) : Label := ⟨W.loop, W.den, num⟩

theorem shape_H (h : W.shapeOK = true) {t : List ℕ × Sparse} (ht : t ∈ W.H) :
    t.1.length = W.loop.dots.length ∧ (W.loop.pairs t.1).length ≤ 4 ∧
      ∀ m ∈ t.2, ∀ i ∈ m.2, i = 9 ∨ i = 10 := by
  simp only [shapeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h.2 t ht
  exact ⟨h1, h2, h3⟩

/-- The power of two in front of a polynomial. -/
theorem two_pow_div {n : ℕ} (h : n ≤ 4) (a b : ℝ) :
    ((2 ^ (4 - n) : ℤ) : ℝ) * a * b / 16 = a * (b / 2 ^ n) := by
  have h1 : (2 : ℝ) ^ (4 - n) * 2 ^ n = 16 := by
    rw [← pow_add, Nat.sub_add_cancel h]; norm_num
  push_cast
  rw [← h1]
  field_simp

/-- **The function `H` as a combination of labels.** -/
theorem core_labels (h : W.shapeOK = true) {x : Fin W.loop.lines.length → ℝ}
    (hU : (loopBlock (Label.form W.loop (pad 0 x))).det ≠ 0) :
    weight (fun i : Fin W.loop.lines.length => W.den.getD i 0 - 1) x * W.core d x s =
      (W.H.map fun t => coefAt t.2 d s * (W.labelAt t.1).dens d s x).sum := by
  have hS : W.loop.ok = true := by
    simp only [shapeOK, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1
  have h1 : ∀ l : List (List ℕ × Sparse), (∀ t ∈ l, t ∈ W.H) →
      weight (fun i : Fin W.loop.lines.length => W.den.getD i 0 - 1) x *
        (Label.gauss W.loop d s (pad 0 x) *
          val (env (Label.form W.loop (pad 0 x)) d s) (total l W.labelPoly) / 16) =
      (l.map fun t => coefAt t.2 d s * (W.labelAt t.1).dens d s x).sum := by
    intro l
    induction l with
    | nil => intro _; simp [Sparse.total]
    | cons t l ih =>
      intro hl
      obtain ⟨a1, a2, a3⟩ := shape_H h (hl t List.mem_cons_self)
      have e1 : total (t :: l) W.labelPoly = W.labelPoly t ++ total l W.labelPoly := rfl
      have e2 : val (env (Label.form W.loop (pad 0 x)) d s) (W.labelPoly t) / 16 =
          coefAt t.2 d s * (val (env (Label.form W.loop (pad 0 x)) d s)
            (wick W.loop.loops (W.loop.pairs t.1)) / 2 ^ (W.loop.pairs t.1).length) := by
        rw [labelPoly, val_mul, val_scale, coefAt_env a3, List.map_nil, List.prod_nil, mul_one]
        exact two_pow_div a2 _ _
      have e3 := label_dens (W.labelAt t.1) hS a1 d s x hU
      rw [List.map_cons, List.sum_cons, ← ih fun t' h' => hl t' (List.mem_cons_of_mem _ h'), e1,
        val_append, e3]
      change _ = coefAt t.2 d s *
        (weight (fun i : Fin W.loop.lines.length => W.den.getD i 0 - 1) x *
        (Label.gauss W.loop d s (pad 0 x) * (val (env (Label.form W.loop (pad 0 x)) d s)
          (wick W.loop.loops (W.loop.pairs t.1)) / 2 ^ (W.loop.pairs t.1).length))) + _
      linear_combination weight (fun i : Fin W.loop.lines.length => W.den.getD i 0 - 1) x *
        Label.gauss W.loop d s (pad 0 x) * e2
  exact h1 W.H fun _ h => h

end WordData

end

end QED.FourLoop.QuenchedLoop.Num
end
