/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Slope
public import QED.FourLoop.SetOneD.Num.Rel.Good
public import QED.FourLoop.SetOneD.Num.WordValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The labels of a word have values

`valued_of_fams`: if a sector has the lines of one of the 44 sectors of the group, or if the lines
of both sectors do not contain the external momentum, have the same masses and the same
determinant, then all labels of the sector have values. `WordData.valued` applies this to the
sectors of a word at the external momentum and at rest.
-/

@[expose] public section

open Matrix QED.DimReg QED.DimReg.GaussForm QED.DimReg.GaussCert QED.DimReg.DilVal
open QED.FourLoop.QuenchedLoop.Electron
open QED.DimReg.TwoLoopSESector (Irr)
open QED.DimReg.ThreeLoop (mellinZeroExtend)
open QED.DimReg.LineCont (WeightFamily)

namespace QED.FourLoop.QuenchedLoop.Num

open Sparse

noncomputable section

namespace Sector

/-- The determinant of the loops, for the parameters of the lines. -/
def detAt (S : Sector) (x : ℕ → ℝ) : ℝ := (loopBlock (Label.form S x)).det

/-- The other polynomial of a sector. -/
def phiAt (S : Sector) (s : ℝ) (x : ℕ → ℝ) : ℝ := S.detAt x *
  (∑ k ∈ Finset.range S.lines.length, ((S.lines.getD k (0, [])).1 : ℝ) * x k +
    s * schur (Label.form S x))

/-- Two functions are the two polynomials of a family with `N` lines and `L` loops. -/
def Rows (L N : ℕ) (D F : (ℕ → ℝ) → ℝ) : Prop := ∃ (W : WeightFamily N) (S : W.Split),
  S.l = L ∧ ∀ x ∈ orth (Fin N), D (pad 0 x) = S.evU x ∧ F (pad 0 x) = S.evΦ x

/-- A form whose lines are those of the sector. -/
theorem Q_lines {T : Sector} {K N : ℕ} {E : GaussForm T.loops K} {g : Fin N ↪ Fin K}
    (hN : N = T.lines.length)
    (hB : ∀ i a b, E.B (g i) a b = ((T.lines.getD i (0, [])).2.getD a 0 : ℝ) *
      (T.lines.getD i (0, [])).2.getD b 0) (x : Fin N → ℝ) :
    E.Q (mellinZeroExtend g x) = Label.form T (pad 0 x) := by
  subst hN
  ext a b
  rw [Q_extend, Matrix.sum_apply, Label.form, Finset.sum_eq_zero (s := Finset.range T.dots.length)
    fun k hk => by rw [WordData.pad_bare T x k (Finset.mem_range.1 hk)]; ring, add_zero,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply, hB, smul_eq_mul, pad, dite_eq_left i.2, mul_assoc]

/-- The rows of a sector from its family. -/
theorem rows_of_family {T : Sector} {t s : ℝ}
    (A : ((Rel.toSec T).form T.loops t).Family (Rel.toSec T).lines s) :
    Rows T.loops T.lines.length T.detAt (T.phiAt s) := by
  refine ⟨A.W, A.S, A.l_eq, fun x hx => ?_⟩
  have hB (i : Fin T.lines.length) (a b : Fin (T.loops + 1)) :
      ((Rel.toSec T).form T.loops t).B ((Rel.toSec T).lines i) a b =
        ((T.lines.getD i (0, [])).2.getD a 0 : ℝ) * (T.lines.getD i (0, [])).2.getD b 0 := by
    change (((Rel.toSec T).var i).mat a b : ℝ) / 2 = _
    rw [Rel.toSec_line, Var.mat]
    push_cast
    ring
  have hm (i : Fin T.lines.length) : ((Rel.toSec T).form T.loops t).m ((Rel.toSec T).lines i) =
      ((T.lines.getD i (0, [])).1 : ℝ) := by
    change (((Rel.toSec T).var i).a : ℝ) + ((Rel.toSec T).var i).b * t = _
    rw [Rel.toSec_line]
    simp
  have hQ := Q_lines (T := T) (g := (Rel.toSec T).lines) rfl hB x
  have h1 := A.evalU x hx
  have h2 := A.evalΦ x hx
  rw [hQ] at h1 h2
  refine ⟨h1, Eq.trans ?_ h2⟩
  rw [phiAt, detAt, Finset.sum_range]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pad, dite_eq_left i.2, mul_comm]
  exact congrArg _ (hm i).symm

/-- Every line contains a loop momentum. -/
def loopy (S : Sector) : Bool := S.lines.all fun l =>
  (List.range S.loops).any fun j => decide (l.2.getD j 0 ≠ 0)

theorem toForm_symm (S : Sector) (h) : ((toForm S).B h).IsSymm := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) h
  · ext a b
    simp only [toForm, Fin.addCases_left, transpose_apply, of_apply]
    ring
  · ext a b
    simp only [toForm, Fin.addCases_right, transpose_apply, of_apply]
    simp only [and_comm (a := (b : ℕ) = _)]
    ring

/-- **All labels of a sector with rows have values.** -/
theorem valued_of_rows {S : Sector} {d s : ℝ} (hs : 0 ≤ s) (hS : S.loopy = true) (hd : Irr d)
    (h : Rows S.loops S.lines.length S.detAt (S.phiAt s)) :
    (toForm S).Valued (lineEmb S) d s := by
  obtain ⟨W, P, hl, hx⟩ := h
  have hB (i : Fin S.lines.length) (a b : Fin (S.loops + 1)) : (toForm S).B (lineEmb S i) a b =
      ((S.lines.getD i (0, [])).2.getD a 0 : ℝ) * (S.lines.getD i (0, [])).2.getD b 0 := by
    simp only [lineEmb, Fin.castAddEmb_apply, toForm, Fin.addCases_left, of_apply]
  have hm (i : Fin S.lines.length) :
      (toForm S).m (lineEmb S i) = ((S.lines.getD i (0, [])).1 : ℝ) := by
    simp only [lineEmb, Fin.castAddEmb_apply, toForm, Fin.addCases_left]
  have hQ := Q_lines (g := lineEmb S) rfl hB
  have A : (toForm S).Family (lineEmb S) s :=
    { W := W
      S := P
      l_eq := hl
      evalU := fun x hx' => by rw [hQ]; exact (hx x hx').1
      evalΦ := fun x hx' => by
        rw [hQ, ← (hx x hx').2, phiAt, detAt, Finset.sum_range]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pad, dite_eq_left i.2, mul_comm, hm] }
  refine A.valued ⟨S.toForm_symm, fun i => ?_, fun i => ?_, hs, ?_⟩ hd
  · refine ⟨fun a => ((S.lines.getD i (0, [])).2.getD a 0 : ℝ), ?_, ?_⟩
    · ext a b
      exact hB i a b
    · simp only [loopy, List.all_eq_true, List.any_eq_true, List.mem_range,
        decide_eq_true_eq] at hS
      have h1 : S.lines.getD i (0, []) ∈ S.lines := by
        rw [List.getD, List.getElem?_eq_getElem i.2]
        exact List.getElem_mem i.2
      obtain ⟨j, hj, h2⟩ := hS _ h1
      exact ⟨⟨j, hj⟩, Int.cast_ne_zero.2 h2⟩
  · rw [hm]
    exact Nat.cast_nonneg _
  · refine ⟨fun _ => 1, fun _ => one_pos, ?_⟩
    have h1 : (fun _ => 1 : Fin S.lines.length → ℝ) ∈ orth _ := mem_orth.2 fun _ => one_pos
    rw [A.evalU _ h1]
    exact (A.S.U_pos h1).ne'

/-! ### Comparison of sectors -/

/-- No line contains the external momentum. -/
def still (S : Sector) : Bool := S.lines.all fun l => decide (l.2.getD S.loops 0 = 0)

theorem schur_still {S : Sector} (h : S.still = true) {x : ℕ → ℝ} (hx : S.Bare x) :
    schur (Label.form S x) = 0 := by
  have h1 (a : Fin (S.loops + 1)) : Label.form S x a (Fin.last _) = 0 := by
    rw [← val_formX hx, formX, val_range]
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [still, List.all_eq_true, decide_eq_true_eq] at h
    have h2 : S.row k (Fin.last S.loops) = 0 := by
      have hk := Finset.mem_range.1 hk
      refine h _ ?_
      rw [List.getD, List.getElem?_eq_getElem hk]
      exact List.getElem_mem hk
    rw [val_scale, h2]
    simp
  rw [schur_mean, h1, zero_add]
  exact Finset.sum_eq_zero fun a _ => by rw [h1, zero_mul]

/-- **The check of a sector** against a sector with rows: the same lines, or lines without the
external momentum, the same masses and the same determinant. -/
def likeOK (S T : Sector) : Bool := decide (S.loops = T.loops) && decide (T.loops ≤ 3) &&
  decide (S.lines.map Prod.fst = T.lines.map Prod.fst) && S.loopy &&
  (decide (S.lines = T.lines) ||
    S.still && T.still && same (detX T.loops S.formX) (detX T.loops T.formX))

theorem rows_congr {S T : Sector} {s t : ℝ} (h : S.likeOK T = true)
    (hs : s = t ∨ S.still = true ∧ T.still = true)
    (hT : Rows T.loops T.lines.length T.detAt (T.phiAt t)) :
    Rows S.loops S.lines.length S.detAt (S.phiAt s) := by
  obtain ⟨L, la, da⟩ := S
  obtain ⟨L', lb, db⟩ := T
  simp only [likeOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h4⟩ := h
  subst h1
  have hn : lb.length = la.length := by
    have := congrArg List.length h3
    simpa using this.symm
  have hm (k : ℕ) : (la.getD k (0, [])).1 = (lb.getD k (0, [])).1 := by
    have h5 := congrArg (fun l : List ℕ => l.getD k 0) h3
    have e : ∀ l : List (ℕ × List ℤ), (l.map Prod.fst).getD k 0 = (l.getD k (0, [])).1 := by
      intro l
      by_cases hk : k < l.length <;> simp [List.getD, hk]
    simpa only [e] using h5
  have hb (x : Fin la.length → ℝ) : (⟨L, lb, db⟩ : Sector).Bare (pad 0 x) := fun k _ => by
    rw [pad, dite_eq_right (by change ¬ lb.length + k < _; omega)]
  have ha (x : Fin la.length → ℝ) : (⟨L, la, da⟩ : Sector).Bare (pad 0 x) :=
    WordData.pad_bare ⟨L, la, da⟩ x
  change Rows L lb.length _ _ at hT
  rw [hn] at hT
  obtain ⟨W, P, hl, hx⟩ := hT
  refine ⟨W, P, hl, fun x hx' => ?_⟩
  have e1 : detAt ⟨L, la, da⟩ (pad 0 x) = detAt ⟨L, lb, db⟩ (pad 0 x) := by
    rw [detAt, detAt, ← val_det (S := ⟨L, la, da⟩) h2 (ha x),
      ← val_det (S := ⟨L, lb, db⟩) h2 (hb x)]
    rcases h4 with h4 | h4
    · change la = lb at h4
      subst h4
      rfl
    · exact val_eq h4.2 _
  have e2 : s * schur (Label.form ⟨L, la, da⟩ (pad 0 x)) =
      t * schur (Label.form ⟨L, lb, db⟩ (pad 0 x)) := by
    have e3 (h5 : still ⟨L, la, da⟩ = true) (h6 : still ⟨L, lb, db⟩ = true) :
        s * schur (Label.form ⟨L, la, da⟩ (pad 0 x)) =
          t * schur (Label.form ⟨L, lb, db⟩ (pad 0 x)) := by
      rw [schur_still h5 (ha x), schur_still h6 (hb x), mul_zero, mul_zero]
    rcases h4 with h4 | h4
    · rcases hs with rfl | hs
      · change la = lb at h4
        subst h4
        have e4 : Label.form ⟨L, la, da⟩ (pad 0 x) = Label.form ⟨L, la, db⟩ (pad 0 x) := by
          ext a b
          rw [← val_formX (S := ⟨L, la, da⟩) (ha x), ← val_formX (S := ⟨L, la, db⟩) (hb x)]
          rfl
        exact congrArg (fun q => s * schur q) e4
      · exact e3 hs.1 hs.2
    · exact e3 h4.1.1 h4.1.2
  obtain ⟨h5, h6⟩ := hx x hx'
  refine ⟨e1.trans h5, ?_⟩
  rw [← h6, phiAt, phiAt, e1, e2]
  congr 2
  change ∑ k ∈ Finset.range la.length, _ = ∑ k ∈ Finset.range lb.length, _
  rw [hn]
  exact Finset.sum_congr rfl fun k _ => by rw [hm k]

/-- **The labels of a sector have values**, by comparison with one of the 44 sectors. -/
theorem valued_of_fams {k : ℕ} (hk : k < Rel.sectors.length) (hF : Rel.prob.Fams k) {S : Sector}
    (h : S.likeOK (Rel.sectors.getD k ⟨0, [], []⟩) = true) {d s : ℝ} (hd : Irr d)
    (hs : 0 < s ∨ 0 ≤ s ∧ S.still = true ∧ (Rel.sectors.getD k ⟨0, [], []⟩).still = true) :
    (toForm S).Valued (lineEmb S) d s := by
  obtain ⟨h1, h2⟩ := Rel.same_sectors.sec hk
  have key {t : ℝ} (ht : 0 < t) : Rows (Rel.sectors.getD k ⟨0, [], []⟩).loops
      (Rel.sectors.getD k ⟨0, [], []⟩).lines.length (Rel.sectors.getD k ⟨0, [], []⟩).detAt
        ((Rel.sectors.getD k ⟨0, [], []⟩).phiAt t) := by
    have A := hF.2.choose t ht
    rw [Rel.prob_sq] at A
    revert A
    rw [h1, ← h2]
    exact rows_of_family
  have hS : S.loopy = true := by
    simp only [likeOK, Bool.and_eq_true] at h
    exact h.1.2
  rcases hs with hs | ⟨hs, h3⟩
  · exact valued_of_rows hs.le hS hd (rows_congr h (.inl rfl) (key hs))
  · exact valued_of_rows hs hS hd (rows_congr h (.inr h3) (key one_pos))

end Sector

/-- A label of a sector whose labels have values. -/
theorem Label.hasValue (l : Label) (hd : ∀ i < l.sector.lines.length, 1 ≤ l.den.getD i 0)
    (hn : l.num.length = l.sector.dots.length) {d s : ℝ}
    (hv : (toForm l.sector).Valued (lineEmb l.sector) d s) : l.HasValue d s :=
  ⟨_, ((hv.isVal l.off_pow) l.ord (l.lift_ord hd)).congr fun x _ => (dens_eq l hd hn d s x).symm⟩

namespace WordData

variable {W : WordData} {j k : ℕ}

/-- **The labels of a word have values.** -/
theorem valued (h : W.shapeOK = true) (hR : W.restOK = true) (hj : j < Rel.sectors.length)
    (hk : k < Rel.sectors.length) (hF : Rel.prob.Fams j) (hG : Rel.prob.Fams k)
    (h1 : W.loop.likeOK (Rel.sectors.getD j ⟨0, [], []⟩) = true)
    (h2 : W.rest.likeOK (Rel.sectors.getD k ⟨0, [], []⟩) = true)
    (h3 : W.rest.still = true ∧ (Rel.sectors.getD k ⟨0, [], []⟩).still = true) {d s : ℝ}
    (hd : d ∈ Dims) (hs : 0 < s) : W.Valued d s := by
  obtain ⟨-, hR1, hR2⟩ := rest_split hR
  have a1 := Sector.valued_of_fams hj hF h1 (Rel.irr_of_mem hd) (.inl hs)
  have a2 := Sector.valued_of_fams hk hG h2 (Rel.irr_of_mem hd) (.inr ⟨le_rfl, h3⟩)
  have key {t : List ℕ × List ℕ × Sparse} (ht : W.termOK t = true) :
      (W.restLabel t).HasValue d 0 := by
    simp only [termOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ht
    refine Label.hasValue _ (fun i hi => ?_) ht.1.1.2 a2
    have h4 : i < (W.restDen t.1).length := by
      rw [restDen, List.length_map, List.length_range]
      exact hi
    change 1 ≤ (W.restDen t.1).getD i 0
    rw [List.getD, List.getElem?_eq_getElem h4]
    exact ht.1.1.1.1.2 _ (List.getElem_mem h4)
  exact ⟨fun t ht => Label.hasValue _ (fun i hi => den_pos h ⟨i, hi⟩) (shape_H h ht).1 a1,
    fun t ht => key (hR1 t ht), fun t ht => key (hR2 t ht)⟩

end WordData

end

end QED.FourLoop.QuenchedLoop.Num
end
