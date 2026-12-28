/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.LabelIntegral
public import QED.FourLoop.LoopA.LaplacePower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A finite check for the limit of a label as a Laplace integral

* `ConvCert`, `convOk`: a list of lines with rational powers, and two lists of bases with weights;
  `conv0_of_convOk`: **the check gives the conditions of convergence** at `T = 0` and `d = 4`;
* `labelOk`: the lines belong to a packed label. Its powers are those of the certificate, but the
  power of the first line may be larger by `q / den`, if the constant of this line is `T`;
* `HasLaplace g θ`: `g` is a Laplace integral with the power `θ`, so that it is analytic for
  `T > 0`, at most `C T ^ (-θ)`, and its derivative at most `C T ^ (-θ - 1)`;
* `tendsto_of_checks`: **the limit of the label for `d → 4` exists and is such an integral**.
-/

public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.GaussCert QED.DimReg.DilVal QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt)

namespace QED.FourLoop.LoopA

/-! ### The lines -/

/-- The lines of the list are different and belong to the family. -/
@[expose] def linesOk (N : ℕ) (on : List ℕ) : Bool := on.all (Nat.blt · N) && decide on.Nodup

/-- The lines of a list. -/
@[expose] def lineEmb {N : ℕ} {on : List ℕ} (h : linesOk N on = true) :
    Fin on.length ↪ Fin N where
  toFun i := ⟨on[i], by
    rw [linesOk, Bool.and_eq_true, List.all_eq_true] at h
    exact Nat.le_of_ble_eq_true (h.1 _ (List.getElem_mem i.2))⟩
  inj' i j hij := by
    rw [linesOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Fin.ext ((h.2.getElem_inj_iff).1 (congrArg Fin.val hij))

theorem lineEmb_val {N : ℕ} {on : List ℕ} (h : linesOk N on = true) (i : Fin on.length) :
    (lineEmb h i : ℕ) = on[i] := rfl

theorem getD_line {on : List ℕ} (i : Fin on.length) : on.getD i 0 = on[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
  rfl

/-! ### The convergence -/

/-- **A certificate of convergence** at `T = 0`: lines with the powers `nu / den`, and two lists of
bases with weights. A base is packed into one number, whose digits are positions in `on`. -/
structure ConvCert where
  /-- The lines. -/
  on : List ℕ
  /-- The common denominator of the powers. -/
  den : ℕ
  /-- The numerators of the powers. -/
  nu : List ℕ
  /-- The bases for large momenta. -/
  uv : List (ℕ × ℕ)
  /-- The bases for small momenta. -/
  ir : List (ℕ × ℕ)

/-- The powers of a certificate. -/
@[expose] noncomputable def ConvCert.pow (c : ConvCert) (i : Fin c.on.length) : ℝ :=
  (c.nu.getD i 0 : ℝ) / c.den

/-- The check of a packed base. -/
@[expose] def posBaseOk (P : Prob) (k : ℕ) (on : List ℕ) (b : ℕ) : Bool :=
  (List.range P.L).all (fun j => Nat.blt (dgt b j) on.length) &&
    !isZ (detL P.L ((List.range P.L).map fun j =>
      (((P.sec k).var (on.getD (dgt b j) 0)).row P.L 0 1).k))

/-- **The check of convergence** at `T = 0` and `d = 4`: twice the mean number of times that a line
occurs in the first list is less than its power; for a photon its power is less than twice this
number in the second list, and for an electron less than four times. -/
@[expose] def convOk (P : Prob) (k : ℕ) (c : ConvCert) : Bool :=
  Nat.blt 0 c.den && (!c.uv.isEmpty && ((c.uv ++ c.ir).all (fun b => posBaseOk P k c.on b.2) &&
    (List.range c.on.length).all fun i =>
      Nat.blt (2 * c.den * digCover P.L i c.uv) (wSum c.uv * c.nu.getD i 0) &&
        (bif isZ (((P.sec k).var (c.on.getD i 0)).u.getD P.L 0) then
          !isZ ((P.sec k).var (c.on.getD i 0)).a ||
            Nat.blt (wSum c.ir * c.nu.getD i 0) (2 * c.den * digCover P.L i c.ir)
        else Nat.blt (wSum c.ir * c.nu.getD i 0) (4 * c.den * digCover P.L i c.ir))))

variable {P : Prob} {k : ℕ} {D : ℤ} {c : ConvCert}

theorem isBase_of_posBaseOk (hl : linesOk (P.sec k).N c.on = true) (hm : 0 < c.on.length) {b : ℕ}
    (h : posBaseOk P k c.on b = true) :
    IsBase (loopPart (P.vecs k ∘ lineEmb hl)) (unpack c.on.length P.L b hm) ∧
      ∀ j < P.L, dgt b j < c.on.length := by
  simp only [posBaseOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    isZ_eq, decide_eq_false_iff_not] at h
  obtain ⟨h1, h2⟩ := h
  have h3 (j : ℕ) (hj : j < P.L) : dgt b j < c.on.length := Nat.le_of_ble_eq_true (h1 j hj)
  refine ⟨?_, h3⟩
  have h4 := isBase_rowU (T := fun i => (P.sec k).tab P.L 0 1 (lineEmb hl i))
    (fun i => length_tab (P.sec k) P.L 0 1 (lineEmb hl i)) (b := unpack c.on.length P.L b hm) (by
      have h5 : (List.ofFn fun j =>
          ((P.sec k).tab P.L 0 1 (lineEmb hl (unpack c.on.length P.L b hm j))).k) =
          (List.range P.L).map fun j =>
            (((P.sec k).var (c.on.getD (dgt b j) 0)).row P.L 0 1).k := by
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        rw [List.length_ofFn] at hj
        have h6 := getD_line (unpack c.on.length P.L b hm ⟨j, hj⟩)
        simp only [unpack, Nat.mod_eq_of_lt (h3 j hj)] at h6
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, Sec.tab, lineEmb_val,
          unpack, Nat.mod_eq_of_lt (h3 j hj), h6]
      rw [minorZ, h5]
      exact h2)
  have h7 : rowU P.L (fun i => (P.sec k).tab P.L 0 1 (lineEmb hl i)) = P.vecs k ∘ lineEmb hl := by
    funext i
    exact rowU_tab (S := P.sec k) (L := P.L) (c := 0) (D := 1) (lineEmb hl i)
  rwa [h7] at h4

/-- **The check gives the conditions of convergence.** -/
theorem conv0_of_convOk (hP : P.Shell k 0 D) (hl : linesOk (P.sec k).N c.on = true)
    (h : convOk P k c = true) : Conv0 P k (lineEmb hl) c.pow := by
  simp only [convOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hden : (0 : ℝ) < c.den := by exact_mod_cast Nat.le_of_ble_eq_true h1
  by_cases hm : 0 < c.on.length
  swap
  · -- without lines there is no base
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h2
    have h5 := h3 b (List.mem_append_left _ hb)
    simp only [posBaseOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h5
    have hL : P.L = 0 := by
      by_contra hL
      have := Nat.le_of_ble_eq_true (h5.1 0 (Nat.pos_of_ne_zero hL))
      omega
    have hN : IsEmpty (Fin c.on.length) := ⟨fun i => hm (by have := i.2; omega)⟩
    have hL' : IsEmpty (Fin P.L) := ⟨fun i => by have := i.2; omega⟩
    refine ⟨⟨fun j => hL'.elim j, ?_⟩, ⟨fun S m hS => ?_, fun A E m hne => ?_⟩⟩
    · rw [isBase_iff, minor, det_isEmpty]
      exact one_ne_zero
    · exact hN.elim hS.choose
    · exact hN.elim hne.choose
  have hb := fun b hb => isBase_of_posBaseOk hl hm (h3 b hb)
  have hd1 : ∀ e ∈ c.uv, ∀ j < P.L, dgt e.2 j < c.on.length := fun e he =>
    (hb e (List.mem_append_left _ he)).2
  have hd2 : ∀ e ∈ c.ir, ∀ j < P.L, dgt e.2 j < c.on.length := fun e he =>
    (hb e (List.mem_append_right _ he)).2
  let l := c.uv.map fun e => (e.1, unpack c.on.length P.L e.2 hm)
  let l' := c.ir.map fun e => (e.1, unpack c.on.length P.L e.2 hm)
  have hvar (i : Fin c.on.length) : (P.sec k).var (c.on.getD i 0) =
      (P.sec k).var (lineEmb hl i) := by rw [getD_line, lineEmb_val]
  have hpow (i : Fin c.on.length) : (c.den : ℝ) * c.pow i = c.nu.getD i 0 := by
    rw [ConvCert.pow, mul_div_cancel₀ _ hden.ne']
  -- the inequalities for the lines
  have hu (i : Fin c.on.length) : 2 * (cover l i : ℝ) < (l.map Prod.fst).sum * c.pow i := by
    have h5 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true (h4 i i.2).1)
    rw [digCover_eq hm i hd1, wSum_eq (L := P.L) hm] at h5
    have h6 : (2 * (c.den : ℝ) * cover l i : ℝ) < (l.map Prod.fst).sum * c.nu.getD i 0 := by
      exact_mod_cast h5
    rw [← hpow] at h6
    refine lt_of_mul_lt_mul_left ?_ hden.le
    linarith
  have hirr (i : Fin c.on.length) (h0 : ¬ IsHeavy (P.vecs k ∘ lineEmb hl)
      (P.masses k 0 ∘ lineEmb hl) i) : (l'.map Prod.fst).sum *
        (c.pow i / if ((P.sec k).var (lineEmb hl i)).u.getD P.L 0 = 0 then 1 else 2) <
          2 * (cover l' i : ℝ) := by
    have h5 := (h4 i i.2).2
    rw [hvar, isZ_eq] at h5
    have hW : (wSum c.ir : ℝ) = (l'.map Prod.fst).sum := by
      rw [wSum_eq (L := P.L) hm]
    by_cases hi : ((P.sec k).var (lineEmb hl i)).u.getD P.L 0 = 0
    · rw [decide_eq_true hi, Bool.cond_true, Bool.or_eq_true, isZ_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at h5
      have ha : ((P.sec k).var (lineEmb hl i)).a = 0 := by
        by_contra ha
        refine h0 ⟨by change ((((P.sec k).var (lineEmb hl i)).u.getD P.L 0 : ℤ) : ℝ) = 0
                      rw [hi, Int.cast_zero], ?_⟩
        change 0 < P.masses k 0 (lineEmb hl i)
        have h6 := hP.shell.line (lineEmb hl i)
        simp only [Var.isLine, Bool.and_eq_true, decide_eq_true_eq] at h6
        rw [Prob.masses_eq, mul_zero, add_zero]
        exact_mod_cast h6.2.1.lt_of_ne' ha
      have h6 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true (h5.resolve_left fun h => h ha))
      rw [digCover_eq hm i hd2] at h6
      have h7 : (wSum c.ir * c.nu.getD i 0 : ℝ) < 2 * c.den * cover l' i := by exact_mod_cast h6
      rw [ite_eq_left hi, div_one, ← hW]
      rw [← hpow] at h7
      refine lt_of_mul_lt_mul_left ?_ hden.le
      linarith
    · rw [decide_eq_false hi, Bool.cond_false] at h5
      have h6 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h5)
      rw [digCover_eq hm i hd2] at h6
      have h7 : (wSum c.ir * c.nu.getD i 0 : ℝ) < 4 * c.den * cover l' i := by exact_mod_cast h6
      rw [ite_eq_right hi, ← hW]
      rw [← hpow] at h7
      refine lt_of_mul_lt_mul_left ?_ hden.le
      linarith
  have hbase : ∀ e ∈ l ++ l', IsBase (loopPart (P.vecs k ∘ lineEmb hl)) e.2 := by
    intro e he
    rw [← List.map_append] at he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    exact (hb a ha).1
  refine ⟨?_, .of_bases zero_le_two (fun A hA => ?_) fun A B hAB hA hB => ?_⟩
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h2
    exact ⟨_, (hb e (List.mem_append_left _ he)).1⟩
  · obtain ⟨e, he, h5⟩ := exists_mem_of_cover hA (y := c.pow) (D := 2) fun i _ => hu i
    exact ⟨e.2, hbase e (List.mem_append_left _ he), h5⟩
  · let y : Fin c.on.length → ℝ := fun i =>
      c.pow i / if ((P.sec k).var (lineEmb hl i)).u.getD P.L 0 = 0 then 1 else 2
    have hext (i : Fin c.on.length) : (P.vecs k ∘ lineEmb hl) i (Fin.last P.L) =
        ((P.sec k).var (lineEmb hl i)).u.getD P.L 0 := rfl
    have hA' (i) (hi : i ∈ A) : ((P.sec k).var (lineEmb hl i)).u.getD P.L 0 = 0 := by
      have h5 := not_not.1 (hA i hi).2
      rw [hext] at h5
      exact_mod_cast h5
    have hB' (i) (hi : i ∈ B) : ((P.sec k).var (lineEmb hl i)).u.getD P.L 0 ≠ 0 := by
      have h5 : (P.vecs k ∘ lineEmb hl) i (Fin.last P.L) ≠ 0 := hB i hi
      rw [hext] at h5
      exact_mod_cast h5
    obtain ⟨e, he, h5⟩ := exists_mem_of_cover (l := l') hAB (y := fun i => -y i) (D := -2)
      fun i hi => by
        have h6 := hirr i ((mem_union.1 hi).elim (fun h => (hA i h).1) fun h h' => hB i h h'.1)
        simp only [y]
        linarith
    refine ⟨e.2, hbase e (List.mem_append_right _ he), ?_⟩
    have hd : Disjoint A B := disjoint_left.2 fun i h5 h6 => hB' i h6 (hA' i h5)
    rw [sum_neg_distrib, sum_union hd] at h5
    have h6 : ∑ i ∈ A, y i = ∑ i ∈ A, c.pow i := sum_congr rfl fun i hi => by
      simp only [y, hA' i hi, ite_true, div_one]
    have h7 : ∑ i ∈ B, y i = (∑ i ∈ B, c.pow i) / 2 := by
      rw [sum_div]
      exact sum_congr rfl fun i hi => by simp only [y, hB' i hi, ite_false]
    rw [h6, h7] at h5
    linarith

/-! ### The label -/

/-- **The check of the lines of a packed label**: the lines `c.on` are those with positive powers,
and the powers are `c.nu / c.den`, but for the first line `(c.nu + q) / c.den`. Only the constant
of the first line may be `T`, and this is so if `q ≠ 0`. -/
@[expose] def labelOk (P : Prob) (K k κ : ℕ) (c : ConvCert) (q : ℕ) : Bool :=
  let b : ℕ → ℤ := fun i => ((P.sec k).var (c.on.getD i 0)).b
  Nat.beq (κ / 16 ^ K) k && ((Nat.blt 0 c.den && Nat.blt 0 c.on.length) &&
    ((List.range c.on.length).all (fun i => Nat.ble 7 (dgt κ (c.on.getD i 0)) &&
      Nat.beq (c.den * (dgt κ (c.on.getD i 0) - 6))
        (c.nu.getD i 0 + bif Nat.beq i 0 then q else 0)) &&
    ((List.range K).all (fun a => Nat.beq (dgt κ a) 6 || c.on.any (Nat.beq a)) &&
      ((List.range c.on.length).all (fun i => Nat.beq i 0 || isZ (b i)) &&
        (decide (b 0 = 1) || (isZ (b 0) && Nat.beq q 0))))))

variable {K κ q : ℕ}

/-- What the check says about the label. -/
theorem isLabel_of_labelOk (hl : linesOk (P.sec k).N c.on = true)
    (h : labelOk P K k κ c q = true) : IsLabel P K k κ (lineEmb hl) := by
  simp only [labelOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨h1, -, h2, h3, -⟩ := h
  refine ⟨Nat.eq_of_beq_eq_true h1, fun i => ?_, fun b hb hi => ?_⟩
  · have h4 := Nat.le_of_ble_eq_true (h2 i i.2).1
    rwa [getD_line] at h4
  · refine Nat.eq_of_beq_eq_true ((h3 b hb).resolve_right fun h4 => ?_)
    rw [List.any_eq_true] at h4
    obtain ⟨a, ha, h5⟩ := h4
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact hi ⟨j, hj⟩ (Nat.eq_of_beq_eq_true h5).symm

/-- The powers of the label and those of the certificate. -/
theorem powers_of_labelOk (hl : linesOk (P.sec k).N c.on = true)
    (h : labelOk P K k κ c q = true) (i : Fin c.on.length) :
    powers κ (lineEmb hl) i = c.pow i + if (i : ℕ) = 0 then (q : ℝ) / c.den else 0 := by
  simp only [labelOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨-, ⟨h1, -⟩, h2, -⟩ := h
  have hden : (0 : ℝ) < c.den := by exact_mod_cast Nat.le_of_ble_eq_true h1
  obtain ⟨h3, h4⟩ := h2 i i.2
  replace h3 := Nat.le_of_ble_eq_true h3
  replace h4 := Nat.eq_of_beq_eq_true h4
  rw [getD_line] at h3 h4
  have h5 : (c.den : ℝ) * ((dgt κ c.on[i] : ℝ) - 6) =
      c.nu.getD i 0 + if (i : ℕ) = 0 then (q : ℝ) else 0 := by
    have h6 : ((dgt κ c.on[i] - 6 : ℕ) : ℝ) = (dgt κ c.on[i] : ℝ) - 6 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [← h6]
    by_cases hi : (i : ℕ) = 0
    · rw [ite_eq_left hi]
      have h7 : Nat.beq (i : ℕ) 0 = true := by rw [hi]; rfl
      rw [h7, Bool.cond_true] at h4
      exact_mod_cast h4
    · rw [ite_eq_right hi]
      have h7 : Nat.beq (i : ℕ) 0 = false := by
        rw [Bool.eq_false_iff]
        exact fun h => hi (Nat.eq_of_beq_eq_true h)
      rw [h7, Bool.cond_false, add_zero] at h4
      rw [add_zero]
      exact_mod_cast h4
  rw [powers, lineEmb_val, ConvCert.pow]
  refine mul_left_cancel₀ hden.ne' (h5.trans ?_)
  split <;> field_simp
  ring

/-- The parameter of the lines with the constant `T`: that of the first line, or `0`. -/
theorem massSum_of_labelOk (hl : linesOk (P.sec k).N c.on = true)
    (h : labelOk P K k κ c q = true) : ∃ hm : 0 < c.on.length,
      (((P.sec k).var (lineEmb hl ⟨0, hm⟩)).b = 1 ∧
        ∀ x, massSum P k (lineEmb hl) x = x ⟨0, hm⟩) ∨
          q = 0 ∧ ∀ x, massSum P k (lineEmb hl) x = 0 := by
  simp only [labelOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, isZ_eq] at h
  obtain ⟨-, ⟨-, hm⟩, -, -, h1, h2⟩ := h
  replace hm : 0 < c.on.length := Nat.le_of_ble_eq_true hm
  have h3 (i : Fin c.on.length) (hi : (i : ℕ) ≠ 0) : ((P.sec k).var (lineEmb hl i)).b = 0 := by
    have h4 := (h1 i i.2).resolve_left fun h => hi (Nat.eq_of_beq_eq_true h)
    rwa [getD_line] at h4
  have h4 : c.on.getD 0 0 = lineEmb hl ⟨0, hm⟩ := getD_line ⟨0, hm⟩
  rw [h4] at h2
  have h5 (x : Fin c.on.length → ℝ) : massSum P k (lineEmb hl) x =
      (((P.sec k).var (lineEmb hl ⟨0, hm⟩)).b : ℝ) * x ⟨0, hm⟩ := by
    rw [massSum]
    refine sum_eq_single _ (fun i _ hi => ?_) (by simp)
    rw [h3 i fun h0 => hi (Fin.ext h0), Int.cast_zero, zero_mul]
  rcases h2 with h2 | ⟨h2, h6⟩
  · exact ⟨hm, .inl ⟨h2, fun x => by rw [h5, h2, Int.cast_one, one_mul]⟩⟩
  · exact ⟨hm, .inr ⟨Nat.eq_of_beq_eq_true h6, fun x => by rw [h5, h2, Int.cast_zero, zero_mul]⟩⟩

/-- **The label at `d = 4`** as an integral over the parameters. -/
@[expose] noncomputable def labInt {m : ℕ} (P : Prob) (k κ : ℕ) (f : Fin m ↪ Fin (P.sec k).N)
    (T : ℝ) : ℝ :=
  labFac κ f * ∫ x in orth (Fin m), Real.exp (-(T * massSum P k f x)) *
    lineDens P k f (powers κ f) 4 x

/-- The integrand of the label by that with the powers of the certificate. -/
theorem lineDens_of_labelOk (hl : linesOk (P.sec k).N c.on = true)
    (h : labelOk P K k κ c q = true) {x : Fin c.on.length → ℝ} (hx : x ∈ orth (Fin c.on.length)) :
    lineDens P k (lineEmb hl) (powers κ (lineEmb hl)) 4 x =
      massSum P k (lineEmb hl) x ^ ((q : ℝ) / c.den) * lineDens P k (lineEmb hl) c.pow 4 x := by
  obtain ⟨hm, h1⟩ := massSum_of_labelOk hl h
  have h2 : ∏ i, x i ^ (powers κ (lineEmb hl) i - 1) =
      x ⟨0, hm⟩ ^ ((q : ℝ) / c.den) * ∏ i, x i ^ (c.pow i - 1) := by
    have h3 : x ⟨0, hm⟩ ^ ((q : ℝ) / c.den) =
        ∏ i : Fin c.on.length, x i ^ (if (i : ℕ) = 0 then (q : ℝ) / c.den else 0) := by
      rw [prod_eq_single ⟨0, hm⟩ (fun i _ hi => by
        rw [ite_eq_right fun h0 => hi (Fin.ext h0), Real.rpow_zero]) (by simp)]
      simp
    rw [h3, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_add (mem_orth.1 hx i), powers_of_labelOk hl h]
    congr 1
    ring
  have h4 : massSum P k (lineEmb hl) x ^ ((q : ℝ) / c.den) = x ⟨0, hm⟩ ^ ((q : ℝ) / c.den) := by
    rcases h1 with ⟨-, h1⟩ | ⟨rfl, -⟩
    · rw [h1]
    · simp
  rw [lineDens, lineDens, h2, h4, mul_assoc]

/-- **The label as a Laplace integral.** -/
theorem labInt_eq_laplace (hl : linesOk (P.sec k).N c.on = true) (h : labelOk P K k κ c q = true)
    (T : ℝ) : labInt P k κ (lineEmb hl) T =
      laplace (volume.restrict (orth (Fin c.on.length))) (massSum P k (lineEmb hl))
        (fun x => labFac κ (lineEmb hl) * lineDens P k (lineEmb hl) c.pow 4 x)
          ((q : ℝ) / c.den) T := by
  rw [labInt, laplace, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_orth fun x hx => ?_
  rw [lineDens_of_labelOk hl h hx]
  ring

/-- **The limit of the label for `d → 4`.** -/
theorem tendsto_of_checks (hP : P.Shell k 0 D)
    (hab : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).a = 0 ∨ ((P.sec k).var i).b = 0)
    (hK : (P.sec k).K = K) (hl : linesOk (P.sec k).N c.on = true) (hc : convOk P k c = true)
    (h : labelOk P K k κ c q = true) {l : Filter ℝ} [l.IsCountablyGenerated] (h4 : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun d => (P.packVal K d T κ).re) l (𝓝 (labInt P k κ (lineEmb hl) T)) := by
  have h1 := (isLabel_of_labelOk hl h).tendsto_packVal hP hab hK (conv0_of_convOk hP hl hc)
    (fun i => by
      rw [powers_of_labelOk hl h]
      refine le_add_of_nonneg_right ?_
      split <;> positivity)
    (fun i hi => by
      obtain ⟨hm, h2⟩ := massSum_of_labelOk hl h
      rw [powers_of_labelOk hl h] at hi
      have h3 : (i : ℕ) = 0 := by
        by_contra h0
        exact hi (by rw [ite_eq_right h0, add_zero])
      have h5 : i = ⟨0, hm⟩ := Fin.ext h3
      rcases h2 with ⟨h2, -⟩ | ⟨rfl, -⟩
      · rw [h5, h2]
        exact one_ne_zero
      · exact absurd (by simp) hi) h4 hi hT
  exact (Complex.continuous_re.tendsto _).comp h1

/-! ### Functions that are Laplace integrals -/

/-- **`g` is a Laplace integral with the power `θ`** for all `T > 0`. -/
@[expose] def HasLaplace (g : ℝ → ℝ) (θ : ℝ) : Prop :=
  ∃ (m : ℕ) (X w : (Fin m → ℝ) → ℝ), Measurable X ∧
    (∀ᵐ x ∂volume.restrict (orth (Fin m)), 0 ≤ X x) ∧
      Integrable w (volume.restrict (orth (Fin m))) ∧
        ∀ T : ℝ, 0 < T → g T = laplace (volume.restrict (orth (Fin m))) X w θ T

variable {g : ℝ → ℝ} {θ : ℝ}

/-- The bound for all `T > 0`. -/
theorem HasLaplace.exists_abs_le (h : HasLaplace g θ) (hθ : 0 ≤ θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → |g T| ≤ C * T ^ (-θ) := by
  obtain ⟨m, X, w, -, h0, hw, h1⟩ := h
  obtain ⟨C, hC, h2⟩ := exists_abs_laplace_le h0 hw hθ
  exact ⟨C, hC, fun T hT => by rw [h1 T hT]; exact h2 T hT⟩

theorem HasLaplace.analyticOnNhd (h : HasLaplace g θ) (hθ : 0 ≤ θ) :
    AnalyticOnNhd ℝ g (Set.Ioi 0) := by
  obtain ⟨m, X, w, hX, h0, hw, h1⟩ := h
  intro T hT
  exact (analyticOnNhd_laplace hX h0 hw hθ T hT).congr
    ((lt_mem_nhds hT).mono fun S hS => (h1 S hS).symm)

/-- The bound for the derivative. -/
theorem HasLaplace.exists_abs_deriv_le (h : HasLaplace g θ) (hθ : 0 ≤ θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → |deriv g T| ≤ C * T ^ (-(θ + 1)) := by
  obtain ⟨m, X, w, hX, h0, hw, h1⟩ := h
  obtain ⟨C, hC, h2⟩ := exists_abs_deriv_laplace_le hX h0 hw hθ
  refine ⟨C, hC, fun T hT => ?_⟩
  have h3 : g =ᶠ[𝓝 T] laplace (volume.restrict (orth (Fin m))) X w θ :=
    (lt_mem_nhds hT).mono fun S hS => h1 S hS
  rw [h3.deriv_eq]
  exact h2 T hT

/-- **The label is a Laplace integral** with the power `q / den`. -/
theorem hasLaplace_of_checks (hP : P.Shell k 0 D)
    (hab : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).a = 0 ∨ ((P.sec k).var i).b = 0)
    (hl : linesOk (P.sec k).N c.on = true) (hc : convOk P k c = true)
    (h : labelOk P K k κ c q = true) :
    HasLaplace (labInt P k κ (lineEmb hl)) ((q : ℝ) / c.den) :=
  ⟨_, _, _, measurable_massSum,
    (ae_restrict_mem measurableSet_orth).mono fun _ hx => massSum_nonneg hP hx,
    ((conv0_of_convOk hP hl hc).integrable hP hab).const_mul _,
    fun T _ => labInt_eq_laplace hl h T⟩

end QED.FourLoop.LoopA

end
