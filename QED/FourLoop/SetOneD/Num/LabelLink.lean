/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Statement
public import QED.DimReg.GaussReal

/-!
# The labels of the statement as values of a quadratic form

`Label.val` is defined by a density in the parameters of the lines, with the scalar products as
derivatives. It is the value `GaussForm.val` of the quadratic form `toForm S` of the sector, whose
variables are the lines and, after them, the scalar products: `Label.val_cast`. So the relations
of `GaussForm.val` are relations of `Label.val`.
-/

@[expose] public section

open Matrix Set QED.DimReg QED.DimReg.F3cJet QED.DimReg.DilVal QED.DimReg.ThreeLoop

namespace QED.FourLoop.QuenchedLoop.Num

/-- The quadratic forms and the constants of the lines and of the scalar products of a sector. -/
noncomputable def toForm (S : Sector) : GaussForm S.loops (S.lines.length + S.dots.length) where
  B := Fin.addCases
    (fun k => of fun i j => ((S.lines.getD k (0, [])).2.getD i 0 : ℝ) *
      (S.lines.getD k (0, [])).2.getD j 0)
    fun k => of fun i j => let p := S.dots.getD k (0, 0)
      ((if (i : ℕ) = p.1 ∧ (j : ℕ) = p.2 then 1 else 0) +
        if (i : ℕ) = p.2 ∧ (j : ℕ) = p.1 then 1 else 0) / 2
  m := Fin.addCases (fun k => ((S.lines.getD k (0, [])).1 : ℝ)) fun _ => 0

/-- The lines of a sector among its variables. -/
def lineEmb (S : Sector) : Fin S.lines.length ↪ Fin (S.lines.length + S.dots.length) :=
  Fin.castAddEmb S.dots.length

namespace Label

/-- The powers of a label: the powers of the lines, and minus the powers of the scalar products. -/
def pow (l : Label) : Fin (l.sector.lines.length + l.sector.dots.length) → ℤ :=
  Fin.addCases (fun k => (l.den.getD k 0 : ℤ)) fun k => -(l.num.getD k 0 : ℤ)

theorem form_eq (S : Sector) (x : ℕ → ℝ) : form S x = (toForm S).Q fun h => x h := by
  refine Matrix.ext fun i j => ?_
  simp only [GaussForm.Q, Fin.sum_univ_add, toForm, Fin.addCases_left, Fin.addCases_right,
    Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul, form,
    Finset.sum_range, Fin.val_castAdd, Fin.val_natAdd]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring

theorem gauss_eq (S : Sector) (d s : ℝ) (x : ℕ → ℝ) :
    gauss S d s x = (toForm S).gauss d s fun h => x h := by
  have h1 : ∑ h : Fin (S.lines.length + S.dots.length), x h * (toForm S).m h =
      ∑ k ∈ Finset.range S.lines.length, ((S.lines.getD k (0, [])).1 : ℝ) * x k := by
    simp only [Fin.sum_univ_add, toForm, Fin.addCases_left, Fin.addCases_right, mul_zero,
      Finset.sum_const_zero, add_zero, Finset.sum_range, Fin.val_castAdd]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [gauss, GaussForm.gauss, h1, ← form_eq]
  rfl

/-- `f` and `F` are the same function, on the finite list of variables and on sequences. -/
def Same {K : ℕ} (f : (Fin K → ℝ) → ℂ) (F : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ x : ℕ → ℝ, f (fun h => x h) = F x

theorem Same.ins {K : ℕ} {f : (Fin K → ℝ) → ℂ} {F : (ℕ → ℝ) → ℝ} (h : Same f F) (i : Fin K) :
    Same (F3cJet.ins i f) fun x => -deriv (fun t => F (Function.update x i t)) (x i) := by
  intro x
  have h1 (t : ℝ) : Function.update (fun h : Fin K => x h) i t =
      fun h : Fin K => Function.update x i t h := by
    funext b
    by_cases hb : b = i
    · subst hb; simp
    · rw [Function.update_of_ne hb, Function.update_of_ne fun h => hb (Fin.ext h)]
  simp only [F3cJet.ins, h1, h _, deriv_ofReal, Complex.ofReal_neg]

theorem Same.replicate {K : ℕ} {f : (Fin K → ℝ) → ℂ} {F : (ℕ → ℝ) → ℝ} (h : Same f F)
    (i : Fin K) (m : ℕ) :
    Same ((F3cJet.ins i)^[m] f) (lower (List.replicate m (i : ℕ)) F) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply', List.replicate_succ]
    exact ih.ins i

theorem lower_append (l l' : List ℕ) (F : (ℕ → ℝ) → ℝ) :
    lower (l ++ l') F = lower l (lower l' F) := by
  induction l with
  | nil => rfl
  | cons k l ih => simp only [List.cons_append, lower, ih]

/-- The powers of the scalar products, as orders of derivatives. -/
def ord (l : Label) : Fin (l.sector.lines.length + l.sector.dots.length) → ℕ :=
  Fin.addCases (fun _ => 0) fun k => l.num.getD k 0

theorem same_slots (l : Label) (hn : l.num.length = l.sector.dots.length) (d s : ℝ) :
    Same (insPow l.ord fun y => ((toForm l.sector).gauss d s y : ℂ))
      (lower l.slots (gauss l.sector d s)) := by
  set N := l.sector.lines.length
  set M := l.sector.dots.length
  have h0 : Same (fun y => ((toForm l.sector).gauss d s y : ℂ)) (gauss l.sector d s) :=
    fun x => by rw [gauss_eq]
  have h1 : List.finRange (N + M) =
      (List.finRange N).map (Fin.castAdd M) ++ (List.finRange M).map (Fin.natAdd N) := by
    refine List.ext_getElem (by simp) fun i hi hi' => ?_
    rw [List.getElem_append]
    split_ifs with h
    · ext; simp
    · ext
      simp only [List.length_map, List.length_finRange, not_lt] at h
      simp [h]
  have h2 : l.slots = (List.finRange M).flatMap fun k : Fin M =>
      List.replicate (l.num.getD (k : ℕ) 0) (N + (k : ℕ)) := by
    rw [slots, hn, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  have h3 (f : (Fin (N + M) → ℝ) → ℂ) (t : List (Fin N)) :
      t.foldr (fun i g => (F3cJet.ins (Fin.castAdd M i))^[l.ord (Fin.castAdd M i)] g) f = f := by
    induction t with
    | nil => rfl
    | cons i t ih =>
      have h2 : l.ord (Fin.castAdd M i) = 0 := Fin.addCases_left i
      rw [List.foldr_cons, ih, h2]
      rfl
  rw [insPow, h1, List.foldr_append, List.foldr_map, List.foldr_map, h3, h2]
  induction List.finRange M with
  | nil => exact h0
  | cons k t ih =>
    rw [List.foldr_cons, List.flatMap_cons, lower_append]
    have h4 : l.ord (Fin.natAdd N k) = l.num.getD k 0 := Fin.addCases_right k
    rw [h4]
    exact ih.replicate (Fin.natAdd N k) _

theorem dens_eq (l : Label) (hd : ∀ i < l.sector.lines.length, 1 ≤ l.den.getD i 0)
    (hn : l.num.length = l.sector.dots.length) (d s : ℝ) (x : Fin l.sector.lines.length → ℝ) :
    (l.dens d s x : ℂ) = (toForm l.sector).dens (lineEmb l.sector) d s l.pow l.ord x := by
  have h1 : mellinZeroExtend (lineEmb l.sector) x =
      fun h : Fin (l.sector.lines.length + l.sector.dots.length) =>
        if h' : (h : ℕ) < l.sector.lines.length then x ⟨h, h'⟩ else 0 := by
    funext h
    induction h using Fin.addCases with
    | left i =>
      rw [show Fin.castAdd _ i = lineEmb l.sector i from rfl, mellinZeroExtend_apply]
      simp [lineEmb]
    | right k =>
      have h2 : Fin.natAdd _ k ∉ range (lineEmb l.sector) := by
        rintro ⟨i, hi⟩
        have := congrArg Fin.val hi
        simp only [lineEmb, Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      rw [mellinZeroExtend_off _ _ h2]
      simp
  have h6 := same_slots l hn d s fun k => if h : k < l.sector.lines.length then x ⟨k, h⟩ else 0
  rw [dens, GaussForm.dens, h1, h6, Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have h2 : l.pow (lineEmb l.sector i) = (l.den.getD i 0 : ℤ) := by
    simp [pow, lineEmb]
  have h3 : l.ord (lineEmb l.sector i) = 0 := by simp [ord, lineEmb]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hd i i.2)
  rw [h2, h3, hm, div_eq_mul_inv]
  have h4 : (((1 + m : ℕ) : ℤ) : ℂ) + ((0 : ℕ) : ℂ) = m + 1 := by push_cast; ring
  have h5 : ((1 + m : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - 1 = (m : ℕ) := by push_cast; ring
  rw [h4, h5, zpow_natCast, Complex.Gamma_nat_eq_factorial, Nat.add_sub_cancel_left]
  push_cast
  rfl

theorem off_pow (l : Label) : GaussForm.Off (lineEmb l.sector) l.pow := by
  intro b hb
  induction b using Fin.addCases with
  | left i => exact absurd ⟨i, rfl⟩ hb
  | right k => simp [pow]

theorem lift_ord (l : Label) (hd : ∀ i < l.sector.lines.length, 1 ≤ l.den.getD i 0) :
    GaussForm.Lift (lineEmb l.sector) l.pow l.ord := by
  refine ⟨fun i => ?_, fun b hb => ?_⟩
  · have := hd i i.2
    simp only [pow, ord, lineEmb, Fin.castAddEmb_apply, Fin.addCases_left]
    omega
  · induction b using Fin.addCases with
    | left i => exact absurd ⟨i, rfl⟩ hb
    | right k => simp [pow, ord]

/-- **The value of a label** is the value of the quadratic form of its sector. -/
theorem val_cast (l : Label) (hd : ∀ i < l.sector.lines.length, 1 ≤ l.den.getD i 0)
    (hn : l.num.length = l.sector.dots.length) {d s : ℝ}
    (hv : (toForm l.sector).Valued (lineEmb l.sector) d s) :
    (l.val d s : ℂ) = (toForm l.sector).val (lineEmb l.sector) d s l.pow := by
  have h1 := (hv.isVal l.off_pow) l.ord (l.lift_ord hd)
  have h2 := GaussForm.val_ofReal (toForm l.sector) (lineEmb l.sector) d s l.off_pow
  rw [← h2] at h1 ⊢
  rw [val_eq (h1.congr fun x _ => (dens_eq l hd hn d s x).symm)]

end Label

end QED.FourLoop.QuenchedLoop.Num
