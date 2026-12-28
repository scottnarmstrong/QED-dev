/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.DecayRelation
public import QED.FourLoop.LoopB.LabelStored
public import QED.FourLoop.LoopB.StoredSystem

/-!
# Relations and equations from tables

The data for a relation from the decay of the functions, and for an equation that follows from
others and from such relations, are tables of integers. One test for each of them is enough.

* `formAt`: the form with a number in a list of numbered forms;
* `forms_vanish`: the forms of a list tend to zero if the stored equations do;
* `DerivedData.ok`, `DerivedData.vanishes`: **a form derived from the forms of a list**, up to a
  factor without zeros outside the exceptional points;
* `RelationData.ok`, `RelationData.vanishes`: **a relation from the decay of its functions**, where
  the equation `(P / D * f)' = 0` is derived from the forms of a list;
* `pointSide`, `RelationData.vanishes_point`: **a relation from one combination of labels at
  `x = 1`**, the derivative of the relation there, if `D` has a simple zero at `x = 1`;
* `RelationData.vanishes_regular`: **a relation from the regularity of the functions at `x = 1`**,
  where the equations have a pole. For a coupled system this gives a first integral, and after it
  the other relations follow one by one;
* `RelationData.vanishes_pole`: **a relation from a pole of its own equation**, where the functions
  are regular;
* `valueSide`, `RelationData.vanishes_value`: **a relation from its value at `x = 1`**;
* `RelationData.vanishes_terms`: the same with a list of labels and coefficients.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumberB

open Filter Topology
open QED.FourLoop.Passage QED.FourLoop.Passage.Packed
open QED.FourLoop.Passage.Leg (eqLead eqCoef)
open QED.FourLoop.Passage.Leg.Stored (badSet)
open QED.Algebra.RowCert (Side Poly sideVal)
open QED.FourLoop.LoopB.Passage QED.FourLoop.LoopB.Families
open QED.FourLoop.SetThree.Num (toFour)

noncomputable section

variable {K N : ℕ} {bad : Finset ℝ} {V : ℝ → ℝ → ℕ → ℝ}

/-- The form with the number `k` in a list; the empty form if there is none. -/
def formAt (k : ℕ) (T : List (ℕ × Form)) : Form :=
  List.rec [] (fun q _ ih => bif Nat.beq q.1 k then q.2 else ih) T

theorem formAt_vanishes {T : List (ℕ × Form)} (h : ∀ q ∈ T, q.2.Vanishes bad V) (k : ℕ) :
    (formAt k T).Vanishes bad V := by
  induction T with
  | nil =>
    intro x₀ _ _
    simp [formAt, Form.sum]
  | cons q T ih =>
    change (bif Nat.beq q.1 k then q.2 else formAt k T).Vanishes bad V
    cases Nat.beq q.1 k with
    | true => exact h q List.mem_cons_self
    | false => exact ih fun r hr => h r (List.mem_cons_of_mem _ hr)

theorem vanishes_mono {bad' : Finset ℝ} {f : Form} (h : f.Vanishes bad V) (hb : bad ⊆ bad') :
    f.Vanishes bad' V := fun x₀ h0 h1 => h x₀ h0 fun h2 => h1 (hb h2)

/-- **The forms of a list tend to zero** if they are equations of the stored system and these tend
to zero. Only the equations of the list are needed. -/
theorem forms_vanish {cs : List ℕ} {fs : List (ℕ × Form)}
    (h : withCols 1 cs (storedOk K N fs) = true)
    (hv : ∀ q ∈ fs, (rowForm (N := N) (K + q.1) (eqLead (cols 1 cs) q.1) fun j =>
      eqCoef (cols 1 cs) q.1 j).Vanishes bad V) : ∀ q ∈ fs, q.2.Vanishes bad V := by
  intro q hq
  rw [withCols_eq] at h
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  have h3 := storedRow_sum (N := N) (Nat.eq_of_beq_eq_true h1) (List.all_eq_true.1 h2 q hq)
  exact (hv q hq).congr fun x₀ _ _ => Eventually.of_forall fun p => (h3 p.2 (V p.1 p.2)).symm

theorem RowsVanish.of_forall : ∀ {fs : List (ℕ × Form)}, (∀ q ∈ fs, q.2.Vanishes bad V) →
    RowsVanish bad V fs
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, .of_forall fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

/-! ### Derived forms -/

/-- **The data of a derived form** `f`: a factor `g` with its own factors, and the multipliers of
the forms of a list, with their numbers: `g * f + ∑ mul * form = 0`. -/
structure DerivedData where
  /-- The form. -/
  f : Form
  /-- The factor of the form. -/
  g : List ℤ
  /-- The factors of `g`. -/
  fac : ℤ × List (List ℤ)
  /-- The multipliers of the other forms. -/
  mul : List (List ℤ × ℕ)

/-- **The test of a derived form.** The number of the columns is at most `M`; `B` and `D` are the
numbers of bits and of coefficients in `cmbOkAt`. -/
def DerivedData.ok (B D M : ℕ) (pts : List (ℕ × ℕ)) (T : List (ℕ × Form)) (r : DerivedData) :
    Bool :=
  and (and (factorTest r.g r.fac.1 r.fac.2) (r.fac.2.all (facOk pts)))
    (cmbOkAt B D M [] ((r.g, r.f) :: r.mul.map fun q => (q.1, formAt q.2 T)))

/-- **A derived form tends to zero** if the forms of the list do. -/
theorem DerivedData.vanishes {B D M : ℕ} {pts : List (ℕ × ℕ)} {T : List (ℕ × Form)}
    {r : DerivedData} (h : r.ok B D M pts T = true) (hb : badSet pts ⊆ bad)
    (hT : ∀ q ∈ T, q.2.Vanishes bad V) : r.f.Vanishes bad V := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨h1, h3⟩ := (Bool.and_eq_true _ _).mp h1
  refine Form.Vanishes.of_cmb_mul h2 (fun x hx h4 => evp_ne_zero_of_factors h1 fun f hf =>
    facOk_sound (List.all_eq_true.1 h3 f hf) hx fun h5 => h4 (hb h5)) fun q hq => ?_
  obtain ⟨u, _, rfl⟩ := List.mem_map.1 hq
  exact formAt_vanishes hT _

/-! ### Relations from the decay -/

/-- **The data of a relation from the decay**: the polynomials `P` and `D`, the relation `f`, and
the data of the equation `(P / D * f)' = 0`. -/
structure RelationData where
  /-- The numerator of the factor. -/
  P : List ℤ
  /-- The denominator of the factor. -/
  D : List ℤ
  /-- The relation. -/
  f : Form
  /-- The factor of the equation. -/
  g : List ℤ
  /-- The factors of `g`. -/
  fac : ℤ × List (List ℤ)
  /-- The multipliers of the equations of the functions. -/
  mul : List (List ℤ × ℕ)

/-- The equation of the relation as a derived form. -/
def RelationData.gap (K : ℕ) (r : RelationData) : DerivedData :=
  ⟨gapForm K r.P r.D r.f, r.g, r.fac, r.mul⟩

/-- **The test of a relation from the decay.** -/
def RelationData.ok (B D K : ℕ) (pts : List (ℕ × ℕ)) (dec : ℕ → ℕ × ℕ) (T : List (ℕ × Form))
    (r : RelationData) : Bool :=
  and (decayTest K dec r.P r.D r.f) ((r.gap K).ok B D (Nat.add K K) pts T)

/-- **A relation from the decay of its functions**, for every `x > 0`. -/
theorem RelationData.vanishes {label : Fin K → ℕ} {dec : ℕ → ℕ × ℕ} {B D : ℕ}
    {pts : List (ℕ × ℕ)} {T : List (ℕ × Form)} {r : RelationData}
    (h : r.ok B D K pts dec T = true) (hb : badSet pts ⊆ bad)
    (hT : ∀ q ∈ T, q.2.Vanishes bad (extVal (fun j => one (label j)) K))
    (conv : ∀ j, convLab (label j) = true) (seeds : ∀ j, seedsOk (one (label j)) = true)
    (decay : ∀ j : Fin K, ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → ∀ᶠ d in toFour,
      |(lab d x (label j)).re| ≤ C * x ^ (-(((dec j).1 : ℝ) / (dec j).2))) :
    r.f.Vanishes ∅ (extVal (fun j => one (label j)) K) := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  exact Form.Vanishes.of_decay (DerivedData.vanishes h2 hb hT) h1 conv seeds fun j _ => decay j

/-! ### Relations from the point `x = 1` -/

/-- **The derivative of a form at `x = 1`** as a combination of labels. The function `j` has the
label `L j`. -/
def pointSide (L : ℕ → ℕ) (f : Form) : Side :=
  (f.map fun q => (L q.1, [(0, 0, (Leg.derL q.2).sum)])) ++
    slopeSide (f.map fun q => (L q.1, [(0, 0, q.2.sum)]))

theorem sideVal_map_const (I : ℕ → ℂ) (y : ℂ) (a : ℕ × List ℤ → ℕ) (c : ℕ × List ℤ → ℤ) :
    ∀ f : Form, sideVal I 1 y (f.map fun q => (a q, [(0, 0, c q)])) =
      (f.map fun q => (c q : ℂ) * I (a q)).sum
  | [] => by simp [sideVal]
  | q :: f => by
    have h := sideVal_map_const I y a c f
    simp only [sideVal, List.map_cons, List.sum_cons] at h ⊢
    rw [h]
    simp [Poly.eval]

theorem sideVal_slope_const (I : ℕ → ℂ) (y : ℂ) (κ : ℕ) (c : ℤ) :
    sideVal I 1 y (slopeSide [(κ, [(0, 0, c)])]) = c * sideVal I 1 y (slopeSide (one κ)) := by
  simp only [slopeSide, one, List.flatMap_cons, List.flatMap_nil, List.append_nil, sideVal,
    List.map_cons, List.sum_cons, List.map_map, mul_add, ← List.sum_map_mul_left]
  refine congrArg₂ _ (by simp [diffX, Poly.eval]) (congrArg List.sum ?_)
  refine List.map_congr_left fun h _ => ?_
  simp only [Function.comp_apply, raised, Poly.eval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  push_cast
  ring

theorem sideVal_slope_map (I : ℕ → ℂ) (y : ℂ) (L : ℕ → ℕ) : ∀ f : Form,
    sideVal I 1 y (slopeSide (f.map fun q => (L q.1, [(0, 0, q.2.sum)]))) =
      (f.map fun q => ((q.2.sum : ℤ) : ℂ) * sideVal I 1 y (slopeSide (one (L q.1)))).sum
  | [] => by simp [sideVal, slopeSide]
  | q :: f => by
    have h := sideVal_slope_map I y L f
    have h1 := sideVal_slope_const I y (L q.1) q.2.sum
    have h2 (S T : Side) : sideVal I 1 y (S ++ T) = sideVal I 1 y S + sideVal I 1 y T := by
      simp [sideVal]
    rw [List.map_cons, List.map_cons, List.sum_cons, ← h, ← h1, ← h2]
    simp [slopeSide]

/-- The value of the combination of labels. -/
theorem pointSide_re {label : Fin K → ℕ} {L : ℕ → ℕ} (hL : ∀ j : Fin K, label j = L j) {d : ℝ}
    {f : Form} (hf : ∀ q ∈ f, q.1 < K) :
    (sideVal (lab d 1) 1 ((d : ℂ) - 4) (pointSide L f)).re =
      (slopeForm K f).sum (fun l => evp l 1) (extVal (fun j => one (label j)) K d 1) := by
  have h2 (S T : Side) : sideVal (lab d 1) 1 ((d : ℂ) - 4) (S ++ T) =
      sideVal (lab d 1) 1 ((d : ℂ) - 4) S + sideVal (lab d 1) 1 ((d : ℂ) - 4) T := by
    simp [sideVal]
  have hc (n : ℤ) (z : ℂ) : ((n : ℂ) * z).re = n * z.re := by simp
  rw [slopeForm_sum, pointSide, h2, sideVal_map_const (lab d 1) _ (fun q => L q.1)
    fun q => (Leg.derL q.2).sum, sideVal_slope_map, ← List.sum_map_add, ← Complex.reCLM_apply,
    map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  have h3 := extVal_fun (N := K) (fun j => one (label j)) d 1 ⟨q.1, hf q hq⟩
  have h4 := extVal_slope (fun j => one (label j)) le_rfl d 1 ⟨q.1, hf q hq⟩
  rw [show extVal (fun j => one (label j)) K d 1 q.1 = _ from h3,
    show extVal (fun j => one (label j)) K d 1 (K + q.1) = _ from h4]
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.add_re, evp_one, fam, pow_zero,
    div_one, sideVal_one, Fin.castLE_rfl, id, hL, Complex.ofReal_one, hc]

/-- **The test of a relation from the point `x = 1`**: `D` has a simple zero there, and `P` is not
zero there. -/
def RelationData.okPoint (B D K : ℕ) (pts : List (ℕ × ℕ)) (T : List (ℕ × Form))
    (r : RelationData) : Bool :=
  and (and (pointTest K r.P r.D r.f) (and (decide (r.D.sum = 0))
    (and (!decide ((Leg.derL r.D).sum = 0)) (!decide (r.P.sum = 0)))))
      ((r.gap K).ok B D (Nat.add K K) pts T)

/-- **A relation from one combination of labels at `x = 1`**, for every `x > 0`. -/
theorem RelationData.vanishes_point {label : Fin K → ℕ} {L : ℕ → ℕ} {B D : ℕ}
    {pts : List (ℕ × ℕ)} {T : List (ℕ × Form)} {r : RelationData}
    (h : r.okPoint B D K pts T = true) (hL : ∀ j : Fin K, label j = L j)
    (hb : badSet pts ⊆ bad)
    (hT : ∀ q ∈ T, q.2.Vanishes bad (extVal (fun j => one (label j)) K))
    (conv : ∀ j, convLab (label j) = true) (seeds : ∀ j, seedsOk (one (label j)) = true)
    (hx : Tendsto (fun d : ℝ => (sideVal (lab d 1) 1 ((d : ℂ) - 4) (pointSide L r.f)).re)
      toFour (𝓝 0)) :
    r.f.Vanishes ∅ (extVal (fun j => one (label j)) K) := by
  simp only [RelationData.okPoint, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  refine Form.Vanishes.of_point_slope (DerivedData.vanishes h5 hb hT) h1 conv seeds one_pos
    (by rw [evp_one]; exact_mod_cast h4) (by rw [evp_one]; exact_mod_cast h2)
    (by rw [evp_one]; exact_mod_cast h3) 0 (hx.congr fun d => ?_)
  rw [zero_mul, add_zero, pointSide_re hL (pointTest_spec h1).2.2]

/-! ### Relations from a regular point -/

/-- The equation at the regular point: the relation, and the further terms `s.f`. -/
def RelationData.atOne (r : RelationData) (s : DerivedData) : DerivedData :=
  ⟨r.f ++ s.f, s.g, s.fac, s.mul⟩

/-- **The test of a relation from the regular point `x = 1`.** The forms of the list give the
equation of the relation, and an equation `f + h = 0` where all coefficients of `h` vanish at
`x = 1`. Here `h = s.f` can contain derivatives. -/
def RelationData.okRegular (B D K : ℕ) (pts : List (ℕ × ℕ)) (T : List (ℕ × Form))
    (r : RelationData) (s : DerivedData) : Bool :=
  and (and (pointTest K r.P r.D r.f) (and (!decide (r.D.sum = 0))
    (s.f.all fun q => and (Nat.blt q.1 (Nat.add K K)) (decide (q.2.sum = 0)))))
      (and ((r.gap K).ok B D (Nat.add K K) pts T) ((r.atOne s).ok B D (Nat.add K K) pts T))

/-- **A relation from the regular point `x = 1`**, for every `x > 0`: the equations have a pole
there, but the functions do not. No value of a function is needed. -/
theorem RelationData.vanishes_regular {label : Fin K → ℕ} {B D : ℕ}
    {pts : List (ℕ × ℕ)} {T : List (ℕ × Form)} {r : RelationData} {s : DerivedData}
    (h : r.okRegular B D K pts T s = true) (hb : badSet pts ⊆ bad)
    (hT : ∀ q ∈ T, q.2.Vanishes bad (extVal (fun j => one (label j)) K))
    (conv : ∀ j, convLab (label j) = true) (seeds : ∀ j, seedsOk (one (label j)) = true) :
    r.f.Vanishes ∅ (extVal (fun j => one (label j)) K) := by
  simp only [RelationData.okRegular, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
  have h6 := Form.Vanishes.everywhere (DerivedData.vanishes h5 hb hT) (fun q hq => by
    obtain hq | hq := List.mem_append.1 hq
    · exact ((pointTest_spec h1).2.2 q hq).trans_le (Nat.le_add_right _ _)
    · exact Nat.le_of_ble_eq_true (h3 q hq).1) conv seeds
  refine Form.Vanishes.of_point (DerivedData.vanishes h4 hb hT) h1 conv seeds one_pos
    (by rw [evp_one]; exact_mod_cast h2) ?_
  refine ((h6 1 one_pos (Finset.notMem_empty _)).comp (tendsto_single (y := (1 : ℝ)))).congr
    fun d => ?_
  have h7 : s.f.sum (fun l => evp l 1) (extVal (fun j => one (label j)) K d 1) = 0 := by
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    change evp q.2 1 * _ = 0
    rw [evp_one, (h3 q hq).2, Int.cast_zero, zero_mul]
  simp only [Form.sum] at h7
  simp only [Function.comp_apply, RelationData.atOne, Form.sum, List.map_append, List.sum_append,
    h7, add_zero]

/-! ### Relations from a pole of their equation -/

/-- The value of a polynomial at an integer. -/
def valueAt (a : ℤ) (l : List ℤ) : ℤ := l.foldr (fun c s => c + a * s) 0

theorem evp_valueAt (a : ℤ) : ∀ l : List ℤ, evp l a = valueAt a l
  | [] => by simp [valueAt]
  | c :: l => by
    rw [evp_cons, evp_valueAt a l]
    simp [valueAt]

/-- **The test of a relation from a pole of its equation** at the integer `a > 0`: `P` vanishes
there and `D` does not. -/
def RelationData.okPole (B D K : ℕ) (a : ℕ) (pts : List (ℕ × ℕ)) (T : List (ℕ × Form))
    (r : RelationData) : Bool :=
  and (and (pointTest K r.P r.D r.f) (and (Nat.blt 0 a)
    (and (decide (valueAt a r.P = 0)) (!decide (valueAt a r.D = 0)))))
      ((r.gap K).ok B D (Nat.add K K) pts T)

/-- **A relation from a pole of its equation**, for every `x > 0`: `P * f = c * D` where `P` has a
zero and `D` has none, so `c = 0`. -/
theorem RelationData.vanishes_pole {label : Fin K → ℕ} {B D a : ℕ}
    {pts : List (ℕ × ℕ)} {T : List (ℕ × Form)} {r : RelationData}
    (h : r.okPole B D K a pts T = true) (hb : badSet pts ⊆ bad)
    (hT : ∀ q ∈ T, q.2.Vanishes bad (extVal (fun j => one (label j)) K))
    (conv : ∀ j, convLab (label j) = true) (seeds : ∀ j, seedsOk (one (label j)) = true) :
    r.f.Vanishes ∅ (extVal (fun j => one (label j)) K) := by
  simp only [RelationData.okPole, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  obtain ⟨⟨_, hP⟩, ⟨_, hD⟩, hf⟩ := pointTest_spec h1
  obtain ⟨g, hg, hlim, c, hc⟩ :=
    exists_const_of_gap (DerivedData.vanishes h5 hb hT) hf hD conv seeds
  have h6 (l : List ℤ) : evp l (a : ℝ) = valueAt a l := by exact_mod_cast evp_valueAt a l
  have h7 := hc a (Nat.cast_pos.2 (Nat.le_of_ble_eq_true h2))
  rw [h6, h6, h3, Int.cast_zero, zero_mul, eq_comm, mul_eq_zero,
    or_iff_left (Int.cast_ne_zero.2 h4)] at h7
  exact .of_const hP hg (fun x₀ h0 q hq => (hlim x₀ h0 q hq).1) fun x hx => by
    rw [hc x hx, h7, zero_mul]

/-! ### Relations from their value at `x = 1` -/

/-- **The value of a form at `x = 1`** as a combination of labels. The function `j` has the label
`L j`. -/
def valueSide (L : ℕ → ℕ) (f : Form) : Side := f.map fun q => (L q.1, [(0, 0, q.2.sum)])

/-- **The test of a relation from its value at `x = 1`**, where `D` is not zero. -/
def RelationData.okValue (B D K : ℕ) (pts : List (ℕ × ℕ)) (T : List (ℕ × Form))
    (r : RelationData) : Bool :=
  and (and (pointTest K r.P r.D r.f) (!decide (r.D.sum = 0)))
    ((r.gap K).ok B D (Nat.add K K) pts T)

/-- **A relation from its value at `x = 1`**, one combination of labels, for every `x > 0`. -/
theorem RelationData.vanishes_value {label : Fin K → ℕ} {L : ℕ → ℕ} {B D : ℕ}
    {pts : List (ℕ × ℕ)} {T : List (ℕ × Form)} {r : RelationData}
    (h : r.okValue B D K pts T = true) (hL : ∀ j : Fin K, label j = L j)
    (hb : badSet pts ⊆ bad)
    (hT : ∀ q ∈ T, q.2.Vanishes bad (extVal (fun j => one (label j)) K))
    (conv : ∀ j, convLab (label j) = true) (seeds : ∀ j, seedsOk (one (label j)) = true)
    (hx : Tendsto (fun d : ℝ => (sideVal (lab d 1) 1 ((d : ℂ) - 4) (valueSide L r.f)).re)
      toFour (𝓝 0)) :
    r.f.Vanishes ∅ (extVal (fun j => one (label j)) K) := by
  simp only [RelationData.okValue, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine Form.Vanishes.of_point (DerivedData.vanishes h3 hb hT) h1 conv seeds one_pos
    (by rw [evp_one]; exact_mod_cast h2) (hx.congr fun d => ?_)
  rw [valueSide, sideVal_map_const (lab d 1) _ (fun q => L q.1) fun q => q.2.sum,
    ← Complex.reCLM_apply, map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  have h4 := extVal_fun (N := K) (fun j => one (label j)) d 1 ⟨q.1, (pointTest_spec h1).2.2 q hq⟩
  rw [show extVal (fun j => one (label j)) K d 1 q.1 = _ from h4]
  have hc (n : ℤ) (z : ℂ) : ((n : ℂ) * z).re = n * z.re := by simp
  simp only [Function.comp_apply, Complex.reCLM_apply, evp_one, hc, fam, pow_zero, div_one,
    sideVal_one, hL]

/-- The labels with their coefficients in the value of a form at `x = 1`, without zeros. -/
def valueTerms (L : ℕ → ℕ) (f : Form) : List (ℕ × ℤ) :=
  (f.map fun q => (L q.1, q.2.sum)).filter fun q => !decide (q.2 = 0)

theorem sideVal_valueTerms (I : ℕ → ℂ) (y : ℂ) (L : ℕ → ℕ) : ∀ f : Form,
    sideVal I 1 y (valueSide L f) =
      sideVal I 1 y ((valueTerms L f).map fun q => (q.1, [(0, 0, q.2)]))
  | [] => rfl
  | q :: f => by
    have h := sideVal_valueTerms I y L f
    simp only [valueSide, valueTerms, sideVal, List.map_cons, List.sum_cons] at h ⊢
    rw [h]
    by_cases h1 : q.2.sum = 0
    · simp [h1, Poly.eval]
    · simp [h1]

/-- The same with the condition for the list of the labels without zeros. -/
theorem RelationData.vanishes_terms {label : Fin K → ℕ} {L : ℕ → ℕ} {B D : ℕ}
    {pts : List (ℕ × ℕ)} {T : List (ℕ × Form)} {r : RelationData}
    (h : r.okValue B D K pts T = true) (hL : ∀ j : Fin K, label j = L j)
    (hb : badSet pts ⊆ bad)
    (hT : ∀ q ∈ T, q.2.Vanishes bad (extVal (fun j => one (label j)) K))
    (conv : ∀ j, convLab (label j) = true) (seeds : ∀ j, seedsOk (one (label j)) = true)
    (hx : Tendsto (fun d : ℝ => (sideVal (lab d 1) 1 ((d : ℂ) - 4)
      ((valueTerms L r.f).map fun q => (q.1, [(0, 0, q.2)]))).re) toFour (𝓝 0)) :
    r.f.Vanishes ∅ (extVal (fun j => one (label j)) K) :=
  r.vanishes_value h hL hb hT conv seeds
    (hx.congr fun d => by rw [sideVal_valueTerms (lab d 1) ((d : ℂ) - 4) L r.f])

end

end QED.FourLoop.LoopB.NumberB

end
