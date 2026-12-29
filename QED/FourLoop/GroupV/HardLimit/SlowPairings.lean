/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.Definitions
public import QED.FourLoop.GroupV.WordPlacement
public import QED.FourLoop.GroupV.WordReverse
public import QED.DimReg.GaussNumerator
public import QED.DimReg.FormalTraceList
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Moments as sums over pairings, and their derivatives

The derivatives of the Gaussian data of a word in the length of one line (`hasDerivAt_det_gram` to
`hasDerivAt_gaussianWeight`), and a form of Wick's rule in which the lines of a word are slots with
names from any finite type.

* `SlotPairing`: a pairing of the slots is an involution, and a slot that is its own partner is not
  paired. `SlotPairing.sum_option` sums over the pairings with one more slot.
* `SlotWord`: a list of fixed factors and of slots; `slotMoment` is its mean, the sum over the
  pairings of its slots.
* `slotMoment_renumber`: the mean does not depend on the order of the slots.
* `hasDerivAt_slotMoment`: the derivative of the mean, if the covariances and the means of the slots
  depend on a parameter.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set Matrix
open QED.DimReg.DilVal QED.DimReg.FormalTrace
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-! ### Derivatives of the Gaussian data -/

section Gaussian

variable {v : PhotonWord} {t : Times} {s : Fin (lineCount v) → ℝ}

/-- The change of one coefficient in a sum of multiples of fixed elements. -/
theorem sum_update_smul {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℝ M] (s : ι → ℝ) (r : ι → M) (e : ι) (x : ℝ) :
    (∑ f, Function.update s e x f • r f) = (∑ f, s f • r f) + (x - s e) • r e := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e),
    ← Finset.sum_erase_add _ (fun f => s f • r f) (Finset.mem_univ e)]
  rw [Finset.sum_congr rfl (fun f hf => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hf)])]
  rw [Function.update_self, sub_smul]
  abel

/-- The Gaussian matrix changes by a matrix of rank one if one length changes. -/
theorem gram_update (e : Fin (lineCount v)) (x : ℝ) :
    gram v t (Function.update s e x) =
      gram v t s + (x - s e) • vecMulVec (lineVector v e) (lineVector v e) := by
  simp only [gram, sum_update_smul, add_assoc]

/-- The source changes by a multiple of the line vector if one length changes. -/
theorem source_update (e : Fin (lineCount v)) (x : ℝ) :
    source v (Function.update s e x) = source v s + (x - s e) • lineVector v e := by
  simp only [source, sum_update_smul]

variable (e : Fin (lineCount v))

/-- The derivative of the determinant in the length of one line. -/
theorem hasDerivAt_det_gram (h : (gram v t s).PosDef) :
    HasDerivAt (fun x => (gram v t (Function.update s e x)).det)
      ((gram v t s).det * gramInv v t s (lineVector v e) (lineVector v e)) (s e) := by
  have hb := hasDerivAt_det_line (B := vecMulVec (lineVector v e) (lineVector v e)) h.det_pos.ne'
  have hx : HasDerivAt (fun x : ℝ => x - s e) 1 (s e) :=
    (hasDerivAt_id (s e)).sub_const (s e)
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at hb
  simpa only [gram_update, gramInv, mul_one, Function.comp_def] using (hb.comp_of_eq (s e) hx
      (sub_self _).symm)

/-- The derivative of the covariance of two fixed vectors in the length of one line. -/
theorem hasDerivAt_gramInv (h : (gram v t s).PosDef) (a b : Photon → ℝ) :
    HasDerivAt (fun x => gramInv v t (Function.update s e x) a b)
      (-(gramInv v t s a (lineVector v e) * gramInv v t s (lineVector v e) b)) (s e) := by
  have hb := hasDerivAt_pair_line (B := vecMulVec (lineVector v e) (lineVector v e)) h.det_pos.ne' a
      b
  have hx : HasDerivAt (fun x : ℝ => x - s e) 1 (s e) :=
    (hasDerivAt_id (s e)).sub_const (s e)
  have hk := hb.comp_of_eq (s e) hx (sub_self _).symm
  simp only [vecMulVec_mulVec, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    mulVec_smul, dotProduct_smul, mul_one] at hk
  simpa only [gram_update, gramInv, Function.comp_def, mul_comm] using hk

/-- The derivative of the mean of a line: the covariance with the changed line times the mean of the
changed line. -/
theorem hasDerivAt_lineMean (h : (gram v t s).PosDef) (f : Fin (lineCount v)) :
    HasDerivAt (fun x => lineMean v t (Function.update s e x) f)
      (-(gramInv v t s (lineVector v f) (lineVector v e) * lineMean v t s e)) (s e) := by
  have hx : HasDerivAt (fun x : ℝ => x - s e) 1 (s e) :=
    (hasDerivAt_id (s e)).sub_const (s e)
  have h₁ := hasDerivAt_gramInv e h (lineVector v f) (source v s)
  have h₂ := hx.mul (hasDerivAt_gramInv e h (lineVector v f) (lineVector v e))
  refine ((h₁.add h₂).const_sub 1).congr_of_eventuallyEq (Eventually.of_forall ?_) |>.congr_deriv ?_
  · intro x
    simp only [lineMean, gramInv, source_update, mulVec_add, mulVec_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul, Pi.add_apply, Pi.mul_apply]
  · simp only [sub_self, zero_mul, one_mul, Function.update_eq_self, lineMean]
    ring

/-- The derivative of the exponent is one minus the square of the mean of the changed line. -/
theorem hasDerivAt_exponent (h : (gram v t s).PosDef) :
    HasDerivAt (fun x => exponent v t (Function.update s e x))
      (1 - lineMean v t s e ^ 2) (s e) := by
  have hx : HasDerivAt (fun x : ℝ => x - s e) 1 (s e) :=
    (hasDerivAt_id (s e)).sub_const (s e)
  have h₁ := hasDerivAt_gramInv e h (source v s) (source v s)
  have h₂ := hx.mul (hasDerivAt_gramInv e h (source v s) (lineVector v e))
  have h₃ := hx.mul (hasDerivAt_gramInv e h (lineVector v e) (source v s))
  have h₄ := (hx.mul hx).mul (hasDerivAt_gramInv e h (lineVector v e) (lineVector v e))
  refine (((h₁.add h₂).add h₃).add h₄).congr_of_eventuallyEq (Eventually.of_forall ?_)
      |>.congr_deriv ?_
  · intro x
    simp only [exponent, gramInv, source_update, mulVec_add, mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, Pi.add_apply, Pi.mul_apply]
    ring
  · simp only [sub_self, zero_mul, mul_zero, add_zero, one_mul, Pi.mul_apply,
      Function.update_eq_self, gramInv_comm v t s (source v s) (lineVector v e), lineMean]
    ring

/-- The logarithmic derivative of the Gaussian weight. -/
theorem hasDerivAt_gaussianWeight (d : ℝ) (h : (gram v t s).PosDef) :
    HasDerivAt (fun x => gaussianWeight v d t 1 (Function.update s e x))
      (gaussianWeight v d t 1 s *
        (-d / 2 * gramInv v t s (lineVector v e) (lineVector v e) - 1 + lineMean v t s e ^ 2))
            (s e) := by
  have hd := hasDerivAt_det_gram e h
  have hq := hasDerivAt_exponent e h
  have hn : (gram v t (Function.update s e (s e))).det ≠ 0 := by
    simpa only [Function.update_eq_self] using h.det_pos.ne'
  refine ((hd.rpow_const (p := -d / 2) (.inl hn)).mul hq.neg.exp).congr_of_eventuallyEq
      (Eventually.of_forall ?_)
    |>.congr_deriv ?_
  · intro x
    simp [gaussianWeight]
  · simp only [Function.update_eq_self, gaussianWeight, one_pow, sub_self, mul_zero, zero_add,
      one_mul, Pi.neg_apply]
    rw [Real.rpow_sub_one h.det_pos.ne']
    field_simp [h.det_pos.ne']
    ring

end Gaussian

/-! ### Pairings and adjunction of a slot -/

/-- A pairing of the slots is an involution. The slots that are not paired are its fixed points. -/
def SlotPairing (α : Type*) := {p : α → α // Function.Involutive p}

namespace SlotPairing

variable {α β : Type*}

instance : CoeFun (SlotPairing α) (fun _ => α → α) :=
  ⟨Subtype.val⟩

noncomputable instance [Fintype α] [DecidableEq α] : Fintype (SlotPairing α) := by
  classical
  unfold SlotPairing
  infer_instance

/-- A pairing is an involution. -/
theorem apply_apply (p : SlotPairing α) (i : α) : p (p i) = i := p.property i

/-- A pairing is injective. -/
theorem injective (p : SlotPairing α) : Function.Injective p := p.property.injective

/-- Two pairings are equal if each slot has the same partner in both. -/
@[ext] theorem ext {p q : SlotPairing α} (h : ∀ i, p i = q i) : p = q :=
  Subtype.ext (funext h)

/-- The pairing after a renaming of the slots. -/
def reindex (k : α ≃ β) : SlotPairing α ≃ SlotPairing β where
  toFun p := ⟨fun i => k (p (k.symm i)), fun i => by simp [p.apply_apply]⟩
  invFun p := ⟨fun i => k.symm (p (k i)), fun i => by simp [p.apply_apply]⟩
  left_inv p := by ext i; simp
  right_inv p := by ext i; simp

/-- The partner of a renamed slot is the renamed partner. -/
@[simp] theorem reindex_apply (k : α ≃ β) (p : SlotPairing α) (i : α) :
    reindex k p (k i) = k (p i) := by
  change k (p (k.symm (k i))) = _
  simp

/-- One more slot, which is not paired. -/
def extend (p : SlotPairing α) : SlotPairing (Option α) :=
  ⟨Option.map p, fun x => by cases x <;> simp [p.apply_apply]⟩

/-- The new slot is not paired. -/
@[simp] theorem extend_none (p : SlotPairing α) : extend p none = none := rfl

/-- The old slots keep their partners. -/
@[simp] theorem extend_some (p : SlotPairing α) (i : α) :
    extend p (some i) = some (p i) := rfl

/-- One more slot, which is paired with an unpaired slot `i`. -/
def attach [DecidableEq α] (p : SlotPairing α) (i : α) (h : p i = i) :
    SlotPairing (Option α) := by
  let f : Option α → Option α :=
    fun j => match j with
      | none => some i
      | some j => if j = i then none else some (p j)
  refine ⟨f, ?_⟩
  intro j
  cases j with
  | none => simp [f]
  | some j =>
    by_cases hj : j = i
    · simp [f, hj]
    · have hj' : p j ≠ i := fun he => hj (p.injective (he.trans h.symm))
      simp [f, hj, hj', p.apply_apply]

/-- The new slot is paired with `i`. -/
@[simp] theorem attach_none [DecidableEq α] (p : SlotPairing α) (i : α) (h : p i = i) :
    attach p i h none = some i := rfl

/-- The slot `i` is paired with the new slot. -/
@[simp] theorem attach_some_self [DecidableEq α] (p : SlotPairing α) (i : α) (h : p i = i) :
    attach p i h (some i) = none := by
  change (if i = i then none else some (p i)) = none
  simp

/-- The other slots keep their partners. -/
@[simp] theorem attach_some_of_ne [DecidableEq α] (p : SlotPairing α) {i j : α} (h : p i = i)
    (hj : j ≠ i) : attach p i h (some j) = some (p j) := by
  change (if j = i then none else some (p j)) = some (p j)
  simp [hj]

/-- The pairing without the new slot. Its partner, if there is one, is not paired any more. -/
def restrict (p : SlotPairing (Option α)) : SlotPairing α :=
  ⟨fun i => (p (some i)).getD i, fun i => by
    change (p (some ((p (some i)).getD i))).getD ((p (some i)).getD i) = i
    cases he : p (some i) with
    | none => simp [he]
    | some j =>
      have hj := p.apply_apply (some i)
      rw [he] at hj
      simp [hj]⟩

/-- After the deletion of the new slot, its partner is not paired. -/
theorem restrict_apply (p : SlotPairing (Option α)) (i : α) :
    restrict p i = (p (some i)).getD i := rfl

/-- If the new slot is paired, its partner is not paired after the deletion. -/
theorem restrict_eq_self (p : SlotPairing (Option α)) {i : α} (hi : p none = some i) :
    restrict p i = i := by
  have hh := p.apply_apply none
  rw [hi] at hh
  simp [restrict_apply, hh]

/-- The slots that are not paired. -/
def Fixed (p : SlotPairing α) := {i : α // p i = i}

noncomputable instance [Fintype α] (p : SlotPairing α) : Fintype p.Fixed := by
  classical
  unfold Fixed
  infer_instance

/-- The empty choice of an unpaired slot is the same for equal pairings. -/
theorem fixed_none_heq {p q : SlotPairing α} (h : p = q) :
    HEq (none : Option p.Fixed) (none : Option q.Fixed) := by
  subst q
  rfl

/-- The choice of an unpaired slot is the same for equal pairings. -/
theorem fixed_some_heq {p q : SlotPairing α} (h : p = q) {i : p.Fixed} {j : q.Fixed}
    (he : i.val = j.val) : HEq (some i) (some j) := by
  subst q
  exact heq_of_eq (congrArg some (Subtype.ext he))

/-- The partner of the new slot, as an unpaired slot of the rest. -/
def newPartner (p : SlotPairing (Option α)) :
    (x : Option α) → x = p none → Option (restrict p).Fixed
  | none, _ => none
  | some i, h => some ⟨i, restrict_eq_self p h.symm⟩

/-- A new slot that is not paired, or is paired with a given unpaired slot. -/
def addSlot [DecidableEq α] (p : SlotPairing α) :
    Option p.Fixed → SlotPairing (Option α)
  | none => extend p
  | some i => attach p i.val i.property

/-- A pairing with one more slot is a pairing of the old slots together with the choice of a partner
for the new slot, or of none. -/
def optionEquiv [DecidableEq α] : (Σ p : SlotPairing α, Option p.Fixed) ≃ SlotPairing (Option α)
    where
  toFun z := addSlot z.1 z.2
  invFun p := ⟨restrict p, newPartner p (p none) rfl⟩
  left_inv := by
    rintro ⟨p, u⟩
    cases u with
    | none =>
      have h : restrict (extend p) = p := by ext i; simp [restrict_apply]
      simp only [addSlot, extend_none, newPartner, Sigma.mk.inj_iff]
      exact ⟨h, fixed_none_heq h⟩
    | some i =>
      have h : restrict (attach p i.val i.property) = p := by
        ext j
        by_cases hj : j = i.val
        · subst j; simp [restrict_apply, i.property]
        · simp [restrict_apply, attach_some_of_ne _ _ hj]
      simp only [addSlot, attach_none, newPartner, Sigma.mk.inj_iff]
      exact ⟨h, fixed_some_heq h rfl⟩
  right_inv p := by
    have aux : ∀ v (h₀ : v = p none),
        addSlot (restrict p) (newPartner p v h₀) = p := by
      intro v hv
      cases v with
      | none =>
        have he := hv.symm
        change extend (restrict p) = p
        apply ext
        intro j
        cases j with
        | none => simp [he]
        | some j =>
          cases hj : p (some j) with
          | none => exact (Option.some_ne_none j (p.injective (hj.trans he.symm))).elim
          | some k => simp [restrict_apply, hj]
      | some i =>
        have he := hv.symm
        have hi := p.apply_apply none
        rw [he] at hi
        change attach (restrict p) i (restrict_eq_self p he) = p
        apply ext
        intro j
        cases j with
        | none => simp [he]
        | some j =>
          by_cases hj : j = i
          · subst j
            simp [hi]
          · cases hq : p (some j) with
            | none => exact (hj (Option.some.inj (p.injective (hq.trans hi.symm)))).elim
            | some k => simp [restrict_apply, attach_some_of_ne _ _ hj, hq]
    exact aux (p none) rfl

/-- The sum over the pairings with one more slot. -/
theorem sum_option [Fintype α] [DecidableEq α] (T : SlotPairing (Option α) → ℝ) :
    ∑ p, T p =
      ∑ p : SlotPairing α, (T (extend p) + ∑ j : p.Fixed, T (attach p j.val j.property)) := by
  rw [← optionEquiv.sum_comp T, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_option]
  rfl

end SlotPairing

open SlotPairing

/-! ### Trace identities and lists of slots -/

/-- The trace of the factors `1 + slash q` with mass 1 and the scalar product of the integrand. -/
abbrev unitMassTrace (d : ℝ) := wordTrace d traceForm 1

/-- The scalar product of the traces is symmetric. -/
theorem traceForm_comm (u v : ℝ) : traceForm u v = traceForm v u := by simp [traceForm, mul_comm]

/-- A vector letter that is multiplied by a number. -/
theorem trace_vec_smul (d : ℝ) (a c : List (Factor ℝ)) (x : ℝ) (h : PairedF (a ++ c)) :
    unitMassTrace d (a ++ .site (.vec x) :: c) =
      x * unitMassTrace d (a ++ .site (.vec 1) :: c) := by
  simp only [unitMassTrace, wordTrace_eq_ev, ev_append, ev_site, ← ev_mul]
  refine ev_congr fun l hl => ?_
  refine ev_congr fun k hk => ?_
  have he := letterTrace_add (B := traceForm) d traceForm_comm l k
    (v := x) (v₁ := 1) (v₂ := 1) (x := x) (y := 0)
    (by intro w; simp [traceForm]) (h.letters hl hk)
  simpa using he

/-- The numerator of a line at a given position is one minus a vector letter. -/
theorem trace_prop_eq_sub (d : ℝ) (a c : List (Factor ℝ)) (x : ℝ) (h : PairedF (a ++ c)) :
    unitMassTrace d (a ++ .prop x :: c) =
      unitMassTrace d (a ++ c) - x * unitMassTrace d (a ++ .site (.vec 1) :: c) := by
  rw [← trace_vec_smul d a c x h]
  simp only [unitMassTrace, wordTrace_eq_ev, ev_append, ev_site, ev_prop, one_mul, ← ev_sub]

/-- Two equal vector letters next to each other give the square of the vector. -/
theorem trace_vec_vec (d : ℝ) (a c : List (Factor ℝ)) (x : ℝ) (h : PairedF (a ++ c)) :
    unitMassTrace d (a ++ .site (.vec x) :: .site (.vec x) :: c) = x ^ 2 * unitMassTrace d (a ++
        c) := by
  simp only [unitMassTrace, wordTrace_eq_ev, ev_append, ev_site, ← ev_mul]
  refine ev_congr fun l hl => ev_congr fun k hk => ?_
  rw [letterTrace_vec_vec d traceForm_comm l k x (h.letters hl hk)]
  simp [traceForm, pow_two]

/-- Two letters next to each other with the same index, which occurs nowhere else, give minus the
dimension. -/
theorem trace_idx_idx (d : ℝ) (a c : List (Factor ℝ)) (q : ℕ) (h : PairedF (a ++ c))
    (hq : countF q (a ++ c) = 0) :
    unitMassTrace d (a ++ .site (.idx q) :: .site (.idx q) :: c) =
      -d * unitMassTrace d (a ++ c) := by
  simp only [unitMassTrace, wordTrace_eq_ev, ev_append, ev_site, ← ev_mul]
  refine ev_congr fun l hl => ev_congr fun k hk => ?_
  exact letterTrace_idx_idx d traceForm_comm l k q (h.letters hl hk)
    (by rw [count_append, hl, hk, ← countF_append, hq])

/-- The substitution of a letter for an index. -/
def replaceIndex (q : ℕ) (z : Letter ℝ) : Factor ℝ → Factor ℝ :=
  Factor.sub (fun r => Letter.put q z (.idx r))

/-- The substitution of one letter, as a map of letters. -/
theorem letterSub_put (q : ℕ) (z : Letter ℝ) :
    Letter.sub (fun r => Letter.put q z (.idx r)) = Letter.put q z := by
  funext r
  cases r <;> rfl

/-- A vector letter moves past an index: the other letter with this index becomes the vector. -/
theorem trace_vec_idx_add_swap (d : ℝ) (a c : List (Factor ℝ)) (q : ℕ) (x : ℝ)
    (h : PairedF (.site (.idx q) :: (a ++ c))) :
    unitMassTrace d (a ++ .site (.vec x) :: .site (.idx q) :: c) +
      unitMassTrace d (a ++ .site (.idx q) :: .site (.vec x) :: c) =
        -2 * unitMassTrace d ((a ++ c).map (replaceIndex q (.vec x))) := by
  simp only [unitMassTrace, wordTrace_eq_ev, ev_append, ev_site, replaceIndex, ← ev_add, ← ev_mul,
    ev_map_sub, letterSub_put]
  refine ev_congr fun l hl => ev_congr fun k hk => ?_
  apply letterTrace_swap_idx d traceForm_comm
  intro r
  have hr := h r
  rwa [count_idx, count_append, hl, hk, ← countF_append, ← countF_idx]

/-- Two different indices are exchanged: their other occurrences get the same index. -/
theorem trace_idx_idx_add_swap (d : ℝ) (a c : List (Factor ℝ)) {q r : ℕ} (hqr : q ≠ r)
    (h : PairedF (.site (.idx q) :: .site (.idx r) :: (a ++ c))) :
    unitMassTrace d (a ++ .site (.idx q) :: .site (.idx r) :: c) +
      unitMassTrace d (a ++ .site (.idx r) :: .site (.idx q) :: c) =
        -2 * unitMassTrace d ((a ++ c).map (replaceIndex q (.idx r))) := by
  simp only [unitMassTrace, wordTrace_eq_ev, ev_append, ev_site, replaceIndex, ← ev_add, ← ev_mul,
    ev_map_sub, letterSub_put]
  refine ev_congr fun l hl => ev_congr fun k hk => ?_
  apply letterTrace_swap_idx_idx d traceForm_comm _ _ hqr
  intro j
  have hj := h j
  rwa [count_idx, count_idx, count_append, hl, hk, ← countF_append, ← countF_idx,
    ← countF_idx]

/-- A list of fixed factors and slots. Each slot occurs once in the words below. -/
abbrev SlotWord (α : Type*) := List (Factor ℝ ⊕ α)

/-- The factors of a word, with a given factor for each slot. -/
def renderSlots {α : Type*} (a : SlotWord α) (f : α → Factor ℝ) : List (Factor ℝ) :=
  a.map (Sum.elim id f)

/-- The slots of a word, in their order. -/
def slotNames {α : Type*} (a : SlotWord α) : List α :=
  a.filterMap (Sum.elim (fun _ => none) some)

/-- The fixed factors of a word. -/
def fixedFactors {α : Type*} (a : SlotWord α) : List (Factor ℝ) :=
  a.filterMap (Sum.elim some (fun _ => none))

/-- The factors of a concatenation. -/
@[simp] theorem renderSlots_append {α : Type*} (a c : SlotWord α) (f : α → Factor ℝ) :
    renderSlots (a ++ c) f = renderSlots a f ++ renderSlots c f := List.map_append

/-- The slots of a concatenation. -/
@[simp] theorem slotNames_append {α : Type*} (a c : SlotWord α) :
    slotNames (a ++ c) = slotNames a ++ slotNames c := List.filterMap_append

/-- The fixed factors of a concatenation. -/
@[simp] theorem fixedFactors_append {α : Type*} (a c : SlotWord α) :
    fixedFactors (a ++ c) = fixedFactors a ++ fixedFactors c := List.filterMap_append

/-- The factors of a word depend only on the factors of the slots that occur in it. -/
theorem renderSlots_congr {α : Type*} (a : SlotWord α) {f g : α → Factor ℝ}
    (h : ∀ i ∈ slotNames a, f i = g i) : renderSlots a f = renderSlots a g := by
  apply List.map_congr_left
  intro z hz
  cases z with
  | inl z => rfl
  | inr i => exact h i (List.mem_filterMap.mpr ⟨.inr i, hz, rfl⟩)

/-- Two words in which each index occurs equally often are paired together. -/
theorem pairedF_congr {a c : List (Factor ℝ)} (h : ∀ q, countF q a = countF q c) :
    PairedF a ↔ PairedF c := by simp only [PairedF, h]

/-- The number of times that an index occurs is the sum over the fixed factors and the slots. -/
theorem countF_renderSlots {α : Type*} [DecidableEq α] (a : SlotWord α) (f : α → Factor ℝ)
    (q : ℕ) (h : (slotNames a).Nodup) :
    countF q (renderSlots a f) = countF q (fixedFactors a) +
      ∑ i ∈ (slotNames a).toFinset, countF q [f i] := by
  induction a with
  | nil => simp [renderSlots, fixedFactors, slotNames]
  | cons z a ih =>
    cases z with
    | inl z =>
      change (slotNames a).Nodup at h
      simp only [renderSlots, List.map_cons, Sum.elim_inl, id_eq, fixedFactors, List.filterMap_cons,
        slotNames, Sum.elim_inl] at *
      rw [show (z :: a.map (Sum.elim id f)) = [z] ++ a.map (Sum.elim id f) from rfl,
        show (z :: a.filterMap (Sum.elim some (fun _ => none))) =
          [z] ++ a.filterMap (Sum.elim some (fun _ => none)) from rfl]
      rw [countF_append, countF_append, ih, add_assoc]
      exact h
    | inr i =>
      have hh : i ∉ slotNames a ∧ (slotNames a).Nodup := List.nodup_cons.mp h
      have hi : i ∉ (slotNames a).toFinset := by simpa using hh.1
      change countF q ([f i] ++ renderSlots a f) =
        countF q (fixedFactors a) + ∑ j ∈ (i :: slotNames a).toFinset, countF q [f j]
      rw [List.toFinset_cons, Finset.sum_insert hi, countF_append, ih hh.2]
      ac_rfl

/-! ### The moment in slot notation -/

variable {α β : Type*} {n : ℕ}

/-- A numbering of the slots, with one more slot at the end. -/
def nextNumbering (k : α ≃ Fin n) : Option α ≃ Fin (n + 1) :=
  (Equiv.optionCongr k).trans finSuccEquivLast.symm

/-- The new slot has the last number. -/
@[simp] theorem nextNumbering_none (k : α ≃ Fin n) : nextNumbering k none = Fin.last n := by
  simp [nextNumbering]

/-- The old slots keep their numbers. -/
@[simp] theorem nextNumbering_some (k : α ≃ Fin n) (i : α) :
    nextNumbering k (some i) = (k i).castSucc := by
  simp [nextNumbering]

/-- The index of a pair: the number of its first end, after the six reserved indices. -/
def pairIndex (k : α ≃ Fin n) (i j : α) : ℕ :=
  6 + min (k i).val (k j).val

/-- The index of a pair of old slots does not change. -/
@[simp] theorem pairIndex_some_some (k : α ≃ Fin n) (i j : α) :
    pairIndex (nextNumbering k) (some i) (some j) = pairIndex k i j := by simp [pairIndex]

/-- The index of a pair with the new slot is that of its old slot. -/
@[simp] theorem pairIndex_some_none (k : α ≃ Fin n) (i : α) :
    pairIndex (nextNumbering k) (some i) none = 6 + (k i).val := by
  simp [pairIndex]

/-- The index of a pair with the new slot is that of its old slot. -/
@[simp] theorem pairIndex_none_some (k : α ≃ Fin n) (i : α) :
    pairIndex (nextNumbering k) none (some i) = 6 + (k i).val := by
  simp [pairIndex]

/-- The factor of a slot for a pairing: the mean if it is not paired, otherwise the index of its
pair. -/
def slotFactor [DecidableEq α] (k : α ≃ Fin n) (m : α → ℝ) (p : SlotPairing α)
    (i : α) : Factor ℝ :=
  if p i = i then .prop (m i) else .site (.idx (pairIndex k i (p i)))

/-- The covariance of a pair, at its first end. The other slots have the factor one. -/
def pairFactor (k : α ≃ Fin n) (C : α → α → ℝ) (p : SlotPairing α) (i : α) : ℝ :=
  if k i < k (p i) then C i (p i) else 1

/-- The product of the covariances of all pairs. -/
def pairProduct [Fintype α] (k : α ≃ Fin n) (C : α → α → ℝ) (p : SlotPairing α) : ℝ :=
  ∏ i, pairFactor k C p i

/-- **The mean of a word with slots**: the sum over all pairings of the slots. -/
def slotMoment [Fintype α] [DecidableEq α] (d : ℝ) (k : α ≃ Fin n) (C : α → α → ℝ)
    (m : α → ℝ) (a : SlotWord α) : ℝ :=
  ∑ p : SlotPairing α, pairProduct k C p * unitMassTrace d (renderSlots a (slotFactor k m p))

/-- A word with renamed slots. -/
def mapSlots {α β : Type*} (k : α → β) (a : SlotWord α) : SlotWord β :=
  a.map (Sum.map id k)

/-- Renaming the slots of a concatenation. -/
@[simp] theorem mapSlots_append (f : α → β) (a c : SlotWord α) :
    mapSlots f (a ++ c) = mapSlots f a ++ mapSlots f c := List.map_append

/-- Renaming the slots is a change of their factors. -/
@[simp] theorem renderSlots_mapSlots (f : α → β) (a : SlotWord α) (g : β → Factor ℝ) :
    renderSlots (mapSlots f a) g = renderSlots a (g ∘ f) := by
  simp only [renderSlots, mapSlots, List.map_map]
  apply List.map_congr_left
  rintro (z | i) _ <;> rfl

/-- Renaming the slots does not change the fixed factors. -/
@[simp] theorem fixedFactors_mapSlots (f : α → β) (a : SlotWord α) :
    fixedFactors (mapSlots f a) = fixedFactors a := by
  induction a with
  | nil => rfl
  | cons z a ih =>
    cases z with
    | inl z => exact congrArg (List.cons z) ih
    | inr i => exact ih

/-- The names of the renamed slots. -/
@[simp] theorem slotNames_mapSlots (f : α → β) (a : SlotWord α) :
    slotNames (mapSlots f a) = (slotNames a).map f := by
  induction a with
  | nil => rfl
  | cons z a ih =>
    cases z with
    | inl z => exact ih
    | inr i => exact congrArg (List.cons (f i)) ih

/-- A new slot between two parts of a word. -/
def insertSlot (a c : SlotWord α) : SlotWord (Option α) :=
  mapSlots some a ++ .inr none :: mapSlots some c

/-- Each slot occurs once, the fixed factors are paired, and they do not use the indices of the
slots. -/
def HasFreshSlots [Fintype α] [DecidableEq α] (l : SlotWord α) : Prop :=
  (slotNames l).Nodup ∧ (slotNames l).toFinset = Finset.univ ∧
    PairedF (fixedFactors l) ∧ ∀ q ≥ 6, countF q (fixedFactors l) = 0

/-- A word with a new slot is of this form again. -/
theorem hasFreshSlots_insertSlot [Fintype α] [DecidableEq α] {a c : SlotWord α}
    (h : HasFreshSlots (a ++ c)) : HasFreshSlots (insertSlot a c) := by
  have h₁ : slotNames (insertSlot a c) =
      (slotNames a).map some ++ none :: (slotNames c).map some := by
    simp only [insertSlot, slotNames_append, slotNames_mapSlots]
    change _ ++ none :: slotNames (mapSlots some c) = _
    rw [slotNames_mapSlots]
  have h₂ : fixedFactors (insertSlot a c) = fixedFactors (a ++ c) := by
    simp only [insertSlot, fixedFactors_append, fixedFactors_mapSlots]
    exact congrArg (fixedFactors a ++ ·) (fixedFactors_mapSlots some c)
  refine ⟨?_, ?_, h₂ ▸ h.2.2.1, h₂ ▸ h.2.2.2⟩
  · rw [h₁]
    have he : (none :: (slotNames (a ++ c)).map some).Perm
        ((slotNames a).map some ++ none :: (slotNames c).map some) := by
      rw [slotNames_append, List.map_append]
      exact List.perm_middle.symm
    exact he.nodup_iff.mp (List.nodup_cons.mpr ⟨by simp, h.1.map (Option.some_injective α)⟩)
  · ext i
    rw [h₁]
    cases i with
    | none => simp
    | some i =>
      have hi := Finset.mem_univ i
      rw [← h.2.1, List.mem_toFinset, slotNames_append, List.mem_append] at hi
      simpa using hi

/-- The mean does not change if the slots are renamed. -/
theorem slotMoment_reindex [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (d : ℝ)
    (f : α ≃ β) (k : β ≃ Fin n) (C : β → β → ℝ) (m : β → ℝ) (l : SlotWord α) :
    slotMoment d k C m (mapSlots f l) =
      slotMoment d (f.trans k) (fun i j => C (f i) (f j)) (m ∘ f) l := by
  unfold slotMoment
  rw [← (SlotPairing.reindex f).sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  · unfold pairProduct
    apply Fintype.prod_equiv f.symm
    intro i
    obtain ⟨j, rfl⟩ := f.surjective i
    simp only [pairFactor, SlotPairing.reindex_apply, Equiv.symm_apply_apply, Equiv.trans_apply]
  · rw [renderSlots_mapSlots]
    apply congrArg (unitMassTrace d)
    apply congrArg (renderSlots l)
    funext i
    simp only [Function.comp_apply, slotFactor, SlotPairing.reindex_apply, f.injective.eq_iff,
      pairIndex, Equiv.trans_apply]

/-- The factors of a word for a pairing are paired. -/
theorem pairedF_renderSlots [Fintype α] [DecidableEq α] {d₀ : ℕ} (k : α ≃ Fin d₀)
    (m : α → ℝ) (p : SlotPairing α) {l : SlotWord α} (h : HasFreshSlots l) :
    PairedF (renderSlots l (slotFactor k m p)) := by
  classical
  intro q
  rw [countF_renderSlots _ _ _ h.1, h.2.1]
  have hv (i : α) : countF q [slotFactor k m p i] =
      if p i ≠ i ∧ pairIndex k i (p i) = q then 1 else 0 := by
    by_cases hi : p i = i <;> simp [slotFactor, hi]
  simp only [hv, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  let U : Finset α := Finset.univ.filter fun i => p i ≠ i ∧ pairIndex k i (p i) = q
  change countF q (fixedFactors l) + U.card = 0 ∨ countF q (fixedFactors l) + U.card = 2
  by_cases hu : U.Nonempty
  · obtain ⟨i, hi⟩ := hu
    have hib := (Finset.mem_filter.1 hi).2
    have hq : 6 ≤ q := by rw [← hib.2]; simp [pairIndex]
    have hU : U = {i, p i} := by
      ext j
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hj
        have ho : pairIndex k j (p j) = pairIndex k i (p i) := hj.2.trans hib.2.symm
        have ho' : min (k j).val (k (p j)).val = min (k i).val (k (p i)).val := by
          simpa [pairIndex] using ho
        rcases min_cases (k j).val (k (p j)).val with hj' | hj' <;>
          rcases min_cases (k i).val (k (p i)).val with hi' | hi'
        · left
          exact k.injective (Fin.ext (hj'.1.symm.trans (ho'.trans hi'.1)))
        · right
          exact k.injective (Fin.ext (hj'.1.symm.trans (ho'.trans hi'.1)))
        · right
          apply p.injective
          rw [p.apply_apply]
          exact k.injective (Fin.ext (hj'.1.symm.trans (ho'.trans hi'.1)))
        · left
          apply p.injective
          exact k.injective (Fin.ext (hj'.1.symm.trans (ho'.trans hi'.1)))
      · rintro (rfl | rfl)
        · exact hib
        · exact ⟨fun hh => hib.1 (hh.symm.trans (p.apply_apply i)), by
            simpa [p.apply_apply, pairIndex, min_comm] using hib.2⟩
    rw [hU, h.2.2.2 q hq]
    simp [Ne.symm hib.1]
  · have hU : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
    simpa [hU] using h.2.2.1 q

/-- The product of the covariances does not change if the new slot is not paired. -/
theorem pairProduct_extend [Fintype α] [DecidableEq α] (k : α ≃ Fin n) (C : Option α → Option α → ℝ)
    (p : SlotPairing α) :
    pairProduct (nextNumbering k) C p.extend =
      pairProduct k (fun i j => C (some i) (some j)) p := by
  simp [pairProduct, Fintype.prod_option, pairFactor]

/-- A new pair multiplies the product of the covariances by one covariance. -/
theorem pairProduct_attach [Fintype α] [DecidableEq α] (k : α ≃ Fin n)
    (C : Option α → Option α → ℝ) (p : SlotPairing α) (i : α) (hi : p i = i) :
    pairProduct (nextNumbering k) C (p.attach i hi) =
      pairProduct k (fun j l => C (some j) (some l)) p * C (some i) none := by
  unfold pairProduct
  rw [Fintype.prod_option]
  have he : pairFactor (nextNumbering k) C (p.attach i hi) none = 1 := by
    simp [pairFactor, Fin.lt_def]
  rw [he, one_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have h₁ : pairFactor (nextNumbering k) C (p.attach i hi) (some i) = C (some i) none := by
    simp [pairFactor, Fin.lt_def, (k i).isLt]
  have h₂ : pairFactor k (fun j l => C (some j) (some l)) p i = 1 := by
    simp [pairFactor, hi]
  rw [h₁, h₂, mul_one]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [pairFactor, attach_some_of_ne _ _ (Finset.ne_of_mem_erase hj)]

/-- The factor of an old slot does not change if the new slot is not paired. -/
@[simp] theorem slotFactor_extend_some [DecidableEq α] (k : α ≃ Fin n) (m : Option α → ℝ)
    (p : SlotPairing α) (i : α) :
    slotFactor (nextNumbering k) m p.extend (some i) = slotFactor k (m ∘ some) p i := by
  simp [slotFactor]

/-- An unpaired new slot has its mean. -/
@[simp] theorem slotFactor_extend_none [DecidableEq α] (k : α ≃ Fin n) (m : Option α → ℝ)
    (p : SlotPairing α) :
    slotFactor (nextNumbering k) m p.extend none = .prop (m none) := by simp [slotFactor]

/-- A paired new slot has the index of its partner. -/
@[simp] theorem slotFactor_attach_none [DecidableEq α] (k : α ≃ Fin n) (m : Option α → ℝ)
    (p : SlotPairing α) (i : α) (hi : p i = i) :
    slotFactor (nextNumbering k) m (p.attach i hi) none =
      .site (.idx (6 + (k i).val)) := by simp [slotFactor]

/-- The partner of the new slot has the index of the new pair. -/
@[simp] theorem slotFactor_attach_self [DecidableEq α] (k : α ≃ Fin n) (m : Option α → ℝ)
    (p : SlotPairing α) (i : α) (hi : p i = i) :
    slotFactor (nextNumbering k) m (p.attach i hi) (some i) =
      .site (.idx (6 + (k i).val)) := by simp [slotFactor]

/-- A new pair changes only the factor of the partner of the new slot. -/
theorem slotFactor_attach_some [DecidableEq α] (k : α ≃ Fin n) (m : Option α → ℝ)
    (p : SlotPairing α) (i : α) (hi : p i = i) :
    (fun j => slotFactor (nextNumbering k) m (p.attach i hi) (some j)) =
      Function.update (slotFactor k (m ∘ some) p) i (.site (.idx (6 + (k i).val))) := by
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp [slotFactor, attach_some_of_ne _ _ hj, Function.update_of_ne hj]

/-! ### Independence of the numbering -/

variable {α : Type*} {n : ℕ}

/-- The first of the two ends of a pair. -/
def firstEnd (k : α ≃ Fin n) (p : SlotPairing α) (i : α) : α :=
  if k i ≤ k (p i) then i else p i

/-- Both ends of a pair have the same first end. -/
theorem firstEnd_apply (k : α ≃ Fin n) (p : SlotPairing α) (i : α) :
    firstEnd k p (p i) = firstEnd k p i := by
  simp only [firstEnd, p.apply_apply]
  rcases lt_trichotomy (k i) (k (p i)) with h | h | h
  · simp [h.le, not_le.mpr h]
  · have he := k.injective h
    simp [← he]
  · simp [h.le, not_le.mpr h]

/-- The renaming of the slots that exchanges the ends of the pairs whose first end changes with the
numbering. -/
def reorientEdges [DecidableEq α] (k j : α ≃ Fin n) (p : SlotPairing α) : Equiv.Perm α := by
  let f : α → α := fun i => if firstEnd k p i = firstEnd j p i then i else p i
  have hf : Function.Involutive f := by
    intro i
    by_cases h : firstEnd k p i = firstEnd j p i
    · simp [f, h]
    · simp [f, h, firstEnd_apply, p.apply_apply]
  exact hf.toPerm f

/-- The definition of `reorientEdges` at a slot. -/
theorem reorientEdges_apply [DecidableEq α] (k j : α ≃ Fin n) (p : SlotPairing α) (i : α) :
    reorientEdges k j p i = if firstEnd k p i = firstEnd j p i then i else p i := rfl

/-- The first end for one numbering goes to the first end for the other. -/
theorem reorientEdges_firstEnd [DecidableEq α] (k j : α ≃ Fin n) (p : SlotPairing α) (i : α) :
    reorientEdges k j p (firstEnd k p i) = firstEnd j p i := by
  have hcase (t : α ≃ Fin n) : firstEnd t p i = i ∨ firstEnd t p i = p i := by
    unfold firstEnd
    split <;> simp
  have hinv (t : α ≃ Fin n) : firstEnd t p (firstEnd k p i) = firstEnd t p i := by
    rcases hcase k with h | h <;> simp [h, firstEnd_apply]
  rw [reorientEdges_apply, hinv, hinv]
  by_cases he : firstEnd k p i = firstEnd j p i
  · rw [ite_eq_left he]
    exact he
  · rw [ite_eq_right he]
    rcases hcase k with hk | hk
    · rw [hk]
      rcases hcase j with hj | hj
      · exact (he (hk.trans hj.symm)).elim
      · exact hj.symm
    · rw [hk, p.apply_apply]
      rcases hcase j with hj | hj
      · exact hj.symm
      · exact (he (hk.trans hj.symm)).elim

/-- The index of a pair is the number of its first end, shifted by the reserved indices. -/
theorem pairIndex_eq_firstEnd (k : α ≃ Fin n) (p : SlotPairing α) (i : α) :
    pairIndex k i (p i) = 6 + (k (firstEnd k p i)).val := by
  unfold pairIndex firstEnd
  split
  · rename_i h
    rw [min_eq_left (show (k i).val ≤ (k (p i)).val from h)]
  · rename_i h
    rw [min_eq_right (Nat.le_of_not_ge (show ¬ (k i).val ≤ (k (p i)).val from h))]

/-- The covariance of a pair does not depend on which end is the first. -/
theorem pairFactor_reorientEdges [DecidableEq α] (k j : α ≃ Fin n) (C : α → α → ℝ)
    (hC : ∀ i l, C i l = C l i) (p : SlotPairing α) (i : α) :
    pairFactor k C p i = pairFactor j C p (reorientEdges k j p i) := by
  rw [reorientEdges_apply]
  by_cases hi : p i = i
  · simp [pairFactor, firstEnd, hi]
  have hk : k i ≠ k (p i) := fun h => hi (k.injective h.symm)
  have hj : j i ≠ j (p i) := fun h => hi (j.injective h.symm)
  rcases lt_or_gt_of_ne hk with hk | hk <;> rcases lt_or_gt_of_ne hj with hj | hj
  · simp [firstEnd, hk.le, hj.le, pairFactor, hk, hj]
  · simp [firstEnd, hk.le, not_le.mpr hj, Ne.symm hi, pairFactor, hk, hj, p.apply_apply, hC i (p i)]
  · simp [firstEnd, not_le.mpr hk, hj.le, hi, pairFactor, p.apply_apply, not_lt_of_ge hk.le,
      not_lt_of_ge hj.le]
  · simp [firstEnd, not_le.mpr hk, not_le.mpr hj, pairFactor, not_lt_of_ge hk.le,
      not_lt_of_ge hj.le]

/-- The indices of the pairs, as an injective map into the numbers after the six reserved ones. -/
def pairIndexEmbedding (n : ℕ) : Fin n ↪ ℕ :=
  ⟨fun i => 6 + i.val, fun _ _ h => Fin.ext (Nat.add_left_cancel h)⟩

/-- **The mean does not depend on the numbering of the slots.** -/
theorem slotMoment_renumber [Fintype α] [DecidableEq α] (d : ℝ) (k j : α ≃ Fin n)
    (C : α → α → ℝ) (hC : ∀ i l, C i l = C l i) (m : α → ℝ) (a : SlotWord α)
    (h : ∀ q ≥ 6, countF q (fixedFactors a) = 0) :
    slotMoment d k C m a = slotMoment d j C m a := by
  unfold slotMoment
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  · unfold pairProduct
    exact Fintype.prod_equiv (reorientEdges k j p) _ _ (pairFactor_reorientEdges k j C hC p)
  · let τ : Equiv.Perm (Fin n) := k.symm.trans ((reorientEdges k j p).trans j)
    let ρ : Equiv.Perm ℕ := τ.viaFintypeEmbedding (pairIndexEmbedding n)
    have hρ (i : α) : ρ (pairIndex k i (p i)) = pairIndex j i (p i) := by
      rw [pairIndex_eq_firstEnd, pairIndex_eq_firstEnd]
      change ρ (pairIndexEmbedding n (k (firstEnd k p i))) = _
      dsimp only [ρ]
      rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
      change 6 + (j (reorientEdges k j p (k.symm (k (firstEnd k p i))))).val = _
      rw [Equiv.symm_apply_apply, reorientEdges_firstEnd]
    have hsmall (q : ℕ) (hq : q < 6) : ρ q = q := by
      exact Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ _ (fun h => by
        obtain ⟨i, hi⟩ := h
        change 6 + i.val = q at hi
        omega)
    have hm : (renderSlots a (slotFactor k m p)).map (Factor.sub (rename ρ)) =
        renderSlots a (slotFactor j m p) := by
      simp only [renderSlots, List.map_map]
      apply List.map_congr_left
      rintro (z | i) hz
      · cases z with
        | prop v => rfl
        | site z =>
          cases z with
          | vec v => rfl
          | idx q =>
            have hq : q < 6 := by
              by_contra hn
              have hmem : Factor.site (Letter.idx q) ∈ fixedFactors a :=
                List.mem_filterMap.mpr ⟨.inl (.site (.idx q)), hz, rfl⟩
              have hc : 0 < countF q (fixedFactors a) :=
                List.countP_pos_iff.mpr ⟨.site (.idx q), hmem, by simp⟩
              rw [h q (by omega)] at hc
              exact Nat.lt_irrefl 0 hc
            change Factor.site (Letter.idx (ρ q)) = Factor.site (Letter.idx q)
            rw [hsmall q hq]
      · change Factor.sub (rename ρ) (slotFactor k m p i) = slotFactor j m p i
        by_cases he : p i = i
        · simp [slotFactor, he, Factor.sub]
        · simp [slotFactor, he, Factor.sub, Letter.sub, rename, hρ]
    have ht := wordTrace_rename d 1 traceForm ρ.injective (renderSlots a (slotFactor k m p))
    rw [hm] at ht
    exact ht.symm

/-! ### Marking and joining an edge -/

namespace SlotPairing

variable {α : Type*} [DecidableEq α]

/-- The unpaired slots if the new slot is not paired: the old ones and the new one. -/
def fixedExtendEquiv (p : SlotPairing α) : Option p.Fixed ≃ p.extend.Fixed :=
  Equiv.ofBijective (fun z => match z with
    | none => ⟨none, rfl⟩
    | some j => ⟨some j.val, by simp [j.property]⟩) (by
    constructor
    · intro i j h
      have hh := congrArg (fun a : p.extend.Fixed => a.val) h
      cases i with
      | none =>
        cases j with
        | none => rfl
        | some j => cases hh
      | some i =>
        cases j with
        | none => cases hh
        | some j => exact congrArg some (Subtype.ext (Option.some.inj hh))
    · rintro ⟨j, hj⟩
      cases j with
      | none => exact ⟨none, rfl⟩
      | some j =>
        exact ⟨some ⟨j, Option.some.inj hj⟩, rfl⟩)

/-- The unpaired slots if the new slot is paired: the old ones without its partner. -/
def fixedAttachEquiv (p : SlotPairing α) (i : p.Fixed) :
    {j : p.Fixed // j.val ≠ i.val} ≃ (p.attach i.val i.property).Fixed :=
  Equiv.ofBijective
    (fun j => ⟨some j.val.val, by simp [attach_some_of_ne _ _ j.property, j.val.property]⟩)
    (by
      constructor
      · intro j k h
        exact Subtype.ext (Subtype.ext (Option.some.inj (congrArg Subtype.val h)))
      · rintro ⟨j, hj⟩
        cases j with
        | none =>
          change some i.val = none at hj
          cases hj
        | some j =>
          have hji : j ≠ i.val := by
            rintro rfl
            simp at hj
          have hfix : p j = j := by
            simpa [attach_some_of_ne _ _ hji] using hj
          exact ⟨⟨⟨j, hfix⟩, hji⟩, rfl⟩)

/-- Two different unpaired slots become a pair. -/
def join (p : SlotPairing α) (i j : α) (hij : i ≠ j) (hi : p i = i) (hj : p j = j) :
    SlotPairing α := by
  let f := fun x => if x = i then j else if x = j then i else p x
  refine ⟨f, fun x => ?_⟩
  by_cases h₁ : x = i
  · simp [f, h₁, hij.symm]
  by_cases h₂ : x = j
  · simp [f, h₂]
  have h₃ : p x ≠ i := fun h => h₁ (p.injective (h.trans hi.symm))
  have h₄ : p x ≠ j := fun h => h₂ (p.injective (h.trans hj.symm))
  simp [f, h₁, h₂, h₃, h₄, p.apply_apply]

/-- The partners after two unpaired slots are joined. -/
theorem join_apply (p : SlotPairing α) (i j : α) (hij : i ≠ j) (hi : p i = i) (hj : p j = j)
    (x : α) : p.join i j hij hi hj x = if x = i then j else if x = j then i else p x := rfl

/-- A pair is cut; both ends are not paired any more. -/
def cut (p : SlotPairing α) (i : α) : SlotPairing α := by
  let j := p i
  let f := fun x => if x = i ∨ x = j then x else p x
  refine ⟨f, fun x => ?_⟩
  by_cases h₁ : x = i
  · simp [f, h₁]
  by_cases h₂ : x = j
  · simp [f, h₂]
  have h₃ : p x ≠ i := fun h => h₂ (p.injective (h.trans (p.apply_apply i).symm))
  have h₄ : p x ≠ j := fun h => h₁ (p.injective h)
  simp [f, h₁, h₂, h₃, h₄, p.apply_apply]

/-- The partners after a pair is cut. -/
theorem cut_apply (p : SlotPairing α) (i x : α) :
    p.cut i x = if x = i ∨ x = p i then x else p x := rfl

/-- The first end of a cut pair is not paired. -/
@[simp] theorem cut_left (p : SlotPairing α) (i : α) : p.cut i i = i := by simp [cut_apply]
/-- The second end of a cut pair is not paired. -/
@[simp] theorem cut_right (p : SlotPairing α) (i : α) : p.cut i (p i) = p i := by simp [cut_apply]

/-- A pairing with two marked unpaired slots is a pairing with a marked pair. -/
def joinFixedEquiv {n : ℕ} (k : α ≃ Fin n) :
    (Σ p : SlotPairing α, {z : p.Fixed × p.Fixed // k z.1.val < k z.2.val}) ≃
      (Σ p : SlotPairing α, {i : α // k i < k (p i)}) where
  toFun z := by
    let i := z.2.val.1
    let j := z.2.val.2
    have h : i.val ≠ j.val := fun he => (ne_of_lt z.2.property) (congrArg k he)
    let p := z.1.join i.val j.val h i.property j.property
    exact ⟨p, ⟨i.val, by simpa [p, join_apply] using z.2.property⟩⟩
  invFun z :=
    ⟨z.1.cut z.2.val, ⟨(⟨z.2.val, cut_left _ _⟩, ⟨z.1 z.2.val, cut_right _ _⟩), z.2.property⟩⟩
  left_inv := by
    rintro ⟨p, ⟨⟨i, j⟩, h⟩⟩
    let u := p.join i.val j.val (fun e => (ne_of_lt h) (congrArg k e)) i.property j.property
    have hu : u i.val = j.val := by simp [u, join_apply]
    have hh : u.cut i.val = p := by
      apply ext
      intro x
      by_cases hx : x = i.val
      · subst x
        simpa using i.property.symm
      by_cases hy : x = j.val
      · subst x
        simp [cut_apply, hu, j.property]
      · simp [cut_apply, hu, u, join_apply, hx, hy]
    apply Sigma.ext hh
    have eqValue : ∀ (p₁ p₂ : SlotPairing α), p₁ = p₂ →
        ∀ (x : {z : p₁.Fixed × p₁.Fixed // k z.1.val < k z.2.val})
          (y : {z : p₂.Fixed × p₂.Fixed // k z.1.val < k z.2.val}),
        x.val.1.val = y.val.1.val → x.val.2.val = y.val.2.val → HEq x y := by
      intro p₁ p₂ he
      subst p₂
      intro x y hx hy
      exact heq_of_eq (Subtype.ext (Prod.ext (Subtype.ext hx) (Subtype.ext hy)))
    exact eqValue _ _ hh _ _ rfl hu
  right_inv := by
    rintro ⟨p, i, h⟩
    let u := (p.cut i).join i (p i) (fun e => (ne_of_lt h) (congrArg k e))
      (cut_left p i) (cut_right p i)
    have hpi : p i ≠ i := fun he => (ne_of_gt h) (congrArg k he)
    have hh : u = p := by
      apply ext
      intro x
      by_cases he₁ : x = i
      · subst x
        simp [u, join_apply]
      by_cases he₂ : x = p i
      · subst x
        simp [u, join_apply, hpi, p.apply_apply]
      · simp [u, join_apply, cut_apply, he₁, he₂]
    apply Sigma.ext hh
    have eqValue : ∀ (p₁ p₂ : SlotPairing α), p₁ = p₂ →
        ∀ (x : {i : α // k i < k (p₁ i)}) (y : {i : α // k i < k (p₂ i)}),
        x.val = y.val → HEq x y := by
      intro p₁ p₂ he
      subst p₂
      intro x y hx
      exact heq_of_eq (Subtype.ext hx)
    exact eqValue _ _ hh _ _ rfl

end SlotPairing

/-! ### The product rule for the moment -/

variable {α : Type*} {n : ℕ}

/-- The empty word has no factors. -/
@[simp] theorem renderSlots_nil (f : α → Factor ℝ) : renderSlots [] f = [] := rfl

/-- A fixed factor stays. -/
@[simp] theorem renderSlots_cons_inl (a : SlotWord α) (f : α → Factor ℝ) (z : Factor ℝ) :
    renderSlots (.inl z :: a) f = z :: renderSlots a f := rfl

/-- A slot gives its factor. -/
@[simp] theorem renderSlots_cons_inr (a : SlotWord α) (f : α → Factor ℝ) (i : α) :
    renderSlots (.inr i :: a) f = f i :: renderSlots a f := rfl

/-- A fixed factor gives no slot. -/
@[simp] theorem slotNames_cons_inl (a : SlotWord α) (z : Factor ℝ) :
    slotNames (.inl z :: a) = slotNames a := rfl

/-- A slot gives its name. -/
@[simp] theorem slotNames_cons_inr (a : SlotWord α) (i : α) :
    slotNames (.inr i :: a) = i :: slotNames a := rfl

/-- The number of times that an index occurs does not depend on the vectors and the means. -/
theorem countF_renderSlots_congr (a : SlotWord α) {f g : α → Factor ℝ}
    (h : ∀ i q, countF q [f i] = countF q [g i]) (q : ℕ) :
    countF q (renderSlots a f) = countF q (renderSlots a g) := by
  induction a with
  | nil => rfl
  | cons z a ih =>
    cases z with
    | inl z =>
      change countF q ([z] ++ renderSlots a f) = countF q ([z] ++ renderSlots a g)
      rw [countF_append, countF_append, ih]
    | inr i =>
      change countF q ([f i] ++ renderSlots a f) = countF q ([g i] ++ renderSlots a g)
      rw [countF_append, countF_append, h i q, ih]

variable [DecidableEq α]

/-- The number of times that an index occurs does not depend on the means. -/
theorem countF_renderSlots_mean (k : α ≃ Fin n) (p : SlotPairing α) (a : SlotWord α)
    (m m' : α → ℝ) (q : ℕ) :
    countF q (renderSlots a (slotFactor k m p)) = countF q (renderSlots a (slotFactor k m' p)) := by
  apply countF_renderSlots_congr
  intro i q
  by_cases hi : p i = i <;> simp [slotFactor, hi]

/-- A vector in place of the mean of an unpaired slot does not change the indices. -/
theorem countF_renderSlots_vec (k : α ≃ Fin n) (p : SlotPairing α) (a : SlotWord α)
    (m : α → ℝ) {i : α} (hi : p i = i) (v : ℝ) (q : ℕ) :
    countF q (renderSlots a (Function.update (slotFactor k m p) i (.site (.vec v)))) =
      countF q (renderSlots a (slotFactor k m p)) := by
  apply countF_renderSlots_congr
  intro j q
  by_cases hj : j = i
  · subst j
    simp [slotFactor, hi]
  · simp [Function.update_of_ne hj]

/-- The trace with a vector letter in place of the mean of one unpaired slot. -/
def vectorTerm (d : ℝ) (f : α → Factor ℝ) (a : SlotWord α) (i : α) : ℝ :=
  unitMassTrace d (renderSlots a (Function.update f i (.site (.vec 1))))

/-- The derivative of the trace if only the means depend on the parameter. -/
theorem hasDerivAt_trace_means (d : ℝ) (k : α ≃ Fin n) (p : SlotPairing α)
    {m : ℝ → α → ℝ} {m' : α → ℝ} {x₀ : ℝ} (hm : ∀ i, HasDerivAt (m · i) (m' i) x₀)
    (a : SlotWord α) (front : List (Factor ℝ)) (hn : (slotNames a).Nodup)
    (hp : PairedF (front ++ renderSlots a (slotFactor k (m x₀) p))) :
    HasDerivAt (fun x => unitMassTrace d (front ++ renderSlots a (slotFactor k (m x) p)))
      (∑ i ∈ (slotNames a).toFinset, if p i = i then
        -m' i * unitMassTrace d (front ++ renderSlots a
          (Function.update (slotFactor k (m x₀) p) i (.site (.vec 1)))) else 0) x₀ := by
  induction a generalizing front with
  | nil => simpa [slotNames] using hasDerivAt_const x₀ (unitMassTrace d front)
  | cons z a ih =>
    cases z with
    | inl z =>
      simpa only [slotNames_cons_inl, renderSlots_cons_inl, List.append_assoc,
          List.singleton_append]
        using ih (front ++ [z]) hn (by simpa using hp)
    | inr i =>
      have hon : i ∉ slotNames a := (List.nodup_cons.mp hn).1
      have hn' : (slotNames a).Nodup := (List.nodup_cons.mp hn).2
      rw [slotNames_cons_inr, List.toFinset_cons, Finset.sum_insert (by simpa using hon)]
      let v : Factor ℝ := .site (.vec 1)
      let f₀ := slotFactor k (m x₀) p
      let w := fun x => renderSlots a (slotFactor k (m x) p)
      have hneq (j : α) (hj : j ∈ (slotNames a).toFinset) : i ≠ j :=
        fun he => hon (he.symm ▸ List.mem_toFinset.mp hj)
      have hiupdate : renderSlots a (Function.update f₀ i v) = w x₀ :=
        renderSlots_congr a fun j hj => Function.update_of_ne
          ((hneq j (List.mem_toFinset.mpr hj)).symm) _ _
      simp only [renderSlots_cons_inr, Function.update_self]
      by_cases hi : p i = i
      · let wa := fun x => unitMassTrace d (front ++ w x)
        let wb := fun x => unitMassTrace d (front ++ v :: w x)
        have hpa (x : ℝ) : PairedF (front ++ w x) := by
          refine (pairedF_congr (a := front ++ renderSlots (.inr i :: a) f₀) (fun q => ?_)).mp hp
          have hfi : f₀ i = .prop (m x₀ i) := by simp [f₀, slotFactor, hi]
          simp only [countF_append, renderSlots_cons_inr, hfi, countF_prop]
          exact congrArg (countF q front + ·) (countF_renderSlots_mean k p a (m x₀) (m x) q)
        have hpb : PairedF ((front ++ [v]) ++ w x₀) := by
          simpa [countF_append, v, PairedF] using hpa x₀
        have ha := ih front hn' (hpa x₀)
        have hb := ih (front ++ [v]) hn' hpb
        simp only [ite_eq_left hi]
        refine ((ha.sub ((hm i).mul hb)).congr_of_eventuallyEq (Eventually.of_forall ?_))
          |>.congr_deriv ?_
        · intro x
          simp only [slotFactor, hi, ite_true, Pi.sub_apply, Pi.mul_apply, List.append_assoc,
            List.singleton_append]
          exact trace_prop_eq_sub d front (w x) (m x i) (hpa x)
        · simp only [List.append_assoc, List.singleton_append]
          have hs :
              (∑ j ∈ (slotNames a).toFinset, if p j = j then -m' j * unitMassTrace d (front ++
                Function.update f₀ j v i :: renderSlots a (Function.update f₀ j v)) else 0) =
                (∑ j ∈ (slotNames a).toFinset, if p j = j then
                  -m' j * unitMassTrace d (front ++ renderSlots a (Function.update f₀ j v)) else 0)
                      -
                m x₀ i * (∑ j ∈ (slotNames a).toFinset, if p j = j then
                  -m' j * unitMassTrace d (front ++ v :: renderSlots a (Function.update f₀ j v))
                      else 0) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hj' : p j = j
            · let c := renderSlots a (Function.update f₀ j v)
              have hc : PairedF (front ++ c) := by
                refine (pairedF_congr (a := front ++ w x₀) (fun q => ?_)).mp (hpa x₀)
                rw [countF_append, countF_append]
                exact congrArg (countF q front + ·) (countF_renderSlots_vec k p a (m x₀) hj' 1
                    q).symm
              have ht := trace_prop_eq_sub d front c (m x₀ i) hc
              have hf : f₀ i = .prop (m x₀ i) := by simp [f₀, slotFactor, hi]
              simp only [ite_eq_left hj', Function.update_of_ne (hneq j hj), hf]
              change -m' j * unitMassTrace d (front ++ .prop (m x₀ i) :: c) =
                -m' j * unitMassTrace d (front ++ c) - m x₀ i * (-m' j * unitMassTrace d (front ++
                    v :: c))
              rw [ht]
              ring
            · simp [hj']
          rw [show renderSlots a (Function.update (slotFactor k (m x₀) p) i (.site (.vec 1))) =
            w x₀ from hiupdate, hs]
          ring
      · let b : Factor ℝ := Factor.site (Letter.idx (pairIndex k i (p i)))
        have hh : PairedF ((front ++ [b]) ++ w x₀) := by
          simpa [b, w, slotFactor, hi] using hp
        refine (ih (front ++ [b]) hn' hh).congr_of_eventuallyEq (Eventually.of_forall ?_)
          |>.congr_deriv ?_
        · intro x
          simp [b, slotFactor, hi]
        · simp only [ite_eq_right hi, zero_add, List.append_assoc, List.singleton_append]
          apply Finset.sum_congr rfl
          intro j hj
          simp [Function.update_of_ne (hneq j hj), slotFactor, hi, b]

variable [Fintype α]

omit [DecidableEq α] in
/-- A sum over a subtype as a sum over the whole type. -/
theorem sum_subtype_eq_sum_ite {P : α → Prop} [DecidablePred P] [Fintype (Subtype P)]
    (f : α → ℝ) : (∑ a : Subtype P, f a.val) = ∑ a, if P a then f a else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
  apply Finset.sum_congr _ fun _ _ => rfl
  ext i
  simp

/-- The sum over the pairings with one marked pair, with the change of its covariance. -/
def sumMarkedPairs (d : ℝ) (k : α ≃ Fin n) (C C' : α → α → ℝ)
    (m : α → ℝ) (a : SlotWord α) : ℝ :=
  ∑ p : SlotPairing α, ∑ i : {i : α // k i < k (p i)},
    (∏ j ∈ Finset.univ.erase i.val, pairFactor k C p j) * C' i.val (p i.val) *
      unitMassTrace d (renderSlots a (slotFactor k m p))

/-- The sum over the pairings with one marked unpaired slot, with the change of its mean. -/
def sumMarkedMeans (d : ℝ) (k : α ≃ Fin n) (C : α → α → ℝ)
    (m m' : α → ℝ) (a : SlotWord α) : ℝ :=
  ∑ p : SlotPairing α, ∑ i : p.Fixed,
    pairProduct k C p * (-m' i.val) * vectorTerm d (slotFactor k m p) a i.val

/-- **The derivative of the mean of a word with slots** is a sum over the pairings with a marked
pair and over those with a marked unpaired slot. -/
theorem hasDerivAt_slotMoment (d : ℝ) (k : α ≃ Fin n) (a : SlotWord α) (ha : HasFreshSlots a)
    {C : ℝ → α → α → ℝ} {m : ℝ → α → ℝ} {C' : α → α → ℝ} {m' : α → ℝ} {x₀ : ℝ}
    (hC : ∀ i j, HasDerivAt (fun x => C x i j) (C' i j) x₀)
    (hm : ∀ i, HasDerivAt (fun x => m x i) (m' i) x₀) :
    HasDerivAt (fun x => slotMoment d k (C x) (m x) a)
      (sumMarkedPairs d k (C x₀) C' (m x₀) a + sumMarkedMeans d k (C x₀) (m x₀) m' a) x₀ := by
  classical
  unfold slotMoment sumMarkedPairs sumMarkedMeans
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro p _
  have hd (i : α) : HasDerivAt (fun x => pairFactor k (C x) p i)
      (if k i < k (p i) then C' i (p i) else 0) x₀ := by
    by_cases hi : k i < k (p i)
    · simpa [pairFactor, hi] using hC i (p i)
    · simpa [pairFactor, hi] using hasDerivAt_const x₀ (1 : ℝ)
  have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hd i)
  have ht := hasDerivAt_trace_means d k p hm a [] ha.1
      (by simpa using pairedF_renderSlots k (m x₀) p ha)
  simp only [List.nil_append, ha.2.1] at ht
  refine (hprod.mul ht).congr_deriv ?_
  simp only [vectorTerm, smul_eq_mul, ← Finset.sum_mul, Finset.mul_sum]
  have hpSum :
      (∑ i : {i : α // k i < k (p i)}, (∏ j ∈ Finset.univ.erase i.val, pairFactor k (C x₀) p j) *
        C' i.val (p i.val)) =
        ∑ i, (∏ j ∈ Finset.univ.erase i, pairFactor k (C x₀) p j) *
          (if k i < k (p i) then C' i (p i) else 0) := by
    let f := fun i : α => (∏ j ∈ Finset.univ.erase i, pairFactor k (C x₀) p j) * C' i (p i)
    calc
      (∑ i : {i : α // k i < k (p i)}, f i.val) =
        ∑ i : α, if k i < k (p i) then f i else 0 :=
        sum_subtype_eq_sum_ite (P := fun i : α => k i < k (p i)) f
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : k i < k (p i) <;> simp [hi, f]

  have hmSum :
      (∑ i : p.Fixed, pairProduct k (C x₀) p * -m' i.val *
        unitMassTrace d (renderSlots a (Function.update (slotFactor k (m x₀) p) i.val
            (.site (.vec 1))))) =
        ∑ i : α, pairProduct k (C x₀) p * (if p i = i then -m' i *
          unitMassTrace d (renderSlots a (Function.update (slotFactor k (m x₀) p) i
              (.site (.vec 1)))) else 0) := by
    let f := fun i : α => pairProduct k (C x₀) p * -m' i *
      unitMassTrace d (renderSlots a (Function.update (slotFactor k (m x₀) p) i (.site (.vec 1))))
    calc
      (∑ i : p.Fixed, f i.val) =
          ∑ i ∈ (Finset.univ.subtype fun i : α => p i = i), f i.val := by
        apply Finset.sum_congr ?_ fun _ _ => rfl
        ext i
        constructor
        · intro _
          exact Finset.mem_subtype.mpr (Finset.mem_univ i.val)
        · intro _
          exact Finset.mem_univ i
      _ = ∑ i, if p i = i then f i else 0 := by
        rw [Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : p i = i <;> simp [hi, f, mul_assoc]
  rw [hpSum, hmSum]

  rfl

end

end QED.FourLoop.GroupV.Word

end
