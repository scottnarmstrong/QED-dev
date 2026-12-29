/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedRuns
public import QED.FourLoop.LineTrace.PackedLabelWords
public import QED.FourLoop.LineTrace.Like

/-! # The sum over a host

The sources of a host are stored registers: the last registers of its words, the lists for its
products, and the stored target. The parts of the sum only shift the keys and multiply by
polynomials. `hparts` follows them on formal sums: a register is a list of sources, each with a
shift of the keys and a polynomial in the dimension minus 4.

* `hparts_spec`: **a stored register is the sum that `hparts` gives**;
* `host_zero`: if the last register is empty, the sum of the sources is zero, each label with its
  exponents. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.LineTrace (polyAt polyAt_nil polyAt_cons addP mulP polyAt_addP polyAt_mulP eqP
    polyAt_eqP)

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Blk)
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.grade
    PackedTest.bd PackedTest.offs PackedTest.high

/-! ### The run on formal sums -/

/-- A term of a formal sum: the register, the shift of its keys, the polynomial in the dimension
minus 4. -/
abbrev HT := ℕ × ℕ × List ℤ
/-- The polynomial `p - r` of a term of the program. -/
def polyL (p r : ℕ) : List ℤ :=
  [((p % 2 ^ 31 : ℕ) : ℤ) - (r % 2 ^ 31 : ℕ),
      ((p / 2 ^ 31 % 2 ^ 31 : ℕ) : ℤ) - (r / 2 ^ 31 % 2 ^ 31 : ℕ),
    ((p / 2 ^ 62 : ℕ) : ℤ) - (r / 2 ^ 62 : ℕ)]
/-- One term of a step: only shifts of the keys are allowed. -/
def hterm (L : List (List HT)) (p r : ℕ) (i : PackedTest.Ins) (j : ℕ) : Option (List HT) :=
    match i with
  | .mon mask val dn s => if mask = 0 ∧ val = 0 ∧ dn = 0 then
      some ((L.getD j []).map fun t => (t.1, t.2.1 + s, mulP (polyL p r) t.2.2)) else none
  | _ => none
/-- The sum of a step. -/
def hsum (L : List (List HT)) : PackedTest.Sum → Option (List HT)
  | .nil => some []
  | .cons p r i j tl => (hterm L p r i j).bind fun a => (hsum L tl).map (a ++ ·)
/-- The steps of a part. -/
def hprog : PackedTest.LP → List (List HT) → Option (List (List HT))
  | .nil, L => some L
  | .st _ _ _ _ s _ tl, L => (hsum L s).bind fun a => hprog tl (a :: L)
  | .rel _ _ _, _ => none
/-- The first registers of a part. -/
def hstart (S : List (ℕ × List HT)) : List ℕ → Option (List (List HT))
  | [] => some []
  | r :: l => (S.lookup r).bind fun a => (hstart S l).map (a :: ·)
/-- **The run on formal sums, through the parts.** -/
def hparts : List Part → List (ℕ × List HT) → Option (List (ℕ × List HT))
  | [], S => some S
  | p :: l, S => (hstart S p.start).bind fun R => if p.N ≤ 2 ^ PackedTest.K then (hprog p.prog
        R).bind fun R' =>
      hparts l ((p.first :: p.ends).map (fun x => (x.2, R'.getD x.1 [])) ++ S) else none

/-! ### What the formal sums mean -/

/-- The polynomial with the coefficients `c`. -/
noncomputable def polX (c : List ℤ) : ℤ[X] := polyAt c Polynomial.X
/-- The state `S` with shifted keys. -/
noncomputable def shiftS (s : ℕ) (S : St) : St := Finsupp.mapDomain (· + s) S
/-- The state of a formal sum of the states `f`. -/
noncomputable def comb (f : ℕ → St) (c : List HT) : St :=
    (c.map fun t => polX t.2.2 • shiftS t.2.1 (f t.1)).sum

theorem polX_polyL (p r : ℕ) : polX (polyL p r) = dif p r := by
  simp only [polX, polyL, polyAt_cons, polyAt_nil, dif, fac]
  rw [← Polynomial.C_eq_intCast, ← Polynomial.C_eq_intCast, ← Polynomial.C_eq_intCast, Int.cast_id,
      Int.cast_id, Int.cast_id,
    C_sub, C_sub, C_sub]
  ring
theorem polX_mul (a b : List ℤ) : polX (mulP a b) = polX a * polX b := polyAt_mulP Polynomial.X a b
theorem shiftS_smul (s : ℕ) (f : ℤ[X]) (S : St) : shiftS s (f • S) = f • shiftS s S :=
    Finsupp.mapDomain_smul f S
theorem shiftS_add (s : ℕ) (S T : St) : shiftS s (S + T) = shiftS s S + shiftS s T :=
    Finsupp.mapDomain_add
theorem shiftS_shift (s s' : ℕ) (S : St) : shiftS s (shiftS s' S) = shiftS (s' + s) S := by
  rw [shiftS, shiftS, shiftS, ← Finsupp.mapDomain_comp]
  exact congrArg (fun f => Finsupp.mapDomain f S) (funext fun k => Nat.add_assoc k s' s)
theorem shiftS_zero (S : St) : shiftS 0 S = S := Finsupp.mapDomain_id
theorem insS_shift {g s : ℕ} (S : St) : insS g (.mon 0 0 0 s) S = shiftS s S := by
  induction S using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Finsupp.mapDomain_zero.symm
  | add S T hS hT => rw [map_add, hS, hT, shiftS_add]
  | single k f =>
    have h := mT_single ⟨1, 0, 0, 0, s, 0⟩ k f
    rw [ite_eq_left takes_all, move_up'] at h
    rw [shiftS, Finsupp.mapDomain_single]; exact h
theorem comb_shift (f : ℕ → St) (c : List HT) (a : List ℤ) (s : ℕ) :
    comb f (c.map fun t => (t.1, t.2.1 + s, mulP a t.2.2)) = polX a • shiftS s (comb f c) := by
  induction c with
  | nil => rw [List.map_nil, comb, List.map_nil, List.sum_nil, shiftS, Finsupp.mapDomain_zero,
        smul_zero]
  | cons t c ih =>
    have h : comb f (t :: c) = polX t.2.2 • shiftS t.2.1 (f t.1) + comb f c := by
      rw [comb, List.map_cons, List.sum_cons]
      rfl
    rw [List.map_cons, comb, List.map_cons, List.sum_cons, ← comb, ih, h, shiftS_add, smul_add,
        shiftS_smul, shiftS_shift, polX_mul,
      mul_smul]
theorem comb_append (f : ℕ → St) (a b : List HT) : comb f (a ++ b) = comb f a + comb f b := by
  rw [comb, List.map_append, List.sum_append]; rfl

/-- The registers have the values of the formal sums. -/
def AllH (f : ℕ → St) (R : List (List HT)) (L : List St) : Prop := ∀ i, L.getD i 0 =
    comb f (R.getD i [])

theorem hsum_spec {f : ℕ → St} {R : List (List HT)} {L : List St} (h : AllH f R L) {g : ℕ}
    {s : PackedTest.Sum} {a : List HT}
    (ha : hsum R s = some a) : sval insS g L s = comb f a := by
  induction s generalizing a with
  | nil => obtain rfl := Option.some.inj ha; rfl
  | cons p r i j tl ih =>
    obtain ⟨b, hb, ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp ha
    cases i with
    | mon mask val dn s =>
      simp only [hterm] at hb
      split_ifs at hb with h0
      obtain ⟨rfl, rfl, rfl⟩ := h0
      obtain rfl := Option.some.inj hb
      rw [sval, ih hc, comb_append, comb_shift, polX_polyL, h j, insS_shift]
    | _ => cases hb
theorem hprog_spec {f : ℕ → St} {l : PackedTest.LP} {R R' : List (List HT)} {L : List St}
    (h : AllH f R L) (hR : hprog l R = some R') :
    AllH f R' (valsL insS l L) := by
  induction l generalizing R L with
  | nil => obtain rfl := Option.some.inj hR; exact h
  | rel i m tl ih => cases hR
  | st g b D n s hn tl ih =>
    obtain ⟨a, ha, hR⟩ := Option.bind_eq_some_iff.mp hR
    refine ih (fun i => ?_) hR
    cases i with
    | zero => exact hsum_spec h ha
    | succ i => exact h i

/-- The state of the register `r`. -/
noncomputable def Table.st (T : Table) (r : ℕ) : St := PackedSound.st (T.reg r).2.2
/-- A register can be used in the packed test. -/
def Table.Fine (T : Table) (r : ℕ) : Prop := (T.reg r).1 < 30 ∧ (T.reg r).2.1 < 7 ∧ ∃ M,
    StOk M (2 ^ (T.reg r).1) (T.reg r).2.1 (T.reg r).2.2
/-- Each register of the list has the value of its formal sum. -/
def KnownH (T : Table) (S : List (ℕ × List HT)) : Prop := ∀ x ∈ S, T.Fine x.1 ∧ T.st x.1 =
    comb T.st x.2

theorem hstart_spec {T : Table} {S : List (ℕ × List HT)} (h : KnownH T S) {l : List ℕ}
    {R : List (List HT)}
    (hR : hstart S l = some R) : EnvFrom (envOf T l) ∧ AllH T.st R (sts (envOf T l)) := by
  induction l generalizing R with
  | nil => obtain rfl := Option.some.inj hR; exact ⟨trivial, fun i => rfl⟩
  | cons r l ih =>
    obtain ⟨a, ha, hR⟩ := Option.bind_eq_some_iff.mp hR
    obtain ⟨R', hR', rfl⟩ := Option.map_eq_some_iff.mp hR
    obtain ⟨l1, l2, hS, -⟩ := List.lookup_eq_some_iff.mp ha
    obtain ⟨h1, h2⟩ := h (r, a) (by simp [hS])
    obtain ⟨h3, h4⟩ := ih hR'
    refine ⟨⟨h1, h3⟩, fun i => ?_⟩
    cases i with
    | zero => exact h2
    | succ i => exact h4 i

/-- **The registers of accepted parts have the values of their formal sums.** -/
theorem hparts_spec {T : Table} {ps : List Part} (ht : Tested T ps) {S S' : List (ℕ × List HT)}
    (h : KnownH T S)
    (hw : hparts ps S = some S') : KnownH T S' := by
  induction ps generalizing S with
  | nil => obtain rfl := Option.some.inj hw; exact h
  | cons p l ih =>
    obtain ⟨R, hR, hw⟩ := Option.bind_eq_some_iff.mp hw
    split_ifs at hw with hN
    obtain ⟨R', hR', hw⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨h1, h2⟩ := hstart_spec h hR
    obtain ⟨hl, H⟩ := cif_true ht.1
    refine ih ht.2 (fun x hx => ?_) hw
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨h3, h4⟩ := (packed_layouts hN hl h1 H).at (endOf_at T hy)
      exact ⟨h3, h4.trans (hprog_spec h2 hR' y.1)⟩
    · exact h x hx

/-! ### The labels of a key -/

/-- The highest bits of the fourteen fields, and the bit before the ninth field. -/
def highs : ℕ := 2 ^ 42 + ((List.range 14).map fun i => 2 ^ (PackedTest.Lab.pos i + 4)).sum
/-- The exponents of a key are below 16, so that two of them can be added in the fields. -/
def Low (k : ℕ) : Prop := k &&& highs = 0

theorem mod_half {k b : ℕ} (h : k.testBit b = false) : k % 2 ^ (b + 1) < 2 ^ b := by
  have h1 : k / 2 ^ b % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h; omega
  rw [Nat.mod_pow_succ, h1, Nat.mul_zero, Nat.add_zero]
  exact Nat.mod_lt _ (by positivity)
theorem Low.bit {k b : ℕ} (h : Low k) (hb : highs.testBit b = true) : k.testBit b = false := by
  have h1 : (k &&& highs).testBit b = false := by rw [h]; exact Nat.zero_testBit b
  rwa [Nat.testBit_land, hb, Bool.and_true] at h1
/-- The field `i` of a sum. -/
theorem field_add {k s : ℕ} (hk : Low k) (hs : Low s) {i : ℕ} (hi : i < 14) :
    (k + s) / 2 ^ PackedTest.Lab.pos i % 32 = k / 2 ^ PackedTest.Lab.pos i % 32 +
        s / 2 ^ PackedTest.Lab.pos i % 32 := by
  have h1 : ∀ i < 14, highs.testBit (PackedTest.Lab.pos i + 4) = true ∧
      (PackedTest.Lab.pos i = 0 ∨ highs.testBit (PackedTest.Lab.pos i - 1) = true) :=
      by decide +kernel
  obtain ⟨h2, h3⟩ := h1 i hi
  set p := PackedTest.Lab.pos i
  have h4 {x : ℕ} (hx : Low x) : x / 2 ^ p % 32 < 16 := by
    have : (x / 2 ^ p).testBit 4 = false := by
      rw [Nat.testBit_div_two_pow, Nat.add_comm]
      exact hx.bit h2
    exact mod_half this
  have h5 : k % 2 ^ p + s % 2 ^ p < 2 ^ p := by
    rcases h3 with h3 | h3
    · rw [h3, pow_zero, Nat.mod_one, Nat.mod_one]; exact Nat.zero_lt_one
    · obtain ⟨b, hb⟩ : ∃ b, p = b + 1 := by
        rcases Nat.eq_zero_or_pos p with h0 | h0
        · rw [h0] at h3; exact absurd h3 (by decide +kernel)
        · exact ⟨p - 1, by omega⟩
      rw [hb, Nat.add_sub_cancel] at h3
      have h6 := mod_half (hk.bit h3)
      have h7 := mod_half (hs.bit h3)
      rw [hb, pow_succ] at *
      omega
  rw [Nat.add_div_eq_of_add_mod_lt h5]
  have := h4 hk
  have := h4 hs
  omega

section Read
variable {K : Type*} [CommRing K] (x : K) (z : ℕ → Kˣ)

/-- The monomial of the labels `z` with the exponents in a key. -/
def exps (k : ℕ) : Kˣ := ∏ i ∈ range 14, z i ^ (k / 2 ^ PackedTest.Lab.pos i % 32)
theorem exps_add {k s : ℕ} (hk : Low k) (hs : Low s) : exps z (k + s) = exps z k * exps z s := by
  rw [exps, exps, exps, ← prod_mul_distrib]
  exact prod_congr rfl fun i hi => by rw [field_add hk hs (mem_range.mp hi), pow_add]
/-- **The value of a state with labels**: a record with the key `k` and the polynomial `f` stands
for `f` at `x`, the dimension minus 4, divided by the labels with the exponents in `k`. -/
noncomputable def rd (S : St) : K := Lf (eval₂RingHom (Int.castRingHom K) x) (fun k =>
    ((exps z k)⁻¹ : Kˣ)) S

variable {x z}
theorem rd_smul (c : List ℤ) (S : St) : rd x z (polX c • S) = polyAt c x * rd x z S := by
  rw [rd, Lf_smul, polX, QED.FourLoop.LineTrace.map_polyAt, coe_eval₂RingHom, eval₂_X]; rfl
theorem rd_shift {s : ℕ} (hs : Low s) {S : St} (h : Keyed Low S) : rd x z (shiftS s S) =
    ((exps z s)⁻¹ : Kˣ) * rd x z S := by
  have h1 : rd x z (shiftS s S) = Lf (eval₂RingHom (Int.castRingHom K) x) (fun k =>
      ((exps z (k + s))⁻¹ : Kˣ)) S := by
    rw [rd, shiftS]
    clear h
    induction S using Finsupp.induction_linear with
    | zero => rw [Finsupp.mapDomain_zero, map_zero, map_zero]
    | add S T hS hT => rw [Finsupp.mapDomain_add, map_add, map_add, hS, hT]
    | single k f => rw [Finsupp.mapDomain_single, Lf_single, Lf_single]
  rw [h1, rd, mul_comm, ← Lf_mul]
  exact Lf_congr _ fun k hk => by rw [exps_add z (h.at k hk) hs, mul_inv, Units.val_mul]
end Read

/-! ### Formal sums that are equal -/

/-- Neighbours with the same register and the same shift are added. -/
def glue : List HT → List HT
  | [] => []
  | t :: l => match glue l with
    | [] => [t]
    | t' :: l' => if t.1 = t'.1 ∧ t.2.1 = t'.2.1 then (t.1, t.2.1,
          addP t.2.2 t'.2.2) :: l' else t :: t' :: l'
/-- The same terms in the same order; the polynomials may have more zeros. -/
def sameH : List HT → List HT → Bool
  | [], [] => true
  | t :: l, t' :: l' => decide (t.1 = t'.1 ∧ t.2.1 = t'.2.1) && eqP t.2.2 t'.2.2 && sameH l l'
  | _, _ => false
/-- The sources with their factors: a register and a list of shifts with polynomials. -/
abbrev Sources := List (ℕ × List (ℕ × List ℤ))
def flat (gs : Sources) : List HT := gs.flatMap fun g => g.2.map fun y => (g.1, y.1, y.2)
/-- **The test of a sum over a host**: the last register `e` is the sum of the sources `gs`, which
are the registers `rs`. -/
def okHost (rs : List ℕ) (ps : List Part) (e : ℕ) (gs : Sources) : Bool :=
  match hparts ps (rs.map fun j => (j, [(j, 0, [1])])) with
  | some S => match S.lookup e with
    | some c => c.all (fun t => rs.contains t.1 && Nat.beq (t.2.1 &&& highs) 0) && sameH (glue c)
          (glue (flat gs))
    | none => false
  | none => false

section Sum
variable {K : Type*} [CommRing K] (x : K) (z : ℕ → Kˣ) (w : ℕ → K)
/-- The value of a formal sum. -/
def hval (c : List HT) : K := (c.map fun t => polyAt t.2.2 x * ((exps z t.2.1)⁻¹ : Kˣ) * w t.1).sum
variable {x z w}
theorem hval_cons (t : HT) (c : List HT) : hval x z w (t :: c) = polyAt t.2.2 x *
    ((exps z t.2.1)⁻¹ : Kˣ) * w t.1 + hval x z w c := by
  rw [hval, List.map_cons, List.sum_cons]; rfl
theorem hval_glue (c : List HT) : hval x z w (glue c) = hval x z w c := by
  induction c with
  | nil => rfl
  | cons t l ih =>
    rw [glue, hval_cons, ← ih]
    split
    · next h => rw [hval_cons, h]
    · next t' l' h =>
      rw [h]
      split_ifs with h1
      · rw [hval_cons, hval_cons, polyAt_addP, h1.1, h1.2]; ring
      · rw [hval_cons]
theorem hval_same {a b : List HT} (h : sameH a b = true) : hval x z w a = hval x z w b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons t b => cases h
  | cons t a ih => cases b with
    | nil => cases h
    | cons t' b =>
      rw [sameH, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [hval_cons, hval_cons, ih h.2, h.1.1.1, h.1.1.2, polyAt_eqP x h.1.2]
theorem hval_flat (gs : Sources) : hval x z w (flat gs) =
    (gs.map fun g => (g.2.map fun y => polyAt y.2 x * ((exps z y.1)⁻¹ : Kˣ)).sum * w g.1).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [flat, List.flatMap_cons, hval, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, ← ih, List.map_map,
      ← List.sum_map_mul_right]
    rfl
theorem rd_comb {f : ℕ → St} {c : List HT} (h : ∀ t ∈ c, Low t.2.1 ∧ Keyed Low (f t.1)) :
    rd x z (comb f c) = hval x z (fun j => rd x z (f j)) c := by
  induction c with
  | nil => rw [comb, List.map_nil, List.sum_nil, rd, map_zero]; rfl
  | cons t c ih =>
    have h1 : comb f (t :: c) = polX t.2.2 • shiftS t.2.1 (f t.1) + comb f c := by
      rw [comb, List.map_cons, List.sum_cons]
      rfl
    obtain ⟨h2, h3⟩ := h t List.mem_cons_self
    have h4 (a b : St) : rd x z (a + b) = rd x z a + rd x z b := map_add _ a b
    rw [h1, h4, ih fun t ht => h t (List.mem_cons_of_mem _ ht), rd_smul, rd_shift h2 h3, hval_cons,
        mul_assoc]

/-- **The sum over a host.** If the kernel has accepted the parts, their last register is empty and
the test `okHost` holds, then the sum of the sources with their factors is zero. -/
theorem host_zero {T : Table} {rs : List ℕ} (hr : ∀ j ∈ rs, T.Fine j ∧ Keyed Low (T.st j))
    {ps : List Part} (ht : Tested T ps)
    {e : ℕ} (he : (T.reg e).2.2 = .nil) {gs : Sources} (h : okHost rs ps e gs = true) :
    (gs.map fun g => (g.2.map fun y => polyAt y.2 x * ((exps z y.1)⁻¹ : Kˣ)).sum *
        rd x z (T.st g.1)).sum = 0 := by
  unfold okHost at h
  split at h
  · next S hS =>
    split at h
    · next c hc =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      have h3 : KnownH T (rs.map fun j => (j, [(j, 0, [1])])) := fun y hy => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        refine ⟨(hr j hj).1, ?_⟩
        have h4 : polX [1] = 1 := by simp [polX, polyAt_cons, polyAt_nil]
        rw [comb, List.map_singleton, List.sum_singleton, h4, one_smul, shiftS_zero]
      obtain ⟨l1, l2, h5, -⟩ := List.lookup_eq_some_iff.mp hc
      obtain ⟨_, h6⟩ := hparts_spec ht h3 hS (e, c) (by simp [h5])
      have h7 : T.st e = 0 := by rw [Table.st, he]; rfl
      rw [← hval_flat (w := fun j => rd x z (T.st j)), ← hval_glue, ← hval_same h2, hval_glue,
          ← rd_comb fun t ht => ?_]
      · change rd x z (comb T.st c) = 0
        rw [← show T.st e = comb T.st c from h6, h7]; exact map_zero _
      · obtain ⟨h8, h9⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1 t ht)
        exact ⟨Nat.eq_of_beq_eq_true h9, (hr t.1 (List.contains_iff_mem.mp h8)).2⟩
    · cases h
  · cases h
end Sum

/-! ### The registers of the sources -/

/-- The test of a source: a register of the packed test, with small exponents. -/
noncomputable def okReg (N : ℕ) (x : ℕ × ℕ × Blk) : Bool := PackedTest.good N x.1 x.2.1 x.2.2 &&
    PackedTest.clean N highs x.2.2
theorem okReg_spec {N : ℕ} {T : Table} {j : ℕ} (h : okReg N (T.reg j) = true) : T.Fine j ∧
    Keyed Low (T.st j) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨good_from h1, clean_spec (by decide +kernel) (good_spec h1).2.2.fits h2⟩
theorem okRegs_spec {N : ℕ} {T : Table} {rs : List ℕ} (h : (rs.all fun j => okReg N (T.reg j)) =
    true) :
    ∀ j ∈ rs, T.Fine j ∧ Keyed Low (T.st j) := fun j hj => okReg_spec (List.all_eq_true.mp h j hj)
end QED.FourLoop.LineTrace.PackedSound
