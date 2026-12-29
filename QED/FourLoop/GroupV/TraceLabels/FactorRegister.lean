/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostLists
public import QED.FourLoop.GroupV.TraceLabels.HostTerms

/-! # The register of a factor, from its run

The run of a factor gives a list of coefficients `T`: digits `k`, `c` for the exponents, and
polynomials in `d`. The kernel turns the list into the number of a register: the digits are the
fields of the keys, the polynomials get their values at `d - 4 = 2 ^ 31`.

* `okRun`: the test that the number `X` belongs to the list;
* `run_register`: **the register stands for the value of the run**, up to a monomial;
* `run_source`: a small table times such a register, as a source in the sum over a host. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.GroupV.Relations.MoveRowProof
open QED.FourLoop.LineTrace (listAt lab digitAt polyAt polyAt_nil polyAt_cons Lay Target Exps expo
    mono mono_add mono_single
  mono_zero runVar intM intM_cast shiftL scaleL sizeL sizeL_cons sizeL_addL sizeL_scaleL
      polyAt_scaleL polyAt_shiftL)
open QED.DimReg QED.DimReg.GaussCert
open QED.DimReg.FormalTrace hiding force
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point
open QED.FourLoop.TraceKernel (force)
namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Blk joined)
open PackedTest.Lab (pos)
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.bd

noncomputable section
/-! ### The test -/
/-- The digits of `c` at the places of `J`, with the sum of the digits. -/
def walkK (J : List ℕ) : ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool) (fun _ y s f => f y s)
    (fun p _ ih c y s f => force (Nat.mod c 16) fun e => force (Nat.add y (Nat.mul e p)) fun y =>
      force (Nat.add s e) fun s => force (Nat.div c 16) fun c => ih c y s f) J
/-- The value of a polynomial in `d` at `d = 4 + 2 ^ 31`, the value of its absolute coefficients at
`5`, and its length. -/
def horK (M : ℕ) (c : List ℤ) : (ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => (ℕ → ℕ → ℕ → Bool) → Bool) (fun f => f 0 0 0)
    (fun a _ ih f => ih fun r t n => force (Nat.add (intM M a) (Nat.mul 2147483652 r)) fun r =>
      force (Nat.add (Int.natAbs a) (Nat.mul 5 t)) fun t => force (Nat.succ n) fun n => f r t n) c
/-- The lanes of the terms `es` with the key `y` and the digit sum `s`, in front of a list. -/
def rowR (M E : ℕ) (J : List ℕ) (es : List (ℕ × List ℤ)) (y s : ℕ) : List ℕ → (List ℕ → Bool) →
    Bool :=
  List.rec (motive := fun _ => List ℕ → (List ℕ → Bool) → Bool) (fun acc f => f acc)
    (fun e _ ih acc f => walkK J e.1 y s fun y s => horK M e.2 fun r t n =>
      Bool.rec (motive := fun _ => Bool) false (force (Nat.pow 2 (Nat.sub E s)) fun w =>
        Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
          (force (Nat.add (Nat.mul y M) (Nat.mod (Nat.mul w r) M)) fun x => ih (x :: acc) f)
          (Nat.ble n 7)) (Nat.ble (Nat.mul w t) 536870912)) (Nat.ble s E)) es
/-- The lanes of all terms, in front of a list. -/
def partR (M E : ℕ) (K J : List ℕ) (T : Target) (f : List ℕ → Bool) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) f (fun g _ ih acc => walkK K g.1 0 0 fun y s =>
    rowR M E J g.2 y s acc fun acc => TraceKernel.step (ih acc)) T
/-- **The test**: `X` has the lanes of the terms of `T`. The digits of the keys have the places `K`,
the other digits the places `J`; `2 ^ E` is the factor of a term with the digits `0`. -/
def okRun (E : ℕ) (K J : List ℕ) (T : Target) (X : ℕ) : Bool := force (2 ^ 217) fun M =>
  partR M E K J T (fun l => Bool.rec (motive := fun _ => Bool) false (Nat.beq (joined l 296) X)
    (Nat.ble l.length 8388608)) []

/-! ### What the test computes -/
/-- The digits at their places. -/
def kw : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: J, c => c % 16 * p + kw J (c / 16)
/-- The sum of the digits. -/
def sd : List ℕ → ℕ → ℕ
  | [], _ => 0
  | _ :: J, c => c % 16 + sd J (c / 16)
/-- The value at `4 + 2 ^ 31` modulo `M`. -/
def hv (M : ℕ) : List ℤ → ℕ
  | [] => 0
  | a :: c => intM M a + 2147483652 * hv M c
/-- The value of the absolute coefficients at `5`. -/
def h5 : List ℤ → ℕ
  | [] => 0
  | a :: c => a.natAbs + 5 * h5 c
/-- The lane of the term `e` in the group `k`. -/
def laneR (M E : ℕ) (K J : List ℕ) (k : ℕ) (e : ℕ × List ℤ) : ℕ :=
  (kw K k + kw J e.1) * M + 2 ^ (E - (sd K k + sd J e.1)) * hv M e.2 % M
/-- The conditions for the term `e` in the group `k`. -/
def FitR (E : ℕ) (K J : List ℕ) (k : ℕ) (e : ℕ × List ℤ) : Prop :=
  sd K k + sd J e.1 ≤ E ∧ 2 ^ (E - (sd K k + sd J e.1)) * h5 e.2 ≤ 2 ^ 29 ∧ e.2.length ≤ 7

/-- `force` does not change the value. -/
theorem force_eq' {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl
/-- What `walkK` hands on: the key and the sum of the digits. -/
theorem walkK_eq (J : List ℕ) (c y s : ℕ) (f : ℕ → ℕ → Bool) : walkK J c y s f =
    f (y + kw J c) (s + sd J c) := by
  induction J generalizing c y s with
  | nil => rfl
  | cons p J ih =>
    change force _ _ = _
    simp only [force_eq']
    refine (ih _ _ _).trans ?_
    change f (y + c % 16 * p + kw J (c / 16)) (s + c % 16 + sd J (c / 16)) = _
    rw [add_assoc, add_assoc]; rfl
/-- What `horK` hands on: the value, the bound and the length. -/
theorem horK_eq (M : ℕ) (c : List ℤ) (f : ℕ → ℕ → ℕ → Bool) : horK M c f =
    f (hv M c) (h5 c) c.length := by
  induction c generalizing f with
  | nil => rfl
  | cons a c ih =>
    refine (ih _).trans ?_
    simp only [force_eq']; rfl
/-- A test that ends with `false` if `b` fails is `b` and the rest. -/
theorem rec_true {b c : Bool} (h : (Bool.rec (motive := fun _ => Bool) false c b : Bool) = true) : b
    = true ∧ c = true := by
  cases b with
  | false => exact absurd h Bool.false_ne_true
  | true => exact ⟨rfl, h⟩
/-- The terms of a group fit, and the rest of the test gets their lanes. -/
theorem rowR_eq {M E : ℕ} {K J : List ℕ} {k : ℕ} {es : List (ℕ × List ℤ)} {acc : List ℕ}
    {f : List ℕ → Bool}
    (h : rowR M E J es (kw K k) (sd K k) acc f = true) :
    (∀ e ∈ es, FitR E K J k e) ∧ f ((es.map (laneR M E K J k)).reverse ++ acc) = true := by
  induction es generalizing acc with
  | nil => exact ⟨fun _ h => absurd h List.not_mem_nil, h⟩
  | cons e es ih =>
    have h := (walkK_eq _ _ _ _ _).symm.trans h
    have h := (horK_eq _ _ _).symm.trans h
    obtain ⟨h1, h⟩ := rec_true h
    rw [force_eq'] at h
    obtain ⟨h2, h⟩ := rec_true h
    obtain ⟨h3, h⟩ := rec_true h
    rw [force_eq'] at h
    obtain ⟨h4, h5⟩ := ih h
    refine ⟨List.forall_mem_cons.mpr ⟨⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2,
        Nat.le_of_ble_eq_true h3⟩, h4⟩, ?_⟩
    rw [List.map_cons, List.reverse_cons, List.append_assoc]
    exact h5
/-- All terms fit, and the rest of the test gets all lanes. -/
theorem partR_eq {M E : ℕ} {K J : List ℕ} {T : Target} {f : List ℕ → Bool} {acc : List ℕ}
    (h : partR M E K J T f acc = true) : (∀ g ∈ T, ∀ e ∈ g.2, FitR E K J g.1 e) ∧
      f ((T.flatMap fun g => g.2.map (laneR M E K J g.1)).reverse ++ acc) = true := by
  induction T generalizing acc with
  | nil => exact ⟨fun _ h => absurd h List.not_mem_nil, h⟩
  | cons g T ih =>
    have h := (walkK_eq _ _ _ _ _).symm.trans h
    simp only [zero_add] at h
    obtain ⟨h1, h⟩ := rowR_eq h
    obtain ⟨h2, h⟩ := ih h
    refine ⟨List.forall_mem_cons.mpr ⟨h1, h2⟩, ?_⟩
    rw [List.flatMap_cons, List.reverse_append, List.append_assoc]
    exact h
/-- All lanes of a list of coefficients. -/
def lanesR (E : ℕ) (K J : List ℕ) (T : Target) : List ℕ :=
    (T.flatMap fun g => g.2.map (laneR (2 ^ 217) E K J g.1)).reverse
/-- What the test says: all terms fit, and `X` consists of their lanes. -/
theorem okRun_eq {E : ℕ} {K J : List ℕ} {T : Target} {X : ℕ} (h : okRun E K J T X = true) :
    (∀ g ∈ T, ∀ e ∈ g.2, FitR E K J g.1 e) ∧ X = packL 296 (lanesR E K J T) := by
  rw [okRun, force_eq'] at h
  obtain ⟨h1, h⟩ := partR_eq h
  obtain ⟨h2, h⟩ := rec_true h
  rw [List.append_nil] at h2 h
  exact ⟨h1, by rw [← Nat.beq_eq.mp h, joined_eq (Nat.le_of_ble_eq_true h2)]; rfl⟩

/-! ### The records of the lanes -/
/-- A list of numbers one after the other, as a sum over the places. -/
theorem packL_pack (s : ℕ) (L : List ℕ) : packL s L = pack s L.length fun i => L.getD i 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change x + packL s L * 2 ^ s = _
    rw [ih, pack, pack, List.length_cons, sum_range_succ', mul_zero, pow_zero, mul_one,
        List.getD_cons_zero, add_comm, sum_mul]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) rfl
    rw [List.getD_cons_succ, mul_assoc, ← pow_add, Nat.mul_succ]
/-- The records of a register that consists of the lanes `L`. -/
theorem st_lanes {L : List ℕ} (h : ∀ x ∈ L, x < 2 ^ PackedTest.w) (n : ℕ) :
    st (.cons 0 n (packL PackedTest.w L) .nil) = (L.map (rec1 0)).sum := by
  have hw : ∀ i < L.length, L.getD i 0 < 2 ^ PackedTest.w := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  have hlt : packL PackedTest.w L < 2 ^ (PackedTest.w * L.length) := by
    rw [packL_pack]
    exact pack_lt _ _ _ hw
  have h1 : ∀ i ∈ range L.length, rec1 0 (lane (packL PackedTest.w L) i) = rec1 0 (L.getD i 0) :=
      fun i hi => by
    rw [packL_pack, lane, digit_pack _ _ _ hw, ite_eq_left (mem_range.mp hi)]
  generalize packL PackedTest.w L = X at hlt h1 ⊢
  rw [st_one, arr, laneSum_eq (rec1_zero 0) hlt, sum_congr rfl h1]
  exact sum_getD _ _

/-- The size of a polynomial in `d - 4` is at most the value of the absolute coefficients at `5`. -/
theorem size_shiftL (c : List ℤ) : sizeL (shiftL c) ≤ h5 c := by
  induction c with
  | nil => exact Nat.zero_le _
  | cons a c ih =>
    have h1 := sizeL_addL [a] (LineTrace.addL (0 :: shiftL c) (scaleL 4 (shiftL c)))
    have h2 := sizeL_addL (0 :: shiftL c) (scaleL 4 (shiftL c))
    have h3 : sizeL [a] = a.natAbs := by rw [sizeL_cons]; rfl
    have h4 : sizeL (0 :: shiftL c) = sizeL (shiftL c) := by rw [sizeL_cons]; exact Nat.zero_add _
    have h6 : sizeL (scaleL 4 (shiftL c)) = 4 * sizeL (shiftL c) := sizeL_scaleL 4 _
    rw [shiftL, h5]
    omega
/-- The length of a sum of two polynomials. -/
theorem length_addL (a b : List ℤ) : (LineTrace.addL a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => rw [LineTrace.addL]; simp
  | cons x a ih =>
    cases b with
    | nil => rw [LineTrace.addL]; exacts [by simp, fun h => absurd h (List.cons_ne_nil _ _)]
    | cons y b => rw [LineTrace.addL, List.length_cons, ih]; simp only [List.length_cons]; omega
/-- In `d - 4` a polynomial is not longer than in `d`. -/
theorem length_shiftL (c : List ℤ) : (shiftL c).length ≤ c.length := by
  induction c with
  | nil => exact le_rfl
  | cons a c ih =>
    have h1 : (scaleL 4 (shiftL c)).length = (shiftL c).length := List.length_map _
    rw [shiftL, length_addL, length_addL, h1]
    simp only [List.length_cons, List.length_nil]; omega
/-- No coefficient is larger than the size. -/
theorem natAbs_le_size {c : List ℤ} {a : ℤ} (h : a ∈ c) : a.natAbs ≤ sizeL c := List.single_le_sum
    (fun _ _ => Nat.zero_le _) _
  (List.mem_map_of_mem h)
/-- `atB` is the value at `2 ^ 31`. -/
theorem atB_eq (c : List ℤ) : atB c = polyAt c (2147483648 : ℤ) := by
  induction c with
  | nil => rfl
  | cons a c ih => rw [atB, ih, polyAt_cons]; rfl
/-- `hv` is the value at `4 + 2 ^ 31` modulo `M`. -/
theorem hv_cast {M : ℕ} (hM : 0 < M) (c : List ℤ) : ((hv M c : ℕ) : ZMod M) =
    ((polyAt c (2147483652 : ℤ) : ℤ) : ZMod M) := by
  induction c with
  | nil => rw [hv, polyAt_nil, Nat.cast_zero, Int.cast_zero]
  | cons a c ih =>
    rw [hv, polyAt_cons, Nat.cast_add, Nat.cast_mul, ih, intM_cast hM, Int.cast_add, Int.cast_mul,
        Int.cast_id, Nat.cast_ofNat, Int.cast_ofNat]
/-- The value part of a lane belongs to the polynomial in `d - 4`. -/
theorem value_mod {M : ℕ} (hM : 0 < M) (c : List ℤ) (n : ℕ) : 2 ^ n * hv M c % M =
    (atB (scaleL (2 ^ n) (shiftL c)) % (M : ℤ)).toNat := by
  have h2 := Int.emod_nonneg (atB (scaleL (2 ^ n) (shiftL c))) (Int.natCast_ne_zero.mpr hM.ne')
  have h5 : (2147483648 : ℤ) + 4 = 2147483652 := by norm_num
  have h3 : ((2 ^ n * hv M c : ℕ) : ZMod M) = ((atB (scaleL (2 ^ n) (shiftL c)) : ℤ) : ZMod M) := by
    rw [atB_eq, polyAt_scaleL, polyAt_shiftL, h5, Nat.cast_mul, hv_cast hM, Int.cast_id,
        Int.cast_mul]
    push_cast; rfl
  have h4 := (ZMod.intCast_eq_intCast_iff _ _ _).mp ((Int.cast_natCast _).trans h3)
  refine Int.natCast_inj.mp ?_
  rw [Int.toNat_of_nonneg h2, Int.natCast_mod]
  exact h4
/-- The value part of a lane, for lanes with 217 bits for the value. -/
theorem value_lane (c : List ℤ) (n : ℕ) : 2 ^ n * hv (2 ^ 217) c % 2 ^ 217 =
    (atB (scaleL (2 ^ n) (shiftL c)) % 2 ^ 217).toNat := by
  have h := value_mod (M := 2 ^ 217) (Nat.pow_pos two_pos) c n
  rwa [Nat.cast_pow, Nat.cast_ofNat] at h

/-- The record of a lane with the fields `g`. -/
theorem rec1_fields {g : ℕ → ℕ} (hg : ∀ i, g i < 16) {c : List ℤ} (hl : c.length ≤ 7) (hc : ∀ a ∈ c,
    a.natAbs ≤ 2 ^ 29) :
    keyOf g * 2 ^ PackedTest.V + (atB c % 2 ^ 217).toNat < 2 ^ PackedTest.w ∧
      rec1 0 (keyOf g * 2 ^ PackedTest.V + (atB c % 2 ^ 217).toNat) = .single (keyOf g) (polX c) :=
          by
  have hv := lane_part c
  constructor
  · refine mk_lt ?_ hv
    have h1 : keyOf g ≤ keyOf fun _ => 15 := sum_le_sum fun j _ => Nat.mul_le_mul_right _
        (Nat.le_of_lt_succ (hg j))
    exact h1.trans_lt (by rw [show PackedTest.K = 79 by unfold PackedTest.K; rfl]; decide +kernel)
  · rw [rec1, pv, value_mk hv, key_mk hv, add_zero, dec_lane (bdd_polX hl hc) (by norm_num)]

/-! ### Digits and monomials -/
/-- The places of variables in the key. -/
def placesOf (J : List (ℕ × ℕ)) : List ℕ := J.map fun e => 2 ^ pos (e.1 - 1)
section Mono
variable {R : Type*} [CommRing R] (two : Rˣ) (z : ℕ → Rˣ)
/-- The monomial of a key with the fields `g`. -/
theorem exps_keyOf {g : ℕ → ℕ} (hg : ∀ i, g i < 16) : exps z (keyOf g) = ∏ i ∈ range 14,
    z i ^ g i := by
  rw [exps]
  exact prod_congr rfl fun i hi => by rw [(keyOf_fields hg).1 i (mem_range.mp hi)]
/-- One more field in a key. -/
theorem keyOf_update {g : ℕ → ℕ} {i : ℕ} (hi : i < 14) (h0 : g i = 0) (e : ℕ) :
    keyOf (Function.update g i e) = e * 2 ^ pos i + keyOf g := by
  have h1 (f : ℕ → ℕ) : keyOf f = f i * 2 ^ pos i + ∑ j ∈ range 14 \ {i}, f j * 2 ^ pos j := by
    rw [keyOf, ← sum_sdiff (singleton_subset_iff.mpr (mem_range.mpr hi)), sum_singleton, add_comm]
  rw [h1, h1 g, Function.update_self, h0, zero_mul, zero_add]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne]
  exact fun e => (mem_sdiff.mp hj).2 (mem_singleton.mpr e)
/-- One more factor in a monomial. -/
theorem prod_update {g : ℕ → ℕ} {i : ℕ} (hi : i < 14) (h0 : g i = 0) (e : ℕ) :
    ∏ j ∈ range 14, z j ^ Function.update g i e j = z i ^ e * ∏ j ∈ range 14, z j ^ g j := by
  have h1 (f : ℕ → ℕ) : ∏ j ∈ range 14, z j ^ f j = z i ^ f i * ∏ j ∈ range 14 \ {i}, z j ^ f j :=
      by
    rw [← prod_sdiff (singleton_subset_iff.mpr (mem_range.mpr hi)), prod_singleton, mul_comm]
  rw [h1, h1 g, Function.update_self, h0, pow_zero, one_mul]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne]
  exact fun e => (mem_sdiff.mp hj).2 (mem_singleton.mpr e)
/-- **The digits of a key as fields**, and the monomial of the exponents. -/
theorem digits_key {J : List (ℕ × ℕ)} (hn : (J.map fun e => e.1 - 1).Nodup)
    (hl : ∀ i ∈ J.map fun e => e.1 - 1, i < 14) (k : ℕ) :
    ∃ g : ℕ → ℕ, (∀ i, g i < 16) ∧ (∀ i, i ∉ J.map (fun e => e.1 - 1) → g i = 0) ∧
        kw (placesOf J) k = keyOf g ∧
      two ^ sd (placesOf J) k * mono (runVar two z) (expo J k) * ∏ i ∈ range 14, z i ^ g i =
        two ^ (J.map Prod.snd).sum * (J.map fun e => z (e.1 - 1) ^ e.2).prod := by
  induction J generalizing k with
  | nil =>
    refine ⟨fun _ => 0, fun _ => by norm_num, fun _ _ => rfl, ?_, ?_⟩
    · rw [keyOf]; simp [placesOf, kw]
    · simp [placesOf, sd, expo, mono_zero]
  | cons e J ih =>
    obtain ⟨j, l⟩ := e
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.map_cons, List.forall_mem_cons] at hl
    obtain ⟨g, h1, h2, h3, h4⟩ := ih hn.2 hl.2 (k / 16)
    have h0 := h2 _ hn.1
    refine ⟨Function.update g (j - 1) (k % 16), fun i => ?_, fun i hi => ?_, ?_, ?_⟩
    · by_cases h : i = j - 1
      · rw [h, Function.update_self]; exact Nat.mod_lt _ (by norm_num)
      · rw [Function.update_of_ne h]; exact h1 i
    · rw [List.map_cons, List.mem_cons, not_or] at hi
      rw [Function.update_of_ne hi.1]; exact h2 i hi.2
    · rw [keyOf_update hl.1 h0, ← h3]; rfl
    · have h5 : sd (placesOf ((j, l) :: J)) k = k % 16 + sd (placesOf J) (k / 16) := rfl
      have h6 : runVar two z j ^ ((k % 16 : ℕ) - l : ℤ) * (two ^ (k % 16) * z (j - 1) ^ (k % 16)) =
          two ^ l * z (j - 1) ^ l := by
        rw [runVar, ← mul_inv, ← mul_pow, ← mul_pow, inv_zpow', ← zpow_natCast,
            ← zpow_natCast (two * z (j - 1)) l, ← zpow_add]
        congr 1; ring
      rw [prod_update z hl.1 h0, h5, expo, mono_add, mono_single, List.map_cons, List.sum_cons,
          List.map_cons, List.prod_cons,
        pow_add, pow_add]
      calc _ = runVar two z j ^ ((k % 16 : ℕ) - l : ℤ) * (two ^ (k % 16) * z (j - 1) ^ (k % 16)) *
            (two ^ sd (placesOf J) (k / 16) * mono (runVar two z) (expo J (k / 16)) *
                ∏ i ∈ range 14, z i ^ g i) := by
              simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = _ := by rw [h6, h4]; simp only [mul_assoc, mul_left_comm]
end Mono

/-! ### The register of a run -/
/-- The variables of the numbers, with their bounds. -/
def restOf (L : Lay) : List (ℕ × ℕ) := L.P.map fun p => (p.1, p.2.1)
/-- The bound of the variable `i + 1` in a layout. -/
def lows (L : Lay) (i : ℕ) : ℕ := ((L.K ++ restOf L).map fun e => if e.1 - 1 =
    i then e.2 else 0).sum
/-- The variables of a layout are different from each other and among the first 14. -/
def okLay (L : Lay) : Prop := ((L.K ++ restOf L).map fun e => e.1 - 1).Nodup ∧
    ∀ i ∈ (L.K ++ restOf L).map fun e => e.1 - 1, i < 14
instance (L : Lay) : Decidable (okLay L) := inferInstanceAs (Decidable (_ ∧ _))
/-- The monomial of the bounds of a layout. -/
theorem prod_lows {R : Type*} [CommRing R] (z : ℕ → Rˣ) {J : List (ℕ × ℕ)}
    (hl : ∀ i ∈ J.map fun e => e.1 - 1, i < 14) :
    ((List.range 14).map fun i => z i ^ (J.map fun e => if e.1 - 1 = i then e.2 else 0).sum).prod =
        (J.map fun e => z (e.1 - 1) ^ e.2).prod := by
  have h0 (f : ℕ → Rˣ) (n : ℕ) : ((List.range n).map f).prod = ∏ i ∈ range n, f i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih,
          prod_range_succ]; simp
  rw [h0]
  induction J with
  | nil => simp
  | cons e J ih =>
    rw [List.map_cons, List.forall_mem_cons] at hl
    rw [List.map_cons, List.prod_cons, ← ih hl.2]
    simp only [List.map_cons, List.sum_cons, pow_add, prod_mul_distrib]
    congr 1
    rw [prod_eq_single (e.1 - 1)]
    · rw [ite_eq_left rfl]
    · intro i _ hi; rw [ite_eq_right (Ne.symm hi), pow_zero]
    · intro h; exact absurd (mem_range.mpr hl.1) h
/-- The value of the lane of a term. -/
theorem rd_lane {R : Type*} [CommRing R] (two : Rˣ) (h2 : (two : R) = 2) (z : ℕ → Rˣ) {L : Lay}
    (hL : okLay L) {E k : ℕ} {e : ℕ × List ℤ}
    (hE : L.low ≤ E) (h : FitR E (placesOf L.K) (placesOf (restOf L)) k e) (x : R) :
    laneR (2 ^ 217) E (placesOf L.K) (placesOf (restOf L)) k e < 2 ^ PackedTest.w ∧
    ∃ g : ℕ → ℕ, (∀ i, g i < 16) ∧ ∃ c,
        rec1 0 (laneR (2 ^ 217) E (placesOf L.K) (placesOf (restOf L)) k e) = .single (keyOf g)
        (polX c) ∧
      (((L.K ++ restOf L).map fun e => z (e.1 - 1) ^ e.2).prod : Rˣ) *
          rd x z (.single (keyOf g) (polX c)) =
        2 ^ (E - L.low) * (((mono (runVar two z) (L.expT k e.1) : Rˣ) : R) * polyAt e.2 (x + 4)) :=
            by
  obtain ⟨hn, hl⟩ := hL
  rw [List.map_append] at hn hl
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hn
  obtain ⟨g1, a1, b1, c1, d1⟩ := digits_key two z n1 (fun i hi => hl i (List.mem_append_left _ hi))
      k
  obtain ⟨g2, a2, b2, c2, d2⟩ := digits_key two z n2 (fun i hi => hl i (List.mem_append_right _ hi))
      e.1
  have hg : ∀ i, g1 i + g2 i < 16 := fun i => by
    by_cases h1 : i ∈ L.K.map fun e => e.1 - 1
    · rw [b2 i fun h2 => n3 i h1 i h2 rfl, add_zero]; exact a1 i
    · rw [b1 i h1, zero_add]; exact a2 i
  have hk : keyOf (fun i => g1 i + g2 i) = kw (placesOf L.K) k + kw (placesOf (restOf L)) e.1 := by
    rw [c1, c2, keyOf, keyOf, keyOf, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => add_mul _ _ _
  obtain ⟨h3, h4, h5⟩ := h
  set s := sd (placesOf L.K) k + sd (placesOf (restOf L)) e.1 with hs
  set c := scaleL (2 ^ (E - s)) (shiftL e.2) with hc
  have hsz : sizeL c ≤ 2 ^ 29 := by
    rw [hc, sizeL_scaleL, Int.natAbs_pow]
    exact (Nat.mul_le_mul_left _ (size_shiftL e.2)).trans h4
  have hlen : c.length ≤ 7 := by
    rw [hc, scaleL, List.length_map]; exact (length_shiftL _).trans h5
  have hlane : laneR (2 ^ 217) E (placesOf L.K) (placesOf (restOf L)) k e =
      keyOf (fun i => g1 i + g2 i) * 2 ^ PackedTest.V + (atB c % 2 ^ 217).toNat := by
    rw [laneR, ← hs, value_lane, hk, V217]
  obtain ⟨r1, r2⟩ := rec1_fields hg hlen fun a ha => (natAbs_le_size ha).trans hsz
  rw [hlane]
  refine ⟨r1, _, hg, c, r2, ?_⟩
  have hp : ∏ i ∈ range 14, z i ^ (g1 i + g2 i) = (∏ i ∈ range 14, z i ^ g1 i) * ∏ i ∈ range 14,
      z i ^ g2 i := by
    rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ => pow_add _ _ _
  have hlow : L.low = (L.K.map Prod.snd).sum + ((restOf L).map Prod.snd).sum := by
    rw [Lay.low, restOf, List.map_map]
    rfl
  -- the monomials as units
  have hu : two ^ (E - s) * (((L.K ++ restOf L).map fun e => z (e.1 - 1) ^ e.2).prod *
      (∏ i ∈ range 14, z i ^ (g1 i + g2 i))⁻¹) =
      two ^ (E - L.low) * mono (runVar two z) (L.expT k e.1) := by
    have h6 : two ^ s * mono (runVar two z) (L.expT k e.1) * ∏ i ∈ range 14, z i ^ (g1 i + g2 i) =
        two ^ L.low * ((L.K ++ restOf L).map fun e => z (e.1 - 1) ^ e.2).prod := by
      rw [hs, hlow, pow_add, pow_add, Lay.expT, mono_add, hp, List.map_append, List.prod_append]
      calc _ = (two ^ sd (placesOf L.K) k * mono (runVar two z) (expo L.K k) * ∏ i ∈ range 14,
               z i ^ g1 i) *
            (two ^ sd (placesOf (restOf L)) e.1 * mono (runVar two z) (expo (restOf L) e.1) *
                ∏ i ∈ range 14, z i ^ g2 i) := by
              rw [restOf]; simp only [mul_assoc, mul_left_comm]
        _ = _ := by rw [d1, d2]; simp only [mul_assoc, mul_left_comm]
    have h7 : two ^ E = two ^ (E - s) * two ^ s := by rw [← pow_add, Nat.sub_add_cancel h3]
    have h8 : two ^ E = two ^ (E - L.low) * two ^ L.low := by rw [← pow_add, Nat.sub_add_cancel hE]
    rw [← mul_assoc, mul_inv_eq_iff_eq_mul]
    refine mul_left_cancel (a := two ^ L.low) ?_
    rw [mul_left_comm, ← h6, mul_assoc (two ^ (E - L.low)), mul_left_comm (two ^ L.low),
        ← mul_assoc (two ^ (E - L.low)), ← h8,
      ← mul_assoc, ← mul_assoc, ← h7, mul_assoc]
  have hv := congrArg Units.val hu
  rw [rd, Lf_single, exps_keyOf z hg, polX, QED.FourLoop.LineTrace.map_polyAt, coe_eval₂RingHom,
      eval₂_X, hc, polyAt_scaleL, polyAt_shiftL]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, h2] at hv
  push_cast
  linear_combination polyAt e.2 (x + 4) * hv

/-- The sum of lists one after the other is the sum of their sums. -/
theorem sum_flat {α R : Type*} [AddCommMonoid R] (l : List α) (f : α → List R) : (l.flatMap f).sum =
    (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
/-- **The register of a run**: the lanes have the value of the coefficients. -/
theorem rd_run {R : Type*} [CommRing R] (two : Rˣ) (h2 : (two : R) = 2) (z : ℕ → Rˣ) {L : Lay}
    (hL : okLay L) {E X : ℕ} {T : Target}
    (hE : L.low ≤ E) (h : okRun E (placesOf L.K) (placesOf (restOf L)) T X = true) (n : ℕ) (x : R) :
    (((L.K ++ restOf L).map fun e => z (e.1 - 1) ^ e.2).prod : Rˣ) * rd x z (st (.cons 0 n X .nil))
        =
      2 ^ (E - L.low) * L.valueAt T (x + 4) (runVar two z) := by
  obtain ⟨h1, h3⟩ := okRun_eq h
  have h4 : ∀ y ∈ lanesR E (placesOf L.K) (placesOf (restOf L)) T, y < 2 ^ PackedTest.w :=
      fun y hy => by
    obtain ⟨g, hg, hy⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hy)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    exact (rd_lane two h2 z hL hE (h1 g hg e he) x).1
  have hw : (296 : ℕ) = PackedTest.w := w296.symm
  have hadd (a b : St) : rd x z (a + b) = rd x z a + rd x z b := map_add _ a b
  have hsum (l : List St) : rd x z l.sum = (l.map (rd x z)).sum :=
      map_list_sum (Lf (eval₂RingHom (Int.castRingHom R) x) _) l
  rw [h3, hw, st_lanes h4, lanesR, List.map_reverse, List.sum_reverse, hsum, List.map_map,
      Lay.valueAt, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left, List.map_flatMap, sum_flat]
  refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
  rw [List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  obtain ⟨-, f, hf, c, r1, r2⟩ := rd_lane two h2 z hL hE (h1 g hg e he) x
  rw [Function.comp_apply, Function.comp_apply, r1, r2]

/-- **The register of a run stands for its value**, up to the monomial with the exponents `M`. -/
theorem run_register {d : ℝ} {L : Lay} {T : Target} {b : ℕ → ℕ} {c : ℚ} {P : HostLabels}
    (hv : RunHasValue d L T b c P)
    (hL : okLay L) {E X : ℕ} (h : okRun E (placesOf L.K) (placesOf (restOf L)) T X = true)
        (hE : L.low ≤ E) {M : ℕ → ℕ}
    (hM : ∀ i ∈ List.range 14, M i = b i + lows L i) {q : ℚ} (hq : q = 2 ^ (E - L.low) * c) (n : ℕ)
        :
    (monomial M : HostLabels) * labelValue d (.cons 0 n X .nil) = (q : ℝ) • P := by
  have h1 : scalar (d - 4) + 4 = scalar d := by
    rw [scalar, scalar, map_sub, map_ofNat, sub_add_cancel]
  have h2 := rd_run (two labelCount) (two_val labelCount) (zVar labelCount) hL hE h n
      (scalar (d - 4))
  have h3 : monomial M = monomial b *
      ((L.K ++ restOf L).map fun e => zVar labelCount (e.1 - 1) ^ e.2).prod := by
    rw [← prod_lows (zVar labelCount) hL.2]
    change ((List.range 14).map fun i => zVar labelCount i ^ M i).prod =
        ((List.range 14).map fun i => zVar labelCount i ^ b i).prod * _
    rw [← List.prod_map_mul]
    exact congrArg List.prod (List.map_congr_left fun i hi => by rw [hM i hi, pow_add]; rfl)
  rw [h1] at h2
  replace hv : (monomial b : HostLabels) * L.valueAt T (scalar d) runUnits = (c : ℝ) • P := hv
  have h4 : algebraMap ℝ HostLabels ((2 : ℝ) ^ (E - L.low)) = 2 ^ (E - L.low) := by
    rw [map_pow, map_ofNat]
  rw [labelValue_eq, h3, Units.val_mul, mul_assoc, h2, mul_left_comm]
  change 2 ^ (E - L.low) * ((monomial b : HostLabels) * L.valueAt T (scalar d) runUnits) = _
  rw [hv, hq, Rat.cast_mul, mul_smul, Rat.cast_pow, Rat.cast_ofNat, Algebra.smul_def ((2 : ℝ) ^ _),
      h4]

variable {mask : Fin 7 → Finset Photon} {D : Fin 5 → Fin 5 → MvPolynomial (Fin (4 + 7 + 3)) ℝ}
    {d : ℝ}
/-- **A small table times a register, as a source** in the sum over a host. -/
theorem run_source {A L : List (ℕ × List ℤ)} {q q' r c : ℚ} {xs zs : List ReadingFactor}
    {x : ReadingFactor}
    {t : Blk} {M : ℕ → ℕ} (hA : HasProductValue mask D d A q xs)
    (ht : (monomial M : HostLabels) * labelValue d t = (q' : ℝ) • factorLabels mask D d x)
    {o : ℤ} (hL : okList M o A L = true) (hp : (xs ++ [x]).Perm zs)
    (hr : r * (c * (zs.map ReadingFactor.ratUnit).prod) = o * q * q') :
    factorOf d L * labelValue d t = (r : ℝ) • ((nine⁻¹ : HostLabelsˣ) * termLabels mask D d
        (c, zs)) := by
  have h1 : (o : HostLabels) = algebraMap ℝ HostLabels o := (map_intCast _ _).symm
  have h2 : ((monomial M : HostLabelsˣ) : HostLabels) *
      (((monomial M)⁻¹ : HostLabelsˣ) : HostLabels) = 1 := Units.mul_inv _
  have h3 : (((monomial M)⁻¹ : HostLabelsˣ) : HostLabels) * ((q' : ℝ) • factorLabels mask D d x) =
      labelValue d t := by
    rw [← ht, ← mul_assoc, mul_comm (((monomial M)⁻¹ : HostLabelsˣ) : HostLabels), h2, one_mul]
  have h4 : factorOf d L * labelValue d t = ((o * q * q' : ℚ) : ℝ) • ((nine⁻¹ : HostLabelsˣ) *
      ((xs.map (factorLabels mask D d)).prod * factorLabels mask D d x)) := by
    rw [HasProductValue, HasValue, Algebra.smul_def] at hA
    rw [list_factor hL, ← h3, hA, Algebra.smul_def, Algebra.smul_def, Rat.cast_mul, Rat.cast_mul,
        Rat.cast_intCast, map_mul, map_mul, h1, Units.val_mul]
    linear_combination ((nine⁻¹ : HostLabelsˣ) : HostLabels) * algebraMap ℝ HostLabels o *
        algebraMap ℝ HostLabels q *
      algebraMap ℝ HostLabels q' * (xs.map (factorLabels mask D d)).prod * factorLabels mask D d x *
          h2
  rw [h4, termLabels, ← (hp.map (factorLabels mask D d)).prod_eq, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton,
    mul_smul_comm, smul_smul, ← hr, Rat.cast_mul]
end
end QED.FourLoop.LineTrace.PackedSound
