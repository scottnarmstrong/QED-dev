/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.RunTerm
public import QED.FourLoop.LineTrace.PackedHostSums

/-! # From the sum over a host to the stored target

* `host_rows`: **if the kernel has accepted the sum over a host, the stored rows are the sum of the
  sources**; the sources are any list of registers with factors;
* `word_source`, `list_source`, `term_source`: the last register of a word, a stored list, and a
  product as sources;
* `host_sum`: the terms of a host add up to the stored target, in the form of
  `isStoredSum_of_hosts`. -/

@[expose] public section

open Finset Polynomial QED.DimReg QED.DimReg.FormalTrace QED.DimReg.GaussCert
open QED.FourLoop.LineTrace (polyAt polyAt_cons polyAt_nil polyAt_smul polyAt_eqP eqP addP listAt
    lab digitAt)
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest.Lab
noncomputable section

/-- The monomial that all sources and the target have in common: the key of a label with the
exponent `e` is `9 - e`. -/
abbrev nine : HostLabelsˣ := monomial fun _ => 9

theorem exps_eq (k : ℕ) : exps (zVar labelCount) k = monomial fun i => k / 2 ^ pos i % 32 := rfl
/-- The value of a register is the value of its records. -/
theorem labelValue_eq (d : ℝ) (t : PackedTest.Blk) : labelValue d t = rd (scalar (d - 4))
    (zVar labelCount) (st t) := by
  have h : scalar d - 4 = scalar (d - 4) := by rw [scalar, scalar, map_sub, map_ofNat]
  rw [labelValue, h]; rfl

/-- The factor of a source. -/
def factorOf (d : ℝ) (L : List (ℕ × List ℤ)) : HostLabels :=
  (L.map fun y => polyAt y.2 (scalar (d - 4)) * ((exps (zVar labelCount) y.1)⁻¹ : HostLabelsˣ)).sum

/-- **The stored rows of a host from its sources.** The sources `gs` are registers with factors. If
the source `g` has the value `q * P`, up to the common monomial, then the rows have the value `q /
m` times the sum of all `P`. -/
theorem host_rows {d : ℝ} {T : Table} {rs : List ℕ} (hr : ∀ j ∈ rs, T.Fine j ∧ Keyed Low (T.st j))
    {ps : List Part}
    (ht : Tested T ps) {e : ℕ} (he : (T.reg e).2.2 = .nil) {gs : Sources} {t m : ℕ} (hm : m ≠ 0)
    (h : okHost rs ps e (gs ++ [(t, [(0, [-(m : ℤ)])])]) = true) {q : ℚ} {Ps : List HostLabels}
    (hP : List.Forall₂ (fun g P => factorOf d g.2 * labelValue d (T.reg g.1).2.2 =
        (q : ℝ) • ((nine⁻¹ : HostLabelsˣ) * P)) gs Ps)
    {A : List (ℕ × List ℤ)}
    (hA : labelValue d (T.reg t).2.2 = (nine⁻¹ : HostLabelsˣ) * listAt (zVar labelCount)
        (scalar (d - 4)) A) :
    HasValue d A (q / m) Ps.sum := by
  have h1 := host_zero (x := scalar (d - 4)) (z := zVar labelCount) hr ht he h
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, List.map_singleton,
      List.sum_singleton,
    show rd (scalar (d - 4)) (zVar labelCount) (T.st t) = _ from (labelValue_eq d _).symm, hA] at h1
  have h2 : (gs.map fun g => (g.2.map fun y => polyAt y.2 (scalar (d - 4)) *
      ((exps (zVar labelCount) y.1)⁻¹ : HostLabelsˣ)).sum *
      rd (scalar (d - 4)) (zVar labelCount) (T.st g.1)).sum =
          (q : ℝ) • ((nine⁻¹ : HostLabelsˣ) * Ps.sum) := by
    clear h h1
    induction hP with
    | nil => rw [List.map_nil, List.sum_nil, mul_zero, smul_zero]
    | cons h3 _ ih =>
      rw [List.map_cons, List.sum_cons, ih, List.sum_cons, mul_add, smul_add, ← h3, labelValue_eq]
      rfl
  have h4 : ((exps (zVar labelCount) 0)⁻¹ : HostLabelsˣ) = 1 := by
    rw [inv_eq_one, exps]; exact prod_eq_one fun i _ => by rw [Nat.zero_div, Nat.zero_mod, pow_zero]
  rw [h2, h4, Units.val_one, mul_one, polyAt_cons, polyAt_nil, mul_zero, add_zero] at h1
  have h5 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have h6 : (nine : HostLabels) * ((nine⁻¹ : HostLabelsˣ) : HostLabels) = 1 := Units.mul_inv nine
  have h7 : (m : ℝ) • listAt (zVar labelCount) (scalar (d - 4)) A = (q : ℝ) • Ps.sum := by
    rw [Algebra.smul_def] at h1 ⊢
    rw [Algebra.smul_def, map_natCast]
    rw [Int.cast_neg, Int.cast_natCast] at h1
    linear_combination (-(nine : HostLabels)) * h1 +
        ((m : HostLabels) * listAt (zVar labelCount) (scalar (d - 4)) A -
      algebraMap ℝ HostLabels q * Ps.sum) * (-h6)
  rw [HasValue, ← inv_smul_smul₀ h5 (listAt _ _ A), h7, smul_smul]
  congr 1
  push_cast
  field_simp

/-- The shift of a word: the exponents of its monomial and the fields of the shift add up to 9. -/
def okShift (s : ℕ) (b : ℕ → ℕ) : Bool := (List.range 14).all fun i => b i + s / 2 ^ pos i % 32 = 9
theorem shift_spec {s : ℕ} {b : ℕ → ℕ} (h : okShift s b = true) : (exps (zVar labelCount) s)⁻¹ =
    nine⁻¹ * monomial b := by
  have h1 : nine = monomial b * exps (zVar labelCount) s := by
    change monomial (fun _ => 9) = _
    rw [exps_eq, ← monomial_add, LastRegister.monomial_eq, LastRegister.monomial_eq]
    exact prod_congr rfl fun i hi => by
      rw [of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (mem_range.mp hi)))]
  rw [h1, mul_inv, mul_right_comm, inv_mul_cancel, one_mul]
/-- **A word as a source**, with the conclusion of `term_of_run`: one shift and an integer factor.
-/
theorem word_source {d : ℝ} {b : ℕ → ℕ} {t : PackedTest.Blk} {r : ℚ} {P : HostLabels}
    (h : (monomial b : HostLabels) * labelValue d t = (r : ℝ) • P)
    {s : ℕ} (hs : okShift s b = true) {c : ℤ} {q : ℚ} (hq : q = c * r) :
    factorOf d [(s, [c])] * labelValue d t = (q : ℝ) • ((nine⁻¹ : HostLabelsˣ) * P) := by
  rw [factorOf, List.map_singleton, List.sum_singleton, shift_spec hs, polyAt_cons, polyAt_nil,
      mul_zero, add_zero, Units.val_mul, hq, Rat.cast_mul, Rat.cast_intCast]
  have h1 : (c : HostLabels) = algebraMap ℝ HostLabels c := (map_intCast _ _).symm
  rw [Algebra.smul_def] at h ⊢
  rw [h1, map_mul]
  linear_combination algebraMap ℝ HostLabels c * ((nine⁻¹ : HostLabelsˣ) : HostLabels) * h

/-! ### Lists as sources -/

/-- The shifts of the factor `L` are the labels of the list `A`, for a register with the common
exponents `M`; the polynomials are those of `A` times `c`. -/
def okList (M : ℕ → ℕ) (c : ℤ) : List (ℕ × List ℤ) → List (ℕ × List ℤ) → Bool
  | [], [] => true
  | a :: A, y :: L => eqP y.2 (a.2.map (c * ·)) && (List.range 14).all (fun i =>
        digitAt a.1 i + y.1 / 2 ^ pos i % 32 + M i = 15) &&
      okList M c A L
  | _, _ => false
theorem lab_shift {M : ℕ → ℕ} {y s : ℕ} (h : ((List.range 14).all fun i => digitAt y i +
    s / 2 ^ pos i % 32 + M i = 15) = true) :
    (exps (zVar labelCount) s)⁻¹ = nine⁻¹ * monomial M * lab (zVar labelCount) y := by
  have h1 : nine = monomial M * lab (zVar labelCount) y * exps (zVar labelCount) s := by
    change (∏ i ∈ range 14, zVar labelCount i ^ 9) = (∏ i ∈ range 14, zVar labelCount i ^ M i) *
      (∏ i ∈ range 14, zVar labelCount i ^ ((digitAt y i : ℤ) - 6)) * _
    rw [exps, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have h2 := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (mem_range.mp hi)))
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add, ← zpow_add]
    congr 1
    omega
  rw [h1]; group
/-- The factor of a source from a list. -/
theorem list_factor {d : ℝ} {M : ℕ → ℕ} {c : ℤ} {A L : List (ℕ × List ℤ)} (h : okList M c A L =
    true) :
    factorOf d L = ((nine⁻¹ * monomial M : HostLabelsˣ) : HostLabels) *
        (c * listAt (zVar labelCount) (scalar (d - 4)) A) := by
  induction A generalizing L with
  | nil => cases L with
    | nil => rw [factorOf, listAt, List.map_nil, List.map_nil, List.sum_nil, mul_zero, mul_zero]
    | cons y L => cases h
  | cons a A ih => cases L with
    | nil => cases h
    | cons y L =>
      rw [okList, Bool.and_eq_true, Bool.and_eq_true] at h
      have h1 := ih h.2
      rw [factorOf] at h1 ⊢
      rw [List.map_cons, List.sum_cons, h1, listAt, listAt, List.map_cons, List.sum_cons,
          lab_shift h.1.2, polyAt_eqP _ h.1.1,
        polyAt_smul, Units.val_mul]
      ring
variable {mask : Fin 7 → Finset Photon} {D : Fin 5 → Fin 5 → MvPolynomial (Fin (4 + 7 + 3)) ℝ}
    {d : ℝ}
/-- **A product as a source**: the list `A` gives the shifts and factors, the list `A'` stands in
the register. -/
theorem prod_source {A A' L : List (ℕ × List ℤ)} {q q' r : ℚ} {P Q : HostLabels}
    (hA : HasValue d A q P) (hA' : HasValue d A' q' Q)
    {t : PackedTest.Blk} {M : ℕ → ℕ}
    (ht : labelValue d t = ((monomial M)⁻¹ : HostLabelsˣ) * listAt (zVar labelCount)
        (scalar (d - 4)) A') {c : ℤ}
    (hL : okList M c A L = true) (hr : r = c * q * q') :
    factorOf d L * labelValue d t = (r : ℝ) • ((nine⁻¹ : HostLabelsˣ) * (P * Q)) := by
  have h1 : (c : HostLabels) = algebraMap ℝ HostLabels c := (map_intCast _ _).symm
  have h2 : ((monomial M : HostLabelsˣ) : HostLabels) *
      (((monomial M)⁻¹ : HostLabelsˣ) : HostLabels) = 1 := Units.mul_inv _
  rw [HasValue, Algebra.smul_def] at hA hA'
  rw [list_factor hL, ht, hA, hA', Algebra.smul_def, hr, Rat.cast_mul, Rat.cast_mul,
      Rat.cast_intCast, map_mul, map_mul, h1,
    Units.val_mul]
  linear_combination ((nine⁻¹ : HostLabelsˣ) : HostLabels) * algebraMap ℝ HostLabels c *
      algebraMap ℝ HostLabels q *
    algebraMap ℝ HostLabels q' * P * Q * h2
/-- **A stored list as a source**, with an integer factor. -/
theorem list_source {A : List (ℕ × List ℤ)} {q r : ℚ} {P : HostLabels} (hA : HasValue d A q P)
    {t : PackedTest.Blk}
    (ht : labelValue d t = (nine⁻¹ : HostLabelsˣ) * listAt (zVar labelCount) (scalar (d - 4)) A)
        {c : ℤ} (hr : r = c * q) :
    factorOf d [(0, [c])] * labelValue d t = (r : ℝ) • ((nine⁻¹ : HostLabelsˣ) * P) := by
  have h1 : okList (fun _ => 9) c [(28823037615171174, [1])] [(0, [c])] = true := by
    rw [okList, okList, Bool.and_true, Bool.and_eq_true]
    refine ⟨?_, (by decide +kernel : ((List.range 14).all fun i => digitAt 28823037615171174 i +
        0 / 2 ^ pos i % 32 + 9 = 15) = true)⟩
    rw [List.map_singleton, mul_one, eqP]
    simp [addP]
  have h2 := prod_source (val_one d) hA ht h1 (r := r) (by rw [hr, mul_one])
  rwa [one_mul] at h2
/-- **A term with several factors as a source**: some factors give the shifts, the others stand in
the register. -/
theorem term_source {A A' L : List (ℕ × List ℤ)} {q q' r c : ℚ} {xs ys zs : List ReadingFactor}
    (hA : HasProductValue mask D d A q xs) (hA' : HasProductValue mask D d A' q' ys)
        {t : PackedTest.Blk} {M : ℕ → ℕ}
    (ht : labelValue d t = ((monomial M)⁻¹ : HostLabelsˣ) * listAt (zVar labelCount)
        (scalar (d - 4)) A') {o : ℤ}
    (hL : okList M o A L = true) (hp : (xs ++ ys).Perm zs) (hr : r *
        (c * (zs.map ReadingFactor.ratUnit).prod) = o * q * q') :
    factorOf d L * labelValue d t = (r : ℝ) • ((nine⁻¹ : HostLabelsˣ) * termLabels mask D d
        (c, zs)) := by
  have h1 := prod_source hA hA' ht hL hr
  rw [h1, termLabels, ← (hp.map (factorLabels mask D d)).prod_eq, List.map_append, List.prod_append,
    mul_smul_comm, smul_smul, Rat.cast_mul]

/-- The result of a run with larger exponents of the monomial. -/
theorem run_up {L : QED.FourLoop.LineTrace.Lay} {T : QED.FourLoop.LineTrace.Target} {b : ℕ → ℕ}
    {c : ℚ} {P : HostLabels}
    (h : RunHasValue d L T b c P) (a : ℕ → ℕ) : RunHasValue d L T (fun i => b i + a i) c
        ((monomial a : HostLabels) * P) := by
  rw [RunHasValue, Algebra.smul_def] at h ⊢
  rw [monomial_add, Units.val_mul]
  linear_combination ((monomial a : HostLabelsˣ) : HostLabels) * h
/-- The result of a run with smaller exponents of the monomial. -/
theorem run_down {L : QED.FourLoop.LineTrace.Lay} {T : QED.FourLoop.LineTrace.Target} {b a : ℕ → ℕ}
    {c : ℚ} {P : HostLabels}
    (h : RunHasValue d L T (fun i => b i + a i) c P) : RunHasValue d L T b c
        (((monomial a)⁻¹ : HostLabelsˣ) * P) := by
  have h1 : ((monomial a : HostLabelsˣ) : HostLabels) *
      (((monomial a)⁻¹ : HostLabelsˣ) : HostLabels) = 1 := Units.mul_inv _
  rw [RunHasValue, Algebra.smul_def] at h ⊢
  rw [monomial_add, Units.val_mul] at h
  linear_combination (((monomial a)⁻¹ : HostLabelsˣ) : HostLabels) * h - (monomial b : HostLabels) *
    L.valueAt T (scalar d) runUnits * h1
/-- **A term with several factors as a source**, if the exponents `a` have been moved from the
shifts to the register, so that no shift is negative. -/
theorem term_source_up {A A' L : List (ℕ × List ℤ)} {q q' r c : ℚ} {xs ys zs : List ReadingFactor}
    {a : ℕ → ℕ}
    (hA : HasValue d A q (((monomial a)⁻¹ : HostLabelsˣ) * (xs.map (factorLabels mask D d)).prod))
    (hA' : HasValue d A' q' ((monomial a : HostLabels) * (ys.map (factorLabels mask D d)).prod))
        {t : PackedTest.Blk} {M : ℕ → ℕ}
    (ht : labelValue d t = ((monomial M)⁻¹ : HostLabelsˣ) * listAt (zVar labelCount)
        (scalar (d - 4)) A') {o : ℤ}
    (hL : okList M o A L = true) (hp : (xs ++ ys).Perm zs) (hr : r *
        (c * (zs.map ReadingFactor.ratUnit).prod) = o * q * q') :
    factorOf d L * labelValue d t = (r : ℝ) • ((nine⁻¹ : HostLabelsˣ) * termLabels mask D d
        (c, zs)) := by
  have h1 := prod_source hA hA' ht hL hr
  rw [h1, termLabels, ← (hp.map (factorLabels mask D d)).prod_eq, List.map_append, List.prod_append,
      mul_smul_comm, smul_smul,
    mul_mul_mul_comm, Units.inv_mul, one_mul, Rat.cast_mul]

/-! ### The stored target -/

/-- **The terms of a host add up to the stored target.** The conclusion is the hypothesis of
`isStoredSum_of_hosts` for the host `k`. The list `ts` are the terms of the host: each source `g`
has its list of terms, for a word a single one. -/
theorem host_sum {C : List (Fin 17 × ReadingTerm)} {B : TargetRows.Data} {k : Fin 17} {T : Table}
    {rs : List ℕ}
    (hr : ∀ j ∈ rs, T.Fine j ∧ Keyed Low (T.st j)) {ps : List Part} (ht : Tested T ps) {e : ℕ}
        (he : (T.reg e).2.2 = .nil)
    {gs : Sources} {t m : ℕ} (hm : m ≠ 0) (h : okHost rs ps e (gs ++ [(t, [(0, [-(m : ℤ)])])]) =
        true)
    {ts : List (List ReadingTerm)} (hC : ((C.filter fun κ => κ.1 = k).map Prod.snd).Perm ts.flatten)
    (hP : List.Forall₂ (fun g κs => factorOf d g.2 * labelValue d (T.reg g.1).2.2 =
      ((16 * m : ℚ) : ℝ) • ((nine⁻¹ : HostLabelsˣ) *
          (κs.map (termLabels (hostPhotons k) (hostDots k) d)).sum)) gs ts)
    (hA : labelValue d (T.reg t).2.2 = (nine⁻¹ : HostLabelsˣ) * listAt (zVar labelCount)
        (scalar (d - 4)) (B.rows k)) :
    ((C.filter fun κ => κ.1 = k).map fun κ => termLabels (hostPhotons κ.1) (hostDots κ.1) d κ.2).sum
        =
      targetOnHost hostLabels B.coefficientsOf (fun _ => [1]) k d := by
  have h0 : List.Forall₂ (fun g P => factorOf d g.2 * labelValue d (T.reg g.1).2.2 =
      ((16 * m : ℚ) : ℝ) • ((nine⁻¹ : HostLabelsˣ) * P)) gs
      (ts.map fun κs => (κs.map (termLabels (hostPhotons k) (hostDots k) d)).sum) := by
    rw [List.forall₂_map_right_iff]; exact hP
  have h1 := host_rows hr ht he hm h h0 hA
  rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hm), groups_sum] at h1
  rw [host_terms hC d]
  exact host_value B k h1
end
end QED.FourLoop.LineTrace.PackedSound
