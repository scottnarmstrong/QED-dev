/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadHplRat
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Set (d), master I₁₂: exact rational certificates for HPL derivatives

After multiplication by common linear factors, an identity of rational
HPL expressions is checked by expanding the polynomial coefficients
in the scale variable. HPL values themselves are left as formal atoms.
-/

public section

open Real Set QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopD

/-- Multiply by a product of the three base factors. -/
@[expose] def I12HSBadHplTerm.shift (a b c : ℤ) (m : I12HSBadHplTerm) : I12HSBadHplTerm :=
  {m with
    xPower := a + m.xPower
    oneSubPower := b + m.oneSubPower
    oneAddPower := c + m.oneAddPower}

private theorem I12HSBadHplTerm.eval_shift (a b c : ℤ) (m : I12HSBadHplTerm) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    (m.shift a b c).eval x = (x ^ a * (1 - x) ^ b * (1 + x) ^ c) * m.eval x := by
  have h₁ := (sub_pos.mpr hx.2).ne'
  have h₂ : 1 + x ≠ 0 := by linarith [hx.1]
  simp only [I12HSBadHplTerm.shift, I12HSBadHplTerm.eval, I12HSBadHplTerm.constant,
    zpow_add₀ hx.1.ne', zpow_add₀ h₁, zpow_add₀ h₂]
  ring

private theorem i12HSBad_hpl_shift_eval (a b c : ℤ) (ms : List I12HSBadHplTerm) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (ms.map (I12HSBadHplTerm.shift a b c)) x =
      (x ^ a * (1 - x) ^ b * (1 + x) ^ c) * i12HSBadHplEval ms x := by
  unfold i12HSBadHplEval
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons, m.eval_shift a b c hx, ih, mul_add]

private theorem i12HSBad_list_range_sum (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- Multiply a single term by an ordinary power of an affine polynomial. -/
@[expose] def i12HSBadHplAffine (sgn : ℚ) (n : ℕ) (m : I12HSBadHplTerm) :
    List I12HSBadHplTerm :=
  (List.range (n + 1)).map fun j =>
    {m with coeff := (n.choose j : ℚ) * sgn ^ j * m.coeff, xPower := (j : ℤ) + m.xPower}

private theorem i12HSBad_hpl_affine_eval (sgn : ℚ) (n : ℕ) (m : I12HSBadHplTerm)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadHplAffine sgn n m) x =
      (1 + (sgn : ℝ) * x) ^ n * m.eval x := by
  unfold i12HSBadHplEval i12HSBadHplAffine
  rw [List.map_map, i12HSBad_list_range_sum, add_comm 1, add_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply, I12HSBadHplTerm.eval, I12HSBadHplTerm.constant,
    Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, zpow_add₀ hx.1.ne', zpow_natCast,
    one_pow, mul_one, mul_pow]
  ring

private theorem i12HSBad_hpl_flatMap_eval (ms : List I12HSBadHplTerm)
    (F : I12HSBadHplTerm → List I12HSBadHplTerm) (c x : ℝ)
    (h : ∀ m ∈ ms, i12HSBadHplEval (F m) x = c * m.eval x) :
    i12HSBadHplEval (ms.flatMap F) x = c * i12HSBadHplEval ms x := by
  induction ms with
  | nil => simp [i12HSBadHplEval]
  | cons m ms ih =>
    rw [List.flatMap_cons, i12HSBadHplEval_append, h m List.mem_cons_self,
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    simp only [i12HSBadHplEval, List.map_cons, List.sum_cons, mul_add]

/-- The basis that keeps only the monomial in the scale as its rational factor. -/
abbrev I12HSBadHplBasis := ℕ × ℕ × ℕ × ℤ × List Letter

@[expose] def I12HSBadHplTerm.basis (m : I12HSBadHplTerm) : I12HSBadHplBasis :=
  (m.logTwoPower, m.piSquarePower, m.zetaThreePower, m.xPower, m.word)

private noncomputable def i12HSBad_hpl_basis_eval (x : ℝ) (b : I12HSBadHplBasis) (c : ℚ) : ℝ :=
  (c : ℝ) * log 2 ^ b.1 * (π ^ 2) ^ b.2.1 * zeta3 ^ b.2.2.1 *
    x ^ b.2.2.2.1 * hpl b.2.2.2.2 x

/-- Expand the two affine factors of one term and collect its monomial coefficients. -/
noncomputable def I12HSBadHplTerm.normalize (m : I12HSBadHplTerm) : I12HSBadHplBasis →₀ ℚ :=
  let v := {m with oneSubPower := 0, oneAddPower := 0}
  let l := (i12HSBadHplAffine (-1) m.oneSubPower.toNat v).flatMap
    (i12HSBadHplAffine 1 m.oneAddPower.toNat)
  (l.map fun k => Finsupp.single k.basis k.coeff).sum

/-- Normalize a sum of rational HPL terms with nonnegative affine exponents. -/
noncomputable def i12HSBadHplNormal (ms : List I12HSBadHplTerm) : I12HSBadHplBasis →₀ ℚ :=
  (ms.map I12HSBadHplTerm.normalize).sum

private theorem i12HSBad_hpl_eval_basis_add (x : ℝ) (u v : I12HSBadHplBasis →₀ ℚ) :
    (u + v).sum (i12HSBad_hpl_basis_eval x) =
      u.sum (i12HSBad_hpl_basis_eval x) + v.sum (i12HSBad_hpl_basis_eval x) := by
  apply Finsupp.sum_add_index'
  · intro k
    simp [i12HSBad_hpl_basis_eval]
  · intro k c d
    simp only [i12HSBad_hpl_basis_eval, Rat.cast_add]
    ring

private theorem i12HSBad_hpl_monomial_eval (x : ℝ) (ms : List I12HSBadHplTerm)
    (h : ∀ m ∈ ms, m.oneSubPower = 0 ∧ m.oneAddPower = 0) :
    ((ms.map fun k => Finsupp.single k.basis k.coeff).sum).sum (i12HSBad_hpl_basis_eval x) =
      i12HSBadHplEval ms x := by
  induction ms with
  | nil => simp [i12HSBadHplEval]
  | cons m ms ih =>
    obtain ⟨hl, hr⟩ := h m List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, i12HSBad_hpl_eval_basis_add,
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)), i12HSBadHplEval]
    rw [Finsupp.sum_single_index (by simp [i12HSBad_hpl_basis_eval])]
    unfold i12HSBad_hpl_basis_eval I12HSBadHplTerm.basis I12HSBadHplTerm.eval
      I12HSBadHplTerm.constant
    simp only [hl, hr, zpow_zero, mul_one]

private theorem i12HSBad_hpl_affine_zeroPowers {sgn : ℚ} (n : ℕ) {m : I12HSBadHplTerm}
    (hm : m.oneSubPower = 0 ∧ m.oneAddPower = 0) :
    ∀ k ∈ i12HSBadHplAffine sgn n m, k.oneSubPower = 0 ∧ k.oneAddPower = 0 := by
  intro k hk
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hk
  exact hm

private theorem I12HSBadHplTerm.normalize_eval (m : I12HSBadHplTerm) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hm : 0 ≤ m.oneSubPower ∧ 0 ≤ m.oneAddPower) :
    m.normalize.sum (i12HSBad_hpl_basis_eval x) = m.eval x := by
  unfold I12HSBadHplTerm.normalize
  dsimp only
  rw [i12HSBad_hpl_monomial_eval _ _ (by
    intro k hk
    obtain ⟨j, hj, hjk⟩ := List.mem_flatMap.mp hk
    exact i12HSBad_hpl_affine_zeroPowers _
      (i12HSBad_hpl_affine_zeroPowers _ ⟨rfl, rfl⟩ j hj) k hjk)]
  rw [i12HSBad_hpl_flatMap_eval _ _ ((1 + x) ^ m.oneAddPower.toNat) x (by
    intro k _
    simpa only [Rat.cast_one, one_mul] using i12HSBad_hpl_affine_eval 1 _ k hx)]
  rw [i12HSBad_hpl_affine_eval (-1) _ _ hx]
  simp only [Rat.cast_neg, Rat.cast_one, neg_one_mul, ← sub_eq_add_neg, ← zpow_natCast,
    Int.toNat_of_nonneg hm.1, Int.toNat_of_nonneg hm.2, I12HSBadHplTerm.eval,
    I12HSBadHplTerm.constant, zpow_zero, mul_one]
  ring

private theorem i12HSBad_hpl_normal_eval (ms : List I12HSBadHplTerm) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hm : ∀ m ∈ ms, 0 ≤ m.oneSubPower ∧ 0 ≤ m.oneAddPower) :
    (i12HSBadHplNormal ms).sum (i12HSBad_hpl_basis_eval x) = i12HSBadHplEval ms x := by
  induction ms with
  | nil => simp [i12HSBadHplNormal, i12HSBadHplEval]
  | cons m ms ih =>
    rw [show i12HSBadHplNormal (m :: ms) = m.normalize + i12HSBadHplNormal ms from rfl,
      i12HSBad_hpl_eval_basis_add, m.normalize_eval hx (hm m List.mem_cons_self),
      ih (fun k hk => hm k (List.mem_cons_of_mem _ hk))]
    rfl

/-- Correctness of the rational identity certificate after clearing its denominators. -/
theorem i12HSBadHplEval_eq_of_normal (a b c : ℤ) (ms ns : List I12HSBadHplTerm)
    (hm : ∀ m ∈ ms, 0 ≤ b + m.oneSubPower ∧ 0 ≤ c + m.oneAddPower)
    (hn : ∀ m ∈ ns, 0 ≤ b + m.oneSubPower ∧ 0 ≤ c + m.oneAddPower)
    (he : i12HSBadHplNormal (ms.map (I12HSBadHplTerm.shift a b c)) =
      i12HSBadHplNormal (ns.map (I12HSBadHplTerm.shift a b c)))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval ms x = i12HSBadHplEval ns x := by
  have hp := sub_pos.mpr hx.2
  have hq : 0 < 1 + x := by linarith [hx.1]
  have hN : x ^ a * (1 - x) ^ b * (1 + x) ^ c ≠ 0 := by positivity [hx.1]
  have hS (ts : List I12HSBadHplTerm) (ht : ∀ m ∈ ts,
      0 ≤ b + m.oneSubPower ∧ 0 ≤ c + m.oneAddPower) :
      ∀ k ∈ ts.map (I12HSBadHplTerm.shift a b c),
        0 ≤ k.oneSubPower ∧ 0 ≤ k.oneAddPower := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
    exact ht m hm
  have h := congrArg (fun q : I12HSBadHplBasis →₀ ℚ => q.sum (i12HSBad_hpl_basis_eval x)) he
  rw [i12HSBad_hpl_normal_eval _ hx (hS ms hm), i12HSBad_hpl_normal_eval _ hx (hS ns hn),
    i12HSBad_hpl_shift_eval _ _ _ _ hx, i12HSBad_hpl_shift_eval _ _ _ _ hx] at h
  exact mul_left_cancel₀ hN h


@[expose] def I12HSBadHplTerm.expanded (m : I12HSBadHplTerm) : List I12HSBadHplTerm :=
  let v := {m with oneSubPower := 0, oneAddPower := 0}
  (i12HSBadHplAffine (-1) m.oneSubPower.toNat v).flatMap
    (i12HSBadHplAffine 1 m.oneAddPower.toNat)

@[expose] def i12HSBadHplSumAt (ms : List I12HSBadHplTerm) (b : I12HSBadHplBasis) : ℚ :=
  (ms.map fun m => if m.basis = b then m.coeff else 0).sum

private theorem i12HSBad_hpl_finsupp_apply (ms : List I12HSBadHplTerm) (b : I12HSBadHplBasis) :
    ((ms.map fun m => Finsupp.single m.basis m.coeff).sum) b = i12HSBadHplSumAt ms b := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [i12HSBadHplSumAt, List.map_cons, List.sum_cons, Finsupp.add_apply,
      Finsupp.single_apply] at ih ⊢
    rw [ih]

private theorem i12HSBad_hpl_normal_apply (ms : List I12HSBadHplTerm) (b : I12HSBadHplBasis) :
    i12HSBadHplNormal ms b = i12HSBadHplSumAt (ms.flatMap I12HSBadHplTerm.expanded) b := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change (m.normalize + i12HSBadHplNormal ms) b = _
    rw [Finsupp.add_apply, ih, List.flatMap_cons]
    change ((m.expanded.map fun k => Finsupp.single k.basis k.coeff).sum) b + _ = _
    rw [i12HSBad_hpl_finsupp_apply]
    simp [i12HSBadHplSumAt]

/-- A positional code for word order in the comparison. -/
@[expose] def i12HSBadHplWordCode : List Letter → ℕ
  | [] => 1
  | a :: w => 3 * i12HSBadHplWordCode w +
      match a with
      | .zero => 0
      | .one => 1
      | .negOne => 2

/-- Order key of a scalar monomial and HPL word. -/
@[expose] def I12HSBadHplTerm.sortKey (m : I12HSBadHplTerm) : ℕ :=
  Nat.pair (Nat.pair m.logTwoPower m.piSquarePower)
    (Nat.pair m.zetaThreePower
      (Nat.pair (if m.xPower < 0 then 2 * (-m.xPower).toNat + 1 else 2 * m.xPower.toNat)
        (i12HSBadHplWordCode m.word)))

/-- Merge an adjacent equal key, adding its rational coefficient. -/
@[expose] def I12HSBadHplTerm.mergeHead (m : I12HSBadHplTerm) :
    List I12HSBadHplTerm → List I12HSBadHplTerm
  | [] => [m]
  | k :: ks => if m.basis = k.basis then {k with coeff := m.coeff + k.coeff} :: ks
      else m :: k :: ks

/-- Change the sign of the coefficient of a term. -/
@[expose] def I12HSBadHplTerm.negate (m : I12HSBadHplTerm) : I12HSBadHplTerm :=
  {m with coeff := -m.coeff}

/-- Merge two ordered lists, using a reversed accumulator. -/
@[expose] def i12HSBadHplMerge : ℕ → List I12HSBadHplTerm →
    List I12HSBadHplTerm → List I12HSBadHplTerm → List I12HSBadHplTerm
  | 0, acc, ms, ns => acc.reverseAux (ms ++ ns)
  | _ + 1, acc, [], ns => acc.reverseAux ns
  | _ + 1, acc, m :: ms, [] => acc.reverseAux (m :: ms)
  | k + 1, acc, m :: ms, n :: ns =>
    if m.sortKey ≤ n.sortKey then i12HSBadHplMerge k (m :: acc) ms (n :: ns)
    else i12HSBadHplMerge k (n :: acc) (m :: ms) ns

/-- Split and merge with a structural bound on the number of splits. -/
@[expose] def i12HSBadHplSort : ℕ → List I12HSBadHplTerm → List I12HSBadHplTerm
  | 0, ms => ms
  | _ + 1, [] => []
  | _ + 1, [m] => [m]
  | k + 1, m :: n :: ms =>
    let ls := m :: n :: ms
    let l := i12HSBadHplSort k (ls.take (ls.length / 2))
    let r := i12HSBadHplSort k (ls.drop (ls.length / 2))
    i12HSBadHplMerge ls.length [] l r

/-- Collect the difference of two expansions, sorting once before merging equal keys. -/
@[expose] def i12HSBadHplCollectDiff (ms ns : List I12HSBadHplTerm) : List I12HSBadHplTerm :=
  let l := ms.flatMap I12HSBadHplTerm.expanded
  let r := ns.flatMap I12HSBadHplTerm.expanded
  let s := (l ++ r.map I12HSBadHplTerm.negate).filter fun m => decide (m.coeff ≠ 0)
  let t := i12HSBadHplSort 16 s
  t.foldr I12HSBadHplTerm.mergeHead []

/-- Compare rational expansions by sorting and collecting their difference. -/
@[expose] def i12HSBadHplCheck (ms ns : List I12HSBadHplTerm) : Bool :=
  (i12HSBadHplCollectDiff ms ns).all fun m => decide (m.coeff = 0)

private theorem i12HSBad_sumAt_append (ms ns : List I12HSBadHplTerm) (b : I12HSBadHplBasis) :
    i12HSBadHplSumAt (ms ++ ns) b = i12HSBadHplSumAt ms b + i12HSBadHplSumAt ns b := by
  simp [i12HSBadHplSumAt]

private theorem i12HSBad_sumAt_negate (ms : List I12HSBadHplTerm) (b : I12HSBadHplBasis) :
    i12HSBadHplSumAt (ms.map I12HSBadHplTerm.negate) b = -i12HSBadHplSumAt ms b := by
  induction ms with
  | nil => simp [i12HSBadHplSumAt]
  | cons m ms ih =>
    rw [List.map_cons]
    change (if m.basis = b then -m.coeff else 0) +
      i12HSBadHplSumAt (ms.map I12HSBadHplTerm.negate) b = _
    rw [ih]
    simp only [i12HSBadHplSumAt, List.map_cons, List.sum_cons, neg_add]
    split <;> simp_all

private theorem i12HSBad_sumAt_filter (ms : List I12HSBadHplTerm) (b : I12HSBadHplBasis) :
    i12HSBadHplSumAt (ms.filter fun m => decide (m.coeff ≠ 0)) b = i12HSBadHplSumAt ms b := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    by_cases h : m.coeff = 0
    · simp [h, i12HSBadHplSumAt] at ih ⊢
      exact ih
    · have he : (m :: ms).filter (fun k => decide (k.coeff ≠ 0)) =
          m :: ms.filter (fun k => decide (k.coeff ≠ 0)) := by simp [h]
      rw [he]
      change (if m.basis = b then m.coeff else 0) +
          i12HSBadHplSumAt (ms.filter fun k => decide (k.coeff ≠ 0)) b =
        (if m.basis = b then m.coeff else 0) + i12HSBadHplSumAt ms b
      rw [ih]

private theorem i12HSBad_sumAt_mergeHead (m : I12HSBadHplTerm) (ls : List I12HSBadHplTerm)
    (b : I12HSBadHplBasis) :
    i12HSBadHplSumAt (m.mergeHead ls) b = i12HSBadHplSumAt (m :: ls) b := by
  cases ls with
  | nil => rfl
  | cons k ks =>
    rw [I12HSBadHplTerm.mergeHead]
    split
    · rename_i h
      change ((if k.basis = b then m.coeff + k.coeff else 0) +
        i12HSBadHplSumAt ks b) = (if m.basis = b then m.coeff else 0) +
          ((if k.basis = b then k.coeff else 0) + i12HSBadHplSumAt ks b)
      rw [h]
      split <;> simp_all [add_assoc]
    · rfl

private theorem i12HSBad_sumAt_foldr (ms : List I12HSBadHplTerm) (b : I12HSBadHplBasis) :
    i12HSBadHplSumAt (ms.foldr I12HSBadHplTerm.mergeHead []) b = i12HSBadHplSumAt ms b := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.foldr_cons, i12HSBad_sumAt_mergeHead]
    change (if m.basis = b then m.coeff else 0) +
      i12HSBadHplSumAt (ms.foldr I12HSBadHplTerm.mergeHead []) b = _
    rw [ih]
    rfl

private theorem i12HSBad_sumAt_all_zero (ms : List I12HSBadHplTerm) (b : I12HSBadHplBasis)
    (h : ms.all (fun m => decide (m.coeff = 0)) = true) : i12HSBadHplSumAt ms b = 0 := by
  unfold i12HSBadHplSumAt
  have he : (ms.map fun m => if m.basis = b then m.coeff else 0) = ms.map (fun _ => 0) := by
    apply List.map_congr_left
    intro m hm
    have hz : m.coeff = 0 := of_decide_eq_true (List.all_eq_true.mp h m hm)
    simp [hz]
  simp [he]

private theorem i12HSBad_sumAt_cons (m : I12HSBadHplTerm) (ms : List I12HSBadHplTerm)
    (b : I12HSBadHplBasis) :
    i12HSBadHplSumAt (m :: ms) b =
      (if m.basis = b then m.coeff else 0) + i12HSBadHplSumAt ms b := rfl

private theorem i12HSBad_sumAt_reverseAux (us vs : List I12HSBadHplTerm)
    (b : I12HSBadHplBasis) :
    i12HSBadHplSumAt (us.reverseAux vs) b = i12HSBadHplSumAt us b + i12HSBadHplSumAt vs b := by
  rw [List.reverseAux_eq, i12HSBad_sumAt_append]
  congr 1
  unfold i12HSBadHplSumAt
  exact ((List.reverse_perm _).map _).sum_eq

private theorem i12HSBad_sumAt_merge (k : ℕ) (acc ms ns : List I12HSBadHplTerm)
    (b : I12HSBadHplBasis) :
    i12HSBadHplSumAt (i12HSBadHplMerge k acc ms ns) b =
      i12HSBadHplSumAt acc b + i12HSBadHplSumAt ms b + i12HSBadHplSumAt ns b := by
  induction k generalizing acc ms ns with
  | zero =>
    rw [i12HSBadHplMerge, i12HSBad_sumAt_reverseAux, i12HSBad_sumAt_append, add_assoc]
  | succ k ih =>
    cases ms with
    | nil =>
      rw [i12HSBadHplMerge, i12HSBad_sumAt_reverseAux]
      simp [i12HSBadHplSumAt]
    | cons m ms =>
      cases ns with
      | nil =>
        rw [i12HSBadHplMerge, i12HSBad_sumAt_reverseAux]
        simp [i12HSBadHplSumAt]
      | cons n ns =>
        rw [i12HSBadHplMerge]
        split <;> rw [ih] <;> simp only [i12HSBad_sumAt_cons] <;> abel

private theorem i12HSBad_sumAt_sort (k : ℕ) (ms : List I12HSBadHplTerm) (b : I12HSBadHplBasis) :
    i12HSBadHplSumAt (i12HSBadHplSort k ms) b = i12HSBadHplSumAt ms b := by
  induction k generalizing ms with
  | zero => rfl
  | succ k ih =>
    rcases ms with _ | ⟨m, ns⟩
    · rfl
    rcases ns with _ | ⟨n, ms⟩
    · rfl
    rw [i12HSBadHplSort, i12HSBad_sumAt_merge, ih, ih]
    change 0 + _ + _ = _
    rw [zero_add, ← i12HSBad_sumAt_append, List.take_append_drop]

/-- A successful finite comparison proves equality of the collected coefficients. -/
theorem i12HSBadHplNormal_eq_of_check {ms ns : List I12HSBadHplTerm}
    (h : i12HSBadHplCheck ms ns = true) : i12HSBadHplNormal ms = i12HSBadHplNormal ns := by
  ext b
  rw [i12HSBad_hpl_normal_apply, i12HSBad_hpl_normal_apply]
  have h0 := i12HSBad_sumAt_all_zero _ b h
  unfold i12HSBadHplCollectDiff at h0
  rw [i12HSBad_sumAt_foldr, i12HSBad_sumAt_sort, i12HSBad_sumAt_filter,
    i12HSBad_sumAt_append, i12HSBad_sumAt_negate, ← sub_eq_add_neg] at h0
  exact sub_eq_zero.mp h0

/-- Select the terms whose words fall in a given bucket. -/
@[expose] def i12HSBadHplBucket (key : List Letter → ℕ) (k : ℕ)
    (ms : List I12HSBadHplTerm) : List I12HSBadHplTerm :=
  ms.filter fun m => decide (key m.word = k)

private theorem i12HSBad_affine_word (sgn : ℚ) (n : ℕ) (m u : I12HSBadHplTerm)
    (hu : u ∈ i12HSBadHplAffine sgn n m) : u.word = m.word := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hu
  rfl

private theorem i12HSBad_expanded_word (m u : I12HSBadHplTerm) (hu : u ∈ m.expanded) :
    u.word = m.word := by
  obtain ⟨k, hk, hu⟩ := List.mem_flatMap.mp hu
  have he := i12HSBad_affine_word _ _ _ _ hk
  exact (i12HSBad_affine_word _ _ _ _ hu).trans he

private theorem i12HSBad_sumAt_word_ne (ms : List I12HSBadHplTerm) (b : I12HSBadHplBasis)
    (h : ∀ m ∈ ms, m.word ≠ b.2.2.2.2) : i12HSBadHplSumAt ms b = 0 := by
  unfold i12HSBadHplSumAt
  have he : (ms.map fun m => if m.basis = b then m.coeff else 0) = ms.map (fun _ => 0) := by
    apply List.map_congr_left
    intro m hm
    have H : m.basis ≠ b := fun he => h m hm (congrArg (·.2.2.2.2) he)
    simp [H]
  simp [he]

private theorem i12HSBad_normal_bucket (key : List Letter → ℕ) (ms : List I12HSBadHplTerm)
    (b : I12HSBadHplBasis) :
    i12HSBadHplNormal (i12HSBadHplBucket key (key b.2.2.2.2) ms) b =
      i12HSBadHplNormal ms b := by
  simp only [i12HSBad_hpl_normal_apply]
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    by_cases h : key m.word = key b.2.2.2.2
    · simp [i12HSBadHplBucket, h, List.flatMap_cons, i12HSBad_sumAt_append] at ih ⊢
      rw [ih]
    · have h0 : i12HSBadHplSumAt m.expanded b = 0 := by
        apply i12HSBad_sumAt_word_ne
        intro u hu he
        exact h (congrArg key ((i12HSBad_expanded_word m u hu).symm.trans he))
      simp [i12HSBadHplBucket, h, List.flatMap_cons, i12HSBad_sumAt_append, h0] at ih ⊢
      exact ih

/-- Rational comparison can be checked separately on any partition by word. -/
theorem i12HSBadHplNormal_eq_of_buckets (key : List Letter → ℕ)
    (ms ns : List I12HSBadHplTerm)
    (h : ∀ k, i12HSBadHplCheck (i12HSBadHplBucket key k ms) (i12HSBadHplBucket key k ns) =
      true) : i12HSBadHplNormal ms = i12HSBadHplNormal ns := by
  ext b
  rw [← i12HSBad_normal_bucket key ms b, ← i12HSBad_normal_bucket key ns b]
  rw [i12HSBadHplNormal_eq_of_check (h (key b.2.2.2.2))]

end QED.ThreeLoopD
