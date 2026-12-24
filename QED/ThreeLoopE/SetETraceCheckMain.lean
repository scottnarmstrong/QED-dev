/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckSum
public import QED.Algebra.IBPCertPoly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# The trace identity of a family from kernel checks

`trace_identity` is the interface for a family. Its hypotheses are Boolean checks: the kinematic
tables, thirty jobs with claimed polynomials, and the comparison `finalCheck` of the labels of
these polynomials with the target combination.
-/

public section

namespace QED.ThreeLoopE.SetETrace.Check

open QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace QED.Algebra.IBPCert
  QED.Algebra.IBPCert.Sector

/-! ### Packed labels -/

/-- The weight of the variable `i` in a packed label. -/
@[expose] def keyW (i : ℕ) : ℕ := Nat.pow 16 (Nat.sub 8 i)

/-- The sum of the weights of a list of variables. -/
@[expose] noncomputable def keySum (m : List ℕ) : ℕ :=
  List.rec 0 (fun i _ ih => Nat.add (keyW i) ih) m

/-- The packed label with all entries zero. -/
@[expose] def keyZero : ℕ := 0x888888888

/-- The packed label of a list of entries, starting from `n`. -/
@[expose] noncomputable def keyL (ν : List ℤ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun n => n)
    (fun x _ ih n => ih (Nat.add (Nat.mul 16 n) (Int.toNat (Int.add x 8)))) ν

/-- The sign `(-1) ^ Σ νᵢ`. -/
@[expose] noncomputable def signL (ν : List ℤ) : ℤ :=
  bif Nat.beq (Nat.mod (List.rec 0 (fun x _ ih => Nat.add (Int.toNat (Int.add x 8)) ih) ν) 2) 0
  then 1 else -1

/-- The value of a packed label. -/
@[expose] noncomputable def keyV (D : Fin 9 → ℂ) (n : ℕ) : ℂ :=
  ∏ i : Fin 9, D i ^ (8 - ((n / 16 ^ (8 - i.val) % 16 : ℕ) : ℤ))

private theorem digits16 (n : ℕ) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℤ)
    (h : ∀ x ∈ [a0, a1, a2, a3, a4, a5, a6, a7, a8], 0 ≤ x ∧ x < 16)
    (hn : (n : ℤ) = a0 * 4294967296 + a1 * 268435456 + a2 * 16777216 + a3 * 1048576 +
      a4 * 65536 + a5 * 4096 + a6 * 256 + a7 * 16 + a8) :
    ((n / 16 ^ 8 % 16 : ℕ) : ℤ) = a0 ∧ ((n / 16 ^ 7 % 16 : ℕ) : ℤ) = a1 ∧
    ((n / 16 ^ 6 % 16 : ℕ) : ℤ) = a2 ∧ ((n / 16 ^ 5 % 16 : ℕ) : ℤ) = a3 ∧
    ((n / 16 ^ 4 % 16 : ℕ) : ℤ) = a4 ∧ ((n / 16 ^ 3 % 16 : ℕ) : ℤ) = a5 ∧
    ((n / 16 ^ 2 % 16 : ℕ) : ℤ) = a6 ∧ ((n / 16 ^ 1 % 16 : ℕ) : ℤ) = a7 ∧
    ((n / 16 ^ 0 % 16 : ℕ) : ℤ) = a8 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h
  norm_num only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem keyV_eq (D : Fin 9 → ℂ) (n : ℕ) (e : Fin 9 → ℤ) (h1 : ∀ i, -8 ≤ e i) (h2 : ∀ i, e i < 8)
    (hn : (n : ℤ) = ∑ i : Fin 9, (e i + 8) * 16 ^ (8 - i.val)) :
    keyV D n = ∏ i : Fin 9, D i ^ (-(e i)) := by
  have hd := digits16 n (e 0 + 8) (e 1 + 8) (e 2 + 8) (e 3 + 8) (e 4 + 8) (e 5 + 8) (e 6 + 8)
    (e 7 + 8) (e 8 + 8) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      have := h1 0; have := h1 1; have := h1 2; have := h1 3; have := h1 4
      have := h1 5; have := h1 6; have := h1 7; have := h1 8
      have := h2 0; have := h2 1; have := h2 2; have := h2 3; have := h2 4
      have := h2 5; have := h2 6; have := h2 7; have := h2 8
      omega)
    (hn.trans (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; simp; ring))
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8⟩ := hd
  have hi : ∀ i : Fin 9, ((n / 16 ^ (8 - i.val) % 16 : ℕ) : ℤ) = e i + 8 := by
    intro i
    fin_cases i
    exacts [d0, d1, d2, d3, d4, d5, d6, d7, d8]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hi]
  congr 1
  ring

/-! ### Terms -/

/-- The product of the inverse denominators in a list. -/
@[expose] noncomputable def invP (D : Fin 9 → ℂ) (xs : List ℕ) : ℂ :=
  (monV (ringOps ℂ) (list9 D) xs)⁻¹

theorem monV_eq (D : Fin 9 → ℂ) (m : List ℕ) (h : ∀ i ∈ m, i < 9) :
    monV (ringOps ℂ) (list9 D) m = ∏ i : Fin 9, D i ^ (m.count i.val) := by
  induction m with
  | nil => simp [monV, ringOps]
  | cons a m ih =>
    have ha : a < 9 := h a (by simp)
    have h1 : getDA ((ringOps ℂ).ofInt 0) (list9 D) a = D ⟨a, ha⟩ := by
      interval_cases a <;> rfl
    change getDA ((ringOps ℂ).ofInt 0) (list9 D) a * monV (ringOps ℂ) (list9 D) m = _
    rw [h1, ih fun i hi => h i (by simp [hi])]
    have h2 : D ⟨a, ha⟩ = ∏ i : Fin 9, D i ^ (if a = i.val then 1 else 0) := by
      rw [Finset.prod_eq_single ⟨a, ha⟩ (fun b _ hb => by
        rw [ite_eq_right fun h => hb (Fin.ext h.symm), pow_zero]) (by simp)]
      simp
    rw [h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, List.count_cons, add_comm]
    simp

theorem keySum_eq (m : List ℕ) (h : ∀ i ∈ m, i < 9) :
    (keySum m : ℤ) = ∑ i : Fin 9, (m.count i.val : ℤ) * 16 ^ (8 - i.val) := by
  induction m with
  | nil => simp [keySum]
  | cons a m ih =>
    have ha : a < 9 := h a (by simp)
    change ((keyW a + keySum m : ℕ) : ℤ) = _
    push_cast
    rw [ih fun i hi => h i (by simp [hi])]
    have h2 : (keyW a : ℤ) = ∑ i : Fin 9, (if a = i.val then 1 else 0) * 16 ^ (8 - i.val) := by
      rw [Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb => by
        rw [ite_eq_right fun h => hb (Fin.ext h.symm), zero_mul]) (by simp)]
      simp [keyW]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.count_cons]
    by_cases h : a = i.val <;> simp [h]
    ring

/-- The terms of a polynomial over the denominators `xs`, with packed labels. -/
@[expose] noncomputable def entsOf (xs : List ℕ) (Q : List (List ℕ × ℤ)) : Ent :=
  (fun b => List.rec [] (fun t _ ih => (Nat.sub b (keySum t.1), t.2) :: ih) Q)
    (Nat.add keyZero (keySum xs))

/-- The variables are in range, and none occurs more than seven times. -/
@[expose] def denOk (xs : List ℕ) : Bool :=
  xs.all (fun i => decide (i < 9)) && decide (∀ i : Fin 9, xs.count i.val ≤ 7)

theorem term_eq (D : Fin 9 → ℂ) (hD : ∀ i, D i ≠ 0) (xs m : List ℕ) (hx : denOk xs = true)
    (hm : m.length ≤ 4) (hm' : ∀ i ∈ m, i < 9) :
    keyV D (Nat.sub (Nat.add keyZero (keySum xs)) (keySum m)) =
      monV (ringOps ℂ) (list9 D) m * invP D xs := by
  simp only [denOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hx
  have hc : ∀ i : Fin 9, m.count i.val ≤ 4 := fun i => List.count_le_length.trans hm
  have hk : (keyZero : ℤ) = ∑ i : Fin 9, 8 * 16 ^ (8 - i.val) := by decide
  have hle : keySum m ≤ keyZero := by
    have h1 := keySum_eq m hm'
    have : (keySum m : ℤ) ≤ keyZero := by
      rw [h1, hk]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := hc i
      omega
    exact_mod_cast this
  rw [keyV_eq D _ fun i => (xs.count i.val : ℤ) - m.count i.val]
  · unfold invP
    rw [monV_eq D m hm', monV_eq D xs hx.1, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [neg_sub, zpow_sub₀ (hD i), zpow_natCast, zpow_natCast, div_eq_mul_inv]
  · intro i
    have := hc i
    omega
  · intro i
    have := hx.2 i
    omega
  · change ((keyZero + keySum xs - keySum m : ℕ) : ℤ) = _
    rw [Nat.cast_sub (by omega), Nat.cast_add, keySum_eq m hm', keySum_eq xs hx.1, hk,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem monos_ok : (monos 9 0 4).all (fun m => decide (m.length ≤ 4) &&
    m.all fun i => decide (i < 9)) = true := by decide +kernel

theorem unpack_mem (w : ℕ) (ms : List (List ℕ)) (n : ℕ) :
    ∀ t ∈ unpack w ms n, t.1 ∈ ms := by
  induction ms generalizing n with
  | nil => intro t ht; simp [unpack] at ht
  | cons m ms ih =>
    intro t ht
    change t ∈ bif izero _ then unpack w ms _ else (m, _) :: unpack w ms _ at ht
    revert ht
    cases izero (Int.subNatNat (Nat.mod n (Nat.pow 2 w)) (Nat.pow 2 (Nat.sub w 1)))
    · intro ht
      rcases List.mem_cons.1 ht with rfl | ht
      · simp
      · exact List.mem_cons_of_mem _ (ih _ t ht)
    · intro ht
      exact List.mem_cons_of_mem _ (ih _ t ht)

/-- The polynomial claimed for a job. -/
@[expose] noncomputable def claim (q : List ℕ) : List (List ℕ × ℤ) :=
  unpack 16 (monos 9 0 4) (joinL q)

theorem eval_entsOf (D : Fin 9 → ℂ) (hD : ∀ i, D i ≠ 0) (xs : List ℕ) (hx : denOk xs = true)
    (q : List ℕ) : Ent.eval (keyV D) (entsOf xs (claim q)) =
      polV (ringOps ℂ) (list9 D) (claim q) * invP D xs := by
  have h : ∀ t ∈ claim q, t.1.length ≤ 4 ∧ ∀ i ∈ t.1, i < 9 := by
    intro t ht
    have := List.all_eq_true.1 monos_ok _ (unpack_mem _ _ _ t ht)
    simpa using this
  generalize claim q = Q at h
  induction Q with
  | nil => simp [entsOf, polV, ringOps]
  | cons t Q ih =>
    have h1 := h t (by simp)
    change Ent.eval (keyV D) ((Nat.sub (Nat.add keyZero (keySum xs)) (keySum t.1), t.2) ::
      entsOf xs Q) = (((t.2 : ℤ) : ℂ) * monV (ringOps ℂ) (list9 D) t.1 +
        polV (ringOps ℂ) (list9 D) Q) * invP D xs
    rw [Ent.eval_cons, ih fun t ht => h t (by simp [ht]), term_eq D hD xs t.1 hx h1.1 h1.2]
    ring

/-! ### The target -/

/-- The terms of the target, multiplied by `-2` and by the sign of the metric convention. Terms
whose coefficient vanishes at `d = 4` are dropped. -/
@[expose] noncomputable def targetEnts (T : LinComb) : List Ent :=
  List.rec [] (fun t _ ih => (fun c => bif izero c then ih else
    [(keyL t.1 0, Int.mul (Int.mul (-2) (signL t.1)) c)] :: ih) (hornerZ 4 t.2)) T

/-- The labels of the target are in range. -/
@[expose] def targetOk (T : LinComb) : Bool :=
  T.all fun t => decide (t.1.length = 9) && t.1.all fun x => decide (-8 ≤ x) && decide (x < 8)

theorem kira_eq (D : Fin 9 → ℂ) (ν : List ℤ) (hl : ν.length = 9)
    (hr : ∀ x ∈ ν, -8 ≤ x ∧ x < 8) :
    seTraceEvalKiraLabel D ν = (signL ν : ℂ) * keyV D (keyL ν 0) := by
  match ν, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _ =>
    have hr' := hr
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true] at hr
    have hk : (keyL [a0, a1, a2, a3, a4, a5, a6, a7, a8] 0 : ℤ) =
        ∑ i : Fin 9, (![a0, a1, a2, a3, a4, a5, a6, a7, a8] i + 8) * 16 ^ (8 - i.val) := by
      have e : ∀ x : ℤ, -8 ≤ x → (Int.toNat (Int.add x 8) : ℤ) = x + 8 := fun x hx =>
        Int.toNat_of_nonneg (by change 0 ≤ x + 8; omega)
      simp only [keyL, Nat.add_eq, Nat.mul_eq]
      push_cast
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      rw [e a0 (by omega), e a1 (by omega), e a2 (by omega), e a3 (by omega), e a4 (by omega),
        e a5 (by omega), e a6 (by omega), e a7 (by omega), e a8 (by omega)]
      simp
      ring
    rw [seTraceEvalKiraLabel_eq, keyV_eq D _ _ ?_ ?_ hk]
    · have hs : (∏ i : Fin 9, (-1 : ℂ) ^ (-([a0, a1, a2, a3, a4, a5, a6, a7, a8].getD i.val 0))) =
          (signL [a0, a1, a2, a3, a4, a5, a6, a7, a8] : ℂ) := by
        have e : ∀ x : ℤ, -8 ≤ x → (-1 : ℂ) ^ (-x) = (-1 : ℂ) ^ (Int.toNat (Int.add x 8)) := by
          intro x hx
          obtain ⟨n, hn⟩ : ∃ n : ℕ, x + 8 = n := Int.eq_ofNat_of_zero_le (by omega)
          rw [show Int.add x 8 = (n : ℤ) from hn, Int.toNat_natCast,
            show -x = 8 - (n : ℤ) by omega, zpow_sub₀ (by norm_num), zpow_natCast]
          rcases Nat.even_or_odd n with h | h
          · rw [h.neg_one_pow]; norm_num
          · rw [h.neg_one_pow]; norm_num
        have hs2 : ∀ n : ℕ, ((bif Nat.beq (Nat.mod n 2) 0 then 1 else -1 : ℤ) : ℂ) =
            (-1 : ℂ) ^ n := by
          intro n
          rcases Nat.even_or_odd n with h | h
          · rw [h.neg_one_pow, show Nat.mod n 2 = 0 from Nat.even_iff.1 h]; simp
          · rw [h.neg_one_pow, show Nat.mod n 2 = 1 from Nat.odd_iff.1 h]; simp
        rw [signL, hs2]
        simp only [Nat.add_eq, pow_add, Fin.prod_univ_succ,
          Fin.prod_univ_zero]
        rw [← e a0 (by omega), ← e a1 (by omega), ← e a2 (by omega), ← e a3 (by omega),
          ← e a4 (by omega), ← e a5 (by omega), ← e a6 (by omega), ← e a7 (by omega),
          ← e a8 (by omega)]
        rfl
      rw [hs]
      congr 1
    · intro i; fin_cases i <;> simp <;> omega
    · intro i; fin_cases i <;> simp <;> omega

theorem eval_targetEnts (D : Fin 9 → ℂ) (T : LinComb) (h : targetOk T = true) :
    ((targetEnts T).map (Ent.eval (keyV D))).sum =
      -2 * LinComb.eval (seTraceEvalKiraLabel D) 4 T := by
  induction T with
  | nil => simp [targetEnts]
  | cons t T ih =>
    simp only [targetOk, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    have hc : Poly.eval (4 : ℂ) t.2 = ((hornerZ 4 t.2 : ℤ) : ℂ) := by
      rw [hornerZ_eq, cast_evalZ]; push_cast; rfl
    change ((bif izero (hornerZ 4 t.2) then targetEnts T else
      [(keyL t.1 0, Int.mul (Int.mul (-2) (signL t.1)) (hornerZ 4 t.2))] ::
        targetEnts T).map _).sum = _
    rw [LinComb.eval_cons, kira_eq D t.1 h1 h2, hc]
    cases hz : izero (hornerZ 4 t.2)
    · rw [Bool.cond_false, List.map_cons, List.sum_cons, ih h3, Ent.eval_cons, Ent.eval_nil,
        show ∀ a b : ℤ, Int.mul a b = a * b from fun _ _ => rfl,
        show ∀ a b : ℤ, Int.mul a b = a * b from fun _ _ => rfl]
      push_cast
      ring
    · rw [Bool.cond_true, ih h3, eq_zero_of_izero hz]
      simp

theorem eval_rApp (J : List ℤ → ℂ) (d : ℂ) (l m : LinComb) :
    LinComb.eval J d (rApp l m) = LinComb.eval J d l + LinComb.eval J d m := by
  rw [rApp_eq]
  induction l with
  | nil => simp
  | cons a l ih => rw [List.cons_append, LinComb.eval_cons, LinComb.eval_cons, ih, add_assoc]

/-! ### The comparison -/

variable (fam : Fin 10)

/-- The variables of the common denominator of insertion `j`. -/
@[expose] def denVars (j : Fin 5) : List ℕ :=
  [0, 1, 2, slotNum fam j 0, slotNum fam j 1, slotNum fam j 2, slotNum fam j 3, slotNum fam j 4,
    slotNum fam j 5]

/-- The terms of the claims of insertion `j`. -/
@[expose] noncomputable def insEnts (q : ℕ → List ℕ) (j : Fin 5) : List Ent :=
  entsOf (denVars fam j) (claim (q 0)) :: entsOf (denVars fam j) (claim (q 1)) ::
    ([0, 1, 2, 3, 4] : List (Fin 5)).map fun s => bif Nat.beq s.val j.val then [] else
      entsOf ((seTraceSegmentOrder fam s).val :: denVars fam j) (claim (q (2 + s.val)))

/-- The comparison of the claims with the target. The number list `q j p` belongs to job `p` of
insertion `j`: `jobA`, `jobB`, and `jobS` for the segment `p - 2`. -/
@[expose] noncomputable def finalCheck (q : ℕ → ℕ → List ℕ) (T : LinComb) : Bool :=
  targetOk T && isNil (tree 64 (rApp (targetEnts T)
    (rCat (fun j : Fin 5 => insEnts fam (q j.val) j) [0, 1, 2, 3, 4])))

theorem denVars_ok : ∀ (fam : Fin 10) (j : Fin 5), denOk (denVars fam j) = true ∧
    ∀ s : Fin 5, denOk ((seTraceSegmentOrder fam s).val :: denVars fam j) = true := by
  decide +kernel

theorem jobs_ok : ∀ (fam : Fin 10) (j : Fin 5), (jobA fam j).ok = true ∧ (jobB fam j).ok = true ∧
    ∀ s : Fin 5, (jobS fam j s).ok = true := by
  decide +kernel

variable (k₁ k₂ k₃ : Fin 4 → ℂ)

/-- The value of a checked job. -/
theorem job_val {K : Kin} (hK : K.ok fam = true) (J : Job) (hJ : J.ok = true) (q : List ℕ)
    (h : checkJob K J q = true) : J.val (letterV fam k₁ k₂ k₃) =
      polV (ringOps ℂ) (list9 (seTraceDen fam k₁ k₂ k₃)) (claim q) := by
  obtain ⟨hc, he⟩ := checkT_sound K (runJob J) _ h
  rw [← trace_runJob _ J hJ, ← Kin.trace_den fam k₁ k₂ k₃ hK _ _ hc]
  exact he _

theorem invP_cons (D : Fin 9 → ℂ) (i : Fin 9) (xs : List ℕ) :
    invP D (i.val :: xs) = invP D xs / D i := by
  have h : getDA ((ringOps ℂ).ofInt 0) (list9 D) i.val = D i := by fin_cases i <;> rfl
  change (getDA ((ringOps ℂ).ofInt 0) (list9 D) i.val * monV (ringOps ℂ) (list9 D) xs)⁻¹ = _
  rw [h, mul_inv, invP]
  ring

theorem invP_denVars (j : Fin 5) : invP (seTraceDen fam k₁ k₂ k₃) (denVars fam j) =
    1 / (seTraceDen fam k₁ k₂ k₃ 0 * seTraceDen fam k₁ k₂ k₃ 1 * seTraceDen fam k₁ k₂ k₃ 2 *
      elDen fam j k₁ k₂ k₃) := by
  have h0 : ∀ xs, invP (seTraceDen fam k₁ k₂ k₃) (0 :: xs) = _ := invP_cons _ 0
  have h1 : ∀ xs, invP (seTraceDen fam k₁ k₂ k₃) (1 :: xs) = _ := invP_cons _ 1
  have h2 : ∀ xs, invP (seTraceDen fam k₁ k₂ k₃) (2 :: xs) = _ := invP_cons _ 2
  have hn : invP (seTraceDen fam k₁ k₂ k₃) [] = 1 := by simp [invP, monV, ringOps]
  unfold denVars slotNum
  rw [h0, h1, h2]
  simp only [invP_cons, hn, elDen, Fin.prod_univ_six, seTraceElectronDen]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **The trace identity of a family.** -/
theorem trace_identity {K : Kin} (hK : K.ok fam = true) (q : ℕ → ℕ → List ℕ) (T : LinComb)
    (hA : ∀ j : Fin 5, checkJob K (jobA fam j) (q j.val 0) = true)
    (hB : ∀ j : Fin 5, checkJob K (jobB fam j) (q j.val 1) = true)
    (hS : ∀ j s : Fin 5, s ≠ j → checkJob K (jobS fam j s) (q j.val (2 + s.val)) = true)
    (hF : finalCheck fam q T = true) (hD : ∀ i, seTraceDen fam k₁ k₂ k₃ i ≠ 0) :
    ∑ j : Fin 5, seCovNumerator fam j k₁ k₂ k₃ / seCovDenominator fam j k₁ k₂ k₃ =
      1 / 48 * LinComb.eval (seTraceEvalKiraLabel (seTraceDen fam k₁ k₂ k₃)) 4 T := by
  set D := seTraceDen fam k₁ k₂ k₃ with hDd
  have hj : ∀ j : Fin 5, 96 * (seCovNumerator fam j k₁ k₂ k₃ / seCovDenominator fam j k₁ k₂ k₃) =
      ((insEnts fam (q j.val) j).map (Ent.eval (keyV D))).sum := by
    intro j
    obtain ⟨o1, o2⟩ := denVars_ok fam j
    obtain ⟨p1, p2, p3⟩ := jobs_ok fam j
    have hs : ∀ s : Fin 5, Ent.eval (keyV D) (bif Nat.beq s.val j.val then [] else
        entsOf ((seTraceSegmentOrder fam s).val :: denVars fam j) (claim (q j.val (2 + s.val)))) =
        (jobS fam j s).val (letterV fam k₁ k₂ k₃) / D (seTraceSegmentOrder fam s) *
          invP D (denVars fam j) := by
      intro s
      by_cases h : s = j
      · subst h
        have h0 : segSign s s = 0 := by simp [segSign]
        rw [jobS_val, h0]
        simp
      · have hb : Nat.beq s.val j.val = false := by
          rw [← Bool.not_eq_true, Nat.beq_eq]; exact fun e => h (Fin.ext e)
        rw [hb, Bool.cond_false, eval_entsOf D hD _ (o2 s),
          ← job_val fam k₁ k₂ k₃ hK _ (p3 s) _ (hS j s h), invP_cons]
        ring
    rw [seCov_eq_jobs fam j k₁ k₂ k₃ hD]
    simp only [insEnts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hs]
    rw [eval_entsOf D hD _ o1, eval_entsOf D hD _ o1, ← job_val fam k₁ k₂ k₃ hK _ p1 _ (hA j),
      ← job_val fam k₁ k₂ k₃ hK _ p2 _ (hB j), invP_denVars]
    simp only [Fin.sum_univ_five]
    ring
  simp only [finalCheck, Bool.and_eq_true] at hF
  obtain ⟨hT, hF⟩ := hF
  have h0 := Ent.eval_tree (keyV D) 64 (rApp (targetEnts T)
    (rCat (fun j : Fin 5 => insEnts fam (q j.val) j) [0, 1, 2, 3, 4]))
  have hnil : ∀ l : Ent, isNil l = true → l = [] := by
    intro l hl
    cases l with
    | nil => rfl
    | cons _ _ => exact absurd hl (by simp [isNil])
  have hcat : rCat (fun j : Fin 5 => insEnts fam (q j.val) j) [0, 1, 2, 3, 4] =
      insEnts fam (q 0) 0 ++ (insEnts fam (q 1) 1 ++ (insEnts fam (q 2) 2 ++
        (insEnts fam (q 3) 3 ++ (insEnts fam (q 4) 4 ++ [])))) := by
    simp only [rCat, rApp_eq]
    rfl
  rw [hnil _ hF, Ent.eval_nil, rApp_eq, List.map_append, List.sum_append,
    eval_targetEnts D T hT, hcat] at h0
  simp only [List.map_append, List.sum_append, List.map_nil, List.sum_nil] at h0
  have e0 := hj 0
  have e1 := hj 1
  have e2 := hj 2
  have e3 := hj 3
  have e4 := hj 4
  rw [Fin.sum_univ_five]
  change _ = ((insEnts fam (q 0) 0).map _).sum at e0
  change _ = ((insEnts fam (q 1) 1).map _).sum at e1
  change _ = ((insEnts fam (q 2) 2).map _).sum at e2
  change _ = ((insEnts fam (q 3) 3).map _).sum at e3
  change _ = ((insEnts fam (q 4) 4).map _).sum at e4
  linear_combination (e0 + e1 + e2 + e3 + e4 - h0) / 96

end QED.ThreeLoopE.SetETrace.Check
