/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLCertEnd
import QED.Polylog.ExtraIntegrals
import QED.Polylog.HPLShuffle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reflective HPL integrals: the evaluator

A certificate `QED.Polylog.HPL.HplCert` consists of a density (a sum of rational functions times
products of harmonic polylogarithms over `{0, 1, -1}`), a primitive and a value. Its checker
`QED.Polylog.HPL.HplCert.check` is meant to be run by `decide +kernel`. It verifies that

* the derivative of the primitive is the density, by collecting numerators word by word;
* the density has no pole at `0` or `1` after cancellation (so it is integrable);
* the primitive has limits at `0` and `1` (all poles and all powers of the logarithm cancel), and
  their difference is the value.

## Main result

* `QED.Polylog.HPL.HplCert.integral_eq`: if the check passes and `f` equals the density on `(0, 1)`,
  then `f` is integrable on `(0, 1)` and its integral is the value. The conclusion does not mention
  the primitive, and there is no analytic hypothesis.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory QED.Algebra.IBPCert

namespace QED.Polylog.HPL

open Letter

/-! ### Vanishing of a sum of terms -/

/-- Comparison of letters. -/
def hplCertLetterCmp : Letter → Letter → Ordering
  | zero, zero => .eq
  | zero, _ => .lt
  | one, zero => .gt
  | one, one => .eq
  | one, negOne => .lt
  | negOne, negOne => .eq
  | negOne, _ => .gt

/-- Lexicographic comparison of words. -/
def hplCertWordCmp : List Letter → List Letter → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: u, b :: v =>
    match hplCertLetterCmp a b with
    | .eq => hplCertWordCmp u v
    | o => o

theorem eq_of_hplCertWordCmp : ∀ u v, hplCertWordCmp u v = .eq → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [hplCertWordCmp] at h
  | _ :: _, [], h => by simp [hplCertWordCmp] at h
  | a :: u, b :: v, h => by
    have ih := eq_of_hplCertWordCmp u v
    cases a <;> cases b <;> simp_all [hplCertWordCmp, hplCertLetterCmp]

/-- The largest value of `f` on a list. -/
def hplCertMax (f : HplCertTerm → ℕ) : List HplCertTerm → ℕ
  | [] => 0
  | T :: L => let m := hplCertMax f L; bif Nat.ble (f T) m then m else f T

theorem le_hplCertMax (f : HplCertTerm → ℕ) : ∀ {L : List HplCertTerm} {T : HplCertTerm},
    T ∈ L → f T ≤ hplCertMax f L
  | U :: L, T, h => by
    simp only [hplCertMax]
    rcases List.mem_cons.1 h with rfl | h
    · cases hb : Nat.ble (f T) (hplCertMax f L)
      · simp
      · simpa using Nat.le_of_ble_eq_true hb
    · have ih := le_hplCertMax f h
      cases hb : Nat.ble (f U) (hplCertMax f L)
      · have : ¬f U ≤ hplCertMax f L := fun h' => by simp [Nat.ble_eq_true_of_le h'] at hb
        simp only [Bool.cond_false]; omega
      · simpa using ih

/-- `n`-fold product by a polynomial. -/
def hplCertPolyPow (q : Poly) : ℕ → Poly → Poly
  | 0, p => p
  | n + 1, p => Poly.mul q (hplCertPolyPow q n p)

theorem hplCertPolyPow_eval (q : Poly) (x : ℝ) (p : Poly) : ∀ n,
    Poly.eval x (hplCertPolyPow q n p) = Poly.eval x q ^ n * Poly.eval x p
  | 0 => by simp [hplCertPolyPow]
  | n + 1 => by rw [hplCertPolyPow, Poly.eval_mul, hplCertPolyPow_eval q x p n]; ring

/-- A term over the common denominator `xᴬ (1 - x)ᴮ (1 + x)ᶜ`. -/
def HplCertTerm.numer (A B C : ℕ) (T : HplCertTerm) : List Letter × List HplCertK :=
  (T.word, (hplCertPolyPow [0, 1] (A - T.e0) (hplCertPolyPow [1, -1] (B - T.e1)
    (hplCertPolyPow [1, 1] (C - T.en) T.poly))).map fun c => HplCertK.smul ⟨c, 0⟩ T.coef)

/-- The value of a numerator. -/
noncomputable def hplCertNumVal (x : ℝ) (w : List Letter) (p : List HplCertK) : ℝ :=
  hplCertEval HplCertK.val x p * hpl w x

theorem hplCert_eval_numer (x : ℝ) (K : HplCertK) : ∀ p : Poly,
    hplCertEval HplCertK.val x (p.map fun c => HplCertK.smul ⟨c, 0⟩ K) = K.val * Poly.eval x p
  | [] => by simp [hplCertEval]
  | c :: p => by
    simp only [List.map_cons, hplCertEval, HplCertK.val_smul, hplCert_eval_numer x K p,
      Poly.eval_cons, HplCertQ.val]
    push_cast; ring

theorem HplCertTerm.numer_val {A B C : ℕ} {T : HplCertTerm} (hA : T.e0 ≤ A) (hB : T.e1 ≤ B)
    (hC : T.en ≤ C) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hplCertNumVal x (T.numer A B C).1 (T.numer A B C).2 =
      x ^ A * (1 - x) ^ B * (1 + x) ^ C * T.val x := by
  have h0 : x ≠ 0 := hx.1.ne'
  have h1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have h2 : 1 + x ≠ 0 := by linarith [hx.1]
  have key : ∀ {y : ℝ} {m n : ℕ}, y ≠ 0 → m ≤ n → y ^ (n - m) = y ^ n * y⁻¹ ^ m :=
    fun hy h => by rw [pow_sub₀ _ hy h, inv_pow]
  have e1 : Poly.eval x ([0, 1] : Poly) = x := by simp [Poly.eval]
  have e2 : Poly.eval x ([1, -1] : Poly) = 1 - x := by simp [Poly.eval]; ring
  have e3 : Poly.eval x ([1, 1] : Poly) = 1 + x := by simp [Poly.eval]
  simp only [numer, hplCertNumVal, hplCert_eval_numer, hplCertPolyPow_eval, e1, e2, e3, val, rat,
    key h0 hA, key h1 hB, key h2 hC]
  ring

/-- One round of pairwise merging of numerators. -/
def hplCertPairs : List (List (List Letter × List HplCertK)) →
    List (List (List Letter × List HplCertK))
  | l :: m :: rest =>
    hplCertMerge hplCertWordCmp (hplCertZip HplCertK.add) (List.all · HplCertK.isZero) l m ::
      hplCertPairs rest
  | ls => ls

/-- Balanced merging. -/
def hplCertTree : ℕ → List (List (List Letter × List HplCertK)) →
    List (List Letter × List HplCertK)
  | 0, ls => ls.flatten
  | n + 1, ls =>
    match ls with
    | [] => []
    | [l] => l
    | l :: m :: rest => hplCertTree n (hplCertPairs (l :: m :: rest))

theorem hplCertSum_num_merge (x : ℝ) (l m : List (List Letter × List HplCertK)) :
    hplCertSum (hplCertNumVal x) (hplCertMerge hplCertWordCmp (hplCertZip HplCertK.add)
      (List.all · HplCertK.isZero) l m) =
      hplCertSum (hplCertNumVal x) l + hplCertSum (hplCertNumVal x) m :=
  hplCertSum_merge eq_of_hplCertWordCmp
    (fun w p q => by simp only [hplCertNumVal, hplCertEval_zip HplCertK.val_add, add_mul])
    (fun w p h => by
      have := HplCertL.val_eq_zero x (P := p) h
      simp only [HplCertL.val] at this
      rw [hplCertNumVal, this, zero_mul]) l m

theorem hplCertPairs_sum (x : ℝ) : ∀ ls : List (List (List Letter × List HplCertK)),
    ((hplCertPairs ls).map (hplCertSum (hplCertNumVal x))).sum =
      (ls.map (hplCertSum (hplCertNumVal x))).sum
  | [] => rfl
  | [_] => rfl
  | l :: m :: rest => by
    simp only [hplCertPairs, List.map_cons, List.sum_cons, hplCertSum_num_merge,
      hplCertPairs_sum x rest]
    ring

theorem hplCertTree_sum (x : ℝ) : ∀ (n : ℕ) (ls : List (List (List Letter × List HplCertK))),
    hplCertSum (hplCertNumVal x) (hplCertTree n ls) =
      (ls.map (hplCertSum (hplCertNumVal x))).sum
  | 0, ls => by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      simp only [hplCertTree, List.flatten_cons, hplCertSum_append, List.map_cons,
        List.sum_cons] at ih ⊢
      rw [ih]
  | _ + 1, [] => rfl
  | _ + 1, [l] => by simp [hplCertTree]
  | n + 1, l :: m :: rest => by rw [hplCertTree, hplCertTree_sum x n, hplCertPairs_sum]

/-- Whether a sum of terms vanishes identically, by collecting numerators word by word. -/
def hplCertVanish (L : List HplCertTerm) : Bool :=
  let A := hplCertMax HplCertTerm.e0 L
  let B := hplCertMax HplCertTerm.e1 L
  let C := hplCertMax HplCertTerm.en L
  (hplCertTree 40 (L.map fun T => [T.numer A B C])).all fun t => t.2.all HplCertK.isZero

theorem hplCertVanish_sound {L : List HplCertTerm} (h : hplCertVanish L = true) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : hplCertVal L x = 0 := by
  unfold hplCertVanish at h
  set A := hplCertMax HplCertTerm.e0 L
  set B := hplCertMax HplCertTerm.e1 L
  set C := hplCertMax HplCertTerm.en L
  have hz : ∀ l : List (List Letter × List HplCertK),
      (l.all fun t => t.2.all HplCertK.isZero) = true → hplCertSum (hplCertNumVal x) l = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons t l ih =>
      intro h
      rw [List.all_cons, Bool.and_eq_true] at h
      have := HplCertL.val_eq_zero x (P := t.2) h.1
      simp only [HplCertL.val] at this
      rw [hplCertSum, ih h.2, hplCertNumVal, this, zero_mul, add_zero]
  have h1 := hz _ h
  rw [hplCertTree_sum, List.map_map] at h1
  have h2 : ∀ K : List HplCertTerm, (∀ T ∈ K, T ∈ L) →
      (K.map (hplCertSum (hplCertNumVal x) ∘ fun T => [T.numer A B C])).sum =
        x ^ A * (1 - x) ^ B * (1 + x) ^ C * hplCertVal K x := by
    intro K
    induction K with
    | nil => intro _; simp
    | cons T K ih =>
      intro hK
      have hT := hK T (by simp)
      rw [List.map_cons, List.sum_cons, ih fun U hU => hK U (by simp [hU]), hplCertVal_cons,
        mul_add, Function.comp_apply, hplCertSum, hplCertSum, add_zero,
        HplCertTerm.numer_val (le_hplCertMax _ hT) (le_hplCertMax _ hT) (le_hplCertMax _ hT) hx]
  rw [h2 L fun _ h => h] at h1
  have h3 : x ^ A * (1 - x) ^ B * (1 + x) ^ C ≠ 0 := by
    have := hx.1; have := sub_pos.2 hx.2; positivity
  exact (mul_eq_zero.1 h1).resolve_left h3

/-! ### Derivatives -/

/-- The derivative of a polynomial, with coefficients multiplied from `n` on. -/
def hplCertPolyDer : ℕ → Poly → Poly
  | _, [] => []
  | n, a :: p => Int.mul (.ofNat n) a :: hplCertPolyDer (n + 1) p

theorem hasDerivAt_hplCertPoly (x : ℝ) : ∀ (n : ℕ) (p : Poly),
    HasDerivAt (fun x => x ^ (n + 1) * Poly.eval x p)
      (x ^ n * Poly.eval x (hplCertPolyDer (n + 1) p)) x
  | n, [] => by simpa [hplCertPolyDer] using hasDerivAt_const x (0 : ℝ)
  | n, a :: p => by
    have h := ((hasDerivAt_pow (n + 1) x).mul_const (a : ℝ)).add
      (hasDerivAt_hplCertPoly x (n + 1) p)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · simp only [hplCertPolyDer, Poly.eval_cons, Poly.int_mul_eq, Nat.add_sub_cancel,
        Int.ofNat_eq_natCast]
      push_cast; ring
    · simp only [Poly.eval_cons, Pi.add_apply]; ring

theorem hasDerivAt_hplCertPoly_tail (x : ℝ) (p : Poly) :
    HasDerivAt (fun x => Poly.eval x p) (Poly.eval x (hplCertPolyDer 0 p).tail) x := by
  cases p with
  | nil => simpa [hplCertPolyDer] using hasDerivAt_const x (0 : ℝ)
  | cons a p => simpa [hplCertPolyDer] using (hasDerivAt_hplCertPoly x 0 p).const_add (a : ℝ)

/-- The derivative of a term. -/
def HplCertTerm.deriv (T : HplCertTerm) : List HplCertTerm :=
  { T with poly := (hplCertPolyDer 0 T.poly).tail } ::
  { T with poly := Poly.smul (Int.negOfNat T.e0) T.poly, e0 := T.e0 + 1 } ::
  { T with poly := Poly.smul (.ofNat T.e1) T.poly, e1 := T.e1 + 1 } ::
  { T with poly := Poly.smul (Int.negOfNat T.en) T.poly, en := T.en + 1 } ::
  match T.word with
  | [] => []
  | zero :: w => [{ T with e0 := T.e0 + 1, word := w }]
  | one :: w => [{ T with e1 := T.e1 + 1, word := w }]
  | negOne :: w => [{ T with en := T.en + 1, word := w }]

theorem HplCertTerm.hasDerivAt (T : HplCertTerm) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt T.val (hplCertVal T.deriv x) x := by
  have h0 : x ≠ 0 := hx.1.ne'
  have h1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have h2 : 1 + x ≠ 0 := by linarith [hx.1]
  have key : ∀ {g : ℝ → ℝ} {g' : ℝ} (n : ℕ), HasDerivAt g g' x → g x ≠ 0 →
      HasDerivAt (fun x => (g x)⁻¹ ^ n) (-(n * g') * (g x)⁻¹ ^ (n + 1)) x := by
    intro g g' n hg hne
    refine ((hg.fun_inv hne).fun_pow n).congr_deriv ?_
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, div_eq_mul_inv, ← inv_pow]; ring
  have d0 := key T.e0 (hasDerivAt_id' x) h0
  have d1 := key T.e1 ((hasDerivAt_id' x).const_sub 1) h1
  have d2 := key T.en ((hasDerivAt_id' x).const_add 1) h2
  have dr := ((((hasDerivAt_hplCertPoly_tail x T.poly).const_mul T.coef.val).mul d0).mul d1).mul d2
  obtain ⟨K, p, a, b, c, w⟩ := T
  cases w with
  | nil =>
    have h := dr.mul (hasDerivAt_const x (1 : ℝ))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · simp only [deriv, hplCertVal_cons, hplCertVal_nil, val, rat, hpl_nil, Poly.eval_smul,
        Int.negOfNat_eq, Int.ofNat_eq_natCast, Pi.mul_apply]
      push_cast; ring
    · simp only [val, rat, hpl_nil, Pi.mul_apply]
  | cons l w =>
    have h := dr.mul (hasDerivAt_hpl_cons l w hx)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · cases l <;>
      · simp only [deriv, hplCertVal_cons, hplCertVal_nil, val, rat, Poly.eval_smul,
          Int.negOfNat_eq, Int.ofNat_eq_natCast, Pi.mul_apply, kernel_zero, kernel_one,
          kernel_negOne]
        push_cast; ring
    · simp only [val, rat, Pi.mul_apply]

theorem hasDerivAt_hplCertVal {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ∀ L : List HplCertTerm,
    HasDerivAt (hplCertVal L) (hplCertVal (L.flatMap HplCertTerm.deriv) x) x
  | [] => hasDerivAt_const x 0
  | T :: L => by
    rw [List.flatMap_cons, hplCertVal_append]
    exact (T.hasDerivAt hx).add (hasDerivAt_hplCertVal hx L)

/-! ### Limits and integrability -/

/-- The value of a series all of whose coefficients vanish except the constant one of the last. -/
def hplCertLim : HplCertS → Option HplCertK
  | [] => none
  | [[]] => some []
  | [c :: P] => bif HplCertL.isZero P then some c else none
  | P :: S => bif HplCertL.isZero P then hplCertLim S else none

theorem hplCertLim_val : ∀ {S : HplCertS} {c : HplCertK} {M : ℕ}, hplCertLim S = some c →
    S.length = M + 1 → ∀ t, S.val t = t ^ M * c.val
  | [], _, _, h, _, _ => by simp [hplCertLim] at h
  | [[]], c, M, h, hl, t => by
    simp only [hplCertLim, Option.some.injEq] at h
    simp [← h, HplCertS.val_cons, HplCertL.val, hplCertEval]
  | [a :: P], c, M, h, hl, t => by
    cases hP : HplCertL.isZero P <;> simp only [hplCertLim, hP, Bool.cond_true, Bool.cond_false,
      reduceCtorEq, Option.some.injEq] at h
    have hM : M = 0 := by simpa using hl.symm
    have := HplCertL.val_eq_zero (log t) hP
    simp only [HplCertL.val] at this
    simp [← h, hM, HplCertS.val_cons, HplCertL.val, hplCertEval, this]
  | P :: Q :: S, c, M, h, hl, t => by
    have h' : (bif HplCertL.isZero P then hplCertLim (Q :: S) else none) = some c := by
      cases P <;> exact h
    cases hP : HplCertL.isZero P <;>
      simp only [hP, Bool.cond_true, Bool.cond_false, reduceCtorEq] at h'
    obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨S.length, by simpa using hl.symm⟩
    rw [HplCertS.val_cons, HplCertL.val_eq_zero _ hP,
      hplCertLim_val (M := N) h' (by simpa using hl) t]
    ring

theorem hplCert_tendsto {s : Bool} {M : ℕ} {L : List HplCertTerm} {c : HplCertK}
    (hok : hplCertEndOk s M L = true) (hc : hplCertLim (hplCertEnd s M L) = some c) :
    Tendsto (fun t => hplCertVal L (hplCertChart s t)) (𝓝[>] 0) (𝓝 c.val) := by
  obtain ⟨hl, C, hC, hb⟩ := hplCertEnd_exp s M L hok
  have h0 : Tendsto (fun t : ℝ => C * √t) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this.const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have hp : 0 < t ^ M := pow_pos ht.1 M
  have h := hb t ht
  rw [hplCertLim_val hc hl, ← mul_sub, abs_mul, abs_of_pos hp, mul_left_comm] at h
  exact le_of_mul_le_mul_left h hp

/-- Whether all coefficients of a series but the last vanish. -/
def hplCertReg0 : HplCertS → Bool
  | [] => true
  | [_] => true
  | P :: S => HplCertL.isZero P && hplCertReg0 S

theorem hplCertReg0_val : ∀ {S : HplCertS} {M : ℕ}, hplCertReg0 S = true → S.length = M + 1 →
    ∃ P : HplCertL, ∀ t, S.val t = t ^ M * P.val (log t)
  | [], _, _, h => by simp at h
  | [P], M, _, hl => by
    have hM : M = 0 := by simpa using hl.symm
    exact ⟨P, fun t => by simp [hM, HplCertS.val_cons]⟩
  | P :: Q :: S, M, h, hl => by
    simp only [hplCertReg0, Bool.and_eq_true] at h
    obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨S.length, by simpa using hl.symm⟩
    obtain ⟨R, hR⟩ := hplCertReg0_val (S := Q :: S) (M := N) h.2 (by simpa using hl)
    exact ⟨R, fun t => by rw [HplCertS.val_cons, HplCertL.val_eq_zero _ h.1, hR]; ring⟩

/-- Whether a sum of terms has at most a power of a logarithm at an endpoint. -/
def hplCertRegular (s : Bool) (L : List HplCertTerm) : Bool :=
  let M := hplCertMax (HplCertTerm.pole s) L
  hplCertEndOk s M L && hplCertReg0 (hplCertEnd s M L)

theorem hplCertRegular_bound {s : Bool} {L : List HplCertTerm} (h : hplCertRegular s L = true) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      |hplCertVal L (hplCertChart s t)| ≤ C * t ^ (-(1 / 2) : ℝ) := by
  simp only [hplCertRegular, Bool.and_eq_true] at h
  set M := hplCertMax (HplCertTerm.pole s) L
  obtain ⟨hl, C, hC, hb⟩ := hplCertEnd_exp s M L h.1
  obtain ⟨P, hP⟩ := hplCertReg0_val h.2 hl
  obtain ⟨D, hD, hDb⟩ := hplCert_bound_L0 P
  refine ⟨C + D, by positivity, fun t ht => ?_⟩
  have hp : 0 < t ^ M := pow_pos ht.1 M
  have hs : 0 < √t := sqrt_pos.2 ht.1
  have h1 := hb t ht
  rw [hP, ← mul_sub, abs_mul, abs_of_pos hp, mul_left_comm] at h1
  have h2 := le_of_mul_le_mul_left h1 hp
  have h3 := hDb t ht
  have hs1 : √t ≤ 1 :=
    (sqrt_le_sqrt (by linarith [ht.2] : t ≤ 1)).trans_eq sqrt_one
  rw [rpow_neg ht.1.le, ← sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ hs]
  have h4 : |hplCertVal L (hplCertChart s t)| ≤ C * √t + |P.val (log t)| := by
    have := abs_sub_abs_le_abs_sub (hplCertVal L (hplCertChart s t)) (P.val (log t))
    linarith
  calc |hplCertVal L (hplCertChart s t)| * √t ≤ (C * √t + |P.val (log t)|) * √t := by gcongr
    _ = C * (√t * √t) + |P.val (log t)| * √t := by ring
    _ ≤ C * 1 + D := by gcongr; nlinarith
    _ = C + D := by ring

theorem continuousOn_hplCertVal (L : List HplCertTerm) : ContinuousOn (hplCertVal L) (Ioo 0 1) :=
  fun _ hx => (hasDerivAt_hplCertVal hx L).continuousAt.continuousWithinAt

theorem hplCert_integrable {L : List HplCertTerm} (h0 : hplCertRegular false L = true)
    (h1 : hplCertRegular true L = true) : IntegrableOn (hplCertVal L) (Ioo 0 1) := by
  obtain ⟨C, hC, hc⟩ := hplCertRegular_bound h0
  obtain ⟨D, hD, hd⟩ := hplCertRegular_bound h1
  set E := |hplCertVal L (1 / 2)|
  have i1 : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have i2 : IntegrableOn (fun x : ℝ => (1 - x) ^ (-(1 / 2) : ℝ)) (Ioo 0 1) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left 1
    simp only [sub_zero, sub_self] at this
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 this.symm
  have i3 : IntegrableOn (fun _ : ℝ => E) (Ioo 0 1) := by simp
  refine (((i1.const_mul C).add (i2.const_mul D)).add i3).mono'
    ((continuousOn_hplCertVal L).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_))
  have p1 : 0 ≤ C * x ^ (-(1 / 2) : ℝ) := mul_nonneg hC (rpow_nonneg hx.1.le _)
  have p2 : 0 ≤ D * (1 - x) ^ (-(1 / 2) : ℝ) :=
    mul_nonneg hD (rpow_nonneg (sub_pos.2 hx.2).le _)
  have p3 : 0 ≤ E := abs_nonneg _
  simp only [Pi.add_apply, norm_eq_abs]
  rcases lt_trichotomy x (1 / 2) with h | h | h
  · have := hc x ⟨hx.1, h⟩
    simp only [hplCertChart, Bool.cond_false] at this
    linarith
  · rw [h] at p1 p2 ⊢; linarith
  · have := hd (1 - x) ⟨by linarith [hx.2], by linarith⟩
    simp only [hplCertChart, Bool.cond_true, sub_sub_cancel] at this
    linarith

/-! ### Certificates -/

/-- A term of a density: `C · p(x) · x⁻ᵃ (1 - x)⁻ᵇ (1 + x)⁻ᶜ` times a product of words. -/
structure HplCertProd where
  /-- The constant `C`. -/
  coef : HplCertK
  /-- The polynomial `p`, constant term first. -/
  poly : Poly
  /-- The order `a` of the pole at `0`. -/
  e0 : ℕ
  /-- The order `b` of the pole at `1`. -/
  e1 : ℕ
  /-- The order `c` of the pole at `-1`. -/
  en : ℕ
  /-- The words. -/
  words : List (List Letter)

/-- The value of a density term. -/
noncomputable def HplCertProd.val (T : HplCertProd) (x : ℝ) : ℝ :=
  T.coef.val * Poly.eval x T.poly * x⁻¹ ^ T.e0 * (1 - x)⁻¹ ^ T.e1 * (1 + x)⁻¹ ^ T.en *
    (T.words.map fun w => hpl w x).prod

/-- The iterated shuffle product of words. -/
def hplCertShuffle : List (List Letter) → List (List Letter)
  | [] => [[]]
  | [w] => [w]
  | w :: ws => (hplCertShuffle ws).flatMap (shuffle w)

theorem hplCertShuffle_sum {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ∀ ws : List (List Letter),
    ((hplCertShuffle ws).map fun w => hpl w x).sum = (ws.map fun w => hpl w x).prod
  | [] => by simp [hplCertShuffle]
  | [w] => by simp [hplCertShuffle]
  | w :: v :: ws => by
    have ih := hplCertShuffle_sum hx (v :: ws)
    have key : ∀ L : List (List Letter), ((L.flatMap (shuffle w)).map fun u => hpl u x).sum =
        hpl w x * (L.map fun u => hpl u x).sum := by
      intro L
      induction L with
      | nil => simp
      | cons u L ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ih, ← hpl_mul_hpl w u hx,
          List.map_cons, List.sum_cons, mul_add]
    rw [hplCertShuffle, key, ih, List.map_cons, List.prod_cons]
    · simp
    · simp

/-- The terms with single words of a density term. -/
def HplCertProd.expand (T : HplCertProd) : List HplCertTerm :=
  (hplCertShuffle T.words).map fun w => ⟨T.coef, T.poly, T.e0, T.e1, T.en, w⟩

theorem HplCertProd.expand_val (T : HplCertProd) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hplCertVal T.expand x = T.val x := by
  rw [val, ← hplCertShuffle_sum hx, ← List.sum_map_mul_left]
  simp only [expand, hplCertVal, List.map_map]
  rfl

/-- The value of a density. -/
noncomputable def hplCertDensity (L : List HplCertProd) (x : ℝ) : ℝ :=
  (L.map fun T => T.val x).sum

/-- A certificate for an integral over `(0, 1)`. -/
structure HplCert where
  /-- The density. -/
  density : List HplCertProd
  /-- A primitive of the density. -/
  prim : List HplCertTerm
  /-- The value of the integral. -/
  value : HplCertK

namespace HplCert

/-- The checker. -/
def check (c : HplCert) : Bool :=
  let D := c.density.flatMap HplCertProd.expand
  let A := hplCertMax (HplCertTerm.pole false) c.prim
  let B := hplCertMax (HplCertTerm.pole true) c.prim
  hplCertVanish (c.prim.flatMap HplCertTerm.deriv ++
    D.map fun T => { T with poly := Poly.neg T.poly }) &&
  (hplCertRegular false D && hplCertRegular true D) &&
  (hplCertEndOk false A c.prim && hplCertEndOk true B c.prim) &&
  match hplCertLim (hplCertEnd false A c.prim), hplCertLim (hplCertEnd true B c.prim) with
  | some a, some b => HplCertK.isZero (HplCertK.add (HplCertK.add c.value a)
      (HplCertK.smul ⟨-1, 0⟩ b))
  | _, _ => false

/-- **Soundness.** If the check passes and `f` is the density on `(0, 1)`, then `f` is integrable on
`(0, 1)` and its integral is the value of the certificate. -/
theorem integral_eq (c : HplCert) (h : c.check = true) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo (0 : ℝ) 1, f x = hplCertDensity c.density x) :
    IntegrableOn f (Ioo 0 1) ∧ ∫ x in Ioo (0 : ℝ) 1, f x = c.value.val := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hv, hr0, hr1⟩, he0, he1⟩, hl⟩ := h
  set D := c.density.flatMap HplCertProd.expand
  have hD : ∀ x ∈ Ioo (0 : ℝ) 1, hplCertVal D x = f x := by
    intro x hx
    rw [hf x hx]
    simp only [D, hplCertDensity]
    induction c.density with
    | nil => simp
    | cons T L ih =>
      rw [List.flatMap_cons, hplCertVal_append, ih, T.expand_val hx, List.map_cons, List.sum_cons]
  have hneg : ∀ (L : List HplCertTerm) (x : ℝ),
      hplCertVal (L.map fun T => { T with poly := Poly.neg T.poly }) x = -hplCertVal L x := by
    intro L x
    induction L with
    | nil => simp
    | cons T L ih =>
      rw [List.map_cons, hplCertVal_cons, ih, hplCertVal_cons]
      simp only [HplCertTerm.val, HplCertTerm.rat, Poly.eval_neg]; ring
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (hplCertVal c.prim) (f x) x := by
    intro x hx
    refine (hasDerivAt_hplCertVal hx c.prim).congr_deriv ?_
    have := hplCertVanish_sound hv hx
    rw [hplCertVal_append, hneg, hD x hx] at this
    linarith
  have hi : IntegrableOn f (Ioo 0 1) :=
    (integrableOn_congr_fun hD measurableSet_Ioo).1 (hplCert_integrable hr0 hr1)
  refine ⟨hi, ?_⟩
  split at hl
  · next a b ha hb =>
    have t0 := hplCert_tendsto he0 ha
    have t1 := (hplCert_tendsto he1 hb).comp tendsto_one_sub_nhdsLT_one
    simp only [Function.comp_def, hplCertChart, Bool.cond_true, Bool.cond_false,
      sub_sub_cancel] at t0 t1
    have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd hI t0 t1]
    have h2 := HplCertK.val_eq_zero hl
    simp only [HplCertK.val_add, HplCertK.val_smul, HplCertQ.val] at h2
    push_cast at h2
    linarith
  · simp at hl

end HplCert

/-- Unfold the value of an explicit density. -/
macro "hpl_cert_dens" : tactic => `(tactic| (
  simp only [hplCertDensity, HplCertProd.val, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_cons, List.prod_nil, Poly.eval_cons, Poly.eval_nil]
  hpl_cert_simp))

end QED.Polylog.HPL
