/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jBasic
public import QED.ThreeLoopE.SetEF3jLiftSmooth
import QED.ThreeLoopE.SetEF3jLiftChk0
import QED.ThreeLoopE.SetEF3jLiftChk1
import QED.ThreeLoopE.SetEF3jLiftChk2
import QED.ThreeLoopE.SetEF3jLiftChk3
import QED.ThreeLoopE.SetEF3jLiftChk4
import QED.ThreeLoopE.SetEF3jLiftChk5
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# The closed form of f3j is the Gaussian mean of the lifted target

`jLiftNum_eq_jMean`: for positive parameters and every complex `d`, the sum over the labels of
`QED.ThreeLoopE.SetECert.f3jTarget` of the Gaussian means of their lifts to the powers `jNu` equals
the closed form `jMean`.

Both sides are polynomials in `d` of degree at most `11`. At `d = 1, …, 12` the identity follows
from the kernel checks `jCheck`: the Horner scheme computes the left side as a polynomial in the
state (`horner_sound`), and the block coordinates turn it into the table of `jMean` (`check_sound`).
-/

public section

namespace QED.ThreeLoopE.SetEF3j

open QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector

/-! ### The Horner scheme -/

/-- Insertions along a list of denominators, with a list of powers. -/
noncomputable def insL : List (Fin 9) → List ℕ → ((Fin 9 → ℝ) → ℂ) → (Fin 9 → ℝ) → ℂ
  | i :: ds, k :: ks, f => (jIns i)^[k] (insL ds ks f)
  | _, _, f => f

/-- The function computed from a list of labels. -/
noncomputable def semL (d : ℤ) (ds : List (Fin 9)) (l : JItems) (β : Fin 9 → ℝ) : ℂ :=
  (l.map fun t => Poly.eval (d : ℂ) t.2 * insL ds t.1 (jGauss d) β).sum

theorem semL_cons (d : ℤ) (ds : List (Fin 9)) (t : List ℕ × Poly) (l : JItems) (β : Fin 9 → ℝ) :
    semL d ds (t :: l) β = Poly.eval (d : ℂ) t.2 * insL ds t.1 (jGauss d) β + semL d ds l β := by
  simp [semL]

theorem jPolyD_insL : ∀ (ds : List (Fin 9)) (ks : List ℕ), ks.length = ds.length →
    JPolyD ks.sum fun d => insL ds ks (jGauss d)
  | [], [], _ => jPolyD_gauss
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | i :: ds, k :: ks, h => by
    have := (jPolyD_insL ds ks (by simpa using h)).iter i k
    simpa only [insL, List.sum_cons, add_comm] using this

theorem differentiable_insL (d : ℂ) (ds : List (Fin 9)) (ks : List ℕ)
    (h : ks.length = ds.length) (i : Fin 9) {β : Fin 9 → ℝ} (hβ : β ∈ jDom) :
    DifferentiableAt ℝ (fun u => insL ds ks (jGauss d) (Function.update β i u)) (β i) :=
  ((jPolyD_insL ds ks h).ins i).2 d β hβ

theorem differentiable_semL (d : ℤ) (ds : List (Fin 9)) (i : Fin 9) {β : Fin 9 → ℝ}
    (hβ : β ∈ jDom) : ∀ l : JItems, (∀ t ∈ l, t.1.length = ds.length) →
      DifferentiableAt ℝ (fun u => semL d ds l (Function.update β i u)) (β i)
  | [], _ => by simp [semL]
  | t :: l, h => by
    simp only [semL_cons]
    exact ((differentiable_insL d ds t.1 (h t (by simp)) i hβ).const_mul _).fun_add
      (differentiable_semL d ds i hβ l fun u hu => h u (by simp [hu]))

theorem jHead_cons_zero (ks : List ℕ) (p : Poly) (l : JItems) :
    jHead ((0 :: ks, p) :: l) = (ks, p) :: jHead l := rfl

theorem jHead_cons_succ (m : ℕ) (ks : List ℕ) (p : Poly) (l : JItems) :
    jHead (((m + 1) :: ks, p) :: l) = jHead l := rfl

theorem jTail_cons_zero (ks : List ℕ) (p : Poly) (l : JItems) :
    jTail ((0 :: ks, p) :: l) = jTail l := rfl

theorem jTail_cons_succ (m : ℕ) (ks : List ℕ) (p : Poly) (l : JItems) :
    jTail (((m + 1) :: ks, p) :: l) = (m :: ks, p) :: jTail l := rfl

/-- The recursion of the Horner scheme. -/
theorem semL_split (d : ℤ) (i : Fin 9) (ds : List (Fin 9)) {β : Fin 9 → ℝ} (hβ : β ∈ jDom) :
    ∀ l : JItems, (∀ t ∈ l, t.1.length = ds.length + 1) →
      (∀ t ∈ jHead l, t.1.length = ds.length) ∧ (∀ t ∈ jTail l, t.1.length = ds.length + 1) ∧
      semL d (i :: ds) l β = semL d ds (jHead l) β + jIns i (semL d (i :: ds) (jTail l)) β
  | [], _ => by simp [semL, jHead, jTail, jIns]
  | ([], p) :: l, h => by simpa using h ([], p) (by simp)
  | (0 :: ks, p) :: l, h => by
    obtain ⟨h1, h2, h3⟩ := semL_split d i ds hβ l fun u hu => h u (by simp [hu])
    rw [jHead_cons_zero, jTail_cons_zero]
    refine ⟨fun t ht => ?_, h2, ?_⟩
    · rcases List.mem_cons.1 ht with rfl | ht
      · simpa using h (0 :: ks, p) (by simp)
      · exact h1 t ht
    · rw [semL_cons, semL_cons, h3]
      simp only [insL, Function.iterate_zero, id]
      ring
  | ((m + 1) :: ks, p) :: l, h => by
    obtain ⟨h1, h2, h3⟩ := semL_split d i ds hβ l fun u hu => h u (by simp [hu])
    have hk : (m :: ks).length = (i :: ds).length := by
      simpa using h ((m + 1) :: ks, p) (by simp)
    rw [jHead_cons_succ, jTail_cons_succ]
    refine ⟨h1, fun t ht => ?_, ?_⟩
    · rcases List.mem_cons.1 ht with rfl | ht
      · simpa using hk
      · exact h2 t ht
    · have e : jIns i (semL d (i :: ds) ((m :: ks, p) :: jTail l)) β =
          Poly.eval (d : ℂ) p * jIns i (insL (i :: ds) (m :: ks) (jGauss d)) β +
            jIns i (semL d (i :: ds) (jTail l)) β := by
        have h4 := differentiable_insL d (i :: ds) (m :: ks) hk i hβ
        have h5 := differentiable_semL d (i :: ds) i hβ (jTail l) (by simpa using h2)
        simp only [jIns, semL_cons]
        rw [deriv_fun_add (h4.const_mul _) h5, deriv_const_mul _ h4]
        ring
      rw [semL_cons, h3, e]
      simp only [insL, Function.iterate_succ_apply']
      ring

theorem JRep.nil (d : ℤ) (ds : List (Fin 9)) : JRep d (semL d ds []) [] := by
  intro β _
  simp [semL]

theorem jLoop_succ (d : ℤ) (o : JOp) (g : JItems → Option Ent) (n : ℕ) (l : JItems) :
    jLoop d o g (n + 1) l = bif isNil l then some [] else
      jAdd (g (jHead l)) (Option.rec none (jStep d o) (jLoop d o g n (jTail l))) := rfl

theorem loop_sound (d : ℤ) (i : Fin 9) (ds : List (Fin 9)) (g : JItems → Option Ent)
    (hg : ∀ l P, (∀ t ∈ l, t.1.length = ds.length) → g l = some P → JRep d (semL d ds l) P) :
    ∀ n l P, (∀ t ∈ l, t.1.length = ds.length + 1) → jLoop d (jOpOf i) g n l = some P →
      JRep d (semL d (i :: ds) l) P := by
  have hnil : ∀ l P, isNil l = true → (some [] : Option Ent) = some P →
      JRep d (semL d (i :: ds) l) P := fun l P h h' => by
    rw [(isNil_eq l).1 h, ← Option.some.inj h']
    exact JRep.nil d _
  intro n
  induction n with
  | zero =>
    intro l P _ h
    change (bif isNil l then some [] else none) = some P at h
    cases hl : isNil l with
    | true => rw [hl] at h; exact hnil l P hl h
    | false => rw [hl] at h; simp at h
  | succ n ih =>
    intro l P hlen h
    rw [jLoop_succ] at h
    cases hl : isNil l with
    | true => rw [hl] at h; exact hnil l P hl h
    | false =>
      rw [hl, Bool.cond_false] at h
      cases ha : g (jHead l) with
      | none => rw [ha] at h; simp [jAdd] at h
      | some a =>
        cases hb : jLoop d (jOpOf i) g n (jTail l) with
        | none => rw [ha, hb] at h; simp [jAdd] at h
        | some b =>
          rw [ha, hb] at h
          change jAdd (some a) (jStep d (jOpOf i) b) = some P at h
          cases hc : jStep d (jOpOf i) b with
          | none => rw [hc] at h; simp [jAdd] at h
          | some c =>
            rw [hc] at h
            have h' : addE a c = P := Option.some.inj h
            intro β hβ
            obtain ⟨h1, h2, h3⟩ := semL_split d i ds (β := β) hβ l hlen
            rw [h3, hg _ _ h1 ha β hβ, (ih _ _ h2 hb).step i hc β hβ, ← h', Ent.eval_addE]
            ring

/-- **The Horner scheme computes the sum over the labels.** -/
theorem horner_sound (d : ℤ) : ∀ (ds : List (Fin 9)) (l : JItems) (P : Ent),
    (∀ t ∈ l, t.1.length = ds.length) → jHorner d (ds.map jOpOf) l = some P →
      JRep d (semL d ds l) P
  | [], l, P, hlen, h => by
    have h' : [(0, List.rec (Int.ofNat 0) (fun t _ ih => Int.add (hornerZ d t.2) ih) l)] = P :=
      Option.some.inj h
    have e : ∀ l : JItems, (((List.rec (Int.ofNat 0) (fun t _ ih => Int.add (hornerZ d t.2) ih) l :
        ℤ)) : ℂ) = (l.map fun t => Poly.eval (d : ℂ) t.2).sum := by
      intro l
      induction l with
      | nil => simp
      | cons t l ih =>
        simp only [List.map_cons, List.sum_cons, ← ih, Poly.int_add_eq, hornerZ_eq,
          cast_evalZ, Int.cast_add]
    intro β _
    rw [← h', Ent.eval_cons, Ent.eval_nil, e, jW9_zero, semL]
    have e2 : ∀ t : List ℕ × Poly, insL [] t.1 (jGauss d) β = jGauss d β := fun t => by
      simp [insL]
    simp only [e2, List.sum_map_mul_right]
    ring
  | i :: ds, l, P, hlen, h =>
    loop_sound d i ds _ (fun l P h1 h2 => horner_sound d ds l P h1 h2) 4 l P hlen h

/-! ### Block coordinates -/

/-- The variables `X, Y, Z, 1 / (2 V), 1 / (2 W), 1 / (2 T)`. -/
noncomputable def jBl (X Y Z v w t : ℂ) : Fin 9 → ℂ := ![X, Y, Z, v, w, t, 1, 1, 1]

/-- The state in block coordinates. -/
noncomputable def jSb (X Y Z v w t : ℂ) : Fin 9 → ℂ :=
  ![Z, Y * Z, X * Y * Z, t, Y * t, X * Y * t, Y ^ 2 * t + w, X * (Y ^ 2 * t + w),
    X ^ 2 * (Y ^ 2 * t + w) + v]

section Block

variable (X Y Z v w t : ℂ)

private theorem jBl_pack (a b c i j k : ℕ) (ha : a < 32) (hb : b < 32) (hc : c < 32)
    (hi : i < 32) (hj : j < 32) (hk : k < 32) {n : ℕ}
    (hn : n = a + b * 32 + c * 1024 + i * 32768 + j * 1048576 + k * 33554432) :
    jW9 (jBl X Y Z v w t) n = X ^ a * Y ^ b * Z ^ c * v ^ i * w ^ j * t ^ k ∧
      ∀ s, jExpo n s = (![a, b, c, i, j, k, 0, 0, 0] : Fin 9 → ℕ) s := by
  have h : ∀ s, (![a, b, c, i, j, k, 0, 0, 0] : Fin 9 → ℕ) s < 32 := by
    intro s; fin_cases s <;> simp <;> assumption
  have hn' : n = jPack ![a, b, c, i, j, k, 0, 0, 0] + 35184372088832 * 0 := by
    rw [hn, jPack_eq]; simp [Matrix.cons_val]
  refine ⟨?_, fun s => ?_⟩
  · rw [jW9_eq _ _ h 0 hn', Fin.prod_univ_castSucc, Fin.prod_univ_eight]
    simp [jBl, Fin.last]
  · rw [hn', jExpo_pack _ h]

private theorem ePow_ok : ∀ k, k ≤ 6 → jOk (rGetL jEPow k) = true := by decide +kernel

private theorem eval_ePow (k : ℕ) (hk : k ≤ 6) :
    Ent.eval (jW9 (jBl X Y Z v w t)) (rGetL jEPow k) = (Y ^ 2 * t + w) ^ k := by
  interval_cases k
  · rw [show rGetL jEPow 0 = [(0, 1)] from rfl]
    simp [jW9_nine, jBl]
  · rw [show rGetL jEPow 1 = [(1048576, 1), (33554496, 1)] from rfl]
    simp [jW9_nine, jBl]
    try ring
  · rw [show rGetL jEPow 2 = [(2097152, 1), (34603072, 2), (67108992, 1)] from rfl]
    simp [jW9_nine, jBl]
    try ring
  · rw [show rGetL jEPow 3 = [(3145728, 1), (35651648, 3), (68157568, 3), (100663488, 1)] from rfl]
    simp [jW9_nine, jBl]
    try ring
  · rw [show rGetL jEPow 4 = [(4194304, 1), (36700224, 4), (69206144, 6),
        (101712064, 4), (134217984, 1)] from rfl]
    simp [jW9_nine, jBl]
    try ring
  · rw [show rGetL jEPow 5 = [(5242880, 1), (37748800, 5), (70254720, 10),
        (102760640, 10), (135266560, 5), (167772480, 1)] from rfl]
    simp [jW9_nine, jBl]
    try ring
  · rw [show rGetL jEPow 6 = [(6291456, 1), (38797376, 6), (71303296, 15), (103809216, 20),
        (136315136, 15), (168821056, 6), (201326976, 1)] from rfl]
    simp [jW9_nine, jBl]
    try ring

private theorem eval_jSft_c0 (W : ℕ → ℂ) (K : ℕ) (l : Ent) : Ent.eval W (jSft K 0 l) = 0 := by
  induction l with
  | nil => simp [jSft]
  | cons u l ih => rw [jSft_cons, Ent.eval_cons, ih]; simp

private theorem jMono_eq (n : ℕ) (c : ℤ) : jMono (n, c) =
    Nat.rec (motive := fun _ => List Ent)
      [jSft (jExpo n 2 + (jExpo n 5 + jExpo n 7) + 32 * (jExpo n 1 + jExpo n 2 +
        (jExpo n 4 + jExpo n 5)) + (1024 * (jExpo n 0 + (jExpo n 1 + jExpo n 2)) +
        33554432 * (jExpo n 3 + (jExpo n 4 + jExpo n 5)))) c (rGetL jEPow (jExpo n 6 + jExpo n 7))]
      (fun _ _ => [jSft (jExpo n 2 + (jExpo n 5 + jExpo n 7) + 32 * (jExpo n 1 + jExpo n 2 +
        (jExpo n 4 + jExpo n 5)) + (1024 * (jExpo n 0 + (jExpo n 1 + jExpo n 2)) +
        33554432 * (jExpo n 3 + (jExpo n 4 + jExpo n 5))) + 2) c
          (rGetL jEPow (jExpo n 6 + jExpo n 7 + 1)),
        jSft (jExpo n 2 + (jExpo n 5 + jExpo n 7) + 32 * (jExpo n 1 + jExpo n 2 +
        (jExpo n 4 + jExpo n 5)) + (1024 * (jExpo n 0 + (jExpo n 1 + jExpo n 2)) +
        33554432 * (jExpo n 3 + (jExpo n 4 + jExpo n 5))) + 32768) c
          (rGetL jEPow (jExpo n 6 + jExpo n 7))]) (jExpo n 8) := by
  simp only [← jDig_eq]
  rfl

private theorem mono_sound (n : ℕ) (c : ℤ) (h : jMonoOk n = true) :
    ((jMono (n, c)).map (Ent.eval (jW9 (jBl X Y Z v w t)))).sum =
      c * jW9 (jSb X Y Z v w t) n := by
  have hd : jMonoOk n = (Nat.ble (jExpo n 0) 4 && Nat.ble (jExpo n 1) 4 && Nat.ble (jExpo n 2) 3 &&
      Nat.ble (jExpo n 3) 2 && Nat.ble (jExpo n 4) 4 && Nat.ble (jExpo n 5) 3 &&
      Nat.ble (jExpo n 6 + (jExpo n 7 + jExpo n 8)) 5 && Nat.ble (jExpo n 8) 1) := by
    simp only [← jDig_eq]; rfl
  rw [hd] at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  have hW : jW9 (jSb X Y Z v w t) n = Z ^ jExpo n 0 * (Y * Z) ^ jExpo n 1 *
      (X * Y * Z) ^ jExpo n 2 * t ^ jExpo n 3 * (Y * t) ^ jExpo n 4 * (X * Y * t) ^ jExpo n 5 *
      (Y ^ 2 * t + w) ^ jExpo n 6 * (X * (Y ^ 2 * t + w)) ^ jExpo n 7 *
      (X ^ 2 * (Y ^ 2 * t + w) + v) ^ jExpo n 8 := by
    rw [jW9, Fin.prod_univ_castSucc, Fin.prod_univ_eight]
    rfl
  rw [jMono_eq, hW, mul_pow X (Y ^ 2 * t + w)]
  generalize jExpo n 0 = a0 at *; generalize jExpo n 1 = a1 at *
  generalize jExpo n 2 = a2 at *; generalize jExpo n 3 = a3 at *
  generalize jExpo n 4 = a4 at *; generalize jExpo n 5 = a5 at *
  generalize jExpo n 6 = a6 at *; generalize jExpo n 7 = a7 at *
  generalize jExpo n 8 = a8 at *
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h8⟩ := h
  have key : ∀ (K a i k : ℕ), a ≤ 15 → i ≤ 1 → k ≤ 6 →
      K = a + (a1 + a2 + (a4 + a5)) * 32 + (a0 + (a1 + a2)) * 1024 + i * 32768 + 0 * 1048576 +
        (a3 + (a4 + a5)) * 33554432 →
      Ent.eval (jW9 (jBl X Y Z v w t)) (jSft K c (rGetL jEPow k)) =
        c * (X ^ a * Y ^ (a1 + a2 + (a4 + a5)) * Z ^ (a0 + (a1 + a2)) * v ^ i *
          t ^ (a3 + (a4 + a5))) * (Y ^ 2 * t + w) ^ k := by
    intro K a i k ha hi hk hK
    obtain ⟨p1, p2⟩ := jBl_pack X Y Z v w t a (a1 + a2 + (a4 + a5)) (a0 + (a1 + a2)) i 0
      (a3 + (a4 + a5)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hK
    rw [eval_jSft _ (fun s => ?_) c (jOk_spec (ePow_ok k hk)), p1, eval_ePow _ _ _ _ _ _ k hk]
    · ring
    · rw [p2 s]; fin_cases s <;> simp <;> omega
  interval_cases a8
  · change (List.map _ [jSft _ c _]).sum = _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [key _ (a2 + (a5 + a7)) 0 _ (by omega) (by omega) (by omega) (by ring)]
    ring
  · change (List.map _ [jSft _ c _, jSft _ c _]).sum = _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [key _ (a2 + (a5 + a7) + 2) 0 _ (by omega) (by omega) (by omega) (by ring),
      key _ (a2 + (a5 + a7)) 1 _ (by omega) (by omega) (by omega) (by ring)]
    ring

private theorem subst_sound : ∀ J : Ent, jSubOk J = true →
    ((jSubst J).map (Ent.eval (jW9 (jBl X Y Z v w t)))).sum = Ent.eval (jW9 (jSb X Y Z v w t)) J
  | [], _ => by simp [jSubst, rCat]
  | (n, c) :: J, h => by
    have h' : ((izero c || jMonoOk n) && jSubOk J) = true := h
    rw [Bool.and_eq_true, Bool.or_eq_true] at h'
    have ih := subst_sound J h'.2
    rw [jSubst, rCat_eq] at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, Ent.eval_cons]
    congr 1
    rcases h'.1 with h0 | h0
    · rw [eq_zero_of_izero h0, jMono_eq]
      cases jExpo n 8 <;> simp [eval_jSft_c0]
    · exact mono_sound X Y Z v w t n c h0

/-- The rows of a block. -/
private theorem rowsE_sound (d c : ℤ) (i j k : ℕ) (hi : i < 32) (hj : j < 32) (hk : k < 32) :
    ∀ l : List JRow, (∀ r ∈ l, r.1 < 32 ∧ r.2.1 < 32 ∧ r.2.2.1 < 32) →
      ((jRowsE d c (32768 * i + (1048576 * j + 33554432 * k)) l).map
        (Ent.eval (jW9 (jBl X Y Z v w t)))).sum = c * (v ^ i * w ^ j * t ^ k) *
          (l.map fun r => Poly.eval (d : ℂ) r.2.2.2 *
            (X ^ r.1 * Y ^ r.2.1 * Z ^ r.2.2.1)).sum
  | [], _ => by simp [jRowsE]
  | r :: l, h => by
    have ih := rowsE_sound d c i j k hi hj hk l fun u hu => h u (by simp [hu])
    obtain ⟨h1, h2, h3⟩ := h r (by simp)
    have e : jRowsE d c (32768 * i + (1048576 * j + 33554432 * k)) (r :: l) =
        [(32768 * i + (1048576 * j + 33554432 * k) + (r.1 + (32 * r.2.1 + 1024 * r.2.2.1)),
          c * hornerZ d r.2.2.2)] :: jRowsE d c (32768 * i + (1048576 * j + 33554432 * k)) l := rfl
    rw [e, List.map_cons, List.sum_cons, ih, Ent.eval_cons, Ent.eval_nil,
      (jBl_pack X Y Z v w t r.1 r.2.1 r.2.2.1 i j k h1 h2 h3 hi hj hk (by ring)).1, hornerZ_eq]
    simp only [List.map_cons, List.sum_cons]
    push_cast
    rw [cast_evalZ]
    ring

private theorem tableE_sound (d c : ℤ) : ∀ L : List ((ℕ × ℕ × ℕ) × List JRow),
    (∀ b ∈ L, (b.1.1 < 32 ∧ b.1.2.1 < 32 ∧ b.1.2.2 < 32) ∧
      ∀ r ∈ b.2, r.1 < 32 ∧ r.2.1 < 32 ∧ r.2.2.1 < 32) →
      ((jTableE d c L).map (Ent.eval (jW9 (jBl X Y Z v w t)))).sum =
        c * (L.map fun b => (2 * v) ^ b.1.1 * (2 * w) ^ b.1.2.1 * (2 * t) ^ b.1.2.2 *
          (b.2.map fun r => Poly.eval (d : ℂ) r.2.2.2 *
            (X ^ r.1 * Y ^ r.2.1 * Z ^ r.2.2.1)).sum).sum
  | [], _ => by simp [jTableE, rCat]
  | b :: L, h => by
    have ih := tableE_sound d c L fun u hu => h u (by simp [hu])
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h b (by simp)
    rw [jTableE, rCat_eq] at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    have e := rowsE_sound X Y Z v w t d (c * ((2 ^ (b.1.1 + (b.1.2.1 + b.1.2.2)) : ℕ) : ℤ)) b.1.1
      b.1.2.1 b.1.2.2 h1 h2 h3 b.2 h4
    refine (congrArg (· + _) e).trans ?_
    simp only [List.map_cons, List.sum_cons]
    push_cast
    ring

end Block

private theorem table_small : ∀ b ∈ jTable, (b.1.1 < 32 ∧ b.1.2.1 < 32 ∧ b.1.2.2 < 32) ∧
    ∀ r ∈ b.2, r.1 < 32 ∧ r.2.1 < 32 ∧ r.2.2.1 < 32 := by
  have h : (jTable.all fun b => decide (b.1.1 < 32 ∧ b.1.2.1 < 32 ∧ b.1.2.2 < 32) &&
      b.2.all fun r => decide (r.1 < 32 ∧ r.2.1 < 32 ∧ r.2.2.1 < 32)) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private theorem allZ_eval (W : ℕ → ℂ) : ∀ l : Ent, jAllZ l = true → Ent.eval W l = 0
  | [], _ => by simp
  | u :: l, h => by
    have h' : (izero u.2 && jAllZ l) = true := h
    rw [Bool.and_eq_true] at h'
    rw [Ent.eval_cons, eq_zero_of_izero h'.1, allZ_eval W l h'.2]
    simp

/-! ### The state in block coordinates -/

theorem jU9_extend (α : Fin 6 → ℝ) : jU9 (jExtend α) = jU α := by
  rw [jU9_eq]
  simp only [jDet, jAdj, jq, Fin.sum_univ_castSucc, Fin.sum_univ_zero, jQ, jExtend, jU]
  simp [Fin.castSucc, Fin.last]
  ring

theorem jF9_extend (α : Fin 6 → ℝ) : jF9 (jExtend α) = jF α := by
  rw [jF9_eq]
  simp only [jNum, jAdj, jq, jb, Fin.sum_univ_castSucc, Fin.sum_univ_zero, jQ, jExt, jExtend, jF]
  simp [Fin.castSucc, Fin.last]
  ring

theorem jState_extend {α : Fin 6 → ℝ} (h : ∀ i, 0 < α i) :
    jCx (jState (jExtend α)) = jSb (jX α) (jY α) (jZ α) (1 / (2 * jV α)) (1 / (2 * jW α))
      (1 / (2 * jT α)) := by
  have hV := (jV_pos h).ne'; have hW := (jW_pos h).ne'; have hT := (jT_pos h).ne'
  have hU := (jU_pos h).ne'
  have q00 : jq 0 0 (jExtend α) = α 0 + α 1 + α 3 := by
    simp [jq, Fin.sum_univ_succ, jQ, jExtend]; ring
  have q01 : jq 0 1 (jExtend α) = -α 1 := by
    simp [jq, Fin.sum_univ_succ, jQ, jExtend]
  have q02 : jq 0 2 (jExtend α) = 0 := by
    simp [jq, Fin.sum_univ_succ, jQ, jExtend]
  have q11 : jq 1 1 (jExtend α) = α 1 + α 2 + α 4 := by
    simp [jq, Fin.sum_univ_succ, jQ, jExtend]; ring
  have q12 : jq 1 2 (jExtend α) = -α 2 := by
    simp [jq, Fin.sum_univ_succ, jQ, jExtend]
  have q22 : jq 2 2 (jExtend α) = α 2 + α 5 := by
    simp [jq, Fin.sum_univ_succ, jQ, jExtend]
  have b0 : jb 0 (jExtend α) = α 3 := by simp [jb, Fin.sum_univ_succ, jQ, jExt, jExtend]
  have b1 : jb 1 (jExtend α) = α 4 := by simp [jb, Fin.sum_univ_succ, jQ, jExt, jExtend]
  have b2 : jb 2 (jExtend α) = α 5 := by simp [jb, Fin.sum_univ_succ, jQ, jExt, jExtend]
  have hD : (jDet fun a b => jq a b (jExtend α)) = jU α := by rw [← jU9_eq, jU9_extend]
  have hb := jU_eq_blocks hV hW
  have hVW := jV_mul_jW hV
  have r1 := jZ_eq hV hW
  have r2 := jYZ_eq hV hW
  have r3 := jXYZ_eq hV hW
  have c1 : 1 / (2 * jT α) = jV α * jW α / (2 * jU α) := by rw [hb]; field_simp
  have cY : jY α * (1 / (2 * jT α)) = α 1 * jV α / (2 * jU α) := by rw [hb, jY]; field_simp
  have cXY : jX α * jY α * (1 / (2 * jT α)) = α 1 * α 2 / (2 * jU α) := by
    rw [hb, jX, jY]; field_simp
  have cE : jY α ^ 2 * (1 / (2 * jT α)) + 1 / (2 * jW α) =
      (α 0 + α 1 + α 3) * jV α / (2 * jU α) := by
    have e : jT α * jW α + α 1 ^ 2 = (α 0 + α 1 + α 3) * jW α := by
      have : jW α = α 1 + (α 4 + α 2 * α 5 / jV α) := by rw [jW]; ring
      rw [jT, add_mul, div_mul_cancel₀ _ hW]
      linear_combination (-α 1) * this
    rw [hb, jY]
    field_simp
    linear_combination e
  have hs : ∀ s, jState (jExtend α) s =
      (![jZ α, jY α * jZ α, jX α * jY α * jZ α, 1 / (2 * jT α), jY α * (1 / (2 * jT α)),
        jX α * jY α * (1 / (2 * jT α)), jY α ^ 2 * (1 / (2 * jT α)) + 1 / (2 * jW α),
        jX α * (jY α ^ 2 * (1 / (2 * jT α)) + 1 / (2 * jW α)),
        jX α ^ 2 * (jY α ^ 2 * (1 / (2 * jT α)) + 1 / (2 * jW α)) + 1 / (2 * jV α)] :
          Fin 9 → ℝ) s := by
    intro s
    rw [cE, cXY, cY, c1, r3, r2, r1, hVW]
    have hV' : α 2 + α 5 ≠ 0 := hV
    fin_cases s
    · simp only [jState, jSt, hD, jNum, jAdj, q00, q01, q02, q11, q12, q22, b0, b1, b2,
        Matrix.cons_val, Fin.zero_eta]
      field_simp; unfold jU; ring
    · simp only [jState, jSt, hD, jNum, jAdj, q00, q01, q02, q11, q12, q22, b0, b1, b2,
        Matrix.cons_val, Fin.mk_one]
      field_simp; unfold jU jV; ring
    · simp only [jState, jSt, hD, jNum, jAdj, q00, q01, q02, q11, q12, q22, b0, b1, b2,
        Matrix.cons_val, Fin.reduceFinMk]
      field_simp; unfold jU; ring
    · simp only [jState, jSt, hD, jAdj, q11, q12, q22, Matrix.cons_val, Fin.reduceFinMk]
      ring
    · simp only [jState, jSt, hD, jAdj, q01, q02, q12, q22, Matrix.cons_val, Fin.reduceFinMk, jV]
      ring
    · simp only [jState, jSt, hD, jAdj, q01, q02, q11, q12, Matrix.cons_val, Fin.reduceFinMk]
      ring
    · simp only [jState, jSt, hD, jAdj, q00, q02, q22, Matrix.cons_val, Fin.reduceFinMk, jV]
      ring
    · simp only [jState, jSt, hD, jAdj, q00, q01, q02, q12, Matrix.cons_val, Fin.reduceFinMk, jX,
        jV]
      field_simp; ring
    · simp only [jState, jSt, hD, jAdj, q00, q01, q11, Matrix.cons_val, Fin.reduceFinMk, jX, jV]
      field_simp; unfold jU; ring
  funext s
  rw [jCx, hs s]
  fin_cases s <;> simp [jSb]

/-! ### The check at an integer dimension -/

/-- The order of the insertions. -/
def jOrder : List (Fin 9) := [5, 4, 3, 2, 1, 0, 8, 7, 6]

theorem jGauss_ne_zero (d : ℂ) {β : Fin 9 → ℝ} (h : 0 < jU9 β) : jGauss d β ≠ 0 := by
  have h1 : (jU9 β : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  refine mul_ne_zero (fun h2 => h1 (Complex.cpow_eq_zero_iff _ _ |>.1 h2).1) ?_
  exact_mod_cast (Real.exp_pos _).ne'

theorem semL_items (d : ℤ) (β : Fin 9 → ℝ) (T : List (List ℤ × Poly)) :
    semL d jOrder (T.map jItem) β = (T.map fun t => Poly.eval (d : ℂ) t.2 *
      (jLiftSign t.1 : ℂ) * jInsPow (jLiftPow t.1) (jGauss d) β).sum := by
  rw [semL, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  have e1 : insL jOrder (jItem t).1 (jGauss d) = jInsPow (jLiftPow t.1) (jGauss d) := rfl
  have e2 : Poly.eval (d : ℂ) (jItem t).2 = Poly.eval (d : ℂ) t.2 * (jLiftSign t.1 : ℂ) := by
    have e3 : (jItem t).2 = bif Int.beq' (t.1.sum % 2) 0 then t.2 else t.2.map Int.neg := rfl
    have e4 : ∀ p : Poly, Poly.eval (d : ℂ) (p.map Int.neg) = -Poly.eval (d : ℂ) p := by
      intro p
      induction p with
      | nil => simp
      | cons a p ih =>
        rw [List.map_cons, Poly.eval_cons, Poly.eval_cons, ih, show Int.neg a = -a from rfl]
        push_cast; ring
    rw [e3, jLiftSign]
    split_ifs with h
    · rw [Int.beq'_eq_beq, h]; simp
    · rw [show Int.beq' (t.1.sum % 2) 0 = false by simpa [Int.beq'_eq_beq] using h,
        Bool.cond_false, e4]
      push_cast; ring
  simp only [Function.comp_apply, e1, e2]

/-- **Soundness of the check.** -/
theorem check_sound (d : ℤ) (h : jCheck d SetECert.f3jTarget = true) {α : Fin 6 → ℝ}
    (hα : ∀ i, 0 < α i) : jLiftNum d α = jMean d α := by
  cases hJ : jHorner d jOps (SetECert.f3jTarget.map jItem) with
  | none => rw [jCheck, hJ] at h; simp at h
  | some J =>
    rw [jCheck, hJ] at h
    change (jSubOk J && jAllZ (tree 16 (rApp (jSubst J)
      (jTableE d ((d - 1) * (d - 2)) jTable)))) = true at h
    rw [Bool.and_eq_true] at h
    have hβ : 0 < jU9 (jExtend α) := by rw [jU9_extend]; exact jU_pos hα
    have h1 := horner_sound d jOrder (SetECert.f3jTarget.map jItem) J
      (fun t ht => by
        obtain ⟨u, -, rfl⟩ := List.mem_map.1 ht
        simp [jItem, jOrder]) hJ (jExtend α) hβ
    rw [semL_items, jState_extend hα] at h1
    set X : ℂ := (jX α : ℂ)
    set Y : ℂ := (jY α : ℂ)
    set Z : ℂ := (jZ α : ℂ)
    have h2 := allZ_eval (jW9 (jBl X Y Z (1 / (2 * jV α)) (1 / (2 * jW α)) (1 / (2 * jT α)))) _ h.2
    rw [Ent.eval_tree, rApp_eq, List.map_append, List.sum_append, subst_sound _ _ _ _ _ _ J h.1,
      tableE_sound _ _ _ _ _ _ d _ jTable table_small] at h2
    have hG := jGauss_ne_zero d hβ
    have e1 : jLiftNum d α = (SetECert.f3jTarget.map fun t => Poly.eval (d : ℂ) t.2 *
        (jLiftSign t.1 : ℂ) * jInsPow (jLiftPow t.1) (jGauss d) (jExtend α)).sum /
          jGauss d (jExtend α) := by
      rw [jLiftNum, div_eq_mul_inv, ← List.sum_map_mul_right]
      simp only [div_eq_mul_inv, mul_assoc]
    rw [e1, h1, mul_div_cancel_left₀ _ hG, eq_neg_of_add_eq_zero_left h2, jMean]
    push_cast
    rw [← neg_mul, ← neg_mul]
    congr 2
    refine List.map_congr_left fun b _ => ?_
    have hv : ∀ r : ℝ, (2 * (1 / (2 * r)) : ℂ) = (r : ℂ)⁻¹ := fun r => by
      rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    rw [hv, hv, hv, jRows, div_eq_mul_inv, mul_inv, mul_inv, inv_pow, inv_pow, inv_pow]
    ring

/-! ### All dimensions -/

/-- `g` is a polynomial function of degree at most `N`. -/
def JDeg (N : ℕ) (g : ℂ → ℂ) : Prop := ∃ p : Polynomial ℂ, p.natDegree ≤ N ∧ ∀ d, g d = p.eval d

theorem JDeg.mul {M N : ℕ} {f g : ℂ → ℂ} (hf : JDeg M f) (hg : JDeg N g) :
    JDeg (M + N) fun d => f d * g d := by
  obtain ⟨p, hp, hp'⟩ := hf; obtain ⟨q, hq, hq'⟩ := hg
  exact ⟨p * q, Polynomial.natDegree_mul_le.trans (add_le_add hp hq), fun d => by
    simp only [hp', hq', Polynomial.eval_mul]⟩

theorem JDeg.mono {M N : ℕ} {f : ℂ → ℂ} (hf : JDeg M f) (h : M ≤ N) : JDeg N f := by
  obtain ⟨p, hp, hp'⟩ := hf
  exact ⟨p, hp.trans h, hp'⟩

theorem JDeg.const (c : ℂ) : JDeg 0 fun _ => c := ⟨Polynomial.C c, by simp, fun d => by simp⟩

theorem JDeg.listSum {N : ℕ} {A : Type*} (F : A → ℂ → ℂ) : ∀ L : List A, (∀ a ∈ L, JDeg N (F a)) →
    JDeg N fun d => (L.map fun a => F a d).sum
  | [], _ => ⟨0, by simp, fun d => by simp⟩
  | a :: L, h => by
    obtain ⟨p, hp, hp'⟩ := h a (by simp)
    obtain ⟨q, hq, hq'⟩ := JDeg.listSum F L fun b hb => h b (by simp [hb])
    refine ⟨p + q, (Polynomial.natDegree_add_le _ _).trans (max_le hp hq), fun d => ?_⟩
    have e := hq' d
    simp only at e
    simp only [List.map_cons, List.sum_cons, hp', Polynomial.eval_add, ← e]

theorem JDeg.poly : ∀ p : Poly, JDeg (p.length - 1) fun d => Poly.eval d p
  | [] => ⟨0, by simp, fun d => by simp⟩
  | [a] => ⟨Polynomial.C (a : ℂ), by simp, fun d => by simp⟩
  | a :: b :: p => by
    obtain ⟨q, hq, hq'⟩ := JDeg.poly (b :: p)
    refine ⟨Polynomial.C (a : ℂ) + Polynomial.X * q, ?_, fun d => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine Polynomial.natDegree_mul_le.trans ?_
      have := Polynomial.natDegree_X_le (R := ℂ)
      simp only [List.length_cons] at hq ⊢
      omega
    · have e := hq' d
      simp only at e
      simp only
      rw [show Poly.eval d (a :: b :: p) = (a : ℂ) + d * Poly.eval d (b :: p) from rfl, e]
      simp

/-- The ratio of an insertion to the Gaussian integral is polynomial in `d`. -/
theorem jDeg_insL (ks : List ℕ) (hk : ks.length = jOrder.length) {β : Fin 9 → ℝ}
    (hβ : 0 < jU9 β) : JDeg ks.sum fun d => insL jOrder ks (jGauss d) β / jGauss d β := by
  obtain ⟨h, -, -, he⟩ := jPolyD_insL jOrder ks hk
  refine ⟨∑ j ∈ Finset.range (ks.sum + 1), Polynomial.C (h j β) * Polynomial.X ^ j,
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_, fun d => ?_⟩
  · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  · have e := he d β hβ
    simp only at e
    simp only
    rw [e, mul_div_cancel_left₀ _ (jGauss_ne_zero d hβ), Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]

theorem jDeg_jLiftNum {α : Fin 6 → ℝ} (hα : ∀ i, 0 < α i) : JDeg 11 fun d => jLiftNum d α := by
  have hβ : 0 < jU9 (jExtend α) := by rw [jU9_extend]; exact jU_pos hα
  have hb : ∀ t ∈ SetECert.f3jTarget, t.2.length - 1 + (jOrder.map (jLiftPow t.1)).sum ≤ 11 := by
    have h : (SetECert.f3jTarget.all fun t =>
        decide (t.2.length - 1 + (jOrder.map (jLiftPow t.1)).sum ≤ 11)) = true := by decide +kernel
    simpa only [List.all_eq_true, decide_eq_true_eq] using h
  refine JDeg.listSum (fun (t : List ℤ × Poly) d => Poly.eval d t.2 * (jLiftSign t.1 : ℂ) *
    (jInsPow (jLiftPow t.1) (jGauss d) (jExtend α) / jGauss d (jExtend α))) _ fun t ht => ?_
  have h1 := jDeg_insL (jOrder.map (jLiftPow t.1)) (List.length_map _) hβ
  exact (((JDeg.poly t.2).mul (JDeg.const _)).mul h1).mono (by rw [add_zero]; exact hb t ht)

theorem jDeg_jMean (α : Fin 6 → ℝ) : JDeg 11 fun d => jMean d α := by
  have hb : ∀ b ∈ jTable, ∀ r ∈ b.2, r.2.2.2.length - 1 ≤ 7 := by
    have h : (jTable.all fun b => b.2.all fun r => decide (r.2.2.2.length - 1 ≤ 7)) = true := by
      decide +kernel
    simpa only [List.all_eq_true, decide_eq_true_eq] using h
  have h1 : JDeg 1 fun d : ℂ => -(d - 1) :=
    ⟨-(Polynomial.X - Polynomial.C 1), by
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C], fun d => by simp⟩
  have h2 : JDeg 1 fun d : ℂ => d - 2 :=
    ⟨Polynomial.X - Polynomial.C 2, by rw [Polynomial.natDegree_X_sub_C], fun d => by simp⟩
  refine ((h1.mul h2).mul (JDeg.listSum (N := 7)
    (fun (b : (ℕ × ℕ × ℕ) × List JRow) d => jRows d (jX α) (jY α) (jZ α) b.2 /
    ((jV α : ℂ) ^ b.1.1 * (jW α : ℂ) ^ b.1.2.1 * (jT α : ℂ) ^ b.1.2.2)) jTable
      fun b h => ?_)).mono (by norm_num)
  simp only [div_eq_mul_inv]
  refine (JDeg.mul (M := 7) (JDeg.listSum _ _ fun r hr => ?_) (JDeg.const _)).mono le_rfl
  exact ((JDeg.poly r.2.2.2).mul (JDeg.const _)).mono (by simpa using hb b h r hr)

/-- **The closed form is the Gaussian mean of the lifted numerator of f3j, for every `d`.** -/
theorem jLiftNum_eq_jMean (d : ℂ) {α : Fin 6 → ℝ} (hα : ∀ i, 0 < α i) :
    jLiftNum d α = jMean d α := by
  obtain ⟨p, hp, hp'⟩ := jDeg_jLiftNum hα
  obtain ⟨q, hq, hq'⟩ := jDeg_jMean α
  have hc : ∀ n : Fin 12, jLiftNum ((n.val + 1 : ℕ) : ℂ) α = jMean ((n.val + 1 : ℕ) : ℂ) α := by
    have e : ∀ m : ℕ, jCheck (m : ℤ) SetECert.f3jTarget = true →
        jLiftNum (m : ℂ) α = jMean (m : ℂ) α := fun m hm => by
      have := check_sound m hm hα
      simpa using this
    intro n
    refine e _ ?_
    fin_cases n
    exacts [jCheck_1, jCheck_2, jCheck_3, jCheck_4, jCheck_5, jCheck_6, jCheck_7, jCheck_8,
      jCheck_9, jCheck_10, jCheck_11, jCheck_12]
  have h0 : p - q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p - q)
      (f := fun n : Fin 12 => ((n.val + 1 : ℕ) : ℂ)) (fun a b hab => ?_) (fun n => ?_) ?_
    · have : a.val + 1 = b.val + 1 := by
        simp only at hab
        exact_mod_cast hab
      exact Fin.ext (by omega)
    · have h1 := hp' ((n.val + 1 : ℕ) : ℂ); have h2 := hq' ((n.val + 1 : ℕ) : ℂ)
      simp only at h1 h2
      rw [Polynomial.eval_sub, ← h1, ← h2, hc n, sub_self]
    · rw [Fintype.card_fin]
      exact lt_of_le_of_lt ((Polynomial.natDegree_sub_le _ _).trans (max_le hp hq)) (by norm_num)
  have h1 := hp' d; have h2 := hq' d
  simp only at h1 h2
  rw [h1, h2, sub_eq_zero.1 h0]

end QED.ThreeLoopE.SetEF3j
