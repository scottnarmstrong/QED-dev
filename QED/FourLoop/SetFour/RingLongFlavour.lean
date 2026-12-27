/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.RingLongMat
public import QED.GradedProof.VP2VPin
import QED.GradedProof.X0Sep
import QED.TwoLoop.ClassLimitVP

/-!
# The flavour sum of a triangle

A closed loop with three propagators decays like the third power of the loop momentum. With flavour
weights that satisfy the two Pauli–Villars conditions, the first two orders of the expansion in the
squared mass cancel, and the sum decays like the fifth power (`flavour_sum`). The expansion is made
around the mass `m` of the electron, so that every line stays on the safe side of the rotation.

`triangle_integrable`: the flavour sum, multiplied by a family of the class `Tilt`, has an
energy-first integral at every positive prescription.
-/

@[expose] public section

open Complex MeasureTheory

namespace QED.FourLoop.Link

open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.TwoLoop (jointEnergyFirstIntegrable)
open QED.TwoLoop.ClassIntegrable (jointEnergyFirstIntegrable_add)
open QED.TwoLoop.ClassLimit (jointEnergyFirstIntegrable_const_mul)
open QED.GradedProof.X0 (jointEnergyFirstIntegrable_sum')
open QED.TwoLoop.Bridge (propDenom electronNumerator propDenom_ne_zero)
open QED.GradedProof.VP2 (tr3 p3E0 p3E2 tr3_eq IsOddG)
open QED.OneLoop (electronPropagator)

/-! ### Algebra -/

/-- The first two orders in `u` of a product of three poles. -/
theorem triple_pole {x y z u : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hx' : x + u ≠ 0)
    (hy' : y + u ≠ 0) (hz' : z + u ≠ 0) :
    (x + u)⁻¹ * (y + u)⁻¹ * (z + u)⁻¹ =
      x⁻¹ * y⁻¹ * z⁻¹ * (1 - u * (x⁻¹ + y⁻¹ + z⁻¹) +
        u ^ 2 * (x⁻¹ * (x + u)⁻¹ + y⁻¹ * (y + u)⁻¹ + z⁻¹ * (z + u)⁻¹ +
          ((x + u)⁻¹ * (y + u)⁻¹ + (y + u)⁻¹ * (z + u)⁻¹ + (x + u)⁻¹ * (z + u)⁻¹) -
          u * ((x + u)⁻¹ * (y + u)⁻¹ * (z + u)⁻¹))) := by
  field_simp
  ring

/-- The two Pauli–Villars conditions remove the first two orders in `u`. -/
theorem flavour_sum {ι : Type*} [Fintype ι] (c u : ι → ℂ) (h1 : ∑ f, c f = 0)
    (h2 : ∑ f, c f * u f = 0) {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : ∀ f, x + u f ≠ 0 ∧ y + u f ≠ 0 ∧ z + u f ≠ 0) (A B : ℂ) :
    ∑ f, c f * ((A + u f * B) * ((x + u f)⁻¹ * (y + u f)⁻¹ * (z + u f)⁻¹)) =
      ∑ f, (c f * u f ^ 2) * (x⁻¹ * y⁻¹ * z⁻¹ * (-(B * (x⁻¹ + y⁻¹ + z⁻¹)) + (A + u f * B) *
        (x⁻¹ * (x + u f)⁻¹ + y⁻¹ * (y + u f)⁻¹ + z⁻¹ * (z + u f)⁻¹ +
          ((x + u f)⁻¹ * (y + u f)⁻¹ + (y + u f)⁻¹ * (z + u f)⁻¹ + (x + u f)⁻¹ * (z + u f)⁻¹) -
          u f * ((x + u f)⁻¹ * (y + u f)⁻¹ * (z + u f)⁻¹)))) := by
  have k : ∑ f, (c f * (x⁻¹ * y⁻¹ * z⁻¹ * A) + c f * u f *
      (x⁻¹ * y⁻¹ * z⁻¹ * (B - A * (x⁻¹ + y⁻¹ + z⁻¹)))) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h1, h2, zero_mul, zero_mul,
      add_zero]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← k]
  refine Finset.sum_congr rfl fun f _ => ?_
  linear_combination (c f * (A + u f * B)) *
    triple_pole hx hy hz (h f).1 (h f).2.1 (h f).2.2

/-- The numerator of a triangle: all three momenta, or only the one of the line `s`. -/
noncomputable def pattern (s : Option (Fin 3)) (i : Fin 3) (k : Fin 4 → ℂ) : Spin4 :=
  match s with
  | none => numC 0 k
  | some j => if i = j then numC 0 k else 1

theorem numC_real (M : ℝ) (k : Fin 4 → ℝ) : numC M (cv k) = electronNumerator M k := by
  rw [numC, slashC_cv, electronNumerator]

theorem pattern_none (B : Fin 3 → Spin4) (y : Fin 3 → Fin 4 → ℝ) :
    p3E0 B y = tr3 B fun i => pattern none i (cv (y i)) := by
  simp [p3E0, tr3, pattern, numC_real, Matrix.mul_assoc]

theorem pattern_some (B : Fin 3 → Spin4) (y : Fin 3 → Fin 4 → ℝ) :
    p3E2 B y = ∑ j, tr3 B fun i => pattern (some j) i (cv (y i)) := by
  simp only [p3E2, tr3, pattern, numC_real, Fin.sum_univ_three, Matrix.mul_assoc]
  simp
  ring

/-! ### The terms of the expansion -/

variable {Ω : Type*} [TopologicalSpace Ω] {n : ℕ} {a : Fin n → Fin 3 → ℤ} {e : Fin n → ℕ}
  {R : Route Ω}

/-- The product of the inverse denominators with the masses of a list. -/
noncomputable def poles (ε : ℝ) (ms : List ℝ) (k : Fin 4 → ℂ) : ℂ :=
  (ms.map fun M => (denC M ε k)⁻¹).prod

@[simp] theorem poles_nil (ε : ℝ) (k : Fin 4 → ℂ) : poles ε [] k = 1 := by simp [poles]

@[simp] theorem poles_cons (ε M : ℝ) (ms : List ℝ) (k : Fin 4 → ℂ) :
    poles ε (M :: ms) k = (denC M ε k)⁻¹ * poles ε ms k := by simp [poles]

theorem Tilt.poles {j : Fin n} {r : Fin 3 → ℤ} {q : Ω → Fin 4 → ℝ} (hq : Ray R a j r q)
    (ms : List ℝ) (hs : ∀ M ∈ ms, Safe R r q M) :
    Tilt R a (Pi.single j (2 * ms.length)) fun ω w =>
      Link.poles (R.ε ω) ms (lc r (q ω) w) := by
  induction ms with
  | nil => simpa using Tilt.const 1
  | cons M ms ih =>
    simp only [poles_cons]
    refine ((Tilt.inv hq (hs M List.mem_cons_self)).mul
      (ih fun N hN => hs N (List.mem_cons_of_mem _ hN))).mono ?_
    rw [← Pi.single_add, List.length_cons]
    exact (congrArg (Pi.single j) (by ring)).le

theorem Cell.pattern {j : Fin n} {r : Fin 3 → ℤ} {q : Ω → Fin 4 → ℝ} (hq : Ray R a j r q)
    (s : Option (Fin 3)) (i : Fin 3) (ms : List ℝ) (h1 : 1 ≤ ms.length)
    (hs : ∀ M ∈ ms, Safe R r q M) :
    Cell R a (Pi.single j (2 * ms.length - 1)) fun ω w =>
      Link.poles (R.ε ω) ms (lc r (q ω) w) • Link.pattern s i (lc r (q ω) w) := by
  obtain ⟨M, ms, rfl⟩ := List.exists_cons_of_length_pos h1
  have hM := hs M List.mem_cons_self
  have hp : Cell R a (Pi.single j 1) fun ω w =>
      (denC M (R.ε ω) (lc r (q ω) w))⁻¹ • Link.pattern s i (lc r (q ω) w) := by
    have h2 : (Pi.single j 1 : Fin n → ℕ) ≤ Pi.single j 2 := Pi.single_le_single.mpr (by norm_num)
    cases s with
    | none => exact Cell.numerator hq hM 0
    | some t =>
      by_cases h : i = t
      · simpa only [Link.pattern, h, ↓reduceIte] using Cell.numerator hq hM 0
      · simpa only [Link.pattern, h, ↓reduceIte] using (Cell.one hq hM).mono h2
  have h := Cell.smul (Tilt.poles hq ms fun N hN => hs N (List.mem_cons_of_mem _ hN)) hp
  refine Cell.mono (e' := Pi.single j (2 * ms.length) + Pi.single j 1) ?_ ?_
  · simpa only [poles_cons, smul_smul, mul_comm] using h
  · rw [← Pi.single_add, List.length_cons]
    exact (congrArg (Pi.single j) (by omega)).le

section triangle

variable {c : Fin 3 → Fin n} {r : Fin 3 → Fin 3 → ℤ} {q : Fin 3 → Ω → Fin 4 → ℝ}
  (hr : ∀ i, Ray R a (c i) (r i) (q i)) (B : Fin 3 → Spin4) {W : Ω → CLoops → ℂ}
  (hW : Tilt R a e W)

/-- The exponents of a triangle with one doubled line `j`. -/
def triExp (e : Fin n → ℕ) (c : Fin 3 → Fin n) (j : Fin 3) : Fin n → ℕ :=
  e + (Pi.single (c 0) 1 + Pi.single (c 1) 1 + Pi.single (c 2) 1) + Pi.single (c j) 2

/-- One term of the expansion: the numerator pattern `s` over the denominators with masses `ms`. -/
noncomputable def triTerm (R : Route Ω) (r : Fin 3 → Fin 3 → ℤ) (q : Fin 3 → Ω → Fin 4 → ℝ)
    (B : Fin 3 → Spin4) (W : Ω → CLoops → ℂ) (s : Option (Fin 3)) (ms : Fin 3 → List ℝ) (ω : Ω)
    (w : CLoops) : ℂ :=
  W ω w * (tr3 B (fun i => pattern s i (lc (r i) (q i ω) w)) *
    (poles (R.ε ω) (ms 0) (lc (r 0) (q 0 ω) w) * poles (R.ε ω) (ms 1) (lc (r 1) (q 1 ω) w) *
      poles (R.ε ω) (ms 2) (lc (r 2) (q 2 ω) w)))

include hr hW in
theorem Tilt.triangle (s : Option (Fin 3)) (ms : Fin 3 → List ℝ) (j : Fin 3)
    (hm : ∀ i, 1 + (if i = j then 1 else 0) ≤ (ms i).length)
    (hs : ∀ i, ∀ M ∈ ms i, Safe R (r i) (q i) M) :
    Tilt R a (triExp e c j) (triTerm R r q B W s ms) := by
  have g (i : Fin 3) := Cell.pattern (hr i) s i (ms i) (by have := hm i; omega) (hs i)
  have k (i : Fin 3) := Cell.const (R := R) (a := a) (B i)
  have t := hW.mul ((((((k 0).mul (g 0)).mul (k 1)).mul (g 1)).mul (k 2)).mul (g 2)).trace
  refine Tilt.mono (e' := e + (0 + Pi.single (c 0) (2 * (ms 0).length - 1) + 0 +
    Pi.single (c 1) (2 * (ms 1).length - 1) + 0 + Pi.single (c 2) (2 * (ms 2).length - 1))) ?_ ?_
  · convert t using 3
    simp only [triTerm, tr3, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  · intro x
    have h0 := hm 0
    have h1 := hm 1
    have h2 := hm 2
    fin_cases j <;> simp only [triExp, Pi.add_apply, Pi.zero_apply, Pi.single_apply] <;>
      simp at h0 h1 h2 ⊢ <;> split_ifs <;> omega

/-- The masses of the denominators of a triangle with the mass `m` and the line `j` doubled. -/
def twice (m : ℝ) (j i : Fin 3) : List ℝ := if i = j then [m, m] else [m]

theorem twice_length (m : ℝ) (j i : Fin 3) :
    1 + (if i = j then 1 else 0) ≤ (twice m j i).length := by
  unfold twice
  split <;> simp

/-- The masses of the denominators in the seven terms of second order. -/
def extra (m M : ℝ) (t : Fin 7) (i : Fin 3) : List ℝ :=
  (![![[m, m, M], [m], [m]], ![[m], [m, m, M], [m]], ![[m], [m], [m, m, M]],
    ![[m, M], [m, M], [m]], ![[m], [m, M], [m, M]], ![[m, M], [m], [m, M]],
    ![[m, M], [m, M], [m, M]]] : Fin 7 → Fin 3 → List ℝ) t i

theorem extra_length (m M : ℝ) (t : Fin 7) (i : Fin 3) :
    1 + (if i = (![0, 1, 2, 0, 1, 0, 0] : Fin 7 → Fin 3) t then 1 else 0) ≤
      (extra m M t i).length := by
  fin_cases t <;> fin_cases i <;> simp [extra]

theorem extra_mem {m M N : ℝ} {t : Fin 7} {i : Fin 3} (h : N ∈ extra m M t i) :
    N = m ∨ N = M := by
  fin_cases t <;> fin_cases i <;> simp [extra] at h <;> tauto

theorem denC_real (M ε : ℝ) (k : Fin 4 → ℝ) : denC M ε (cv k) = propDenom M ε k := denC_cv M ε k

include hr hW in
/-- **The flavour sum of a triangle** times a family of the class `Tilt` has an energy-first
integral at every positive prescription. -/
theorem triangle_integrable (hB : ∀ i, IsOddG (B i)) (hc : ∀ j, BasisCrit a (triExp e c j) 5)
    {ι : Type*} [Fintype ι] (w M : ι → ℝ) (m : ℝ) (h1 : ∑ f, w f = 0) (h2 : ∑ f, w f * M f ^ 2 = 0)
    (hm : ∀ i, Safe R (r i) (q i) m) (hM : ∀ i f, Safe R (r i) (q i) (M f)) {ω : Ω}
    (hω : 0 < R.ε ω) :
    jointEnergyFirstIntegrable 3 fun ℓ => W ω (fun s => cv (ℓ s)) * ∑ f, (w f : ℂ) *
      tr3 B fun i => electronPropagator (M f) (R.ε ω) (rowMom3 (r i) (q i ω) ℓ) := by
  -- the terms of the expansion are integrable
  let Q (s : Option (Fin 3)) (ms : Fin 3 → List ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
    triTerm R r q B W s ms ω fun s => cv (ℓ s)
  have T (s : Option (Fin 3)) (ms : Fin 3 → List ℝ) (j : Fin 3)
      (hl : ∀ i, 1 + (if i = j then 1 else 0) ≤ (ms i).length)
      (hs : ∀ i, ∀ N ∈ ms i, Safe R (r i) (q i) N) : jointEnergyFirstIntegrable 3 (Q s ms) :=
    (Tilt.triangle hr B hW s ms j hl hs).integrable (hc j) hω
  have T2 (s : Option (Fin 3)) (j : Fin 3) := T s (twice m j) j (twice_length m j)
    fun i N hN => by
      have : N = m := by
        unfold twice at hN
        split at hN <;> simpa using hN
      exact this ▸ hm i
  have T3 (s : Option (Fin 3)) (f : ι) (t : Fin 7) := T s (extra m (M f) t) _
    (extra_length m (M f) t) fun i N hN => by
      rcases extra_mem hN with h | h
      · exact h ▸ hm i
      · exact h ▸ hM i f
  have big : jointEnergyFirstIntegrable 3 fun ℓ =>
      ∑ f, ((w f : ℂ) * ((M f : ℂ) ^ 2 - (m : ℂ) ^ 2) ^ 2) * (
        -1 * (∑ j : Fin 3, ∑ s, Q (some s) (twice m j) ℓ) +
        ∑ t : Fin 7, (if t = 6 then -((M f : ℂ) ^ 2 - (m : ℂ) ^ 2) else 1) *
          (Q none (extra m (M f) t) ℓ + (M f : ℂ) ^ 2 * ∑ s, Q (some s) (extra m (M f) t) ℓ)) := by
    refine jointEnergyFirstIntegrable_sum' _ fun f _ => jointEnergyFirstIntegrable_const_mul _
      (jointEnergyFirstIntegrable_add (jointEnergyFirstIntegrable_const_mul _
        (jointEnergyFirstIntegrable_sum' _ fun j _ => jointEnergyFirstIntegrable_sum' _
          fun s _ => T2 (some s) j)) (jointEnergyFirstIntegrable_sum' _ fun t _ =>
        jointEnergyFirstIntegrable_const_mul _ (jointEnergyFirstIntegrable_add (T3 none f t)
          (jointEnergyFirstIntegrable_const_mul _ (jointEnergyFirstIntegrable_sum' _
            fun s _ => T3 (some s) f t)))))
  -- the expansion
  refine (congrArg (jointEnergyFirstIntegrable 3) (funext fun ℓ => ?_)).mp big
  set y : Fin 3 → Fin 4 → ℝ := fun i => rowMom3 (r i) (q i ω) ℓ
  set ε := R.ε ω
  have hz (i : Fin 3) : propDenom m ε (y i) ≠ 0 := propDenom_ne_zero hω.ne' _
  have hd (f : ι) (i : Fin 3) : propDenom (M f) ε (y i) =
      propDenom m ε (y i) + ((M f : ℂ) ^ 2 - (m : ℂ) ^ 2) := by
    simp only [propDenom]; push_cast; ring
  have hn (f : ι) (i : Fin 3) := hd f i ▸ propDenom_ne_zero (M := M f) hω.ne' (y i)
  have e1 : ∑ f, (w f : ℂ) = 0 := by exact_mod_cast h1
  have e2 : ∑ f, (w f : ℂ) * ((M f : ℂ) ^ 2 - (m : ℂ) ^ 2) = 0 := by
    have : ∑ f, (w f : ℂ) * (M f : ℂ) ^ 2 = 0 := by exact_mod_cast h2
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, this, e1, zero_mul, sub_zero]
  have ht (f : ι) : tr3 B (fun i => electronPropagator (M f) ε (y i)) =
      ((p3E0 B y + (m : ℂ) ^ 2 * p3E2 B y) + ((M f : ℂ) ^ 2 - (m : ℂ) ^ 2) * p3E2 B y) *
      ((propDenom m ε (y 0) + ((M f : ℂ) ^ 2 - (m : ℂ) ^ 2))⁻¹ *
        (propDenom m ε (y 1) + ((M f : ℂ) ^ 2 - (m : ℂ) ^ 2))⁻¹ *
        (propDenom m ε (y 2) + ((M f : ℂ) ^ 2 - (m : ℂ) ^ 2))⁻¹) := by
    have h := tr3_eq hB (M f) y
    rw [← hd, ← hd, ← hd]
    have h' : tr3 B (fun i => electronPropagator (M f) ε (y i)) =
        tr3 B (fun i => electronNumerator (M f) (y i)) * ((propDenom (M f) ε (y 0))⁻¹ *
          (propDenom (M f) ε (y 1))⁻¹ * (propDenom (M f) ε (y 2))⁻¹) := by
      have hp (i : Fin 3) : electronPropagator (M f) ε (y i) =
        (propDenom (M f) ε (y i))⁻¹ • electronNumerator (M f) (y i) := rfl
      simp only [tr3, hp, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      ring
    rw [h', h]
    ring
  change _ = W ω (fun s => cv (ℓ s)) * ∑ f, (w f : ℂ) *
    tr3 B fun i => electronPropagator (M f) ε (y i)
  simp only [ht]
  rw [flavour_sum _ _ e1 e2 (hz 0) (hz 1) (hz 2) (fun f => ⟨hn f 0, hn f 1, hn f 2⟩)]
  refine (Finset.sum_congr rfl fun f _ => ?_).trans (Finset.mul_sum _ _ _).symm
  rw [pattern_none, pattern_some]
  have hQ (s : Option (Fin 3)) (ms : Fin 3 → List ℝ) : Q s ms ℓ = W ω (fun s => cv (ℓ s)) *
      (tr3 B (fun i => pattern s i (cv (y i))) * (poles ε (ms 0) (cv (y 0)) *
        poles ε (ms 1) (cv (y 1)) * poles ε (ms 2) (cv (y 2)))) := by
    simp only [Q, triTerm, lc_cv]
    rfl
  simp only [hQ, Fin.sum_univ_seven, Fin.sum_univ_three, twice, extra, Matrix.cons_val]
  simp only [reduceIte, Fin.reduceEq, poles_cons, poles_nil, denC_real, hd f]
  ring

end triangle

end QED.FourLoop.Link

end
