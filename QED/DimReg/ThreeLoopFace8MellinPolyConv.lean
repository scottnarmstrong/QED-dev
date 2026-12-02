/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8MellinPolyBounds
public import QED.DimReg.ThreeLoopFace8MellinBounds

/-!
# Convergence on intermediate coordinate faces

An ordering with the active indices first gives a sequence of nested
faces. If each additional variable has a linear term independent of the
other inactive variables, the beta-prime bounds preserve every fixed
positive inactive exponent.
-/

@[expose] public section

open Complex Filter MeasureTheory Set QED.DimReg QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector (atRe eventually_re_gt)

namespace QED.DimReg.ThreeLoop

variable {N M : ℕ}

/-- The embedding of the active coordinates at the beginning of a face. -/
def mellinActiveEmb (K : ℕ) (f : Fin (M + K) ↪ Fin N) : Fin M ↪ Fin N :=
  (Fin.castLEEmb (Nat.le_add_right M K)).trans f

theorem mellinActiveEmb_succ (K : ℕ) (f : Fin (M + (K + 1)) ↪ Fin N) :
    mellinActiveEmb (K + 1) f = mellinActiveEmb K (Fin.castSuccEmb.trans f) := by
  ext i
  rfl

theorem measurable_nPoly_at_zeroExtend (P : NPoly) (f : Fin M ↪ Fin N) :
    Measurable (fun x => P.eval (mellinZeroExtend f x)) :=
  (continuous_npolyEval P).measurable.comp (measurable_mellinZeroExtend f)

/-- Nonnegative added variables preserve strict positivity from the active face. -/
theorem nPoly_eval_mellinZeroExtend_pos (P : NPoly) (K : ℕ) (f : Fin (M + K) ↪ Fin N)
    (hp : ∀ x ∈ posOrthant M, 0 < P.eval (mellinZeroExtend (mellinActiveEmb K f) x))
    (x : Fin (M + K) → ℝ) (hx : ∀ i, 0 ≤ x i)
    (ha : ∀ i : Fin (M + K), i.val < M → 0 < x i) :
    0 < P.eval (mellinZeroExtend f x) := by
  induction K with
  | zero =>
    exact hp x (mem_posOrthant.mpr fun i => ha i i.isLt)
  | succ k ih =>
    have hp' : ∀ y ∈ posOrthant M,
        0 < P.eval (mellinZeroExtend (mellinActiveEmb k (Fin.castSuccEmb.trans f)) y) := by
      rwa [← mellinActiveEmb_succ]
    have hpos := ih (Fin.castSuccEmb.trans f) hp' (Fin.init x)
      (fun i => hx i.castSucc) (fun i hi => ha i.castSucc hi)
    have hle := nPoly_eval_mellinZeroExtend_snoc_mono (M := M + k) P f (Fin.init x)
      (fun i => hx i.castSucc) (hx (Fin.last (M + k)))
    rw [Fin.snoc_init_self] at hle
    exact hpos.trans_le hle

/-- Eventual integrability extends from the active face to every larger coordinate face
using the same active exponents and fixed positive exponents in the added coordinates. -/
theorem eventually_integrableOn_of_nPoly_linear_faces
    (P : NPoly) (g : Fin M ↪ Fin N)
    (hp : ∀ x ∈ posOrthant M, 0 < P.eval (mellinZeroExtend g x))
    (hlin : ∀ j ∉ Set.range g, ∃ t ∈ P, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range g, i ≠ j → t.1.getD i 0 = 0)
    (v : Fin N → ℝ) (hv : ∀ j ∉ Set.range g, v j = 0) {h : ℝ} (hh : 0 < h)
    (hbase : ∀ (b : Fin M → ℝ) (c : ℝ), ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (b i + v (g i) * l.re - 1)) *
        P.eval (mellinZeroExtend g x) ^ (-(c + h * l.re))) (posOrthant M))
    (K : ℕ) (f : Fin (M + K) ↪ Fin N) (hg : g = mellinActiveEmb K f)
    (b : Fin (M + K) → ℝ) (c : ℝ)
    (hb : ∀ i : Fin (M + K), M ≤ i.val → 0 < b i) :
    ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (b i + v (f i) * l.re - 1)) *
        P.eval (mellinZeroExtend f x) ^ (-(c + h * l.re))) (posOrthant (M + K)) := by
  induction K generalizing c with
  | zero =>
    subst g
    exact hbase b c
  | succ k ih =>
    let f' : Fin (M + k) ↪ Fin N := Fin.castSuccEmb.trans f
    have hg' : g = mellinActiveEmb k f' := hg.trans (mellinActiveEmb_succ k f)
    have hpre (i : Fin (M + k + 1)) (hi : M ≤ i.val) : f i ∉ Set.range g := by
      rw [hg]
      rintro ⟨j, hj⟩
      have he := congrArg Fin.val (f.injective hj)
      exact (not_lt.mpr hi) (he ▸ j.isLt)
    let j := Fin.last (M + k)
    have hj : f j ∉ Set.range g := hpre j (by simp [j])
    obtain ⟨t, ht, hct, htj, hti⟩ := hlin (f j) hj
    let β (i : Fin (M + k)) := t.1.getD (f' i) 0
    have hβ (i : Fin (M + k)) (hi : M ≤ i.val) : β i = 0 :=
      hti _ (hpre i.castSucc hi) (f.injective.ne (Fin.castSucc_ne_last i))
    have htoff (i : Fin N) (hi : i ∉ Set.range f) : t.1.getD i 0 = 0 := by
      apply hti i
      · rw [hg]
        rintro ⟨a, ha⟩
        exact hi ⟨Fin.castLE (Nat.le_add_right M (k + 1)) a, ha⟩
      · intro he
        exact hi ⟨j, he.symm⟩
    have hu := hb j (by simp [j])
    let u := b j
    have hc : ∀ᶠ l in atRe, u + 1 ≤ c + h * l.re := by
      filter_upwards [eventually_re_gt ((u + 1 - c) / h)] with l hl
      have := (div_lt_iff₀ hh).mp hl
      linarith
    have he := ih f' hg' (fun i => b i.castSucc - u * β i) (c - u) (fun i hi => by
      simpa only [hβ i hi, Nat.cast_zero, mul_zero, sub_zero] using hb i.castSucc hi)
    filter_upwards [he, hc] with l hl hσ
    let μ : Fin (M + k + 1) → ℝ := fun i => b i + v (f i) * l.re
    have hμ : μ (Fin.last (M + k)) = u := by
      change b j + v (f j) * l.re = b j
      rw [hv (f j) hj, zero_mul, add_zero]
    have hμp : 0 < μ (Fin.last (M + k)) := hμ ▸ hu
    have hμs : μ (Fin.last (M + k)) + 1 ≤ c + h * l.re := hμ ▸ hσ
    change IntegrableOn (fun x : Fin (M + k + 1) → ℝ =>
      (∏ i, x i ^ (μ i - 1)) * P.eval (mellinZeroExtend f x) ^ (-(c + h * l.re)))
        (posOrthant (M + k + 1))
    refine integrableOn_of_linear_face (fun x => P.eval (mellinZeroExtend f' x))
      (fun x => P.eval (mellinZeroExtend f x)) β
      (measurable_nPoly_at_zeroExtend P f') (measurable_nPoly_at_zeroExtend P f) ?_
      (nPoly_linear_face_bound P f ht hct htj htoff) hμp hμs ?_
    · intro x hx
      exact nPoly_eval_mellinZeroExtend_pos P k f' (hg' ▸ hp) x
        (fun i => (mem_posOrthant.mp hx i).le) (fun i _ => mem_posOrthant.mp hx i)
    · convert hl using 3
      · refine Finset.prod_congr rfl fun i _ => ?_
        congr 1
        rw [hμ]
        change b i.castSucc + v (f' i) * l.re - u * β i - 1 =
          b i.castSucc - u * β i + v (f' i) * l.re - 1
        ring
      · rw [hμ]
        congr 1
        ring

end QED.DimReg.ThreeLoop
