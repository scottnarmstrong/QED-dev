/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.LevelLongWord
import Mathlib.Tactic.NoncommRing

/-!
# The self-energy graphs of order `e⁴` with one longitudinal photon

`Plain Y X E`: the data `Y` of one loop are the regulated photon of `X` in Feynman gauge at the
prescription zero, with the counterterms of level `0` of `E`.

* `self_two`: the 4 pairs of a graph with two photons and one of its photons are, for the momentum
  `k` of the longitudinal photon and `l` of the other, the insertions of the two ends of a
  longitudinal photon into the one-loop word with its two external lines.
* `self_one`: the same for the 3 graphs with one photon and a counterterm.
* `self_raised`: the 3 graphs with one photon and a counterterm of level `1` with the coefficients
  `(ζ, ζ, ζ)` add up to `ζ` times the one-loop word.
-/

@[expose] public section

open Complex Matrix MeasureTheory
open QED.WickModel QED.OrderNine QED.Dirac
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.FourLoop.Rows QED.FourLoop.Link
open QED.FourLoop.Rows.Step (out back outCt backCt extCt line)

namespace QED.FourLoop.SetThree.Ward

/-- The factor of a longitudinal photon: two vertices, two propagators and the measure. -/
noncomputable def pairUnit (X : Params) : ℂ := (X.e : ℂ) ^ 2 * Mixed.norm 1

/-- The factor of the other photon. -/
noncomputable def loopFactor (X : Params) : ℂ := I * pairUnit X

/-- The regulated photon of `X` as the photon of one loop, with the counterterms of level `0`. -/
structure Plain (Y : Loop₁ Duo) (X : Params) (E : Ct) : Prop where
  mass : Y.m = X.m
  photon : ∀ y, Y.D y = lightFun X 0 (dotC (Y.l y) (Y.l y))
  factor : ∀ i, Y.c i = loopFactor X * (Minkowski.metric i.1 i.2 : ℂ)
  left : ∀ i, Y.A i = gamma i.2
  right : ∀ i, Y.B i = gamma i.1
  current : Y.d₁ = ct₁ X E 0
  kinetic : Y.d₁ = ct₂ X E 0
  scalar : Y.dm = ctₘ X E 0

theorem norm_two : Mixed.norm 2 = Mixed.norm 1 * Mixed.norm 1 := by
  simp [Mixed.norm]
  ring

variable {Y : Loop₁ Duo} {X : Params} {E U : Ct} {g : ℝ → ℂ → ℂ}

/-- The insertions into a word with two vertices and one line, between two external lines. -/
theorem pairs_line {R : Type*} [Ring R] (a b s t K S T A B : R) (hc : T * K * S = S * K * T) :
    pairSum [.left a s K, .vertex A, .line S T K, .vertex B, .right b t K] =
      A * (S * (K * (T * (B * (t * K))))) + K * (s * (A * (T * (K * (S * B))))) +
      K * (s * (A * (T * (B * (t * K))))) + A * (S * (K * (T * (K * (S * B))))) := by
  simp only [pairSum_cons, enterSum_cons, value_cons, value_nil, Letter.left, Letter.right,
    Letter.vertex, Letter.line, ← hc]
  simp only [enterSum, pairSum, placeSum_nil, mul_zero, zero_mul, add_zero, zero_add, mul_one,
    one_mul, mul_add, mul_assoc]
  have hc' (N : R) : S * (K * (T * N)) = T * (K * (S * N)) := by
    simpa only [mul_assoc] using (congrArg (· * N) hc).symm
  simp only [hc']
  abel

/-- The insertions into the one-loop word of the self-energy. -/
theorem pairs_self {m : ℝ} {k l p : Fin 4 → ℂ} (a b s t A B : Mat)
    (h1 : denC m 0 (p + l) ≠ 0) (h2 : denC m 0 (p + l + k) ≠ 0) :
    pairSum (.left a s (slashC k) :: (word m k (selfWord p l A B) ++ [.right b t (slashC k)])) =
      A * (epC m 0 (p + l) * (slashC k * (epC m 0 (p + l + k) * (B * (t * slashC k))))) +
      slashC k * (s * (A * (epC m 0 (p + l + k) * (slashC k * (epC m 0 (p + l) * B))))) +
      slashC k * (s * (A * (epC m 0 (p + l + k) * (B * (t * slashC k))))) +
      A * (epC m 0 (p + l) * (slashC k * (epC m 0 (p + l + k) *
        (slashC k * (epC m 0 (p + l) * B))))) :=
  pairs_line a b s t (slashC k) _ _ A B
    (Letter.line_comm (inverse_epC h1) (inverse_epC h2) (slashC_eq m (p + l) k))

/-- **The four pairs of a graph with two photons and one of them.** -/
theorem self_two (hY : Plain Y X E) (p : Fin 4 → ℝ) (μ : Id) (k : Fin 4 → ℂ) (y : Pt)
    (h1 : denC X.m 0 (cv p + Y.l y) ≠ 0) (h2 : denC X.m 0 (cv p + Y.l y + k) ≠ 0) :
    (1 / I * I ^ 2 : ℂ) • (
      (⟨3, 2, ![out 0, out 1, back 0, back 1]⟩ : LineGraph).ker X E
        (Function.update (fun _ => .scalar (lightFun X)) 0 ⟨fun _ _ => 0, g⟩) 0
          (at2 0 k (Y.l y)) p p μ +
      (⟨3, 2, ![out 0, out 1, back 0, back 1]⟩ : LineGraph).ker X E
        (Function.update (fun _ => .scalar (lightFun X)) 1 ⟨fun _ _ => 0, g⟩) 0
          (at2 1 k (Y.l y)) p p μ +
      (⟨3, 2, ![out 0, out 1, back 1, back 0]⟩ : LineGraph).ker X E
        (Function.update (fun _ => .scalar (lightFun X)) 0 ⟨fun _ _ => 0, g⟩) 0
          (at2 0 k (Y.l y)) p p μ +
      (⟨3, 2, ![out 0, out 1, back 1, back 0]⟩ : LineGraph).ker X E
        (Function.update (fun _ => .scalar (lightFun X)) 1 ⟨fun _ _ => 0, g⟩) 0
          (at2 1 k (Y.l y)) p p μ) =
    (pairUnit X * (I * g 0 (dotC k k))) • ∑ i, (Y.D y * Y.c i) •
      pairSum (Y.legL k (cv p) :: (word Y.m k (selfWord (cv p) (Y.l y) (Y.A i) (Y.B i)) ++
        [Y.legR k (cv p)])) := by
  set l := Y.l y with hl
  have e1 : cv p + (k + l) = cv p + l + k := by abel
  have e2 : cv p + (l + k) = cv p + l + k := by abel
  have v (j : Fin 2) (a b : Fin 4 → ℂ) : at2 j a b j = a ∧ at2 j a b (1 - j) = b := by
    fin_cases j <;> simp [at2]
  rw [ker_two ![out 0, out 1, back 0, back 1] 0 (c := (I * X.e) ^ 4 * (1 / I) ^ 3)
      (fun i => gamma i.2 * epC X.m 0 (cv p + l))
      (fun i => epC X.m 0 (cv p + l + k) * gamma i.1 * epC X.m 0 (cv p + k)) (fun _ => 1)
      (fun i a => by
        rw [← e1]
        line_word ![(false, ![true, false]), (false, ![true, true]), (false, ![false, true])]),
    ker_two ![out 0, out 1, back 0, back 1] 1 (c := (I * X.e) ^ 4 * (1 / I) ^ 3)
      (fun _ => 1) (fun i => epC X.m 0 (cv p + k) * gamma i.2 * epC X.m 0 (cv p + l + k))
      (fun i => epC X.m 0 (cv p + l) * gamma i.1)
      (fun i a => by
        rw [← e2]
        line_word ![(false, ![true, false]), (false, ![true, true]), (false, ![false, true])]),
    ker_two ![out 0, out 1, back 1, back 0] 0 (c := (I * X.e) ^ 4 * (1 / I) ^ 3)
      (fun _ => 1) (fun i => epC X.m 0 (cv p + k) * gamma i.2 * epC X.m 0 (cv p + l + k) *
        gamma i.1 * epC X.m 0 (cv p + k)) (fun _ => 1)
      (fun i a => by
        rw [← e1]
        line_word ![(false, ![true, false]), (false, ![true, true]), (false, ![true, false])]),
    ker_two ![out 0, out 1, back 1, back 0] 1 (c := (I * X.e) ^ 4 * (1 / I) ^ 3)
      (fun i => gamma i.2 * epC X.m 0 (cv p + l)) (fun _ => epC X.m 0 (cv p + l + k))
      (fun i => epC X.m 0 (cv p + l) * gamma i.1)
      (fun i a => by
        rw [← e2]
        line_word ![(false, ![true, false]), (false, ![true, true]), (false, ![true, false])])]
  simp only [(v _ _ _).1, (v _ _ _).2]
  have hp (i : Duo) := pairs_self (inv X.m (cv p)) (inv X.m (cv p)) (epC X.m 0 (cv p + k))
    (epC X.m 0 (cv p + k)) (gamma i.2) (gamma i.1) h1 h2
  simp only [Loop₁.legL, Loop₁.legR, hY.mass, hY.left, hY.right, hY.factor, hY.photon, hp, ← hl]
  simp only [← smul_add, ← Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  · have hI : (1 / I : ℂ) = -I := by simp
    rw [norm_two, loopFactor, pairUnit, hI]
    unit_ring
  · simp only [mul_assoc, one_mul, mul_one, add_assoc]

/-- The insertions into the counterterm step between two external lines. -/
theorem pairs_step {R : Type*} [Ring R] (a b s t K v w u : R) :
    pairSum [.left a s K, .step v w u, .right b t K] =
      K * (s * (w * (t * K))) + K * (s * u) + u * (t * K) := by
  simp only [pairSum_cons, enterSum_cons, value_cons, value_nil, Letter.left, Letter.right,
    Letter.step]
  simp only [enterSum, pairSum, placeSum_nil, mul_zero, zero_mul, add_zero, mul_one, one_mul,
    mul_add, mul_assoc]
  abel

/-- **The three graphs with a longitudinal photon and a counterterm.** -/
theorem self_one (hY : Plain Y X E) (p : Fin 4 → ℝ) (μ : Id) (k : Fin 4 → ℂ) :
    (1 / I * I ^ 1 : ℂ) • (
      (⟨2, 1, ![out 0, line 0, back 0]⟩ : LineGraph).ker X E
        (Function.update (fun _ => .scalar (lightFun X)) 0 ⟨fun _ _ => 0, g⟩) 0
          (fun _ => k) p p μ +
      (⟨1, 1, ![outCt 0 0, back 0]⟩ : LineGraph).ker X E
        (Function.update (fun _ => .scalar (lightFun X)) 0 ⟨fun _ _ => 0, g⟩) 0
          (fun _ => k) p p μ +
      (⟨1, 1, ![out 0, backCt 0 0]⟩ : LineGraph).ker X E
        (Function.update (fun _ => .scalar (lightFun X)) 0 ⟨fun _ _ => 0, g⟩) 0
          (fun _ => k) p p μ) =
    (pairUnit X * (I * g 0 (dotC k k))) •
      pairSum (Y.legL k (cv p) :: (word Y.m k [.step Y.d₁ Y.dm (cv p)] ++
        [Y.legR k (cv p)])) := by
  rw [ker_one ![out 0, line 0, back 0] (c := (I * X.e) ^ 2 * (1 / I) ^ 2 * I) 1
      (epC X.m 0 (cv p + k) * stepValue X.m (ct₂ X E 0) (ctₘ X E 0) (cv p + k) *
        epC X.m 0 (cv p + k)) 1
      (fun a => by line_word ![(false, ![true]), (false, ![true])]),
    ker_one ![outCt 0 0, back 0] (c := (I * X.e) ^ 2 * (1 / I) * ct₁ X E 0) 1
      (epC X.m 0 (cv p + k)) 1 (fun a => by line_word ![(false, ![true])]),
    ker_one ![out 0, backCt 0 0] (c := (I * X.e) ^ 2 * (1 / I) * ct₁ X E 0) 1
      (epC X.m 0 (cv p + k)) 1 (fun a => by line_word ![(false, ![true])])]
  have hs := pairs_step (inv X.m (cv p)) (inv X.m (cv p)) (epC X.m 0 (cv p + k))
    (epC X.m 0 (cv p + k)) (slashC k) (stepValue X.m (ct₂ X E 0) (ctₘ X E 0) (cv p))
    (stepValue X.m (ct₂ X E 0) (ctₘ X E 0) (cv p + k)) (ct₂ X E 0 • slashC k)
  have hc : ct₁ X E 0 = ct₂ X E 0 := hY.current.symm.trans hY.kinetic
  simp only [Loop₁.legL, Loop₁.legR, hY.mass, hY.kinetic, hY.scalar, hc, word, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, Factor.letter, hs]
  have hI : (1 / I : ℂ) = -I := by simp
  simp only [hI, pairUnit, mul_one, one_mul, mul_assoc, smul_mul_assoc, mul_smul_comm]
  match_scalars <;> unit_ring

/-- **The three graphs with a counterterm of level** `1` that is `ζ` times `(1, 1, 1)`. -/
theorem self_raised (hY : Plain Y X E) {ζ : ℂ}
    (hU : ct₁ X U 1 = ζ ∧ ct₂ X U 1 = ζ ∧ ctₘ X U 1 = ζ) (p : Fin 4 → ℝ) (μ : Id) (y : Pt)
    (h1 : denC X.m 0 (cv p + Y.l y) ≠ 0) :
    (1 / I * I ^ 1 : ℂ) • (
      (⟨2, 1, ![out 0, line 1, back 0]⟩ : LineGraph).ker X U (fun _ => .scalar (lightFun X)) 0
          (fun _ => Y.l y) p p μ +
      (⟨1, 1, ![outCt 1 0, back 0]⟩ : LineGraph).ker X U (fun _ => .scalar (lightFun X)) 0
          (fun _ => Y.l y) p p μ +
      (⟨1, 1, ![out 0, backCt 1 0]⟩ : LineGraph).ker X U (fun _ => .scalar (lightFun X)) 0
          (fun _ => Y.l y) p p μ) =
    ζ • ∑ i, (Y.D y * Y.c i) • (Y.A i * epC Y.m 0 (cv p + Y.l y) * Y.B i) := by
  set l := Y.l y with hl
  have e : epC X.m 0 (cv p + l) * (stepValue X.m (ct₂ X U 1) (ctₘ X U 1) (cv p + l) *
      epC X.m 0 (cv p + l)) = (-ζ) • epC X.m 0 (cv p + l) := by
    have : stepValue X.m ζ ζ (cv p + l) = -(ζ • inv X.m (cv p + l)) := by
      rw [stepValue, inv, smul_add, smul_smul]
    rw [hU.2.1, hU.2.2, this, neg_mul, mul_neg, smul_mul_assoc, (inverse_epC h1).2, mul_smul_comm,
      mul_one, neg_smul]
  rw [ker_plain ![out 0, line 1, back 0] (c := (I * X.e) ^ 2 * (1 / I) ^ 2 * I * (-ζ))
      (fun i => gamma i.2 * epC X.m 0 (cv p + l) * gamma i.1)
      (fun i => by
        rw [mul_smul, ← smul_mul_assoc (-ζ), ← mul_smul_comm (-ζ), ← e]
        line_word ![(false, ![true]), (false, ![true])]),
    ker_plain ![outCt 1 0, back 0] (c := (I * X.e) ^ 2 * (1 / I) * ζ)
      (fun i => gamma i.2 * epC X.m 0 (cv p + l) * gamma i.1)
      (fun i => by rw [← hU.1]; line_word ![(false, ![true])]),
    ker_plain ![out 0, backCt 1 0] (c := (I * X.e) ^ 2 * (1 / I) * ζ)
      (fun i => gamma i.2 * epC X.m 0 (cv p + l) * gamma i.1)
      (fun i => by rw [← hU.1]; line_word ![(false, ![true])])]
  simp only [hY.mass, hY.left, hY.right, hY.factor, hY.photon, ← hl]
  simp only [← Finset.sum_add_distrib, ← add_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hI : (1 / I : ℂ) = -I := by simp
  rw [loopFactor, pairUnit, hI]
  unit_ring

end QED.FourLoop.SetThree.Ward

end
