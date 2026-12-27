/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RotateLowLine
public import QED.FourLoop.SetThree.RotateValue

/-!
# The projection of an open-line graph with metric photons

The integrand `LineGraph.ker` of an open-line graph is taken at the photon momenta `m k c`, with
complex `k c`, and with a scalar function for each photon. Its soft Pauli projection is computed as
a product of dual numbers.

* `momU`, `coefU`: the momentum of an electron line at rest in units of the mass, and the
  coefficient of the transfer on it.
* `stepD`, `dualWord`: the dual number of a vertex and the ordered product along the line.
* `linkProj_ker`: the projection of `ker` in terms of `dualWord`.
* `linkProj_ker_trace`: the same as a trace `seCtTrace`, if the ordered product is a multiple of
  `seCtLine`.
-/

@[expose] public section

open Complex Matrix
open QED.WickModel QED.OrderNine QED.Dirac QED.Algebra.DiracTrace
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo)
open QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.ChainProof.RepsIntBB QED.ChainProof.SetEFixed QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetECtLine (lineProd)
open QED.FourLoop.SetThree

namespace QED.FourLoop.Rows

/-- The dual number of a vertex, at the momentum `m κ` of the incoming line with the transfer
coefficient `z`. -/
noncomputable def stepD {c : ℕ} (P : Params) (E : Ct) (l : Option (Fin c × Fin 2) → Id) (z : ℂ)
    (κ : Fin 4 → ℂ) (a : Fin 3) : Step c → SeCtDual
  | .gauge b => TrivSqZeroExt.inl ((I * P.e) • gamma (l b))
  | .current n b => TrivSqZeroExt.inl
      ((I * ((P.e ^ (2 * (n + 1)) * E.d₁ electron n * P.e : ℝ) : ℂ)) • gamma (l b))
  | .kinetic n => (-I) • ((P.m : ℂ) • seCtIns ((P.e ^ (2 * (n + 1)) * E.d₂ electron n : ℝ) : ℂ)
      ((P.e ^ (2 * (n + 1)) * E.dm electron n : ℝ) : ℂ) z κ a)

theorem jet_stepD {c : ℕ} (P : Params) (E : Ct) (l : Option (Fin c × Fin 2) → Id) (z : ℂ)
    (κ : Fin 4 → ℂ) (a : Fin 3) (s : Step c) :
    Jet (fun t : ℝ => LineGraph.vertexC P E l ((P.m : ℂ) • (κ + ((t : ℂ) * z) • cx (axis a))) s)
      (stepD P E l z κ a s) := by
  cases s with
  | gauge b => exact Jet.const _
  | current n b => exact Jet.const _
  | kinetic n =>
    set A : ℂ := ((P.e ^ (2 * (n + 1)) * E.d₂ electron n : ℝ) : ℂ) with hA
    set B : ℂ := ((P.e ^ (2 * (n + 1)) * E.dm electron n : ℝ) : ℂ) with hB
    have h (t : ℝ) : A • slashC ((P.m : ℂ) • (κ + ((t : ℂ) * z) • cx (axis a))) +
        ((P.e ^ (2 * (n + 1)) * E.dm electron n * P.m : ℝ) : ℂ) •
          (1 : Matrix (Fin 4) (Fin 4) ℂ) =
        (P.m : ℂ) • ((A • slashV κ + B • 1) + ((t : ℂ) * (A * z)) • gamma a.succ) := by
      rw [show slashC _ = _ from slashV_axis κ (P.m : ℂ) ((t : ℂ) * z) a, ofReal_mul, ← hB]
      module
    simp only [LineGraph.vertexC, stepD, ← hA, ← hB, h]
    refine Jet.smul _ (Jet.smul _ ⟨?_, fun i j => ?_⟩)
    · simp [seCtIns, TrivSqZeroExt.fst]
    · have h1 := (((hasDerivAt_id (0 : ℂ)).mul_const (A * z)).mul_const
        (gamma a.succ i j)).const_add ((A • slashV κ + B • 1 : Matrix (Fin 4) (Fin 4) ℂ) i j)
      have h2 := h1.comp_ofReal (z := 0)
      simpa [seCtIns, TrivSqZeroExt.snd] using h2

namespace LineGraph

variable (x : LineGraph)

/-- The momentum of the electron line after the vertex `i` at rest, in units of the mass. -/
noncomputable def momU (k : Fin x.c → Fin 4 → ℂ) (i : Fin x.m) : Fin 4 → ℂ :=
  sdUnitRestMomentum + ∑ c, if x.under i c then k c else 0

/-- The coefficient of the transfer on the electron line after the vertex `i`. -/
noncomputable def coefU (i : Fin x.m) : ℂ := if x.passed i none then 1 / 2 else -1 / 2

theorem momentumC_rest (m : ℝ) (k : Fin x.c → Fin 4 → ℂ) (a : Fin 3) (t : ℝ) (i : Fin x.m) :
    x.momentumC (m • (restU + (t / 2) • axis a)) (m • (restU - (t / 2) • axis a))
      (fun c => (m : ℂ) • k c) i =
      (m : ℂ) • (x.momU k i + ((t : ℂ) * x.coefU i) • cx (axis a)) := by
  have h : ∑ c, (if x.under i c then (m : ℂ) • k c else 0) =
      (m : ℂ) • ∑ c, if x.under i c then k c else 0 := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
  rw [momentumC, h, momU, ← cx_restU]
  unfold coefU
  funext μ
  split_ifs <;>
    simp only [cv, cx, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ofReal_mul,
      ofReal_add, ofReal_sub, ofReal_div, ofReal_ofNat] <;> ring

/-- The momentum of the electron line before the vertex `i` at rest, in units of the mass. -/
noncomputable def momI (k : Fin x.c → Fin 4 → ℂ) : Fin (x.m + 1) → Fin 4 → ℂ :=
  Fin.cons sdUnitRestMomentum (x.momU k)

/-- The coefficient of the transfer on the electron line before the vertex `i`. -/
noncomputable def coefI : Fin (x.m + 1) → ℂ := Fin.cons (-1 / 2) x.coefU

/-- The ordered product of the dual numbers along the line, for the photon indices `r`. -/
noncomputable def dualWord (P : Params) (E : Ct) (k : Fin x.c → Fin 4 → ℂ) (a : Fin 3) (μ : Id)
    (r : Fin x.c → Id) : SeCtDual :=
  dualProd x.m (fun i => stepD P E (x.index μ fun c => (r c, r c))
      (x.coefI i) (x.momI k i) a (x.step i))
    fun i => ((1 / I) * (P.m : ℂ)⁻¹) • seCtProp (x.coefU i) (x.momU k i) a

/-- A pair of photon indices contracted with the metric is one index. -/
theorem sum_metric_pair {M : Type*} [AddCommMonoid M] [Module ℂ M] {n : ℕ}
    (F : (Fin n → Duo) → M) :
    ∑ d : Fin n → Duo, (∏ c, (Minkowski.metric (d c).1 (d c).2 : ℂ)) • F d =
      ∑ r : Fin n → Id, (∏ c, sdTraceMetricSign (r c)) • F fun c => (r c, r c) := by
  symm
  refine Fintype.sum_of_injective (fun (r : Fin n → Id) c => ((r c, r c) : Duo))
    (fun r r' h => funext fun c => congrArg Prod.fst (congrFun h c)) _ _ (fun d hd => ?_)
      fun r => ?_
  · obtain ⟨c, hc⟩ : ∃ c, (d c).1 ≠ (d c).2 := by
      by_contra h
      push Not at h
      exact hd ⟨fun c => (d c).1, funext fun c => Prod.ext rfl (h c)⟩
    have h0 : (Minkowski.metric (d c).1 (d c).2 : ℂ) = 0 := by simp [Minkowski.metric, hc]
    rw [Finset.prod_eq_zero (Finset.mem_univ c) h0, zero_smul]
  · congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    simp only [Minkowski.metric, sdTraceMetricSign, ite_true]
    split_ifs <;> simp

/-- The integrand with metric photon lines. -/
theorem ker_scalar (P : Params) (E : Ct) (Φ : Fin x.c → ℝ → ℂ → ℂ) (ε : ℝ)
    (w : Fin x.c → Fin 4 → ℂ) (p' p : Fin 4 → ℝ) (μ : Id) :
    x.ker P E (fun c => .scalar (Φ c)) ε w p' p μ =
      (Mixed.norm x.c * ∏ c, Φ c ε (dotC (w c) (w c))) •
        ∑ r : Fin x.c → Id, (∏ c, sdTraceMetricSign (r c)) •
          x.wordC P E ε p' p w μ fun c => (r c, r c) := by
  unfold ker
  simp only [PhotonFun.tensor, PhotonFun.scalar, mul_zero, add_zero, Finset.prod_mul_distrib]
  simp only [mul_comm (∏ c, (Minkowski.metric _ _ : ℂ)), mul_smul, ← Finset.smul_sum]
  rw [sum_metric_pair fun d => x.wordC P E ε p' p w μ d]

/-- **The projection of the integrand** at the complex photon momenta `m k`, with metric photon
lines. -/
theorem linkProj_ker (P : Params) (hm : P.m ≠ 0) (E : Ct) (Φ : Fin x.c → ℝ → ℂ → ℂ)
    (k : Fin x.c → Fin 4 → ℂ) (hD : ∀ i, dotV (x.momU k i) (x.momU k i) + 1 ≠ 0) :
    linkProj P.m (x.ker P E (fun c => .scalar (Φ c)) 0 fun c => (P.m : ℂ) • k c) =
      (Mixed.norm x.c * ∏ c, Φ c 0 ((P.m : ℂ) ^ 2 * dotV (k c) (k c))) *
        seCovPauliValue
          (fun μ => (∑ r : Fin x.c → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
            x.dualWord P E k 0 μ r).fst)
          (fun a μ => (∑ r : Fin x.c → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
            x.dualWord P E k a μ r).snd) := by
  have hdot (c : Fin x.c) : dotC ((P.m : ℂ) • k c) ((P.m : ℂ) • k c) =
      (P.m : ℂ) ^ 2 * dotV (k c) (k c) := by
    change dotV ((P.m : ℂ) • k c) ((P.m : ℂ) • k c) = _
    simp only [dotV, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hin (a : Fin 3) (t : ℝ) (i : Fin (x.m + 1)) :
      x.incomingC (P.m • (restU + (t / 2) • axis a)) (P.m • (restU - (t / 2) • axis a))
        (fun c => (P.m : ℂ) • k c) i = (P.m : ℂ) •
          (x.momI k i + ((t : ℂ) * x.coefI i) • cx (axis a)) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [incomingC, momI, coefI, Fin.cons_zero, ← cx_restU]
      funext μ
      simp only [cv, cx, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ofReal_mul,
        ofReal_sub, ofReal_div, ofReal_ofNat]
      ring
    · simp only [incomingC, momI, coefI, Fin.cons_succ]
      exact x.momentumC_rest P.m k a t i
  have key (a : Fin 3) (μ : Fin 4) : Jet (fun t : ℝ =>
      x.ker P E (fun c => .scalar (Φ c)) 0 (fun c => (P.m : ℂ) • k c)
        (P.m • (restU + (t / 2) • axis a)) (P.m • (restU - (t / 2) • axis a)) μ)
      ((Mixed.norm x.c * ∏ c, Φ c 0 ((P.m : ℂ) ^ 2 * dotV (k c) (k c))) •
        ∑ r : Fin x.c → Fin 4, (∏ c, sdTraceMetricSign (r c)) • x.dualWord P E k a μ r) := by
    simp only [ker_scalar, hdot]
    refine Jet.smul _ (Jet.sum _ fun r => Jet.smul _ ?_)
    unfold wordC dualWord
    refine Jet.lineProd x.m (fun i => ?_) fun i => ?_
    · simp only [hin]
      exact jet_stepD P E _ _ _ a (x.step i)
    · simp only [momentumC_rest]
      rw [mul_smul]
      exact (jet_epC hm (x.momU k i) (x.coefU i) a (hD i)).smul (1 / I)
  rw [linkProj_eq_of_jet hm key]
  exact seCovPauliValue_smul _ _ _

/-- **The projection as a trace**, if the ordered product is `z` times `seCtLine`. -/
theorem linkProj_ker_trace (P : Params) (hm : P.m ≠ 0) (E : Ct) (Φ : Fin x.c → ℝ → ℂ → ℂ)
    (k : Fin x.c → Fin 4 → ℂ) (hD : ∀ i, dotV (x.momU k i) (x.momU k i) + 1 ≠ 0)
    {N : ℕ} (od : Fin (N + 1) → Fin x.c) (j : Fin N) (w : Fin (N + 2) → ℂ)
    (S : Fin (N + 1) → Fin 3 → SeCtDual) (z : ℂ)
    (h : ∀ a μ r, x.dualWord P E k a μ r = z • seCtLine od j w (fun i => S i a) r μ) :
    linkProj P.m (x.ker P E (fun c => .scalar (Φ c)) 0 fun c => (P.m : ℂ) • k c) =
      (Mixed.norm x.c * ∏ c, Φ c 0 ((P.m : ℂ) ^ 2 * dotV (k c) (k c))) * z *
        seCtTrace od j w S := by
  rw [x.linkProj_ker P hm E Φ k hD, mul_assoc _ z]
  congr 1
  unfold seCtTrace
  rw [← seCovPauliValue_smul]
  have e : ∀ a μ, (∑ r : Fin x.c → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
      x.dualWord P E k a μ r) = z • seCtContract od j w (fun i => S i a) μ := by
    intro a μ
    simp only [h, seCtContract, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ => smul_comm _ _ _
  simp only [e]
  rfl

end LineGraph

end QED.FourLoop.Rows

end
