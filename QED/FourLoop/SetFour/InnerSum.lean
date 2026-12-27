/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphInside
public import QED.FourLoop.SetFour.InnerEps
public import QED.FourLoop.SetFour.RingLongTrace
public import QED.TotalProof.LblWordDirac
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Group IV(d): the sum of the 18 integrands

* `amplitudeIVd_eq`: at a positive prescription the amplitude is `1 / i` times one energy-first
  integral of the sum of the 18 integrands.
* `sum_raw`: this sum is `-(i e⁹ / (2 π)¹⁶)` times the four photon propagators, the open line
  `lineAt` and the integrand `ringSumAt` of the closed loop, summed over the indices of the four
  photons. All momenta are in Euclidean components.

The three places of the external photon give the three terms of `lineAt`, and the six graphs with a
fixed place give the six orders of `ringSumAt`.
-/

@[expose] public section

open Complex Matrix
open QED.TotalProof.Lbl (gammaE numE slashE)
open QED.TotalProof.Lbl.Word (phase gamma_eq metric_phase)
open QED.WickModel (Params)
open QED.OrderNine QED.OrderNine.Campaign
open QED.TwoLoop (jointEnergyFirstIntegral jointEnergyFirstIntegrable)
open QED.ChainPilot
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Mixed (Id basis realize)

namespace QED.FourLoop.InnerLight

/-! ### The graphs under one integral -/

/-- The integrands of the 18 graphs are added inside one energy-first integral. -/
theorem amplitudeIVd_eq {X : Params} {D : Ct} (h : Physical X) (hd : lower X D) {ε : ℝ}
    (hε : 0 < ε) (p' p : Momentum) (μ α β : Fin 4) :
    jointEnergyFirstIntegrable 4 (fun ℓ => ∑ i, ∑ a,
      Ring.raw { X with ε := ε } D (Ring.graphD i a) p' p (α, β, μ) ℓ) ∧
    Ring.amplitudeIVd X D p' p ε μ α β = (1 / I) * jointEnergyFirstIntegral 4 fun ℓ =>
      ∑ i, ∑ a, Ring.raw { X with ε := ε } D (Ring.graphD i a) p' p (α, β, μ) ℓ :=
  ⟨Ring.integrable_insideD h.toRegulated hd hε p' p (α, β, μ),
    Ring.amplitudeIVd_inside h.toRegulated hd hε p' p μ α β⟩

/-! ### Euclidean components -/

/-- `realE` as a homomorphism. -/
noncomputable def realHom : (Fin 4 → ℝ) →+ (Fin 4 → ℂ) where
  toFun := realE
  map_zero' := by
    funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [realE, toE]
  map_add' v w := by
    funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [realE, toE]; ring

theorem sqC_realE_dot (v : Fin 4 → ℝ) : sqC (realE v) = (Minkowski.dot v v : ℂ) := by
  simp [sqC, realE, toE, Minkowski.dot, Minkowski.metric, Fin.sum_univ_succ, mul_pow]
  ring

theorem slashE_realE (v : Fin 4 → ℝ) : slashE (realE v) = Dirac.slash v := by
  have h0 : realE v 0 = -I * v 0 := rfl
  have h1 : realE v 1 = v 1 := rfl
  have h2 : realE v 2 = v 2 := rfl
  have h3 : realE v 3 = v 3 := rfl
  simp only [slashE, Dirac.slash, Fin.sum_univ_four, h0, h1, h2, h3]
  simp [Minkowski.lower, Minkowski.metric, gammaE, smul_smul, mul_right_comm I]

/-- The electron propagator with the factor `1 / i`. -/
theorem propMat_eq (M ε : ℝ) (v : Momentum) :
    Ring.propMat M ε v = (1 / I) • propAt M ((M ^ 2 : ℝ) - ε * I) (realE v) := by
  rw [Ring.propMat, propAt, OneLoop.electronPropagator, sqC_realE_dot, numE, slashE_realE]
  push_cast
  rw [add_sub_assoc]

/-- The photon propagator with the factor `1 / i`. -/
theorem light_eq (P : Params) (v : Momentum) (a b : Id) : Mixed.light P v a b =
    (1 / I) * ((Minkowski.metric a b : ℂ) * photonAt P.mγ P.Λ P.ε (sqC (realE v))) := by
  rw [Mixed.light, OneLoop.photonPropagator, photonAt, sqC_realE_dot]
  push_cast
  simp only [add_sub_assoc]

/-! ### The momenta -/

section Momenta

variable (p' p : Momentum) (ℓ : Fin 4 → Momentum)

/-- The momenta of the photons in Euclidean components. -/
theorem photon_eq (j : Fin 4) : realE (realize p' p ℓ (Ring.fourMomenta j)) =
    photon (fun j => realE (partialSums (fun s => ℓ s.castSucc) j)) j := by
  change realHom _ = photon (fun j => realHom _) j
  fin_cases j
  · change realHom (realize p' p ℓ (basis (.inl 0))) = realHom (ℓ 0)
    rw [Ring.realize_loop]
  · change realHom (realize p' p ℓ (basis (.inl 1))) = realHom (ℓ 0 + ℓ 1) - realHom (ℓ 0)
    rw [Ring.realize_loop, map_add]; abel
  · change realHom (realize p' p ℓ (basis (.inl 2))) =
      realHom (ℓ 0 + ℓ 1 + ℓ 2) - realHom (ℓ 0 + ℓ 1)
    rw [Ring.realize_loop, map_add realHom (ℓ 0 + ℓ 1)]; abel
  · change realHom (realize p' p ℓ (-(basis (.inl 0) + basis (.inl 1) + basis (.inl 2)))) =
      -realHom (ℓ 0 + ℓ 1 + ℓ 2)
    simp only [map_neg, map_add, Ring.realize_loop]

/-- The order of the loop in the graph `i`. -/
theorem loopD_eq (i : Fin 6) (j : Fin 4) :
    Ring.loopD i j = .gauge (Ring.away (order (Ring.order i) j)) := by
  fin_cases j <;> rfl

/-- The momenta of the closed loop. -/
theorem ring_eq (i : Fin 6) (a : Fin 3) (j : Fin 4) :
    realE (realize p' p ℓ ((Ring.graphD i a).ring j)) = realE (ℓ 3) +
      ringMom (order (Ring.order i))
        (photon fun j => realE (partialSums (fun s => ℓ s.castSucc) j)) j := by
  have h (s : Fin 4) : Ring.ruleFlow Ring.fourMomenta (Ring.loopD i s) =
      -Ring.fourMomenta (order (Ring.order i) s) := by
    rw [loopD_eq]
    change Fin.addCases (motive := fun _ => Mixed.Linear 4) (fun j => -Ring.fourMomenta j)
      Ring.fourMomenta (Fin.castAdd 4 (order (Ring.order i) s)) = _
    exact Fin.addCases_left _
  have e : (Finset.univ.filter fun s => j < s) = Finset.Ioi j := by ext; simp
  change realHom (realize p' p ℓ (basis (.inl 3) + ∑ s, if j < s then
    Ring.ruleFlow Ring.fourMomenta (Ring.loopD i s) else 0)) = realHom (ℓ 3) + _
  rw [← Finset.sum_filter, e, map_add, map_add, Ring.realize_loop, map_sum, map_sum, ringMom,
    ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [h, map_neg, map_neg]
  exact congrArg Neg.neg (photon_eq p' p ℓ _)

/-- The momenta of the open line. The places `0, 1, 2` of the external photon are counted from the
input. -/
theorem electron_eq (i : Fin 6) (a : Fin 3) (e : Fin 4) :
    let z := fun j => realE (partialSums (fun s => ℓ s.castSucc) j)
    realE (realize p' p ℓ ((Ring.graphD i a).electron e)) =
      (![![realE p - z 2, realE p' - z 2, realE p' - z 1, realE p' - z 0],
        ![realE p - z 2, realE p - z 1, realE p' - z 1, realE p' - z 0],
        ![realE p - z 2, realE p - z 1, realE p - z 0, realE p' - z 0]] :
          Fin 3 → Fin 4 → Fin 4 → ℂ) a e := by
  intro z
  have h (j : Fin 4) : realHom (realize p' p ℓ (Ring.ruleFlow Ring.fourMomenta
      (.gauge (Ring.into j)))) = photon z j := by
    refine Eq.trans ?_ (photon_eq p' p ℓ j)
    change realE (realize p' p ℓ (Fin.addCases (motive := fun _ => Mixed.Linear 4)
      (fun j => -Ring.fourMomenta j) Ring.fourMomenta (Fin.natAdd 4 j))) = _
    rw [Fin.addCases_right]
  have h0 : realHom (realize p' p ℓ (Ring.ruleFlow Ring.fourMomenta (.gauge none))) =
      realE p' - realE p := by
    change realHom (realize p' p ℓ (basis (.inr true) - basis (.inr false))) =
      realHom p' - realHom p
    rw [map_sub, map_sub, Ring.realize_out, Ring.realize_in]
  have e1 : realE (realize p' p ℓ ((Ring.graphD i a).electron e)) = realE p +
      ∑ s, if s ≤ e.castSucc then
        realHom (realize p' p ℓ (Ring.ruleFlow Ring.fourMomenta (Ring.lineD a s))) else 0 := by
    change realHom (realize p' p ℓ (basis (.inr false) + ∑ s, if s ≤ e.castSucc then
      Ring.ruleFlow Ring.fourMomenta (Ring.lineD a s) else 0)) = realHom p + _
    simp only [map_add, map_sum, apply_ite (realize p' p ℓ), apply_ite realHom, map_zero,
      Ring.realize_in]
  rw [e1]
  clear_value z
  generalize realE p = q at *
  generalize realE p' = q' at *
  fin_cases a <;> fin_cases e <;>
    simp [Fin.sum_univ_succ, Ring.lineD, h, h0, photon, Fin.le_def] <;> abel

end Momenta

/-! ### One graph -/

/-- The indices of the eight photon ends, equal in pairs. -/
theorem sum_pairs (F : (Fin (4 + 4) → Id) → ℂ) (g : Fin 4 → ℂ) :
    ∑ d : Fin (4 + 4) → Id, F d * ∏ j, (1 / I) *
        ((Minkowski.metric (d (j.castAdd 4)) (d (j.natAdd 4)) : ℂ) * g j) =
      ∑ ν : Fin 4 → Id, F (Fin.append ν ν) * ∏ j, (1 / I) *
        ((Minkowski.metric (ν j) (ν j) : ℂ) * g j) := by
  rw [← (Fin.appendEquiv 4 4).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ν _ => ?_
  refine (Fintype.sum_eq_single ν fun u hu => ?_).trans ?_
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hu
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
    have e : Minkowski.metric (ν j) (u j) = 0 := ite_eq_right hj.symm
    change (1 / I) * ((Minkowski.metric (Fin.append ν u (j.castAdd 4))
      (Fin.append ν u (j.natAdd 4)) : ℂ) * g j) = 0
    rw [Fin.append_left, Fin.append_right, e, ofReal_zero, zero_mul, mul_zero]
  · change F (Fin.append ν ν) * ∏ j, (1 / I) * ((Minkowski.metric (Fin.append ν ν (j.castAdd 4))
      (Fin.append ν ν (j.natAdd 4)) : ℂ) * g j) = _
    simp only [Fin.append_left, Fin.append_right]

theorem siteMat_gauge (P : Params) (D : Ct) (f : Fields) {b : ℕ} (μ : Id) (d : Fin b → Id)
    (k : Momentum) (a : Option (Fin b)) :
    Ring.siteMat P D f μ d k (.gauge a) = (I * P.e) • Dirac.gamma (a.elim μ d) := rfl

/-- The product of the phases of the four indices. -/
noncomputable def phases (ν : Fin 4 → Id) : ℂ := ∏ j, phase (ν j)

theorem ringProd_smul (c d : ℂ) (φ : Fin 4 → ℂ) (G T : Fin 4 → Spin) :
    (Ring.ringProd (fun j => c • φ j • G j) (fun j => d • T j)).trace =
      c ^ 4 * d ^ 4 * (∏ j, φ j) * ringWord G T := by
  have h (A : Fin 4 → Spin) : (List.ofFn A).prod = A 0 * A 1 * A 2 * A 3 := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      ← mul_assoc]
    rfl
  rw [Ring.ringProd, h, ringWord, Fin.prod_univ_four]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, trace_smul, smul_eq_mul, ← mul_assoc]
  ring

/-- The sites of the open line, from the input to the output, with the external vertex `M` at one of
three places. -/
def lineSites (c : ℂ) (φ : Fin 4 → ℂ) (G : Fin 4 → Spin) (M : Spin) : Fin 3 → Fin 5 → Spin :=
  ![![c • φ 3 • G 3, c • M, c • φ 2 • G 2, c • φ 1 • G 1, c • φ 0 • G 0],
    ![c • φ 3 • G 3, c • φ 2 • G 2, c • M, c • φ 1 • G 1, c • φ 0 • G 0],
    ![c • φ 3 • G 3, c • φ 2 • G 2, c • φ 1 • G 1, c • M, c • φ 0 • G 0]]

/-- The three open lines, with the external vertex `M` after the first, the second and the third
propagator. -/
theorem lineProd_smul (c d : ℂ) (φ : Fin 4 → ℂ) (G : Fin 4 → Spin) (M : Spin) (X : Fin 4 → Spin)
    (a : Fin 3) :
    Ring.lineProd 4 (lineSites c φ G M a) (fun e => d • X e) =
      (c ^ 5 * d ^ 4 * ∏ j, φ j) •
        (![G 0 * X 3 * G 1 * X 2 * G 2 * (X 1 * M * X 0) * G 3,
          G 0 * X 3 * G 1 * (X 2 * M * X 1) * G 2 * X 0 * G 3,
          G 0 * (X 3 * M * X 2) * G 1 * X 1 * G 2 * X 0 * G 3] : Fin 3 → Spin) a := by
  have h (N : Fin 5 → Spin) (S : Fin 4 → Spin) : Ring.lineProd 4 N S =
      N 4 * S 3 * (N 3 * S 2 * (N 2 * S 1 * (N 1 * S 0 * N 0))) := rfl
  rw [h, Fin.prod_univ_four]
  fin_cases a
  all_goals
    simp only [lineSites, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc]
    congr 1
    ring

/-- The closed loop of the graph `i` in Euclidean components. -/
theorem ringTrace_eq (P : Params) (D : Ct) (p' p : Momentum) (μ : Id) (ℓ : Fin 4 → Momentum)
    (i : Fin 6) (a : Fin 3) (ν : Fin 4 → Id) (f : Fields) :
    (Ring.ringProd
      (fun j => Ring.siteMat P D f μ (Fin.append ν ν : Fin (4 + 4) → Id)
        (realize p' p ℓ ((Ring.graphD i a).ring j)) (Ring.loopD i j))
      (fun j => Ring.propMat ((flavors P).mass f) P.ε
        (realize p' p ℓ ((Ring.graphD i a).ring j)))).trace =
      (I * P.e) ^ 4 * (1 / I) ^ 4 * phases ν *
        ringWord (fun j => gammaE (ν (order (Ring.order i) j))) fun j =>
          propAt ((flavors P).mass f) (((flavors P).mass f ^ 2 : ℝ) - P.ε * I) (realE (ℓ 3) +
            ringMom (order (Ring.order i))
              (photon fun j => realE (partialSums (fun s => ℓ s.castSucc) j)) j) := by
  have hs (j : Fin 4) (k : Momentum) :
      Ring.siteMat P D f μ (Fin.append ν ν : Fin (4 + 4) → Id) k (Ring.loopD i j) =
        (I * P.e) • phase (ν (order (Ring.order i) j)) •
          gammaE (ν (order (Ring.order i) j)) := by
    rw [loopD_eq, siteMat_gauge, ← gamma_eq]
    exact congrArg (fun x => (I * (P.e : ℂ)) • Dirac.gamma x) (Fin.append_left ν ν _)
  have hp : phases ν = ∏ j, phase (ν (order (Ring.order i) j)) := by
    have hb : Function.Bijective (order (Ring.order i)) := by
      clear hs; revert i; decide
    exact (hb.prod_comp fun j => phase (ν j)).symm
  have hT := funext fun j => (propMat_eq ((flavors P).mass f) P.ε _).trans
    (congrArg (fun v => (1 / I) • propAt ((flavors P).mass f)
      (((flavors P).mass f ^ 2 : ℝ) - P.ε * I) v) (ring_eq p' p ℓ i a j))
  rw [hp, ← ringProd_smul]
  exact congrArg₂ (fun N S => (Ring.ringProd N S).trace) (funext fun j => hs j _) hT

/-- The open line of the graph with the external photon at the place `a`. -/
theorem lineProd_eq (P : Params) (D : Ct) (p' p : Momentum) (μ : Id) (ℓ : Fin 4 → Momentum)
    (i : Fin 6) (a : Fin 3) (ν : Fin 4 → Id) :
    let z := fun j => realE (partialSums (fun s => ℓ s.castSucc) j)
    let s : ℂ := (P.m ^ 2 : ℝ) - P.ε * I
    Ring.lineProd 4
      (fun j => Ring.siteMat P D (.inl 0) μ (Fin.append ν ν : Fin (4 + 4) → Id)
        (Ring.incoming (Ring.graphD i a) p' p ℓ j) (Ring.lineD a j))
      (fun j => Ring.propMat P.m P.ε (realize p' p ℓ ((Ring.graphD i a).electron j))) =
      ((I * P.e) ^ 5 * (1 / I) ^ 4 * phases ν) • lineWord ν fun i =>
        if i < a.rev then propAt P.m s (realE p' - z i)
        else if a.rev < i then propAt P.m s (realE p - z i)
        else propAt P.m s (realE p' - z a.rev) * Dirac.gamma μ *
          propAt P.m s (realE p - z a.rev) := by
  intro z s
  have hs (j : Fin 4) (k : Momentum) :
      Ring.siteMat P D (.inl 0) μ (Fin.append ν ν : Fin (4 + 4) → Id) k
        (.gauge (Ring.into j)) = (I * P.e) • phase (ν j) • gammaE (ν j) := by
    rw [siteMat_gauge, ← gamma_eq]
    exact congrArg (fun x => (I * (P.e : ℂ)) • Dirac.gamma x) (Fin.append_right ν ν _)
  have hn (k : Momentum) :
      Ring.siteMat P D (.inl 0) μ (Fin.append ν ν : Fin (4 + 4) → Id) k (.gauge none) =
        (I * P.e) • Dirac.gamma μ := rfl
  have hN : (fun j => Ring.siteMat P D (.inl 0) μ (Fin.append ν ν : Fin (4 + 4) → Id)
      (Ring.incoming (Ring.graphD i a) p' p ℓ j) (Ring.lineD a j)) =
      lineSites (I * P.e) (fun j => phase (ν j)) (fun j => gammaE (ν j)) (Dirac.gamma μ) a := by
    funext j
    generalize Ring.incoming (Ring.graphD i a) p' p ℓ j = k
    fin_cases a <;> fin_cases j <;> first | exact hn k | exact hs _ k
  have hS := funext fun e => (propMat_eq P.m P.ε _).trans
    (congrArg (fun v => (1 / I) • propAt P.m s v) (electron_eq p' p ℓ i a e))
  refine (congrArg₂ (Ring.lineProd 4) hN hS).trans ((lineProd_smul (I * P.e) (1 / I)
    (fun j => phase (ν j)) (fun j => gammaE (ν j)) (Dirac.gamma μ) _ a).trans ?_)
  refine congrArg _ ?_
  clear hN hS hs hn
  fin_cases a <;> rfl

/-- **One graph of IV(d)** in Euclidean components. -/
theorem raw_graphD (P : Params) (D : Ct) (p' p : Momentum) (μ α β : Fin 4)
    (ℓ : Fin 4 → Momentum) (i : Fin 6) (a : Fin 3) :
    let z := fun j => realE (partialSums (fun s => ℓ s.castSucc) j)
    let s : ℂ := (P.m ^ 2 : ℝ) - P.ε * I
    Ring.raw P D (Ring.graphD i a) p' p (α, β, μ) ℓ =
      -(I * (P.e : ℂ) ^ 9 / (2 * Real.pi) ^ 16) * ∑ ν : Fin 4 → Fin 4,
        (∏ j, photonAt P.mγ P.Λ P.ε (sqC (photon z j))) *
          (lineWord ν fun i =>
            if i < a.rev then propAt P.m s (realE p' - z i)
            else if a.rev < i then propAt P.m s (realE p - z i)
            else propAt P.m s (realE p' - z a.rev) * Dirac.gamma μ *
              propAt P.m s (realE p - z a.rev)) α β *
          ∑ f, ((flavors P).coeff f : ℂ) *
            ringWord (fun j => gammaE (ν (order (Ring.order i) j))) fun j =>
              propAt ((flavors P).mass f) (((flavors P).mass f ^ 2 : ℝ) - P.ε * I)
                (realE (ℓ 3) + ringMom (order (Ring.order i)) (photon z) j) := by
  intro z s
  refine (Ring.raw_wordHost (Ring.lineD a) (Ring.loopD i) (.inl (a.succ.castSucc))
    Ring.fourMomenta 3 P D p' p α β μ ℓ).trans ?_
  simp only [light_eq, photon_eq]
  rw [sum_pairs, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have h1 := congrFun (congrFun (lineProd_eq P D p' p μ ℓ i a ν) α) β
  have h2 := ringTrace_eq P D p' p μ ℓ i a ν
  rw [h1]
  simp only [h2]
  have h3 : ∏ j, (Minkowski.metric (ν j) (ν j) : ℂ) * phase (ν j) * phase (ν j) = 1 :=
    Finset.prod_eq_one fun j _ => metric_phase (ν j)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at h3
  have hI : (1 / I : ℂ) ^ 4 = 1 := by rw [one_div, inv_pow, I_pow_four, inv_one]
  have h4 (x : ℂ) : (I * x) ^ 4 = x ^ 4 := by rw [mul_pow, I_pow_four, one_mul]
  have h5 (x : ℂ) : (I * x) ^ 5 = I * x ^ 5 := by rw [pow_succ, h4]; ring
  have hs (c : ℂ) (u v : Fields → ℂ) : ∑ f, u f * (c * v f) = c * ∑ f, u f * v f := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => mul_left_comm ..
  rw [Matrix.smul_apply, smul_eq_mul, hs, hI, h4, h5, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, hI, Finset.prod_mul_distrib, Mixed.norm]
  change (∏ j, (Minkowski.metric (ν j) (ν j) : ℂ)) * phases ν * phases ν = 1 at h3
  simp only [z, s]
  push_cast
  generalize ∏ j, (Minkowski.metric (ν j) (ν j) : ℂ) = g at *
  generalize ∏ j : Fin 4, photonAt P.mγ P.Λ P.ε _ = u
  generalize lineWord ν _ α β = v
  generalize ∑ f : Fields, ((flavors P).coeff f : ℂ) * _ = w
  linear_combination (-(I * (P.e : ℂ) ^ 9 / (2 * Real.pi) ^ 16) * (u * v * w)) * h3

/-! ### The sum -/

/-- **The sum of the 18 integrands of IV(d)** in Euclidean components. -/
theorem sum_raw (X : Params) (D : Ct) (ε : ℝ) (p' p : Momentum) (μ α β : Fin 4)
    (ℓ : Fin 4 → Momentum) :
    let z := fun j => realE (partialSums (fun s => ℓ s.castSucc) j)
    ∑ i, ∑ a, Ring.raw { X with ε := ε } D (Ring.graphD i a) p' p (α, β, μ) ℓ =
      -(I * (X.e : ℂ) ^ 9 / (2 * Real.pi) ^ 16) * ∑ ν : Fin 4 → Fin 4,
        (∏ j, photonAt X.mγ X.Λ ε (sqC (photon z j))) *
          lineAt X.m ((X.m ^ 2 : ℝ) - ε * I) (realE p') (realE p) z ν μ α β *
            ringSumAt X ε (photon z) ν (realE (ℓ 3)) := by
  intro z
  have key (C : ℂ) (A : (Fin 4 → Fin 4) → ℂ) (L : Fin 3 → (Fin 4 → Fin 4) → ℂ)
      (R : Fin 6 → (Fin 4 → Fin 4) → ℂ) : ∑ i, ∑ a, C * ∑ ν, A ν * L a ν * R i ν =
        C * ∑ ν, A ν * (∑ a, L a ν) * ∑ i, R i ν := by
    simp only [← Finset.mul_sum]
    refine congrArg _ ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    raw_graphD { X with ε := ε } D p' p μ α β ℓ i a).trans ((key ..).trans ?_)
  refine congrArg _ (Finset.sum_congr rfl fun ν _ => congrArg₂ (· * ·) (congrArg _ ?_) ?_)
  · rw [lineAt, Matrix.sum_apply]
    exact Equiv.sum_comp Fin.revPerm fun a => (lineWord ν fun i =>
      if i < a then propAt X.m ((X.m ^ 2 : ℝ) - ε * I) (realE p' - z i)
      else if a < i then propAt X.m ((X.m ^ 2 : ℝ) - ε * I) (realE p - z i)
      else propAt X.m ((X.m ^ 2 : ℝ) - ε * I) (realE p' - z a) * Dirac.gamma μ *
        propAt X.m ((X.m ^ 2 : ℝ) - ε * I) (realE p - z a)) α β
  · have hb : Function.Bijective Ring.order := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨by decide, by decide⟩
    rw [ringSumAt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_sum]
    exact congrArg _ (hb.sum_comp fun σ : Equiv.Perm (Fin 3) =>
      ringWord (fun j => gammaE (ν (order σ j))) fun j => propAt ((flavors X).mass f)
        (((flavors X).mass f ^ 2 : ℝ) - ε * I) (realE (ℓ 3) + ringMom (order σ) (photon z) j))

end QED.FourLoop.InnerLight

end
