/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtChargeVal
public import QED.ChainProof.SetECtProjSelfSum
public import QED.ChainProof.SetECtTotalWard
public import QED.TwoLoop.WardIdentity
import all QED.ChainProof.SetECtTotalMain
import QED.ChainProof.SetCRegKKCov
import QED.ThreeLoopE.SetETraceCheckSum
import Mathlib.Tactic.LinearCombination

/-!
# The charge conditions as equations between contour values

* `chP_tendsto_of_isChargeZero`: a charge condition between on-shell spinors gives the vanishing of
  the charge projection `chP` at the rest momentum;
* `chOne_shell`: the one-loop charge condition, `m⁴ u₀ = -4 i e δ₂` with the on-shell `δ₂`;
* **`exists_contourValue_ctCharge`**: the sum `∑ d₁` of the level-`1` split in terms of the two-loop
  values `v s j` and the one-loop values `u₀`, `u₁`.
-/

public section

open Complex Filter Topology Matrix
open QED.WickModel QED.TwoLoop.Enumeration QED.TwoLoop.Relabel
open QED.ThreeLoopE.SetETrace
open QED.TwoLoop.PauliZero (restMomentum)
open QED.TwoLoop.Insertion (vertexValue contractionValue₂_d1At1 contractionValue₂_d1At2
  contractionValue₂_d1At3)
open QED.ChainProof.SetESplit QED.ChainProof.SetEFixed QED.ChainProof.SetECtNumLink
open QED.ChainProof.RegLink (regParams regFlavors)
open QED.GradedProof (ctParams)

namespace QED.ChainProof.SetECtProj

/-! ### The projection -/

private theorem rest_shell (m : ℝ) :
    Minkowski.dot (restMomentum m) (restMomentum m) = -m ^ 2 :=
  QED.TwoLoop.PauliZero.dot_restMomentum

private theorem slash_rest (m : ℝ) :
    Dirac.slash (restMomentum m) = -((m : ℂ) • Dirac.gamma 0) :=
  SetCRegDisp.slash_restMomentum m

private theorem spin_right (m : ℝ) (a : Fin 4) :
    Dirac.slash (restMomentum m) *ᵥ (fun i => (1 + Dirac.gamma 0) i a) =
      -((m : ℂ) • fun i => (1 + Dirac.gamma 0) i a) := by
  have h : Dirac.gamma 0 * (1 + Dirac.gamma 0) = 1 + Dirac.gamma 0 := by
    rw [Matrix.mul_add, QED.ThreeLoopE.SetETrace.Check.gamma_zero_sq, Matrix.mul_one, add_comm]
  rw [slash_rest, Matrix.neg_mulVec, Matrix.smul_mulVec]
  congr 2
  funext i
  exact congrFun (congrFun h i) a

private theorem spin_left (m : ℝ) (a : Fin 4) :
    ((1 + Dirac.gamma 0) a) ᵥ* Dirac.slash (restMomentum m) =
      -((m : ℂ) • (1 + Dirac.gamma 0) a) := by
  have h : (1 + Dirac.gamma 0) * Dirac.gamma 0 = 1 + Dirac.gamma 0 := by
    rw [Matrix.add_mul, QED.ThreeLoopE.SetETrace.Check.gamma_zero_sq, Matrix.one_mul, add_comm]
  rw [slash_rest, Matrix.vecMul_neg, Matrix.vecMul_smul]
  congr 2
  funext i
  exact congrFun (congrFun h a) i

/-- The projection is half the sum of the sandwiches between the columns of `1 + γ⁰`. -/
private theorem chP_eq_sandwich (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    chP V = 1 / 2 * ∑ a, (1 + Dirac.gamma 0) a ⬝ᵥ
      (V 0 *ᵥ fun i => (1 + Dirac.gamma 0) i a) := by
  have h : ∑ a, (1 + Dirac.gamma 0) a ⬝ᵥ (V 0 *ᵥ fun i => (1 + Dirac.gamma 0) i a) =
      ((1 + Dirac.gamma 0) * (V 0 * (1 + Dirac.gamma 0))).trace := rfl
  have h2 : (1 + Dirac.gamma 0) * (1 + Dirac.gamma 0) = (2 : ℂ) • (1 + Dirac.gamma 0) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      QED.ThreeLoopE.SetETrace.Check.gamma_zero_sq,
      two_smul]
    simp only [Matrix.one_mul, Matrix.mul_one]
    abel
  rw [h, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, h2, Matrix.smul_mul, Matrix.trace_smul, chP,
    smul_eq_mul]
  ring

theorem chP_gamma : chP Dirac.gamma = 4 := by
  rw [chP, Matrix.add_mul, QED.ThreeLoopE.SetETrace.Check.gamma_zero_sq, Matrix.trace_add]
  simp [Matrix.trace, Fin.sum_univ_four, Dirac.gamma]

theorem chP_add (V W : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    chP (fun μ => V μ + W μ) = chP V + chP W := by
  simp only [chP, Matrix.mul_add, Matrix.trace_add]

/-- **A charge condition gives the vanishing of the projection.** -/
theorem chP_tendsto_of_isChargeZero {m : ℝ} (hm : 0 < m)
    {V : ℝ → (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsChargeZero m V) :
    Tendsto (fun ε => chP (V ε (restMomentum m))) (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_finsetSum Finset.univ fun a (_ : a ∈ Finset.univ) =>
    h (restMomentum m) (rest_shell m) (by simpa [restMomentum] using hm) 0 _ _
      (spin_right m a) (spin_left m a)
  have h2 := h1.const_mul (1 / 2 : ℂ)
  rw [Finset.sum_const_zero, mul_zero] at h2
  exact h2.congr fun ε => (chP_eq_sandwich _).symm

/-! ### One loop -/

variable {Q : Params} {σ : ℝ}

/-- **The one-loop charge condition.** -/
theorem chOne_shell (hσ : Shift Q σ) {u₀ : ℂ}
    (h : ContourValue (L := 1) (fun _ => σ)
      (fun k => linkOneK Q (k 0) * seCtChgOne 0 (cx (k 0))) u₀) :
    (Q.m : ℂ) ^ 4 * u₀ = -4 * I * Q.e * onShellδ₂ Q := by
  have hm := hσ.hm
  have hγ : 0 < Q.mγ := (mul_pos hm hσ.pos).trans hσ.lt_mγ
  have hΛ : 0 < Q.Λ := (mul_pos hm hσ.pos).trans hσ.lt_Λ
  have hr := rest_shell Q.m
  have hr0 : 0 < restMomentum Q.m 0 := by simpa [restMomentum] using hm
  obtain ⟨v, hv, hlim⟩ := exists_chOne hσ
  rw [h.unique hv]
  have h1 : Tendsto (fun ε => chP (oneV { Q with ε := ε } (restMomentum Q.m) (restMomentum Q.m)))
      (𝓝[>] 0) (𝓝 (chP fun μ => I • QED.OneLoop.vertexOneLoop Q.e Q.m Q.mγ Q.Λ hm hγ hΛ
        (restMomentum Q.m) (restMomentum Q.m) hr hr hr0 hr0 μ)) := by
    simp only [chP_eq_sum]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      Tendsto.const_mul _ ?_
    exact (QED.OneLoop.tendsto_energyFirstIntegral_iff_vertexOneLoop Q.e Q.m Q.mγ Q.Λ hm hγ hΛ
      _ _ hr hr hr0 hr0 0 j i _).2 rfl
  have hZ := QED.OneLoop.VertexLimit.isChargeNormalized_chargeZ (e := Q.e) hm hγ hΛ
  rw [QED.TwoLoop.Ward.chargeZ_eq_one_add_onShellδ₂ Q hm hγ hΛ] at hZ
  have h2 : chP (QED.OneLoop.vertexFunction Q.e (1 + onShellδ₂ Q) Q.m Q.mγ Q.Λ hm hγ hΛ
      (restMomentum Q.m) (restMomentum Q.m) hr hr hr0 hr0) = Q.e * chP Dirac.gamma := by
    rw [chP_eq_sandwich, chP_eq_sandwich Dirac.gamma, Finset.sum_congr rfl fun a _ =>
      hZ _ hr hr0 0 _ _ (spin_right Q.m a) (spin_left Q.m a), ← Finset.mul_sum]
    ring
  have h3 : chP (QED.OneLoop.vertexFunction Q.e (1 + onShellδ₂ Q) Q.m Q.mγ Q.Λ hm hγ hΛ
      (restMomentum Q.m) (restMomentum Q.m) hr hr hr0 hr0) =
      (((1 + onShellδ₂ Q) * Q.e : ℝ) : ℂ) * chP Dirac.gamma +
        chP (QED.OneLoop.vertexOneLoop Q.e Q.m Q.mγ Q.Λ hm hγ hΛ
          (restMomentum Q.m) (restMomentum Q.m) hr hr hr0 hr0) := by
    rw [← chP_smul, ← chP_add]
    rfl
  rw [tendsto_nhds_unique hlim h1, chP_smul]
  rw [h2, chP_gamma] at h3
  push_cast at h3
  linear_combination -I * h3

/-! ### The graphs with a `fermionCt` -/

private theorem cycle_line : ∀ l x, Equiv.Perm.SameCycle (lineRep l).1.1 x (.inl 0) := by
  decide +kernel

/-- The graph `lineRep l` has no `gaugeCt` and does not read `δ₁`. -/
private theorem cv₂_lineRep_unit (Q : Params) (l : Fin 2) :
    cv₂ Q (lineRep l) = cv₂ { Q with δ₁ := 1 } (lineRep l) := by
  funext p' p μ
  ext i j
  simp only [cv₂, Matrix.of_apply, contractionValue₂,
    QED.TwoLoop.Insertion.regulatedAmplitude₂_eq_zeroFlavoring _ (cycle_line l),
    QED.WickModel.contractionAmplitude₂]
  congr 1

/-- **The two one-loop graphs with a `fermionCt` add up.** -/
theorem exists_chLines (hσ : Shift Q σ) : ∃ (x : Fin 2 → ℂ) (u₀ u₁ : ℂ),
    ContourValue (L := 1) (fun _ => σ)
      (fun k => linkOneK Q (k 0) * seCtChgOne 0 (cx (k 0))) u₀ ∧
    ContourValue (L := 1) (fun _ => σ)
      (fun k => linkOneK Q (k 0) * seCtChgOne 1 (cx (k 0))) u₁ ∧
    (∀ l, Tendsto (fun ε => chP (cv₂ { Q with ε := ε } (lineRep l) (restMomentum Q.m)
        (restMomentum Q.m))) (𝓝[>] 0) (𝓝 ((Q.m : ℂ) ^ 4 * x l))) ∧
    ∑ l, x l = -2 * Q.δ₂ * u₀ - (Q.δm - Q.δ₂) * u₁ := by
  obtain ⟨u₀, hu₀, -⟩ := exists_chOne hσ
  have hσ' : ∀ a b, Shift { Q with δ₁ := 1, δ₂ := a, δm := b } σ := fun _ _ =>
    ⟨hσ.hm, hσ.pos, hσ.lt_one, hσ.lt_mγ, hσ.lt_Λ⟩
  choose y hy _ using exists_chLine (hσ' 0 1) rfl
  choose x hx hxl using exists_chLine (hσ' Q.δ₂ Q.δm) rfl
  have hu₁ : ContourValue (L := 1) (fun _ => σ)
      (fun k => linkOneK Q (k 0) * seCtChgOne 1 (cx (k 0))) (-(y 0 + y 1)) := by
    refine ((hy 0).lin (hy 1) (-1) (-1)).congr (fun k => ?_) (by ring)
    rw [← sum_seCtChgHalf, Fin.sum_univ_two]
    change -1 * (linkOneK Q (k 0) * (-((0 : ℝ) : ℂ) * _ + (((0 : ℝ) : ℂ) - ((1 : ℝ) : ℂ)) * _)) +
      -1 * (linkOneK Q (k 0) * (-((0 : ℝ) : ℂ) * _ + (((0 : ℝ) : ℂ) - ((1 : ℝ) : ℂ)) * _)) = _
    push_cast
    ring
  refine ⟨x, u₀, _, hu₀, hu₁, fun l => (hxl l).congr fun ε => ?_, ?_⟩
  · rw [cv₂_lineRep_unit { Q with ε := ε }]
  · have h := ((hx 0).lin (hx 1) 1 1).unique ((hu₀.lin hu₁ (-2 * (Q.δ₂ : ℂ))
      (-((Q.δm : ℂ) - Q.δ₂))).congr (fun k => ?_) rfl)
    · rw [Fin.sum_univ_two]
      linear_combination h
    · rw [← sum_seCtChgHalf, Fin.sum_univ_two]
      change _ = 1 * (linkOneK Q (k 0) * (-(Q.δ₂ : ℂ) * _ + ((Q.δ₂ : ℂ) - Q.δm) * _)) +
        1 * (linkOneK Q (k 0) * (-(Q.δ₂ : ℂ) * _ + ((Q.δ₂ : ℂ) - Q.δm) * _))
      ring

/-! ### The inner vertex classes -/

section Inner

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Graded.Counterterms F)

private theorem vtxVal_eq {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
    (hC : ∀ x, Equiv.Perm.SameCycle C.1.1 x (.inl 0)) (p : Fin 4 → ℝ) (μ a b : Fin 4) :
    vtxVal P Φ D C p p μ a b = cv₂ (ctParams P Φ D) C p p μ a b :=
  QED.GradedProof.contractionValue_zero_eq_of_reaches _ _ _ C (fun _ => ⟨0, (hC _).symm⟩)
    _ _ _ _ _ _

private theorem cycles : (∀ s j x, Equiv.Perm.SameCycle (innerRep s j).rep.1.1 x (.inl 0)) ∧
    (∀ x, Equiv.Perm.SameCycle repD1At1.1.1 x (.inl 0)) ∧
    (∀ x, Equiv.Perm.SameCycle repD1At2.1.1 x (.inl 0)) ∧
    (∀ x, Equiv.Perm.SameCycle repD1At3.1.1 x (.inl 0)) ∧
    (∀ l x, Equiv.Perm.SameCycle (lineRep l).1.1 x (.inl 0)) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The counterterm graph of the class `(s, j)`: `n` copies of the one-loop vertex times `δ₁`, or
one of the two line graphs. -/
private theorem innerVtx_eq (s : Fin 2) (j : Fin 3) (p : Fin 4 → ℝ) :
    innerVtx P Φ D s j p p = fun μ => (1 / I) • (cv₂ (ctParams P Φ D) (innerRep s j).rep p p μ +
      ![![((ctParams P Φ D).δ₁ : ℂ) • oneV (ctParams P Φ D) p p μ, 0,
          ((ctParams P Φ D).δ₁ : ℂ) • oneV (ctParams P Φ D) p p μ],
        ![cv₂ (ctParams P Φ D) (lineRep 1) p p μ,
          ((ctParams P Φ D).δ₁ : ℂ) • oneV (ctParams P Φ D) p p μ,
          cv₂ (ctParams P Φ D) (lineRep 0) p p μ]] s j) := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := cycles
  funext μ
  ext a b
  have e1 : vtxVal P Φ D repD1At1 p p μ a b =
      ((ctParams P Φ D).δ₁ : ℂ) * oneV (ctParams P Φ D) p p μ a b :=
    (vtxVal_eq P Φ D _ c1 p μ a b).trans (contractionValue₂_d1At1 _ (pOut := fun _ => p)
      (pIn := fun _ => p) (kIn := fun _ => p - p) (by simp) _ _ _)
  have e2 : vtxVal P Φ D repD1At2 p p μ a b =
      ((ctParams P Φ D).δ₁ : ℂ) * oneV (ctParams P Φ D) p p μ a b :=
    (vtxVal_eq P Φ D _ c2 p μ a b).trans (contractionValue₂_d1At2 _ (pOut := fun _ => p)
      (pIn := fun _ => p) (kIn := fun _ => p - p) (by simp) _ _ _)
  have e3 : vtxVal P Φ D repD1At3 p p μ a b =
      ((ctParams P Φ D).δ₁ : ℂ) * oneV (ctParams P Φ D) p p μ a b :=
    (vtxVal_eq P Φ D _ c3 p μ a b).trans (contractionValue₂_d1At3 _ (pOut := fun _ => p)
      (pIn := fun _ => p) (kIn := fun _ => p - p) (by simp) _ _ _)
  have e4 := vtxVal_eq P Φ D _ (c4 1) p μ a b
  have e5 := vtxVal_eq P Φ D _ (c4 0) p μ a b
  rw [innerVtx, Matrix.of_apply, vtxVal_eq P Φ D _ (c0 s j), Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  congr 2
  revert s j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> intro j <;> fin_cases j
  exacts [e3, rfl, e1, e4, e2, e5]

/-- **The charge conditions of the inner vertex classes.** -/
theorem exists_contourValue_innerVtx (hσ : Shift (ctParams P Φ D) σ) {x : InnerSplit}
    (hx : IsInnerSplit P Φ D x) : let Q := ctParams P Φ D
    ∃ (v : Fin 2 → Fin 3 → ℂ) (u₀ u₁ : ℂ),
      (∀ s j, ContourValue (L := 2) (fun _ => σ)
        (fun k => linkTwoK Q (k 0) (k 1) * seCtChg s j (cx (k 0)) (cx (k 1))) (v s j)) ∧
      ContourValue (L := 1) (fun _ => σ)
        (fun k => linkOneK Q (k 0) * seCtChgOne 0 (cx (k 0))) u₀ ∧
      ContourValue (L := 1) (fun _ => σ)
        (fun k => linkOneK Q (k 0) * seCtChgOne 1 (cx (k 0))) u₁ ∧
      -4 * I * ((Q.e ^ 5 * x.total.1 : ℝ) : ℂ) = (Q.m : ℂ) ^ 8 * ∑ s, ∑ j, v s j +
        (Q.m : ℂ) ^ 4 * ((3 * (Q.δ₁ : ℂ) - 2 * Q.δ₂) * u₀ - ((Q.δm : ℂ) - Q.δ₂) * u₁) := by
  intro Q
  choose v hv hvl using exists_chTwo hσ
  obtain ⟨y, u₀, u₁, h0, h1, hy, hsum⟩ := exists_chLines hσ
  obtain ⟨u, hu, hul⟩ := exists_chOne hσ
  obtain rfl := hu.unique h0
  refine ⟨v, u, u₁, hv, h0, h1, ?_⟩
  set R := restMomentum Q.m with hR
  set c : Fin 2 → Fin 3 → ℂ := ![![(Q.δ₁ : ℂ) * ((Q.m : ℂ) ^ 4 * u), 0,
    (Q.δ₁ : ℂ) * ((Q.m : ℂ) ^ 4 * u)], ![(Q.m : ℂ) ^ 4 * y 1, (Q.δ₁ : ℂ) * ((Q.m : ℂ) ^ 4 * u),
      (Q.m : ℂ) ^ 4 * y 0]] with hc
  have key : ∀ s j, (1 / I) * ((Q.m : ℂ) ^ 8 * v s j + c s j) +
      ((Q.e ^ 5 * x.d₁ s j : ℝ) : ℂ) * 4 = 0 := by
    intro s j
    refine tendsto_nhds_unique ?_ (chP_tendsto_of_isChargeZero hσ.hm (hx.vtx s j))
    have hct : Tendsto (fun ε => chP fun μ =>
        ![![(Q.δ₁ : ℂ) • oneV { Q with ε := ε } R R μ, 0,
            (Q.δ₁ : ℂ) • oneV { Q with ε := ε } R R μ],
          ![cv₂ { Q with ε := ε } (lineRep 1) R R μ,
            (Q.δ₁ : ℂ) • oneV { Q with ε := ε } R R μ,
            cv₂ { Q with ε := ε } (lineRep 0) R R μ]] s j) (𝓝[>] 0) (𝓝 (c s j)) := by
      have hδ := (hul.const_mul (Q.δ₁ : ℂ)).congr fun ε => (chP_smul _ _).symm
      revert s j
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> intro j <;> fin_cases j
      · exact hδ
      · refine tendsto_const_nhds.congr fun ε => ?_
        change (0 : ℂ) = ((1 + Dirac.gamma 0) * 0).trace
        simp
      · exact hδ
      · exact hy 1
      · exact hδ
      · exact hy 0
    refine ((((hvl s j).add hct).const_mul (1 / I)).add_const _).congr fun ε => ?_
    rw [← chP_gamma, ← chP_smul, ← chP_add, ← chP_smul, ← chP_add]
    exact congrArg chP (funext fun μ => congrArg₂ (· + ·)
      (congrFun (innerVtx_eq { P with ε := ε } Φ D s j R) μ).symm rfl)
  have hs : ∑ s, ∑ j, ((1 / I) * ((Q.m : ℂ) ^ 8 * v s j + c s j) +
      ((Q.e ^ 5 * x.d₁ s j : ℝ) : ℂ) * 4) = 0 :=
    Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun j _ => key s j
  have hI : I * (1 / I) = 1 := mul_one_div_cancel I_ne_zero
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, hc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, InnerSplit.total] at hs hsum ⊢
  push_cast at hs ⊢
  generalize (1 / I : ℂ) = z at hs hI
  linear_combination (-I) * hs + (Q.m : ℂ) ^ 4 * hsum + ((Q.m : ℂ) ^ 8 *
    (v 0 0 + v 0 1 + v 0 2 + (v 1 0 + v 1 1 + v 1 2)) + (Q.m : ℂ) ^ 4 *
      (3 * (Q.δ₁ : ℂ) * u + (y 0 + y 1))) * hI

end Inner

/-- **The charge share of the level-`1` counterterms.** -/
theorem exists_contourValue_ctCharge {P₀ : Params} (he : P₀.e ≠ 0) {mγ Λ : ℝ} (hmγ : 0 < mγ)
    (hΛ : 0 < Λ) (hm2 : mγ < 2 * P₀.m) {σ : ℝ}
    (hσ : Shift (photonParams P₀ mγ Λ) σ) : let Q := photonParams P₀ mγ Λ
    ∃ (v : Fin 2 → Fin 3 → ℂ) (u₀ u₁ : ℂ),
      (∀ s j, ContourValue (L := 2) (fun _ => σ)
        (fun k => linkTwoK Q (k 0) (k 1) * seCtChg s j (cx (k 0)) (cx (k 1))) (v s j)) ∧
      ContourValue (L := 1) (fun _ => σ)
        (fun k => linkOneK Q (k 0) * seCtChgOne 0 (cx (k 0))) u₀ ∧
      ContourValue (L := 1) (fun _ => σ)
        (fun k => linkOneK Q (k 0) * seCtChgOne 1 (cx (k 0))) u₁ ∧
      -4 * I * ((Q.e ^ 5 * (ctSplitTotal P₀ mγ Λ).1 : ℝ) : ℂ) =
        (Q.m : ℂ) ^ 8 * ∑ s, ∑ j, v s j + (Q.m : ℂ) ^ 4 *
          ((onShellδ₂ Q : ℂ) * u₀ - ((onShellδm Q : ℂ) - onShellδ₂ Q) * u₁) := by
  intro Q
  have hm : 0 < Q.m := hσ.hm
  obtain ⟨x, hx⟩ := exists_isCtSplit he hm hmγ hΛ
  rw [ctSplitTotal_eq he hmγ hΛ hm2 hx]
  obtain ⟨M₁, M₂, c₁, c₂, hM₁, hM₂, -, -, D, hD, hx⟩ := hx
  obtain ⟨a1, a2, a3⟩ := level_zero he hM₁ hM₂ hmγ hΛ hm2 hD
  obtain ⟨v, u₀, u₁, h2, h0, h1, e1⟩ := exists_contourValue_innerVtx
    (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ) (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D (σ := σ)
    ⟨hσ.hm, hσ.pos, hσ.lt_one, hσ.lt_mγ, hσ.lt_Λ⟩ hx
  refine ⟨v, u₀, u₁, h2, h0, h1, Eq.trans e1 ?_⟩
  change _ + (Q.m : ℂ) ^ 4 * ((3 * ((P₀.e ^ 2 * D.d₁ (.inl 0) 0 : ℝ) : ℂ) -
    2 * ((P₀.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ)) * u₀ -
      (((P₀.e ^ 2 * D.dm (.inl 0) 0 : ℝ) : ℂ) - ((P₀.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ)) * u₁) = _
  rw [a1, a2, a3]
  change (Q.m : ℂ) ^ 8 * _ + _ = _
  ring

/-- **The level-`1` Ward identity** for `ctSplitTotal`. -/
theorem ctSplitTotal_ward {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m) {mγ Λ : ℝ}
    (hmγ : 0 < mγ) (hΛ : 0 < Λ) (hm2 : mγ < 2 * P₀.m) :
    (ctSplitTotal P₀ mγ Λ).1 = (ctSplitTotal P₀ mγ Λ).2.1 := by
  obtain ⟨x, hx⟩ := exists_isCtSplit he hm hmγ hΛ
  rw [ctSplitTotal_eq he hmγ hΛ hm2 hx]
  obtain ⟨M₁, M₂, c₁, c₂, hM₁, hM₂, h1, h2, D, hD, hx⟩ := hx
  exact total_ward he hM₁ hM₂ h1 h2 hmγ hΛ hm2 hD hx

end QED.ChainProof.SetECtProj

end
