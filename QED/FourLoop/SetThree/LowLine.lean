/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.CounterVertexWord
public import QED.FourLoop.SetThree.LowValue
public import QED.FourLoop.SetThree.RotateLowRead

/-!
# Traces of the open-line graphs with one or two photons at equal external momenta

The integrand `LineGraph.ker` is taken with metric photon lines, at the photon momenta `-m k c` and
with the external momenta `p' = p = m u`.

* `wordU`: the open line in units of the mass, and `ker_wordU`: the integrand in terms of it.
* `propU_insert`: a counterterm of the electron line between two propagators at the same momentum.
* `trace_selfTwo`, `trace_vertexTwo`: at `u = (1, 0, 0, 0)`, the traces with `1 + γ⁰` of the two
  self-energy graphs and the six vertex graphs with two photons are `seCtSelf`, `seCtChg`.
* `trace_selfOne`, `trace_selfOne_line`, `trace_vertexOne`, `trace_vertexOne_line`: the same for the
  graphs with one photon, without and with one counterterm of the electron line, in terms of
  `seCtSelfOne` and `seCtChgOne`.
-/

@[expose] public section

open Complex Matrix
open QED.WickModel QED.OrderNine QED.Dirac QED.Algebra.DiracTrace
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo)
open QED.ThreeLoopD.SetDTrace QED.ThreeLoopE QED.ThreeLoopE.SetETrace
open QED.ChainProof.RepsIntBB
open QED.ChainProof.SetECtLine (lineProd)
open QED.FourLoop.SetThree

namespace QED.FourLoop.Rows

open Step

/-! ### The line in units of the mass -/

/-- The propagator of the electron at unit mass, without the prescription. -/
noncomputable def propU (κ : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (dotV κ κ + 1)⁻¹ • sdUnitNumerator κ

/-- The matrix of a vertex at the momentum `m κ` of the incoming line. -/
noncomputable def stepU {c : ℕ} (P : Params) (E : Ct) (l : Option (Fin c × Fin 2) → Id)
    (κ : Fin 4 → ℂ) : Step c → Matrix (Fin 4) (Fin 4) ℂ
  | .gauge b => (I * P.e) • gamma (l b)
  | .current n b => (I * ((P.e ^ (2 * (n + 1)) * E.d₁ electron n * P.e : ℝ) : ℂ)) • gamma (l b)
  | .kinetic n => (-I * P.m) • (((P.e ^ (2 * (n + 1)) * E.d₂ electron n : ℝ) : ℂ) • slashV κ +
      ((P.e ^ (2 * (n + 1)) * E.dm electron n : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))

theorem slashC_smul (z : ℂ) (κ : Fin 4 → ℂ) : slashC (z • κ) = z • slashV κ := by
  change slashV (z • κ) = _
  simp only [slashV, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun ν _ => by ring

theorem dotC_smul (z : ℂ) (κ : Fin 4 → ℂ) : dotC (z • κ) (z • κ) = z ^ 2 * dotV κ κ := by
  change dotV (z • κ) (z • κ) = _
  simp only [dotV, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem epC_smul {m : ℝ} (hm : m ≠ 0) (κ : Fin 4 → ℂ) :
    epC m 0 ((m : ℂ) • κ) = (m : ℂ)⁻¹ • propU κ := by
  have h : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  have h1 : denC m 0 ((m : ℂ) • κ) = (m : ℂ) ^ 2 * (dotV κ κ + 1) := by
    rw [denC, dotC_smul]; simp; ring
  have h2 : numC m ((m : ℂ) • κ) = (m : ℂ) • sdUnitNumerator κ := by
    rw [numC, slashC_smul, sdUnitNumerator, smul_sub]
  rw [epC, h1, h2, propU, smul_smul, smul_smul]
  congr 1
  rw [mul_inv]
  field_simp

theorem vertexC_smul {c : ℕ} (P : Params) (E : Ct) (l : Option (Fin c × Fin 2) → Id)
    (κ : Fin 4 → ℂ) (s : Step c) :
    LineGraph.vertexC P E l ((P.m : ℂ) • κ) s = stepU P E l κ s := by
  cases s with
  | gauge b => rfl
  | current n b => rfl
  | kinetic n =>
    simp only [LineGraph.vertexC, stepU, slashC_smul, ofReal_mul _ P.m]
    module

namespace LineGraph

variable (x : LineGraph)

/-- The momentum of the electron line after the vertex `i` in units of the mass, for the external
momentum `u` and the photon momenta `-k`. -/
noncomputable def lineU (u : Fin 4 → ℂ) (k : Fin x.c → Fin 4 → ℂ) (i : Fin x.m) : Fin 4 → ℂ :=
  u + ∑ c, if x.under i c then -k c else 0

/-- The open line in units of the mass, for the photon indices `r`. -/
noncomputable def wordU (P : Params) (E : Ct) (u : Fin 4 → ℂ) (k : Fin x.c → Fin 4 → ℂ) (μ : Id)
    (r : Fin x.c → Id) : Matrix (Fin 4) (Fin 4) ℂ :=
  lineProd x.m (fun i => stepU P E (x.index μ fun c => (r c, r c))
      ((Fin.cons u (x.lineU u k) : Fin (x.m + 1) → Fin 4 → ℂ) i) (x.step i))
    fun i => ((1 / I) * (P.m : ℂ)⁻¹) • propU (x.lineU u k i)

/-- The open line with the photon indices contracted with the metric. -/
noncomputable def lineSum (P : Params) (E : Ct) (u : Fin 4 → ℂ) (k : Fin x.c → Fin 4 → ℂ)
    (μ : Id) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ r : Fin x.c → Id, (∏ c, sdTraceMetricSign (r c)) • x.wordU P E u k μ r

/-- **The integrand in units of the mass**, with metric photon lines, at equal external momenta and
at the prescription zero. -/
theorem ker_wordU (P : Params) (hm : P.m ≠ 0) (E : Ct) (Φ : Fin x.c → ℝ → ℂ → ℂ)
    (k : Fin x.c → Fin 4 → ℂ) {p : Fin 4 → ℝ} {u : Fin 4 → ℂ} (hu : cv p = (P.m : ℂ) • u)
    (μ : Id) : x.ker P E (fun c => .scalar (Φ c)) 0 (fun c => (P.m : ℂ) • -k c) p p μ =
      (Mixed.norm x.c * ∏ c, Φ c 0 ((P.m : ℂ) ^ 2 * dotV (k c) (k c))) •
        x.lineSum P E u k μ := by
  have h1 (i : Fin x.m) : x.momentumC p p (fun c => (P.m : ℂ) • -k c) i =
      (P.m : ℂ) • x.lineU u k i := by
    rw [momentumC, ite_self, hu, lineU, smul_add, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
  have h2 (i : Fin (x.m + 1)) : x.incomingC p p (fun c => (P.m : ℂ) • -k c) i =
      (P.m : ℂ) • (Fin.cons u (x.lineU u k) : Fin (x.m + 1) → Fin 4 → ℂ) i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [incomingC, Fin.cons_zero, hu]
    · simp only [incomingC, Fin.cons_succ, h1]
  have h3 (q : Fin 4 → ℂ) : dotV (-q) (-q) = dotV q q := by simp [dotV]
  rw [ker_scalar]
  simp only [dotC_smul, h3, lineSum, wordC, wordU, h1, h2, vertexC_smul, epC_smul hm, smul_smul]

end LineGraph

/-! ### A counterterm between two propagators -/

theorem slashV_sq (κ : Fin 4 → ℂ) :
    slashV κ * slashV κ = -(dotV κ κ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := slashC_mul_self κ

theorem propU_mul {κ : Fin 4 → ℂ} (h : dotV κ κ + 1 ≠ 0) : propU κ * (slashV κ + 1) = 1 := by
  have e : sdUnitNumerator κ * (slashV κ + 1) =
      (dotV κ κ + 1) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [sdUnitNumerator, sub_mul, one_mul, mul_add, slashV_sq, mul_one, add_smul, one_smul,
      neg_smul]
    abel
  rw [propU, smul_mul_assoc, e, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- **A counterterm between two propagators** is a multiple of the propagator and a multiple of its
square. -/
theorem propU_insert {κ : Fin 4 → ℂ} (h : dotV κ κ + 1 ≠ 0) (a b : ℂ) :
    propU κ * (a • slashV κ + b • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * propU κ =
      a • propU κ + (b - a) • propU κ ^ 2 := by
  have e : a • slashV κ + b • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      a • (slashV κ + 1) + (b - a) • 1 := by
    module
  rw [e, mul_add, mul_smul_comm, propU_mul h, mul_smul_comm, mul_one, add_mul, smul_mul_assoc,
    one_mul, smul_mul_assoc, pow_two]

/-- The factors of the vertices and of the propagators in an open line. -/
theorem lineProd_factor (g z : ℂ) : ∀ (n : ℕ) (A : Fin (n + 1) → Matrix (Fin 4) (Fin 4) ℂ)
    (B : Fin n → Matrix (Fin 4) (Fin 4) ℂ), lineProd n (fun i => g • A i) (fun i => z • B i) =
      (g ^ (n + 1) * z ^ n) • lineProd n A B
  | 0, A, _ => by simp [lineProd]
  | n + 1, A, B => by
    rw [lineProd, lineProd_factor g z n (fun i => A i.succ) fun i => B i.succ, lineProd]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    ring

private theorem lineProd_gauge {g z : ℂ} {n : ℕ} {V A : Fin (n + 1) → Matrix (Fin 4) (Fin 4) ℂ}
    (h : ∀ i, V i = g • A i) (B : Fin n → Matrix (Fin 4) (Fin 4) ℂ) :
    lineProd n V (fun i => z • B i) = (g ^ (n + 1) * z ^ n) • lineProd n A B := by
  rw [show V = fun i => g • A i from funext h, lineProd_factor]

/-! ### Two photons -/

section Two

/-- The self-energy graphs with two photons: crossed (`s = 0`) or one inside the other (`s = 1`). -/
def selfWord (s : Fin 2) : Fin 4 → Step 2 :=
  ![![out 0, out 1, back 0, back 1], ![out 0, out 1, back 1, back 0]] s

/-- The vertex graphs with two photons, with the external photon on the line `j`. -/
def vertexWord (s : Fin 2) (j : Fin 3) : Fin 5 → Step 2 :=
  ![![![out 0, .ext, out 1, back 0, back 1], ![out 0, out 1, .ext, back 0, back 1],
      ![out 0, out 1, back 0, .ext, back 1]],
    ![![out 0, .ext, out 1, back 1, back 0], ![out 0, out 1, .ext, back 1, back 0],
      ![out 0, out 1, back 1, .ext, back 0]]] s j

/-- The photon `c` is above the line `i` of the self-energy graph `s`. -/
def above (s : Fin 2) (i : Fin 3) (c : Fin 2) : Bool :=
  ![![![true, false], ![true, true], ![false, true]],
    ![![true, false], ![true, true], ![true, false]]] s i c

private theorem under_self : ∀ s i c,
    (⟨3, 2, selfWord s⟩ : LineGraph).under i c = above s i c := by decide +kernel

private theorem under_vertex : ∀ s j i c,
    (⟨4, 2, vertexWord s j⟩ : LineGraph).under i c = above s (j.predAbove i) c := by
  decide +kernel

/-- The momentum of the line `i` of the self-energy graph `s` in units of the mass. -/
noncomputable def segU (s : Fin 2) (u : Fin 4 → ℂ) (k : Fin 2 → Fin 4 → ℂ) (i : Fin 3) :
    Fin 4 → ℂ := u + ∑ c, if above s i c then -k c else 0

theorem segU_rest (s : Fin 2) (k : Fin 2 → Fin 4 → ℂ) (i : Fin 3) :
    segU s sdUnitRestMomentum k i = seCtMom2 s (k 0) (k 1) (seCtSeg2 s i) := by
  fin_cases s <;> fin_cases i <;>
    simp [segU, above, seCtMom2, seCtSeg2, Fin.sum_univ_two, sub_eq_add_neg, add_assoc]

/-- The open line of the self-energy graph `s` with the factors `X i` on its lines. -/
noncomputable def openTwo (s : Fin 2) (X : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ r : Fin 2 → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
    (gamma (r (seCtOrd2 s 3)) * X 2 * gamma (r (seCtOrd2 s 2)) * X 1 * gamma (r (seCtOrd2 s 1)) *
      X 0 * gamma (r (seCtOrd2 s 0)))

/-- The self-energy graphs with two photons. -/
theorem lineSum_self (P : Params) (E : Ct) (s : Fin 2) (u : Fin 4 → ℂ) (k : Fin 2 → Fin 4 → ℂ)
    (μ : Id) : LineGraph.lineSum ⟨3, 2, selfWord s⟩ P E u k μ =
      ((I * P.e) ^ 4 * ((1 / I) * (P.m : ℂ)⁻¹) ^ 3) • openTwo s fun i => propU (segU s u k i) := by
  have hl (i : Fin 3) : LineGraph.lineU ⟨3, 2, selfWord s⟩ u k i = segU s u k i := by
    simp only [LineGraph.lineU, under_self, segU]
  rw [LineGraph.lineSum, openTwo, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_comm]
  congr 1
  simp only [LineGraph.wordU, hl]
  rw [lineProd_gauge (g := I * P.e) (A := fun i => gamma (r (seCtOrd2 s i))) fun i => by
    fin_cases s <;> fin_cases i <;> rfl]
  rfl

/-- The word with one more vertex `M` on the line `j`. -/
private theorem word_insert (j : Fin 3) (g z : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (V : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (a : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (B : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (hM : V j.succ.castSucc = g • M)
    (ha : ∀ i, V (j.succ.castSucc.succAbove i) = g • a i) :
    lineProd 4 V (fun i => z • B (j.predAbove i)) = (g ^ 5 * z ^ 4) •
      (a 3 * (if 2 = j then B 2 * M * B 2 else B 2) * a 2 *
        (if 1 = j then B 1 * M * B 1 else B 1) * a 1 *
          (if 0 = j then B 0 * M * B 0 else B 0) * a 0) := by
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  have h3 := ha 3
  match j with
  | 0 =>
    change V 1 = _ at hM
    change V 0 = _ at h0
    change V 2 = _ at h1
    change V 3 = _ at h2
    change V 4 = _ at h3
    change V 4 * (z • B 2) * V 3 * (z • B 1) * V 2 * (z • B 0) * V 1 * (z • B 0) * V 0 =
      _ • (a 3 * B 2 * a 2 * B 1 * a 1 * (B 0 * M * B 0) * a 0)
    rw [hM, h0, h1, h2, h3]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.mul_assoc]
    congr 1
    ring
  | 1 =>
    change V 2 = _ at hM
    change V 0 = _ at h0
    change V 1 = _ at h1
    change V 3 = _ at h2
    change V 4 = _ at h3
    change V 4 * (z • B 2) * V 3 * (z • B 1) * V 2 * (z • B 1) * V 1 * (z • B 0) * V 0 =
      _ • (a 3 * B 2 * a 2 * (B 1 * M * B 1) * a 1 * B 0 * a 0)
    rw [hM, h0, h1, h2, h3]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.mul_assoc]
    congr 1
    ring
  | 2 =>
    change V 3 = _ at hM
    change V 0 = _ at h0
    change V 1 = _ at h1
    change V 2 = _ at h2
    change V 4 = _ at h3
    change V 4 * (z • B 2) * V 3 * (z • B 2) * V 2 * (z • B 1) * V 1 * (z • B 0) * V 0 =
      _ • (a 3 * (B 2 * M * B 2) * a 2 * B 1 * a 1 * B 0 * a 0)
    rw [hM, h0, h1, h2, h3]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.mul_assoc]
    congr 1
    ring

private theorem step_probe (P : Params) (E : Ct) (s : Fin 2) (j : Fin 3)
    (l : Option (Fin 2 × Fin 2) → Id) (κ : Fin 4 → ℂ) :
    stepU P E l κ (vertexWord s j j.succ.castSucc) = (I * P.e) • gamma (l none) := by
  fin_cases s <;> fin_cases j <;> rfl

private theorem step_photon (P : Params) (E : Ct) (s : Fin 2) (j : Fin 3) (μ : Id)
    (r : Fin 2 → Id) (κ : Fin 4 → ℂ) (i : Fin 4) :
    stepU P E (LineGraph.index ⟨4, 2, vertexWord s j⟩ μ fun c => (r c, r c)) κ
      (vertexWord s j (j.succ.castSucc.succAbove i)) =
        (I * P.e) • gamma (r (seCtOrd2 s i)) := by
  fin_cases s <;> fin_cases j <;> fin_cases i <;> rfl

private theorem wordU_vertex (P : Params) (E : Ct) (s : Fin 2) (j : Fin 3) (u : Fin 4 → ℂ)
    (k : Fin 2 → Fin 4 → ℂ) (μ : Id) (r : Fin 2 → Id) :
    LineGraph.wordU ⟨4, 2, vertexWord s j⟩ P E u k μ r =
      ((I * P.e) ^ 5 * ((1 / I) * (P.m : ℂ)⁻¹) ^ 4) •
        (gamma (r (seCtOrd2 s 3)) * (if 2 = j then propU (segU s u k 2) * gamma μ *
            propU (segU s u k 2) else propU (segU s u k 2)) * gamma (r (seCtOrd2 s 2)) *
          (if 1 = j then propU (segU s u k 1) * gamma μ * propU (segU s u k 1) else
            propU (segU s u k 1)) * gamma (r (seCtOrd2 s 1)) *
          (if 0 = j then propU (segU s u k 0) * gamma μ * propU (segU s u k 0) else
            propU (segU s u k 0)) * gamma (r (seCtOrd2 s 0))) := by
  have hl : (fun i : Fin 4 => ((1 / I) * (P.m : ℂ)⁻¹) •
      propU (LineGraph.lineU ⟨4, 2, vertexWord s j⟩ u k i)) =
        fun i => ((1 / I) * (P.m : ℂ)⁻¹) • propU (segU s u k (j.predAbove i)) := by
    funext i
    simp only [LineGraph.lineU, under_vertex, segU]
  exact (congrArg (lineProd 4 _) hl).trans
    (word_insert j (I * P.e) ((1 / I) * (P.m : ℂ)⁻¹) (gamma μ) _
      (fun i => gamma (r (seCtOrd2 s i))) (fun i => propU (segU s u k i))
      (step_probe P E s j _ _) fun i => step_photon P E s j μ r _ i)

/-- The vertex graphs with two photons at zero transfer, with the index `μ` of the external
photon. -/
theorem lineSum_vertex (P : Params) (E : Ct) (s : Fin 2) (j : Fin 3) (u : Fin 4 → ℂ)
    (k : Fin 2 → Fin 4 → ℂ) (μ : Id) :
    LineGraph.lineSum ⟨4, 2, vertexWord s j⟩ P E u k μ =
      ((I * P.e) ^ 5 * ((1 / I) * (P.m : ℂ)⁻¹) ^ 4) • openTwo s fun i => if i = j then
        propU (segU s u k i) * gamma μ * propU (segU s u k i) else propU (segU s u k i) := by
  generalize hz : (I * (P.e : ℂ)) ^ 5 * ((1 / I) * (P.m : ℂ)⁻¹) ^ 4 = z
  rw [openTwo, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_comm z, wordU_vertex, hz]

/-- Scalar factors on the lines. -/
theorem openTwo_smul (s : Fin 2) (z : Fin 3 → ℂ) (X : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) :
    openTwo s (fun i => z i • X i) = (∏ i, z i) • openTwo s X := by
  rw [openTwo, openTwo, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_comm]
  congr 1
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Fin.prod_univ_three]
  congr 1
  ring

/-- The denominator of an electron line at rest. -/
theorem den_seg (s : Fin 2) (k : Fin 2 → Fin 4 → ℂ) (i : Fin 3) :
    dotV (segU s sdUnitRestMomentum k i) (segU s sdUnitRestMomentum k i) + 1 =
      seCtDen2 s (k 0) (k 1) (seCtSeg2 s i) := by
  rw [segU_rest, seCtDen2]
  congr 1
  fin_cases s <;> fin_cases i <;> rfl

/-- **The trace of the self-energy graphs with two photons at rest.** -/
theorem trace_openTwo (s : Fin 2) (k : Fin 2 → Fin 4 → ℂ) (h₀ : dotV (k 0) (k 0) ≠ 0)
    (h₁ : dotV (k 1) (k 1) ≠ 0) :
    ((1 + gamma 0) * openTwo s fun i => propU (segU s sdUnitRestMomentum k i)).trace =
      dotV (k 0) (k 0) * dotV (k 1) (k 1) * seCtSelf s (k 0) (k 1) := by
  have e : (openTwo s fun i => propU (segU s sdUnitRestMomentum k i)) =
      (∏ i, seCtDen2 s (k 0) (k 1) (seCtSeg2 s i))⁻¹ • seCtSelfNum s (k 0) (k 1) := by
    simp only [propU, den_seg]
    rw [openTwo_smul, Finset.prod_inv_distrib]
    simp only [segU_rest]
    rfl
  rw [e, mul_smul_comm, trace_smul, seCtSelf, smul_eq_mul]
  field_simp

/-- **The trace of the vertex graphs with two photons at rest.** -/
theorem trace_openTwo_vertex (s : Fin 2) (j : Fin 3) (k : Fin 2 → Fin 4 → ℂ)
    (h₀ : dotV (k 0) (k 0) ≠ 0) (h₁ : dotV (k 1) (k 1) ≠ 0) :
    ((1 + gamma 0) * openTwo s fun i => if i = j then propU (segU s sdUnitRestMomentum k i) *
        gamma 0 * propU (segU s sdUnitRestMomentum k i) else
          propU (segU s sdUnitRestMomentum k i)).trace =
      dotV (k 0) (k 0) * dotV (k 1) (k 1) * seCtChg s j (k 0) (k 1) := by
  let d : Fin 3 → ℂ := fun i => seCtDen2 s (k 0) (k 1) (seCtSeg2 s i)
  have h (i : Fin 3) : (if i = j then propU (segU s sdUnitRestMomentum k i) *
        gamma 0 * propU (segU s sdUnitRestMomentum k i) else
          propU (segU s sdUnitRestMomentum k i)) =
      ((d i)⁻¹ * if i = j then (d i)⁻¹ else 1) • seCtChgSeg s j (k 0) (k 1) i := by
    simp only [propU, den_seg, seCtChgSeg, ← segU_rest, d]
    split_ifs
    · simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    · rw [mul_one]
  have e : (∏ i, ((d i)⁻¹ * if i = j then (d i)⁻¹ else 1)) = ((∏ i, d i) * d j)⁻¹ := by
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_ite_eq' Finset.univ j,
      ite_eq_left (Finset.mem_univ _), mul_inv]
  simp only [h]
  rw [openTwo_smul, e, mul_smul_comm, trace_smul, seCtChg, smul_eq_mul]
  change _ * ((1 + gamma 0) * seCtChgNum s j (k 0) (k 1)).trace = _
  field_simp
  rfl

end Two

/-! ### One photon -/

section One

/-- The vertex with the photon end `b`: the ordinary vertex, or a vertex counterterm. -/
def vertexAt {c : ℕ} (b : Option (Fin c × Fin 2)) : Option ℕ → Step c
  | none => .gauge b
  | some n => .current n b

/-- The factor of `γ` at a vertex. -/
noncomputable def amp (P : Params) (E : Ct) : Option ℕ → ℂ
  | none => I * P.e
  | some n => I * ((P.e ^ (2 * (n + 1)) * E.d₁ electron n * P.e : ℝ) : ℂ)

/-- The counterterm of the electron line of level `n` in units of the mass. -/
noncomputable def kinU (P : Params) (E : Ct) (n : ℕ) (κ : Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ((P.e ^ (2 * (n + 1)) * E.d₂ electron n : ℝ) : ℂ) • slashV κ +
    ((P.e ^ (2 * (n + 1)) * E.dm electron n : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)

/-- An open line under one photon with the factor `M` between the two ends. -/
noncomputable def openOne (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ r : Fin 4, sdTraceMetricSign r • (gamma r * M * gamma r)

theorem openOne_add (M N : Matrix (Fin 4) (Fin 4) ℂ) :
    openOne (M + N) = openOne M + openOne N := by
  simp only [openOne, mul_add, add_mul, smul_add, Finset.sum_add_distrib]

theorem openOne_smul (z : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    openOne (z • M) = z • openOne M := by
  simp only [openOne, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
  exact Finset.sum_congr rfl fun r _ => smul_comm _ _ _

variable (P : Params) (E : Ct) (o o' o'' : Option ℕ) (n : ℕ) (u : Fin 4 → ℂ)
  (k : Fin 1 → Fin 4 → ℂ) (μ : Id)

private theorem step_at {c : ℕ} (l : Option (Fin c × Fin 2) → Id) (κ : Fin 4 → ℂ)
    (b : Option (Fin c × Fin 2)) (o : Option ℕ) :
    stepU P E l κ (vertexAt b o) = amp P E o • gamma (l b) := by cases o <;> rfl

private theorem step_line {c : ℕ} (l : Option (Fin c × Fin 2) → Id) (κ : Fin 4 → ℂ) :
    stepU P E l κ (.kinetic n) = (-I * P.m) • kinU P E n κ := rfl

/-- The sum over the index of one photon. -/
private theorem sum_one (z : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (f : (Fin 1 → Id) → Matrix (Fin 4) (Fin 4) ℂ)
    (h : ∀ r, f r = z • (gamma (r 0) * M * gamma (r 0))) :
    ∑ r : Fin 1 → Id, (∏ c, sdTraceMetricSign (r c)) • f r = z • openOne M := by
  rw [openOne, Finset.smul_sum, ← (Equiv.funUnique (Fin 1) Id).symm.sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [h, Fin.prod_univ_one, smul_comm]
  rfl

/-- The graph with one photon. -/
theorem lineSum_pair :
    LineGraph.lineSum ⟨1, 1, ![vertexAt (some (0, 0)) o, vertexAt (some (0, 1)) o']⟩ P E u k μ =
      (amp P E o * amp P E o' * ((1 / I) * (P.m : ℂ)⁻¹)) • openOne (propU (u - k 0)) := by
  have hl (i : Fin 1) : LineGraph.lineU
      ⟨1, 1, ![vertexAt (some (0, 0)) o, vertexAt (some (0, 1)) o']⟩ u k i = u - k 0 := by
    have : LineGraph.under ⟨1, 1, ![vertexAt (some (0, 0)) o, vertexAt (some (0, 1)) o']⟩ i 0 =
        true := by fin_cases i; cases o <;> cases o' <;> rfl
    simp only [LineGraph.lineU, Fin.sum_univ_one, this, ite_true, sub_eq_add_neg]
  refine sum_one _ _ _ fun r => ?_
  simp only [LineGraph.wordU, hl]
  change stepU P E _ _ (vertexAt _ o') * _ * stepU P E _ _ (vertexAt _ o) = _
  rw [step_at, step_at]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

private theorem word_two {V : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ}
    {A A' M Z : Matrix (Fin 4) (Fin 4) ℂ} {a a' z w : ℂ} (h₀ : V 0 = a • A) (h₁ : V 1 = z • M)
    (h₂ : V 2 = a' • A') : lineProd 2 V (fun _ => w • Z) =
      (a * a' * z * w ^ 2) • (A' * (Z * M * Z) * A) := by
  change V 2 * (w • Z) * V 1 * (w • Z) * V 0 = _
  rw [h₀, h₁, h₂]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.mul_assoc]
  congr 1
  ring

private theorem word_three {V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    {A A' M N Z : Matrix (Fin 4) (Fin 4) ℂ} {a a' y z w : ℂ} (h₀ : V 0 = a • A)
    (h₁ : V 1 = y • M) (h₂ : V 2 = z • N) (h₃ : V 3 = a' • A') :
    lineProd 3 V (fun _ => w • Z) =
      (a * a' * y * z * w ^ 3) • (A' * (Z * N * Z * M * Z) * A) := by
  change V 3 * (w • Z) * V 2 * (w • Z) * V 1 * (w • Z) * V 0 = _
  rw [h₀, h₁, h₂, h₃]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.mul_assoc]
  congr 1
  ring

/-- The graph with one photon and one factor on the electron line. -/
private theorem lineSum_mid (S : Step 1) (z : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hu : ∀ i, LineGraph.under
      ⟨2, 1, ![vertexAt (some (0, 0)) o, S, vertexAt (some (0, 1)) o']⟩ i 0 = true)
    (hS : ∀ r : Id, stepU P E (LineGraph.index
      ⟨2, 1, ![vertexAt (some (0, 0)) o, S, vertexAt (some (0, 1)) o']⟩ μ fun _ => (r, r))
        (u - k 0) S = z • M) :
    LineGraph.lineSum ⟨2, 1, ![vertexAt (some (0, 0)) o, S, vertexAt (some (0, 1)) o']⟩
      P E u k μ = (amp P E o * amp P E o' * z * ((1 / I) * (P.m : ℂ)⁻¹) ^ 2) •
        openOne (propU (u - k 0) * M * propU (u - k 0)) := by
  have hl (i : Fin 2) : LineGraph.lineU
      ⟨2, 1, ![vertexAt (some (0, 0)) o, S, vertexAt (some (0, 1)) o']⟩ u k i = u - k 0 := by
    simp only [LineGraph.lineU, Fin.sum_univ_one, hu, ite_true, sub_eq_add_neg]
  refine sum_one _ _ _ fun r => ?_
  have hr : (fun c : Fin 1 => (r c, r c)) = fun _ => (r 0, r 0) :=
    funext fun c => by rw [Subsingleton.elim c 0]
  simp only [LineGraph.wordU, hl, hr]
  exact word_two (step_at P E _ _ (some (0, 0)) o)
    ((congrArg (fun κ => stepU P E _ κ S) (hl 0)).trans (hS (r 0)))
    (step_at P E _ _ (some (0, 1)) o')

/-- The graph with one photon and one counterterm of the electron line. -/
theorem lineSum_line :
    LineGraph.lineSum ⟨2, 1, ![vertexAt (some (0, 0)) o, line n, vertexAt (some (0, 1)) o']⟩
      P E u k μ = (amp P E o * amp P E o' * (-I * P.m) * ((1 / I) * (P.m : ℂ)⁻¹) ^ 2) •
        openOne (propU (u - k 0) * kinU P E n (u - k 0) * propU (u - k 0)) :=
  lineSum_mid P E o o' u k μ _ _ _
    (fun i => by fin_cases i <;> cases o <;> cases o' <;> rfl) fun _ => rfl

/-- The vertex graph with one photon at zero transfer. -/
theorem lineSum_ext :
    LineGraph.lineSum
      ⟨2, 1, ![vertexAt (some (0, 0)) o, vertexAt none o'', vertexAt (some (0, 1)) o']⟩
      P E u k μ = (amp P E o * amp P E o' * amp P E o'' * ((1 / I) * (P.m : ℂ)⁻¹) ^ 2) •
        openOne (propU (u - k 0) * gamma μ * propU (u - k 0)) :=
  lineSum_mid P E o o' u k μ _ _ _
    (fun i => by fin_cases i <;> cases o <;> cases o' <;> cases o'' <;> rfl)
    fun _ => step_at P E _ _ _ _

/-- The graph with one photon and two factors on the electron line. -/
private theorem lineSum_mids (S T : Step 1) (z w : ℂ) (M N : Matrix (Fin 4) (Fin 4) ℂ)
    (hu : ∀ i, LineGraph.under
      ⟨3, 1, ![vertexAt (some (0, 0)) o, S, T, vertexAt (some (0, 1)) o']⟩ i 0 = true)
    (hS : ∀ r : Id, stepU P E (LineGraph.index
      ⟨3, 1, ![vertexAt (some (0, 0)) o, S, T, vertexAt (some (0, 1)) o']⟩ μ fun _ => (r, r))
        (u - k 0) S = z • M)
    (hT : ∀ r : Id, stepU P E (LineGraph.index
      ⟨3, 1, ![vertexAt (some (0, 0)) o, S, T, vertexAt (some (0, 1)) o']⟩ μ fun _ => (r, r))
        (u - k 0) T = w • N) :
    LineGraph.lineSum ⟨3, 1, ![vertexAt (some (0, 0)) o, S, T, vertexAt (some (0, 1)) o']⟩
      P E u k μ = (amp P E o * amp P E o' * z * w * ((1 / I) * (P.m : ℂ)⁻¹) ^ 3) •
        openOne (propU (u - k 0) * N * propU (u - k 0) * M * propU (u - k 0)) := by
  have hl (i : Fin 3) : LineGraph.lineU
      ⟨3, 1, ![vertexAt (some (0, 0)) o, S, T, vertexAt (some (0, 1)) o']⟩ u k i =
        u - k 0 := by
    simp only [LineGraph.lineU, Fin.sum_univ_one, hu, ite_true, sub_eq_add_neg]
  refine sum_one _ _ _ fun r => ?_
  have hr : (fun c : Fin 1 => (r c, r c)) = fun _ => (r 0, r 0) :=
    funext fun c => by rw [Subsingleton.elim c 0]
  simp only [LineGraph.wordU, hl, hr]
  exact word_three (step_at P E _ _ (some (0, 0)) o)
    ((congrArg (fun κ => stepU P E _ κ S) (hl 0)).trans (hS (r 0)))
    ((congrArg (fun κ => stepU P E _ κ T) (hl 1)).trans (hT (r 0)))
    (step_at P E _ _ (some (0, 1)) o')

/-- The vertex graph with one photon and a counterterm of the electron line before the external
photon. -/
theorem lineSum_line_ext :
    LineGraph.lineSum
      ⟨3, 1, ![vertexAt (some (0, 0)) o, line n, vertexAt none o'', vertexAt (some (0, 1)) o']⟩
      P E u k μ = (amp P E o * amp P E o' * (-I * P.m) * amp P E o'' *
        ((1 / I) * (P.m : ℂ)⁻¹) ^ 3) • openOne (propU (u - k 0) * gamma μ * propU (u - k 0) *
          kinU P E n (u - k 0) * propU (u - k 0)) :=
  lineSum_mids P E o o' u k μ _ _ _ _ _ _
    (fun i => by fin_cases i <;> cases o <;> cases o' <;> cases o'' <;> rfl) (fun _ => rfl)
    fun _ => step_at P E _ _ _ _

/-- The vertex graph with one photon and a counterterm of the electron line after the external
photon. -/
theorem lineSum_ext_line :
    LineGraph.lineSum
      ⟨3, 1, ![vertexAt (some (0, 0)) o, vertexAt none o'', line n, vertexAt (some (0, 1)) o']⟩
      P E u k μ = (amp P E o * amp P E o' * amp P E o'' * (-I * P.m) *
        ((1 / I) * (P.m : ℂ)⁻¹) ^ 3) • openOne (propU (u - k 0) * kinU P E n (u - k 0) *
          propU (u - k 0) * gamma μ * propU (u - k 0)) :=
  lineSum_mids P E o o' u k μ _ _ _ _ _ _
    (fun i => by fin_cases i <;> cases o <;> cases o' <;> cases o'' <;> rfl)
    (fun _ => step_at P E _ _ _ _) fun _ => rfl

private theorem propU_rest (q : Fin 4 → ℂ) : propU (sdUnitRestMomentum - q) =
    (seCtDen1 q 1)⁻¹ • sdUnitNumerator (sdUnitRestMomentum - q) := rfl

/-- **The trace of the self-energy with one photon at rest**, with `n` unit insertions. -/
theorem trace_openOne (q : Fin 4 → ℂ) (h : dotV q q ≠ 0) :
    ((1 + gamma 0) * openOne (propU (sdUnitRestMomentum - q) ^ (n + 1))).trace =
      dotV q q * seCtSelfOne n q := by
  rw [propU_rest, smul_pow, openOne_smul, mul_smul_comm, trace_smul, seCtSelfOne, smul_eq_mul,
    inv_pow]
  change _ * ((1 + gamma 0) * seCtSelfOneNum n q).trace = _
  field_simp

/-- **The trace of the vertex with one photon at rest**, with `n` unit insertions. -/
theorem trace_openOne_vertex (q : Fin 4 → ℂ) (h : dotV q q ≠ 0) :
    ((1 + gamma 0) * openOne (∑ a ∈ Finset.range (n + 1), propU (sdUnitRestMomentum - q) ^ (a + 1) *
        gamma 0 * propU (sdUnitRestMomentum - q) ^ (n - a + 1))).trace =
      dotV q q * seCtChgOne n q := by
  have e : (∑ a ∈ Finset.range (n + 1), propU (sdUnitRestMomentum - q) ^ (a + 1) * gamma 0 *
      propU (sdUnitRestMomentum - q) ^ (n - a + 1)) = (seCtDen1 q 1 ^ (n + 2))⁻¹ •
        ∑ a ∈ Finset.range (n + 1), sdUnitNumerator (sdUnitRestMomentum - q) ^ (a + 1) * gamma 0 *
          sdUnitNumerator (sdUnitRestMomentum - q) ^ (n - a + 1) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h2 : n + 2 = (a + 1) + (n - a + 1) := by have := Finset.mem_range.1 ha; omega
    rw [propU_rest]
    simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    rw [h2, ← inv_pow, ← pow_add]
    congr 1
    omega
  rw [e, openOne_smul, mul_smul_comm, trace_smul, seCtChgOne, smul_eq_mul]
  change _ * ((1 + gamma 0) * seCtChgOneNum n q).trace = _
  field_simp

end One

end QED.FourLoop.Rows

end
