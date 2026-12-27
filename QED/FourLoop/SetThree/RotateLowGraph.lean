/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import QED.FourLoop.SetThree.RotateLowDrop
public import QED.FourLoop.SetThree.RotateLowLine

/-!
# The rotation of the open-line graphs with one or two photons

The integrand of a graph with the property `LineGraph.Fit`, multiplied by one spare loop for each
missing photon, is in the class `Flow` with three loops (`Fit.turns`). A counterterm of the electron
line costs the power of the propagator before it: `slash k * S k` is a constant and a multiple of
`S k` (`slash_mul_epC`).

* `LowShift`: the shifts of the photon energies in units of the mass. `lowPt` is the contour. The
  shifts have a minus sign, because the electron has the momentum `p + k`.
* `Fit.turns`: the integrand of the graph can be rotated, near the pair of external momenta at rest.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology Set
open QED.WickModel QED.OrderNine QED.Dirac
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj QED.ChainProof.SetALinkV
open QED.ChainProof.SetECtLine (lineProd)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.FourLoop.Link

namespace QED.FourLoop.SetThree

/-! ### Matrices -/

section Matrix

variable {c : Fin 3 → ℝ} {y₀ : Ext} {ρ : ℝ} {n : ℕ} {a : Fin n → Fin 3 → ℤ} {e e' : Fin n → ℕ}
  {X Y : ℝ → Ext → CLoops → Spin4} {j : Fin n} {r : Fin 3 → ℤ} {s : Fin 2} {M : ℝ}

theorem FlowM.add (h : FlowM c y₀ ρ a e X) (g : FlowM c y₀ ρ a e Y) :
    FlowM c y₀ ρ a e fun ε y w => X ε y w + Y ε y w := fun s t => (h s t).add (g s t)

theorem FlowM.smul (h : FlowM c y₀ ρ a e X) (z : ℂ) :
    FlowM c y₀ ρ a e fun ε y w => z • X ε y w := fun s t => by
  have := (Flow.const (c := c) (y₀ := y₀) (ρ := ρ) (a := a) z).mul (h s t)
  rwa [zero_add] at this

theorem FlowM.mono (h : FlowM c y₀ ρ a e' X) (he : e ≤ e') : FlowM c y₀ ρ a e X :=
  fun s t => (h s t).mono he

theorem slashC_mul_self (q : Fin 4 → ℂ) :
    slashC q * slashC q = -(dotC q q) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h : slashC q * slashC q + slashC q * slashC q =
      (-2 * dotC q q) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
    QED.Algebra.DiracTrace.slashV_mul_slashV_add q q
  have h2 : (2 : ℂ) • (slashC q * slashC q) =
      (2 : ℂ) • (-(dotC q q) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [two_smul, h, smul_smul]
    congr 1
    ring
  exact smul_right_injective _ (two_ne_zero (α := ℂ)) h2

/-- A propagator with a slashed momentum in front. -/
theorem slash_mul_epC (M ε : ℝ) (q : Fin 4 → ℂ) : slashC q * epC M ε q =
    ((dotC q q + (M : ℂ) ^ 2) * (denC M ε q)⁻¹) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
      (-(M : ℂ)) • epC M ε q := by
  rw [epC, numC, mul_smul_comm, mul_sub, slashC_mul_self, mul_smul_comm, mul_one]
  module

theorem norm_dotC_le (k : Fin 4 → ℂ) : ‖dotC k k‖ ≤ 4 * ‖k‖ ^ 2 := by
  have h (μ : Fin 4) : ‖k μ * k μ‖ ≤ ‖k‖ ^ 2 := by
    rw [norm_mul, sq]
    exact mul_le_mul (norm_le_pi_norm k μ) (norm_le_pi_norm k μ) (norm_nonneg _) (norm_nonneg _)
  have e : dotC k k = -(k 0 * k 0) + k 1 * k 1 + k 2 * k 2 + k 3 * k 3 := by
    simp [dotC, Fin.sum_univ_four, Minkowski.metric]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_add_le (-(k 0 * k 0) + k 1 * k 1) (k 2 * k 2)
  have h2 := norm_add_le (-(k 0 * k 0)) (k 1 * k 1)
  rw [norm_neg] at h2
  linarith [h 0, h 1, h 2, h 3]

/-- The square of the momentum of a line over its denominator. On the rotated path at the
prescription zero this is `1`. -/
theorem Flow.shell (hq : Ray (nearRoute c y₀ ρ) a j r fun ω => ω.1.2 s)
    (hs : Safe (nearRoute c y₀ ρ) r (fun ω => ω.1.2 s) M) :
    Flow c y₀ ρ a 0 fun ε y w =>
      (dotC (lc r (y s) w) (lc r (y s) w) + (M : ℂ) ^ 2) * (denC M ε (lc r (y s) w))⁻¹ := by
  refine ⟨fun _ _ _ _ _ => 0, ?_, fun _ _ => Tilt.zero, fun y hy ℓ => ?_⟩
  · have h := Tilt.line hq hs (N := fun k => dotC k k + (M : ℂ) ^ 2) (d := 2)
      (C := 4 + M ^ 2) (differentiable_dotC.add_const _) le_rfl (by positivity) fun k => ?_
    · rw [Nat.sub_self, Pi.single_zero] at h
      exact h
    · refine (norm_add_le _ _).trans ?_
      have h1 := norm_dotC_le k
      have h2 : ‖(M : ℂ) ^ 2‖ = M ^ 2 := by simp
      have h3 := norm_nonneg k
      rw [h2]
      nlinarith [sq_nonneg M, mul_nonneg (sq_nonneg M) h3, mul_nonneg (sq_nonneg M) (sq_nonneg ‖k‖)]
  · have h1 : ∀ᶠ y' in 𝓝 y, (dotC (lc r (y' s) (turnPt c ℓ)) (lc r (y' s) (turnPt c ℓ)) +
        (M : ℂ) ^ 2) * (denC M 0 (lc r (y' s) (turnPt c ℓ)))⁻¹ = 1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with y' hy'
      have hne : denC M 0 (lc r (y' s) (turnPt c ℓ)) ≠ 0 :=
        hs.flat_ne (⟨(0, y'), ⟨le_rfl, zero_le_one⟩, Metric.ball_subset_closedBall hy'⟩ :
          Near y₀ ρ) _ _
      have e : dotC (lc r (y' s) (turnPt c ℓ)) (lc r (y' s) (turnPt c ℓ)) + (M : ℂ) ^ 2 =
          denC M 0 (lc r (y' s) (turnPt c ℓ)) := by simp [denC]
      rw [e, mul_inv_cancel₀ hne]
    refine ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℂ) y).congr_of_eventuallyEq h1).congr_fderiv ?_
    ext v
    simp only [_root_.zero_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, zero_mul,
      Finset.sum_const_zero]

theorem FlowM.slash (hq : Ray (nearRoute c y₀ ρ) a j r fun ω => ω.1.2 s)
    (hs : Safe (nearRoute c y₀ ρ) r (fun ω => ω.1.2 s) M) :
    FlowM c y₀ ρ a 0 fun ε y w => slashC (lc r (y s) w) * epC M ε (lc r (y s) w) := by
  simp only [slash_mul_epC]
  refine FlowM.add (fun s' t => ?_) (((FlowM.propagator hq hs).mono zero_le).smul _)
  simp only [Matrix.smul_apply, smul_eq_mul]
  simpa only [zero_add] using (Flow.shell hq hs).mul (Flow.const ((1 : Spin4) s' t))

/-- An ordered product along a line. The vertex `i + 1` is taken together with the propagator `i`
before it. -/
theorem FlowM.lineProd {R : ℝ → Ext → CLoops → Spin4} : ∀ {k : ℕ}
    {V : Fin (k + 1) → ℝ → Ext → CLoops → Spin4} {S : Fin k → ℝ → Ext → CLoops → Spin4}
    {e : Fin k → Fin n → ℕ} {e₀ : Fin n → ℕ},
    (∀ i, FlowM c y₀ ρ a (e i) fun ε y w => V i.succ ε y w * S i ε y w) →
    (FlowM c y₀ ρ a e₀ fun ε y w => V 0 ε y w * R ε y w) →
    FlowM c y₀ ρ a (∑ i, e i + e₀) fun ε y w =>
      QED.ChainProof.SetECtLine.lineProd k (fun i => V i ε y w) (fun i => S i ε y w) * R ε y w
  | 0, V, S, e, e₀, _, h0 => by simpa [QED.ChainProof.SetECtLine.lineProd] using h0
  | k + 1, V, S, e, e₀, h, h0 => by
    have h1 := FlowM.lineProd (R := fun ε y w => S 0 ε y w * (V 0 ε y w * R ε y w))
      (V := fun i => V i.succ) (S := fun i => S i.succ) (e := fun i => e i.succ)
      (e₀ := e 0 + e₀) (fun i => h i.succ) (by simpa only [← mul_assoc] using (h 0).mul h0)
    rw [Fin.sum_univ_succ, add_comm (e 0), add_assoc]
    simpa only [QED.ChainProof.SetECtLine.lineProd, mul_assoc] using h1

end Matrix

/-! ### The exponents -/

/-- The four classes of lines: the first photon, the second photon, the sum of both, and the spare
loop. -/
def lowRow : Fin 4 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1]]

/-- An allocation of the exponents for one photon. -/
def allocOne (t : Tri 4) : Fin 4 → Fin 3 → ℕ := fun x p =>
  if x = 0 then (if t.1 = 0 then (if p = 0 then 15 else 0) else if p = 1 then 15 else 0)
  else if x = 1 then (if t.1 = 1 then (if p = 0 then 24 else 0) else if p = 1 then 24 else 0)
  else if x = 2 then 0 else if p = 2 then 24 else 0

/-- An allocation of the exponents for two photons. -/
def allocTwo (t : Tri 4) : Fin 4 → Fin 3 → ℕ := fun x p =>
  if x = 0 then (if t.1 = 0 then ![12, 0, 0] p else ![1, 11, 0] p)
  else if x = 1 then (if t.1 = 1 then ![12, 0, 0] p else if t.2.1 = 1 then ![0, 12, 0] p
    else ![1, 11, 0] p)
  else if x = 2 then (if t.2.1 = 1 then ![1, 2, 0] p else ![0, 3, 0] p) else ![0, 0, 24] p

theorem fair_one : Fair lowRow ![5, 8, 0, 8] := by
  refine fair_of_third ⟨⟨(0, 1, 3), by decide⟩, fun t hs ht => ?_⟩
  suffices h : |triDet lowRow t| = 1 ∧ (∀ x, ∑ p, allocOne t x p = ![5, 8, 0, 8] x * 3) ∧
      (∀ x p, allocOne t x p ≠ 0 → admB lowRow t x p = true) ∧
      (∀ p, 13 ≤ ∑ x, allocOne t x p) ∧ ∀ x, ∃ p, admB lowRow t x p = true from
    ⟨h.1, allocOne t, h.2⟩
  revert t
  decide +kernel

theorem fair_two : Fair lowRow ![4, 4, 1, 8] := by
  refine fair_of_third ⟨⟨(0, 1, 3), by decide⟩, fun t hs ht => ?_⟩
  suffices h : |triDet lowRow t| = 1 ∧ (∀ x, ∑ p, allocTwo t x p = ![4, 4, 1, 8] x * 3) ∧
      (∀ x p, allocTwo t x p ≠ 0 → admB lowRow t x p = true) ∧
      (∀ p, 13 ≤ ∑ x, allocTwo t x p) ∧ ∀ x, ∃ p, admB lowRow t x p = true from
    ⟨h.1, allocTwo t, h.2⟩
  revert t
  decide +kernel

/-! ### The contour -/

/-- The shifts of the photon energies in units of the electron mass; `lam` is a lower bound for the
photon masses in the same units. -/
def LowShift {L : ℕ} (lam : ℝ) (β : Fin L → ℝ) : Prop :=
  (∀ s, 0 < β s ∧ β s < lam) ∧ ∑ s, β s < 2

/-- **The contour**: the photon energies are `i ℓ⁰ - m β`. -/
noncomputable def lowPt {L : ℕ} (m : ℝ) (β : Fin L → ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    Fin L → Fin 4 → ℂ := shiftPt I (-(m • β)) ℓ

/-- The contour with the opposite sign of all momenta. -/
theorem lowPt_neg {L : ℕ} (m : ℝ) (β : Fin L → ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    lowPt m β (-ℓ) = -shiftPt I (m • β) ℓ := by
  funext s μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp [lowPt, shiftPt]
    ring
  · simp [lowPt, shiftPt]

end QED.FourLoop.SetThree

namespace QED.FourLoop.Rows.LineGraph

open QED.FourLoop.SetThree

variable (x : LineGraph)

/-- The row of the electron line after the vertex `j`, in three loops. -/
def row (j : Fin x.m) (s : Fin 3) : ℤ :=
  if h : s.val < x.c then (if x.under j ⟨s, h⟩ then 1 else 0) else 0

/-- The class of the electron line after the vertex `j`. -/
def cls (j : Fin x.m) : Fin 4 := if x.row j 1 = 0 then 0 else if x.row j 0 = 0 then 1 else 2

/-- The exponent of the propagator after the vertex `j` with the vertex behind it. -/
def weight (j : Fin x.m) : Fin 4 → ℕ :=
  if (x.step j.succ).port = none then 0 else Pi.single (x.cls j) 1

/-- Which of the two external momenta is in the line after the vertex `j`. -/
def leg (j : Fin x.m) : Fin 2 := if x.passed j none then 0 else 1

variable {x}

/-- The first `x.c` loop momenta. -/
def head (hc : x.c ≤ 3) (w : CLoops) : Fin x.c → Fin 4 → ℂ := fun s => w (Fin.castLE hc s)

theorem momentumC_head (hc : x.c ≤ 3) (y : Ext) (w : CLoops) (j : Fin x.m) :
    x.momentumC (y 0) (y 1) (head hc w) j = lc (x.row j) (y (x.leg j)) w := by
  have h1 : cv (if x.passed j none then y 0 else y 1) = cv (y (x.leg j)) := by
    unfold leg
    split_ifs <;> rfl
  rw [momentumC, h1, lc, add_comm]
  congr 1
  obtain ⟨m, c, step⟩ := x
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
    have : c ≤ 3 := hc
    omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [Fin.sum_univ_succ, row, head]

theorem row_cls (hc : x.c = 1 ∨ x.c = 2) (h : ∀ j : Fin x.m, ∃ k, x.under j k = true)
    (j : Fin x.m) : x.row j = lowRow (x.cls j) := by
  obtain ⟨k, hk⟩ := h j
  have h01 (s : Fin 3) : x.row j s = 0 ∨ x.row j s = 1 := by
    unfold row
    split_ifs <;> simp
  have h2 : x.row j 2 = 0 := dite_eq_right (by rcases hc with h | h <;> rw [h] <;> decide)
  have hk1 : x.row j ⟨k, by have := k.2; omega⟩ = 1 := by
    simp [row, hk]
  have h3 : x.row j 0 = 1 ∨ x.row j 1 = 1 := by
    have : k.val = 0 ∨ k.val = 1 := by have := k.2; omega
    rcases this with h | h
    · exact .inl ((congrArg (x.row j) (Fin.ext h.symm)).trans hk1)
    · exact .inr ((congrArg (x.row j) (Fin.ext h.symm)).trans hk1)
  funext s
  unfold cls
  rcases h01 0 with a0 | a0 <;> rcases h01 1 with a1 | a1 <;> simp [a0, a1] at h3 ⊢ <;>
    fin_cases s <;> simp [a0, a1, h2, lowRow]

/-! ### The integrand in the class of the rotation -/

section Flow

variable {c : Fin 3 → ℝ} {y₀ : Ext} {ρ : ℝ} {P : Params} {D : Ct}

/-- The conditions on the path for the electron lines. -/
def Clear (x : LineGraph) (P : Params) (c : Fin 3 → ℝ) (y₀ : Ext) (ρ : ℝ) : Prop :=
  ∀ (j : Fin x.m) (s : Fin 2), Safe (nearRoute c y₀ ρ) (x.row j) (fun ω => ω.1.2 s) P.m

theorem flow_word (h : x.Fit) (hc : x.c ≤ 3) (hs : Clear x P c y₀ ρ) (μ : Id)
    (d : Fin x.c → Duo) : FlowM c y₀ ρ lowRow (∑ j, x.weight j) fun ε y w =>
      x.wordC P D ε (y 0) (y 1) (head hc w) μ d := by
  have hr (j : Fin x.m) := ray_near (c := c) (y₀ := y₀) (ρ := ρ) (a := lowRow) (i := x.cls j)
    (.inl (row_cls h.photons h.covered j)) (x.leg j)
  have key := FlowM.lineProd (c := c) (y₀ := y₀) (ρ := ρ) (a := lowRow) (k := x.m)
    (V := fun i _ y w => vertexC P D (x.index μ d) (x.incomingC (y 0) (y 1) (head hc w) i)
      (x.step i))
    (S := fun j ε y w => (1 / I) • epC P.m ε (x.momentumC (y 0) (y 1) (head hc w) j))
    (R := fun _ _ _ => 1) (e := x.weight) (e₀ := 0) (fun j => ?_) ?_
  · simp only [mul_one, add_zero] at key
    exact key
  · simp only [incomingC, Fin.cons_succ, momentumC_head]
    have hp := FlowM.propagator (hr j) (hs j (x.leg j))
    have hq := FlowM.slash (hr j) (hs j (x.leg j))
    unfold weight
    cases x.step j.succ with
    | gauge a =>
      simp only [Step.port, reduceCtorEq, ite_false, vertexC]
      exact (hp.smul _).const_mul _
    | current n a =>
      simp only [Step.port, reduceCtorEq, ite_false, vertexC]
      exact (hp.smul _).const_mul _
    | kinetic n =>
      simp only [Step.port, ite_true, vertexC, smul_mul_assoc, add_mul, one_mul, mul_smul_comm]
      exact (((hq.smul _).add ((hp.mono zero_le).smul _)).smul _).smul _
  · have h0 := h.first
    cases h1 : x.step 0 with
    | gauge a =>
      simp only [vertexC]
      exact (FlowM.const _).mul_const _
    | current n a =>
      simp only [vertexC]
      exact (FlowM.const _).mul_const _
    | kinetic n => exact absurd (by rw [h1]; rfl) h0

end Flow

end QED.FourLoop.Rows.LineGraph

end
