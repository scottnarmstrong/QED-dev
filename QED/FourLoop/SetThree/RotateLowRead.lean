/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import QED.FourLoop.SetThree.RotateLowTurn
public import QED.GradedProof.GEx2Solve
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The limits of the open-line graphs with one or two photons

For a graph with the property `LineGraph.Fit`, with one photon function of the class
`PhotonFun.Decays` for each photon, near the pair of external momenta at rest:

* `integrable_low`: the energy-first integrals exist at every prescription `0 < ε ≤ 1`;
* `tendsto_low`: the amplitude has a limit `ε → 0⁺`, on and off the mass shell, and the limit is
  `i ^ c` times an absolutely convergent integral over the shifted contour;
* `smooth_low`: the limit is jointly differentiable at rest, `hasDerivAt_low`: its derivative goes
  under the integral;
* `linkProj_low`, `linkProj_rows`: the Pauli projection of the limit, for one graph and for a finite
  sum of graphs;
* `shell_low`: the two scalar functions of a self-energy at the mass shell, with the first
  derivative. `shellPart_eq` identifies `shellPart` with `GEx2.shellFun`.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology Set
open QED.WickModel QED.OrderNine QED.Dirac
open QED.ChainProof.RepsIntBB QED.ChainProof.SetEFixed QED.ChainProof.SetECtProj
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtSmooth
open QED.TwoLoop.PauliZero (restMomentum)
open QED.TwoLoop (jointEnergyFirstIntegral jointEnergyFirstIntegrable)
open QED.GradedProof.X1D (pairY)

namespace QED.FourLoop.SetThree

/-! ### The Pauli projection of a vertex function -/

/-- The entries of a vertex function at rest and of its derivatives along the axes. -/
noncomputable def jet (m : ℝ) (A : VertexFun) : ProjIx → ℂ := Sum.elim
  (fun k => A (restMomentum m) (restMomentum m) k.1 k.2.1 k.2.2)
  fun k => m * deriv (fun t : ℝ => A (symm m k.1 t 0) (symm m k.1 t 1) k.2.1 k.2.2.1 k.2.2.2) 0

theorem linkProj_jet (m : ℝ) (A : VertexFun) : linkProj m A = seLin (jet m A) :=
  linkProj_eq_seLin (fun _ _ _ => rfl) fun _ _ _ _ => rfl

theorem tendsto_symm (m : ℝ) (a : Fin 3) : Tendsto (fun t : ℝ => (symm m a t 0, symm m a t 1))
    (𝓝 0) (𝓝 (restMomentum m, restMomentum m)) := by
  have : Continuous fun t : ℝ => (restMomentum m + (t / 2) • axis a,
    restMomentum m - (t / 2) • axis a) := by fun_prop
  simpa [symm, pairY_zero, pairY_one] using this.tendsto 0

/-- The projection depends only on the vertex function near rest. -/
theorem linkProj_congr {m : ℝ} {A B : VertexFun}
    (h : ∀ᶠ x in 𝓝 (restMomentum m, restMomentum m), A x.1 x.2 = B x.1 x.2) :
    linkProj m A = linkProj m B := by
  rw [linkProj_jet, linkProj_jet]
  congr 1
  funext k
  rcases k with ⟨μ, s, t⟩ | ⟨a, μ, s, t⟩
  · exact congrFun (congrFun (congrFun h.self_of_nhds μ) s) t
  · refine congrArg (fun z : ℂ => (m : ℂ) * z) (EventuallyEq.deriv_eq ?_)
    filter_upwards [(tendsto_symm m a).eventually h] with t' h'
    exact congrFun (congrFun (congrFun h' μ) s) t

/-- The projection of a finite sum. -/
theorem linkProj_sum {ι : Type*} (S : Finset ι) {m : ℝ} (z : ι → ℂ) {A : ι → VertexFun}
    (h : ∀ i ∈ S, ∀ a μ s t, DifferentiableAt ℝ
      (fun t' : ℝ => A i (symm m a t' 0) (symm m a t' 1) μ s t) 0) :
    linkProj m (fun p' p μ => ∑ i ∈ S, z i • A i p' p μ) = ∑ i ∈ S, z i * linkProj m (A i) := by
  simp only [linkProj_jet]
  simp_rw [← smul_eq_mul, ← map_smul]
  rw [← map_sum]
  congr 1
  funext k
  rcases k with ⟨μ, s, t⟩ | ⟨a, μ, s, t⟩
  · simp [jet, Matrix.sum_apply]
  · simp only [jet, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [deriv_fun_sum fun i hi => (h i hi a μ s t).const_mul (z i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [deriv_const_mul_field]
    ring

/-! ### Vertex functions with a rotated integral -/

section Vertex

variable {L : ℕ} {c : Fin L → ℝ} {m ρ : ℝ} {K : ℝ → (Fin L → Fin 4 → ℂ) → VertexFun}

/-- Every entry of the integrand `K` can be rotated near rest. -/
def VTurns (m : ℝ) (c : Fin L → ℝ) (ρ : ℝ) (K : ℝ → (Fin L → Fin 4 → ℂ) → VertexFun) : Prop :=
  ∀ μ s t, Turns c (rest m) ρ fun ε y w => K ε w (y 0) (y 1) μ s t

/-- The energy-first integral of `K`. -/
noncomputable def efi (K : ℝ → (Fin L → Fin 4 → ℂ) → VertexFun) : ℝ → VertexFun :=
  fun ε p' p μ => Matrix.of fun s t =>
    jointEnergyFirstIntegral L fun ℓ => K ε (fun k => cv (ℓ k)) p' p μ s t

/-- The rotated integral at the prescription zero. -/
noncomputable def rotated (c : Fin L → ℝ) (K : ℝ → (Fin L → Fin 4 → ℂ) → VertexFun) : VertexFun :=
  fun p' p μ => Matrix.of fun s t => I ^ L * ∫ ℓ, K 0 (shiftPt I c ℓ) p' p μ s t

theorem Turns.tendsto {y₀ : Ext} {F : ℝ → Ext → (Fin L → Fin 4 → ℂ) → ℂ}
    (h : Turns c y₀ ρ F) {y : Ext} (hy : y ∈ Metric.closedBall y₀ ρ) :
    Tendsto (fun ε => jointEnergyFirstIntegral L fun ℓ => F ε y fun s => cv (ℓ s)) (𝓝[>] 0)
      (𝓝 (I ^ L * ∫ ℓ, F 0 y (shiftPt I c ℓ))) := by
  refine ((h.limit y hy).const_mul _).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε using (h.value ε hε y hy).symm

theorem VTurns.tendsto (h : VTurns m c ρ K) {y : Ext}
    (hy : y ∈ Metric.closedBall (rest m) ρ) :
    EntryLim (efi K) (y 0) (y 1) (rotated c K (y 0) (y 1)) := fun μ s t => (h μ s t).tendsto hy

theorem VTurns.smooth (h : VTurns m c ρ K) (hρ : 0 < ρ) : SmoothVertex m (efi K) := by
  intro μ s t
  refine ⟨fun y => rotated c K (y 0) (y 1) μ s t, ?_, (h μ s t).diff.const_mul _⟩
  filter_upwards [Metric.closedBall_mem_nhds (rest m) hρ] with y hy using h.tendsto hy μ s t

theorem VTurns.differentiable (h : VTurns m c ρ K) (a : Fin 3) (μ s t : Fin 4) :
    DifferentiableAt ℝ (fun t' : ℝ => rotated c K (symm m a t' 0) (symm m a t' 1) μ s t) 0 :=
  (((h μ s t).curve (hasDerivAt_symm m a) (symm_zero m a)).2.const_mul _).differentiableAt

/-- The limit of the energy-first integral is the rotated integral. -/
theorem VTurns.unique (h : VTurns m c ρ K) (hρ : 0 < ρ) {V : VertexFun}
    (hV : ∀ᶠ x in 𝓝 (restMomentum m, restMomentum m), EntryLim (efi K) x.1 x.2 (V x.1 x.2)) :
    ∀ᶠ x in 𝓝 (restMomentum m, restMomentum m), V x.1 x.2 = rotated c K x.1 x.2 := by
  have hc : Continuous fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => pairY x.1 x.2 := by
    refine continuous_pi fun s => ?_
    fin_cases s
    · exact continuous_fst
    · exact continuous_snd
  filter_upwards [hV, hc.continuousAt.eventually
    (Metric.closedBall_mem_nhds (rest m) hρ)] with x h1 h2
  exact h1.unique (h.tendsto h2)

/-- **The projection of the rotated integral** goes under the integral. -/
theorem VTurns.proj (h : VTurns m c ρ K) (hρ : 0 < ρ) :
    Integrable (fun ℓ => linkProj m (K 0 (shiftPt I c ℓ))) ∧
      linkProj m (rotated c K) = I ^ L * ∫ ℓ, linkProj m (K 0 (shiftPt I c ℓ)) := by
  have hb : rest m ∈ Metric.closedBall (rest m) ρ := Metric.mem_closedBall_self hρ.le
  have hder (a : Fin 3) (μ s t : Fin 4) := (h μ s t).curve (hasDerivAt_symm m a) (symm_zero m a)
  have hint : ∀ k, Integrable fun ℓ => jet m (K 0 (shiftPt I c ℓ)) k := by
    rintro (⟨μ, s, t⟩ | ⟨a, μ, s, t⟩)
    · exact (h μ s t).flat 0 ⟨le_rfl, zero_le_one⟩ _ hb
    · exact (hder a μ s t).1.const_mul _
  simp only [linkProj_jet]
  constructor
  · simp only [seLin_eq_sum (jet _ _)]
    exact integrable_finsetSum _ fun k _ => (hint k).mul_const _
  · rw [← seLin_integral hint, ← smul_eq_mul, ← map_smul]
    congr 1
    funext k
    rcases k with ⟨μ, s, t⟩ | ⟨a, μ, s, t⟩
    · rfl
    · have h2 := ((hder a μ s t).2.const_mul (I ^ L)).deriv
      refine (congrArg (fun z : ℂ => (m : ℂ) * z) h2).trans ?_
      simp only [jet, Pi.smul_apply, Sum.elim_inr, smul_eq_mul, integral_const_mul]
      ring

end Vertex

/-! ### The mass shell of a self-energy -/

/-- The part of a matrix function of one momentum that belongs to the eigenvalue `z` of the slashed
momentum, at the momentum `(-z, 0, 0, 0)`. -/
noncomputable def shellPart (T : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) (z : ℝ) : ℂ :=
  trace ((1 - slash (restMomentum 1)) * T (restMomentum (-z))) / 4

theorem shellPart_sum (T : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) (z : ℝ) : shellPart T z =
    ∑ s, ∑ t, ((1 - slash (restMomentum 1)) s t / 4) * T (restMomentum (-z)) t s := by
  simp only [shellPart, trace, diag_apply, Matrix.mul_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

/-- For a matrix function of the covariant form the shell part is `GEx2.shellFun`. -/
theorem shellPart_eq {m : ℝ} {a b : ℝ → ℂ} {T : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ} {z : ℝ}
    (h : T (restMomentum (-z)) = a (-z ^ 2) • slash (restMomentum (-z)) +
      (b (-z ^ 2) * m) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) :
    shellPart T z = QED.GradedProof.GEx2.shellFun a b m z := by
  have e1 : slash (restMomentum (-z)) = (-z : ℂ) • slash (restMomentum 1) := by
    have : restMomentum (-z) = (-z) • restMomentum 1 := by
      funext μ
      fin_cases μ <;> simp [restMomentum]
    rw [this, slash_smul]
    simp
  have e2 : slash (restMomentum 1) * slash (restMomentum 1) = 1 := by
    rw [slash_mul_slash, Minkowski.dot_eq]
    simp [restMomentum]
  have e3 : trace (slash (restMomentum 1)) = 0 := trace_slash _
  rw [shellPart, h, e1, QED.GradedProof.GEx2.shellFun]
  simp only [mul_add, mul_smul_comm, sub_mul, one_mul, mul_one, e2, trace_add, trace_smul,
    trace_sub, e3, trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

section Shell

variable {L : ℕ} {c : Fin L → ℝ} {m ρ : ℝ} {K : ℝ → (Fin L → Fin 4 → ℂ) → VertexFun}

/-- The two equal external momenta `(m - t, 0, 0, 0)`. -/
def still (m t : ℝ) : Ext := fun _ => restMomentum (m - t)

theorem hasDerivAt_still (m : ℝ) : HasDerivAt (still m) (fun _ => restMomentum (-1)) 0 := by
  refine hasDerivAt_pi.2 fun _ => hasDerivAt_pi.2 fun μ => ?_
  fin_cases μ
  · simpa [still, restMomentum] using (hasDerivAt_id (0 : ℝ)).const_sub m
  all_goals simpa [still, restMomentum] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

theorem still_zero (m : ℝ) : still m 0 = rest m := by
  funext s
  fin_cases s <;> simp [still, rest, pairY]

/-- **Value and first derivative at the mass shell** of the limit of a self-energy. -/
theorem VTurns.shell (h : VTurns m c ρ K) (hρ : 0 < ρ) (μ : Fin 4)
    {T : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ}
    (hT : ∀ᶠ p in 𝓝 (restMomentum m), ∀ s t,
      Tendsto (fun ε => efi K ε p p μ s t) (𝓝[>] 0) (𝓝 (T p s t))) :
    let k := fun ℓ p => K 0 (shiftPt I c ℓ) p p μ
    Integrable (fun ℓ => shellPart (k ℓ) (-m)) ∧
      shellPart T (-m) = I ^ L * ∫ ℓ, shellPart (k ℓ) (-m) ∧
      Integrable (fun ℓ => deriv (shellPart (k ℓ)) (-m)) ∧
      HasDerivAt (shellPart T) (I ^ L * ∫ ℓ, deriv (shellPart (k ℓ)) (-m)) (-m) := by
  intro k
  set N : Matrix (Fin 4) (Fin 4) ℂ := 1 - slash (restMomentum 1)
  have hb : rest m ∈ Metric.closedBall (rest m) ρ := Metric.mem_closedBall_self hρ.le
  have h1 (s t : Fin 4) := (h μ s t).curve (hasDerivAt_still m) (still_zero m)
  have h0 (s t : Fin 4) : Integrable fun ℓ => k ℓ (restMomentum m) s t :=
    (h μ s t).flat 0 ⟨le_rfl, zero_le_one⟩ _ hb
  have hz (t : ℝ) : restMomentum (-(-m + t)) = restMomentum (m - t) := by congr 1; ring
  have hs (f : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) (t : ℝ) : shellPart f (-m + t) =
      ∑ s, ∑ t', (N s t' / 4) * f (restMomentum (m - t)) t' s := by rw [shellPart_sum, hz]
  have hs0 (f : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) : shellPart f (-m) =
      ∑ s, ∑ t', (N s t' / 4) * f (restMomentum m) t' s := by rw [shellPart_sum, neg_neg]
  have hc : Tendsto (fun t : ℝ => restMomentum (m - t)) (𝓝 0) (𝓝 (restMomentum m)) := by
    have h2 := ((hasDerivAt_pi.1 (hasDerivAt_still m)) 0).continuousAt.tendsto
    simpa [still] using h2
  have hball : ∀ᶠ t : ℝ in 𝓝 0, still m t ∈ Metric.closedBall (rest m) ρ :=
    (hasDerivAt_still m).continuousAt.eventually
      (still_zero m ▸ Metric.closedBall_mem_nhds (rest m) hρ)
  have hV : ∀ᶠ t : ℝ in 𝓝 0, ∀ s t', T (restMomentum (m - t)) s t' =
      I ^ L * ∫ ℓ, k ℓ (restMomentum (m - t)) s t' := by
    filter_upwards [hc.eventually hT, hball] with t h2 h3 s t'
    exact tendsto_nhds_unique (h2 s t') (h.tendsto h3 μ s t')
  have hV0 (s t : Fin 4) : T (restMomentum m) s t = I ^ L * ∫ ℓ, k ℓ (restMomentum m) s t := by
    simpa using hV.self_of_nhds s t
  have hd (ℓ : Fin L → Fin 4 → ℝ) (s t' : Fin 4) :
      DifferentiableAt ℝ (fun t : ℝ => k ℓ (restMomentum (m - t)) s t') 0 :=
    DifferentiableAt.comp (g := fun y : Ext => K 0 (shiftPt I c ℓ) (y 0) (y 1) μ s t')
      (0 : ℝ) (by rw [still_zero]; exact (h μ s t').point ℓ) (hasDerivAt_still m).differentiableAt
  have hdk (ℓ : Fin L → Fin 4 → ℝ) : deriv (shellPart (k ℓ)) (-m) = ∑ s, ∑ t', (N s t' / 4) *
      deriv (fun t : ℝ => k ℓ (restMomentum (m - t)) t' s) 0 := by
    have h2 : deriv (fun t : ℝ => shellPart (k ℓ) (-m + t)) 0 = deriv (shellPart (k ℓ)) (-m) := by
      rw [deriv_comp_const_add, add_zero]
    rw [← h2]
    simp only [hs]
    rw [deriv_fun_sum fun s _ => DifferentiableAt.fun_sum fun t' _ => (hd ℓ t' s).const_mul _]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [deriv_fun_sum fun t' _ => (hd ℓ t' s).const_mul _]
    exact Finset.sum_congr rfl fun t' _ => deriv_const_mul_field _
  have i1 (s t' : Fin 4) : Integrable fun ℓ =>
      deriv (fun t : ℝ => k ℓ (restMomentum (m - t)) s t') 0 := (h1 s t').1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hs0]
    exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t' _ => (h0 t' s).const_mul _
  · simp only [hs0, hV0]
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t' _ => (h0 t' s).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_finsetSum _ fun t' _ => (h0 t' s).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [integral_const_mul]
    ring
  · simp only [hdk]
    exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t' _ => (i1 t' s).const_mul _
  · simp only [hdk]
    have h3 : HasDerivAt (fun t : ℝ => shellPart T (-m + t)) (∑ s, ∑ t', (N s t' / 4) *
        (I ^ L * ∫ ℓ, deriv (fun t : ℝ => k ℓ (restMomentum (m - t)) t' s) 0)) 0 := by
      refine HasDerivAt.congr_of_eventuallyEq (f := fun t : ℝ => ∑ s, ∑ t', (N s t' / 4) *
        (I ^ L * ∫ ℓ, k ℓ (restMomentum (m - t)) t' s)) ?_ ?_
      · exact HasDerivAt.fun_sum fun s _ => HasDerivAt.fun_sum fun t' _ =>
          ((h1 t' s).2.const_mul _).const_mul _
      · filter_upwards [hV] with t ht
        rw [hs]
        simp only [ht]
    have h4 := HasDerivAt.comp_const_add m (-m) ((add_neg_cancel m).symm ▸ h3)
    simp only [neg_add_cancel_left, add_neg_cancel] at h4
    refine h4.congr_deriv ?_
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t' _ => (i1 t' s).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_finsetSum _ fun t' _ => (i1 t' s).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [integral_const_mul]
    ring

end Shell

end QED.FourLoop.SetThree

/-! ### The graphs -/

namespace QED.FourLoop.Rows.LineGraph

open QED.FourLoop.SetThree

variable {x : LineGraph} {P : Params} {G : ℝ} {A : Fin x.c → PhotonFun} {β : Fin x.c → ℝ}

theorem Fit.vturns (h : x.Fit) (hm : 0 < P.m) (hA : ∀ k, (A k).Decays (G ^ 2))
    (hβ : LowShift (G / P.m) β) (D : Ct) :
    ∃ ρ > 0, VTurns P.m (-(P.m • β)) ρ (x.ker P D A) :=
  (h.turns hm hA hβ).imp fun _ hρ => ⟨hρ.1, fun μ s t => hρ.2 D μ s t⟩

theorem exists_lowShift {n : ℕ} {lam : ℝ} (hl : 0 < lam) : ∃ β : Fin n → ℝ, LowShift lam β := by
  have h1 : 0 < min lam (1 / (n + 1)) := lt_min hl (by positivity)
  refine ⟨fun _ => min lam (1 / (n + 1)) / 2, fun _ => ⟨half_pos h1, ?_⟩, ?_⟩
  · linarith [min_le_left lam (1 / ((n : ℝ) + 1))]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 := min_le_right lam (1 / ((n : ℝ) + 1))
    have h3 : (n : ℝ) * (1 / (n + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)
    linarith

/-- **The energy-first integrals exist** at every prescription `0 < ε ≤ 1`, for all external momenta
near rest. -/
theorem integrable_low (h : x.Fit) (hm : 0 < P.m) (hG : 0 < G)
    (hA : ∀ k, (A k).Decays (G ^ 2)) (D : Ct) :
    ∀ᶠ y in 𝓝 (rest P.m), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ μ s t, jointEnergyFirstIntegrable x.c
      fun ℓ => x.ker P D A ε (fun k => cv (ℓ k)) (y 0) (y 1) μ s t := by
  obtain ⟨β, hβ⟩ := exists_lowShift (n := x.c) (div_pos hG hm)
  obtain ⟨ρ, hρ, ht⟩ := h.vturns hm hA hβ D
  filter_upwards [Metric.closedBall_mem_nhds (rest P.m) hρ] with y hy ε hε μ s t
  exact (ht μ s t).exist ε hε y hy

/-- **The limit** `ε → 0⁺` at every pair of external momenta near rest, on or off the mass shell, is
`i ^ c` times an absolutely convergent integral over the shifted contour. -/
theorem tendsto_low (h : x.Fit) (hm : 0 < P.m) (hA : ∀ k, (A k).Decays (G ^ 2))
    (hβ : LowShift (G / P.m) β) (D : Ct) :
    ∀ᶠ y in 𝓝 (rest P.m), ∀ μ s t,
      Integrable (fun ℓ => x.ker P D A 0 (lowPt P.m β ℓ) (y 0) (y 1) μ s t) ∧
        Tendsto (fun ε => x.amp P D A ε (y 0) (y 1) μ s t) (𝓝[>] 0)
          (𝓝 (I ^ x.c * ∫ ℓ, x.ker P D A 0 (lowPt P.m β ℓ) (y 0) (y 1) μ s t)) := by
  obtain ⟨ρ, hρ, ht⟩ := h.vturns hm hA hβ D
  filter_upwards [Metric.closedBall_mem_nhds (rest P.m) hρ] with y hy μ s t
  exact ⟨(ht μ s t).flat 0 ⟨le_rfl, zero_le_one⟩ y hy, ht.tendsto hy μ s t⟩

/-- **The derivative of the rotated integral at rest**, along every curve of external momenta, is
the integral of the derivative. -/
theorem hasDerivAt_low (h : x.Fit) (hm : 0 < P.m) (hA : ∀ k, (A k).Decays (G ^ 2))
    (hβ : LowShift (G / P.m) β) (D : Ct) {γ : ℝ → Ext} {v : Ext} (hγ : HasDerivAt γ v 0)
    (h0 : γ 0 = rest P.m) (μ s t : Fin 4) :
    (Integrable fun ℓ =>
        deriv (fun u => x.ker P D A 0 (lowPt P.m β ℓ) (γ u 0) (γ u 1) μ s t) 0) ∧
      HasDerivAt (fun u => ∫ ℓ, x.ker P D A 0 (lowPt P.m β ℓ) (γ u 0) (γ u 1) μ s t)
        (∫ ℓ, deriv (fun u => x.ker P D A 0 (lowPt P.m β ℓ) (γ u 0) (γ u 1) μ s t) 0) 0 := by
  obtain ⟨ρ, hρ, ht⟩ := h.vturns hm hA hβ D
  exact (ht μ s t).curve hγ h0

/-- **The amplitude has a differentiable limit** near the pair at rest. -/
theorem smooth_low (h : x.Fit) (hm : 0 < P.m) (hG : 0 < G) (hA : ∀ k, (A k).Decays (G ^ 2))
    (D : Ct) : SmoothVertex P.m (x.amp P D A) := by
  obtain ⟨β, hβ⟩ := exists_lowShift (n := x.c) (div_pos hG hm)
  obtain ⟨ρ, hρ, ht⟩ := h.vturns hm hA hβ D
  exact ht.smooth hρ

/-- **The projection of the limit** of one graph. The first derivative at rest, which the projection
contains, goes under the integral over the shifted contour. -/
theorem linkProj_low (h : x.Fit) (hm : 0 < P.m) (hA : ∀ k, (A k).Decays (G ^ 2))
    (hβ : LowShift (G / P.m) β) (D : Ct) {V : VertexFun}
    (hV : ∀ᶠ y in 𝓝 (restMomentum P.m, restMomentum P.m),
      EntryLim (x.amp P D A) y.1 y.2 (V y.1 y.2)) :
    Integrable (fun ℓ => linkProj P.m (x.ker P D A 0 (lowPt P.m β ℓ))) ∧
      linkProj P.m V = I ^ x.c * ∫ ℓ, linkProj P.m (x.ker P D A 0 (lowPt P.m β ℓ)) := by
  obtain ⟨ρ, hρ, ht⟩ := h.vturns hm hA hβ D
  rw [linkProj_congr (ht.unique hρ hV)]
  exact ht.proj hρ

/-- **Value and first derivative at the mass shell** for the limit `T` of a self-energy. -/
theorem shell_low (h : x.Fit) (hm : 0 < P.m) (hA : ∀ k, (A k).Decays (G ^ 2))
    (hβ : LowShift (G / P.m) β) (D : Ct) (μ : Fin 4)
    {T : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ}
    (hT : ∀ᶠ p in 𝓝 (restMomentum P.m), ∀ s t,
      Tendsto (fun ε => x.amp P D A ε p p μ s t) (𝓝[>] 0) (𝓝 (T p s t))) :
    let K := fun ℓ p => x.ker P D A 0 (lowPt P.m β ℓ) p p μ
    Integrable (fun ℓ => shellPart (K ℓ) (-P.m)) ∧
      shellPart T (-P.m) = I ^ x.c * ∫ ℓ, shellPart (K ℓ) (-P.m) ∧
      Integrable (fun ℓ => deriv (shellPart (K ℓ)) (-P.m)) ∧
      HasDerivAt (shellPart T) (I ^ x.c * ∫ ℓ, deriv (shellPart (K ℓ)) (-P.m)) (-P.m) := by
  obtain ⟨ρ, hρ, ht⟩ := h.vturns hm hA hβ D
  exact ht.shell hρ μ hT

/-! ### Finite sums of graphs -/

section Rows

variable {ι : Type*} {S : Finset ι} {y : ι → LineGraph} {B : ∀ i, Fin (y i).c → PhotonFun}
  {b : ∀ i, Fin (y i).c → ℝ} {E : ι → Ct} (z : ι → ℂ)

/-- **A finite sum of graphs** with constant coefficients, each with its own counterterms and photon
functions, has a differentiable limit. -/
theorem smooth_rows (h : ∀ i ∈ S, (y i).Fit) (hm : 0 < P.m) (hG : 0 < G)
    (hB : ∀ i ∈ S, ∀ k, (B i k).Decays (G ^ 2)) :
    SmoothVertex P.m fun ε p' p μ => ∑ i ∈ S, z i • (y i).amp P (E i) (B i) ε p' p μ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun μ s t => ⟨fun _ => 0, .of_forall fun _ => tendsto_const_nhds,
      differentiableAt_const _⟩
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((smooth_low (h i (Finset.mem_insert_self i S)) hm hG
      (hB i (Finset.mem_insert_self i S)) (E i)).smul (z i)).add
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
          fun j hj => hB j (Finset.mem_insert_of_mem hj))

/-- **The projection of the limit of a finite sum of graphs.** -/
theorem linkProj_rows (h : ∀ i ∈ S, (y i).Fit) (hm : 0 < P.m)
    (hB : ∀ i ∈ S, ∀ k, (B i k).Decays (G ^ 2)) (hb : ∀ i ∈ S, LowShift (G / P.m) (b i))
    {V : VertexFun} (hV : ∀ᶠ q in 𝓝 (restMomentum P.m, restMomentum P.m),
      EntryLim (fun ε p' p μ => ∑ i ∈ S, z i • (y i).amp P (E i) (B i) ε p' p μ)
        q.1 q.2 (V q.1 q.2)) :
    linkProj P.m V = ∑ i ∈ S, z i * (I ^ (y i).c *
      ∫ ℓ, linkProj P.m ((y i).ker P (E i) (B i) 0 (lowPt P.m (b i) ℓ))) := by
  classical
  have ht (i : S) := (h i i.2).vturns hm (hB i i.2) (hb i i.2) (E i)
  choose ρ hρ hv using ht
  set W : ι → VertexFun := fun i =>
    rotated (-(P.m • b i)) ((y i).ker P (E i) (B i))
  have h1 : ∀ᶠ q in 𝓝 (restMomentum P.m, restMomentum P.m), ∀ i : S,
      EntryLim ((y i).amp P (E i) (B i)) q.1 q.2 (W i q.1 q.2) := by
    refine eventually_all.2 fun i => ?_
    obtain ⟨V', -, hV'⟩ := ((hv i).smooth (hρ i)).exists_linkDiff
    filter_upwards [hV', (hv i).unique (hρ i) hV'] with q h2 h3
    have h4 : EntryLim (efi ((y i).ker P (E i) (B i))) q.1 q.2
        (rotated (-(P.m • b i)) ((y i).ker P (E i) (B i)) q.1 q.2) := by
      rw [← h3]
      exact h2
    exact h4
  have h2 : ∀ᶠ q in 𝓝 (restMomentum P.m, restMomentum P.m),
      V q.1 q.2 = fun μ => ∑ i ∈ S, z i • W i q.1 q.2 μ := by
    filter_upwards [hV, h1] with q h3 h4
    refine h3.unique fun μ s t => ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply]
    exact tendsto_finsetSum _ fun i hi => (h4 ⟨i, hi⟩ μ s t).const_smul (z i)
  rw [linkProj_congr (B := fun p' p μ => ∑ i ∈ S, z i • W i p' p μ) h2,
    linkProj_sum S z fun i hi a μ s t => (hv ⟨i, hi⟩).differentiable a μ s t]
  exact Finset.sum_congr rfl fun i hi => by rw [((hv ⟨i, hi⟩).proj (hρ ⟨i, hi⟩)).2]; rfl

end Rows

end QED.FourLoop.Rows.LineGraph

end
