/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RotateRowsGraph
public import QED.FourLoop.SetFour.LinkTensor
public import QED.FourLoop.Shares.ReadingsWeak

/-!
# The limits of the rows of group III with the photon functions of the theory

The renormalized photon is the sum of a metric and a longitudinal part. `Part` is one of the two
parts or the whole. `Part.line` is the photon function of the part, and `Part.tensor_eq` identifies
it with the photon of the theory at every prescription `ε > 0`. For `Physical X` it is in the class
`PhotonFun.Decays` (`Part.decays`).

With these functions the limits near rest have no hypothesis on the graphs or on the photons left:
* `limit_three`: the rows of every set of graphs of order `e⁷`; `limit_metricRows` for `metricRows`,
  `limit_longRows` for `longRows`;
* `limit_two`, `limit_self`: the vertex graphs of order `e⁵` and the self-energy graphs of order
  `e⁴`, for arbitrary counterterms;
* `RestLimit.selfReading`, `RestLimit.chargeReading`: if a selected self-energy, or a selected
  vertex, is equal to `Y` for `ε > 0`, then the numbers in `SelfReading` and in `ChargeReading` are
  the sums of the rotated integrals of the shell value, of its first derivative, and of the charge
  at rest. **The equality is a hypothesis** of these two theorems.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology Set
open QED.WickModel QED.OrderNine QED.Dirac
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo Ends light)
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.RepsIntBB
open QED.ChainProof.SetEFixed (VertexFun EntryLim)
open QED.ChainProof.SetECtProj QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtSmooth
open QED.TwoLoop.PauliZero (restMomentum)
open QED.GradedProof.X1D (pairY)
open QED.FourLoop.Link QED.FourLoop.Rows
open QED.FourLoop.Shares (withLineShares)
open QED.FourLoop.Ring (renormalizedPhoton)
open QED.ThreeLoop (noLoopRemainder)

namespace QED.FourLoop.SetThree

/-! ### The photon functions -/

/-- The coefficient of `k_a k_b` in the renormalized photon. -/
noncomputable def gaugeFun (X : Params) (D : Ct) (ε : ℝ) (s : ℂ) : ℂ :=
  I * (photC X ε s ^ 2 * transC X D ε s)

/-- The metric part, the longitudinal part, or the whole of the renormalized photon. -/
inductive Part
  | metric
  | long
  | full

namespace Part

/-- The photon of the theory. -/
noncomputable def photon : Part → Params → Ct → Momentum → Id → Id → ℂ
  | metric => metricPhoton
  | long => longPhoton
  | full => renormalizedPhoton

/-- Its two scalar functions. -/
noncomputable def line : Part → Params → Ct → PhotonFun
  | metric, X, D => .scalar (metricFun X D)
  | long, X, D => ⟨fun _ _ => 0, gaugeFun X D⟩
  | full, X, D => ⟨metricFun X D, gaugeFun X D⟩

/-- The shares of the electron counterterms that belong to the part. -/
noncomputable def shares : Part → Params → Ct → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)
  | metric => metricShares
  | long => longShares
  | full => dressedLineShare

theorem _root_.QED.FourLoop.SetThree.long_tensor (X : Params) (D : Ct) (ε : ℝ) (q : Momentum)
    (a b : Id) :
    longPhoton { X with ε := ε } D q a b = (long.line X D).tensor ε (cv q) a b := by
  have hl (a : Id) : lowerC (cv q) a = (Minkowski.lower q a : ℂ) := by
    simp [lowerC, cv, Minkowski.lower]
  rw [longPhoton, PhotonFun.tensor, dotC_cv, hl, hl]
  simp only [line, gaugeFun]
  change I * photC X ε _ ^ 2 * transC X D ε _ * _ = _
  ring

variable {X : Params} {D : Ct}

/-- **The photon of the theory is given by `line`** at every prescription `ε > 0`. -/
theorem tensor_eq (a : Part) (h : Physical X) (hd : lower X D) {ε : ℝ} (hε : 0 < ε)
    (q : Momentum) (i j : Id) :
    a.photon { X with ε := ε } D q i j = (a.line X D).tensor ε (cv q) i j := by
  cases a with
  | metric => exact metric_tensor X D ε q i j
  | long => exact long_tensor X D ε q i j
  | full =>
    refine (renormalizedPhoton_split (physical_eps h ε) (show lower { X with ε := ε } D from hd)
      hε q i j).trans ?_
    rw [long_tensor]
    change metricPhoton { X with ε := ε } D q i j + _ = _
    rw [metric_tensor]
    simp only [PhotonFun.tensor, line, PhotonFun.scalar]
    ring

/-- **The photon functions are in the class** `PhotonFun.Decays`, with the bound `(mγ / 2)²`. -/
theorem decays (a : Part) (h : Physical X) (D : Ct) :
    (a.line X D).Decays ((X.mγ / 2) ^ 2) := by
  have hl : Fast 3 ((X.mγ / 2) ^ 2) (gaugeFun X D) := (fast_gauge h D).const_mul I
  cases a with
  | metric => exact decays_metric h D
  | long => exact PhotonFun.decays_long hl
  | full => exact ⟨(decays_metric h D).1, hl⟩

end Part

/-! ### The limits -/

section Limits

variable {X : Params} {D : Ct}

/-- **The limit of the rows of order `e⁷`** over any set `S` of the 121 graphs, for the metric part,
the longitudinal part or the whole of the renormalized photon, with the shares of this part. -/
theorem limit_three (a : Part) (h : Physical X) (hd : lower X D) (S : Finset (Fin 121))
    {b : ∀ i, Fin (graphThree i).c → ℝ} (hb : ∀ i ∈ S, LowShift (X.mγ / 2 / X.m) (b i)) :
    RestLimit X.m S (fun i => 1 / I * I ^ (graphThree i).c)
      (fun i ℓ => (graphThree i).changeKer X (noLoopRemainder D (dressedLineShare X D).1)
        (withLineShares D (a.shares X D).1 (a.shares X D).2) (a.line X D) 0 (lowPt X.m (b i) ℓ))
      fun ε p' p => groupRows S a.photon a.shares X D p' p ε :=
  restLimit_rows (y := graphThree) (fun i _ => rotates_three i) h (a.decays h D) hb
    (G := fun ε => a.photon { X with ε := ε } D) (fun _ hε => a.tensor_eq h hd hε.1) _ _

theorem metricRows_eq (S : Finset (Fin 121)) (X : Params) (D : Ct) :
    metricRows S X D = fun ε p' p => groupRows S metricPhoton metricShares X D p' p ε := by
  funext ε p' p μ
  ext α β
  simp only [metricRows, markedRows, raisedRows, groupRows, Matrix.add_apply, Matrix.of_apply,
    Finset.sum_add_distrib, mul_add]

/-- **The metric rows** over any set of the 121 graphs, in particular over the 71 graphs
`counterGraphs`. -/
theorem limit_metricRows (h : Physical X) (hd : lower X D) (S : Finset (Fin 121))
    {b : ∀ i, Fin (graphThree i).c → ℝ} (hb : ∀ i ∈ S, LowShift (X.mγ / 2 / X.m) (b i)) :
    RestLimit X.m S (fun i => 1 / I * I ^ (graphThree i).c)
      (fun i ℓ => (graphThree i).changeKer X (noLoopRemainder D (dressedLineShare X D).1)
        (withLineShares D (metricShares X D).1 (metricShares X D).2)
          (.scalar (metricFun X D)) 0 (lowPt X.m (b i) ℓ))
      (metricRows S X D) :=
  metricRows_eq S X D ▸ limit_three .metric h hd S hb

/-- The metric rows have a differentiable limit near rest. -/
theorem smooth_metricRows (h : Physical X) (hd : lower X D) (S : Finset (Fin 121)) :
    SmoothVertex X.m (metricRows S X D) := by
  obtain ⟨b, hb⟩ := exists_shifts h graphThree
  exact (limit_metricRows h hd S fun i _ => hb i).smooth

/-- **The longitudinal rows** over all 121 graphs. -/
theorem limit_longRows (h : Physical X) (hd : lower X D)
    {b : ∀ i, Fin (graphThree i).c → ℝ} (hb : ∀ i, LowShift (X.mγ / 2 / X.m) (b i)) :
    RestLimit X.m Finset.univ (fun i => 1 / I * I ^ (graphThree i).c)
      (fun i ℓ => (graphThree i).changeKer X (noLoopRemainder D (dressedLineShare X D).1)
        (withLineShares D (longShares X D).1 (longShares X D).2)
          ⟨fun _ _ => 0, gaugeFun X D⟩ 0 (lowPt X.m (b i) ℓ))
      fun ε p' p => longRows X D p' p ε :=
  limit_three .long h hd Finset.univ fun i _ => hb i

/-- The longitudinal rows have a differentiable limit near rest. -/
theorem smooth_longRows (h : Physical X) (hd : lower X D) :
    SmoothVertex X.m fun ε p' p => longRows X D p' p ε := by
  obtain ⟨b, hb⟩ := exists_shifts h graphThree
  exact (limit_longRows h hd hb).smooth

/-- **The vertex graphs of order `e⁵`**, with the counterterms `E` in the graphs with a marked
photon and `U` in the graphs with a raised counterterm. -/
theorem limit_two (a : Part) (h : Physical X) (hd : lower X D) (E U : Ct) (S : Finset (Fin 11))
    {b : ∀ i, Fin (graphTwo i).c → ℝ} (hb : ∀ i ∈ S, LowShift (X.mγ / 2 / X.m) (b i)) :
    RestLimit X.m S (fun i => 1 / I * I ^ (graphTwo i).c)
      (fun i ℓ => (graphTwo i).changeKer X E U (a.line X D) 0 (lowPt X.m (b i) ℓ))
      fun ε => rowsValue graphTwo S { X with ε := ε } E U (a.photon { X with ε := ε } D) :=
  restLimit_rows (fun i _ => rotates_two i) h (a.decays h D) hb
    (G := fun ε => a.photon { X with ε := ε } D) (fun _ hε => a.tensor_eq h hd hε.1) E U

/-- **The self-energy graphs of order `e⁴`**, with the counterterms `E` in the graphs with a marked
photon and `U` in the graphs with a raised counterterm. The index of the external photon does not
occur. -/
theorem limit_self (a : Part) (h : Physical X) (hd : lower X D) (E U : Ct) (S : Finset (Fin 5))
    {b : ∀ i, Fin (graphSelf i).c → ℝ} (hb : ∀ i ∈ S, LowShift (X.mγ / 2 / X.m) (b i)) :
    RestLimit X.m S (fun i => 1 / I * I ^ (graphSelf i).c)
      (fun i ℓ => (graphSelf i).changeKer X E U (a.line X D) 0 (lowPt X.m (b i) ℓ))
      fun ε => rowsValue graphSelf S { X with ε := ε } E U (a.photon { X with ε := ε } D) :=
  restLimit_rows (fun i _ => rotates_self i) h (a.decays h D) hb
    (G := fun ε => a.photon { X with ε := ε } D) (fun _ hε => a.tensor_eq h hd hε.1) E U

end Limits

/-! ### The readings of the shares -/

section Readings

open QED.FourLoop.Shares (Selection SelfReading ChargeReading)
open QED.GradedProof.GEx2 (shellFun)
open QED.PowerCounting (massProj sameSpin_iff projector_norm)

variable {F : Type} [Fintype F] [DecidableEq F] {ι : Type*} {L : ι → ℕ} {m : ℝ} {S : Finset ι}
  {z : ι → ℂ} {K : ∀ i, (Fin (L i) → Fin 4 → ℝ) → VertexFun} {Y : ℝ → VertexFun}
  {P : Params} {Φ : Lepton.Flavors F} {D : Graded.Counterterms F} {f : F}

/-- **Value and slope of a selected self-energy.** If the selected self-energy is `Y` at equal
external momenta, its value and its slope at the shell are the sums of rotated integrals. -/
theorem RestLimit.selfReading (h : RestLimit m S z K Y) (hm : 0 < m) (hf : Φ.mass f = m)
    {Sel : Selection 1 0} {s a : ℝ} (hr : SelfReading P Φ D Sel f s a) (μ : Id)
    (hY : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (p : Fin 4 → ℝ) (α β : Id),
      Graded.selfEnergySelPart { P with ε := ε } Φ D Sel f 3 p α β = Y ε p p μ α β) :
    (s : ℂ) = ∑ i ∈ S, z i * ∫ ℓ, shellPart (fun p => K i ℓ p p μ) (-m) ∧
      (a : ℂ) = ∑ i ∈ S, z i * ∫ ℓ, deriv (shellPart fun p => K i ℓ p p μ) (-m) := by
  subst hf
  set M := Φ.mass f
  obtain ⟨r, hr0, A, B, hl, hv, hd⟩ := hr
  obtain ⟨-, h1, h2⟩ := h.shell μ
  have hdot (z : ℝ) : Minkowski.dot (restMomentum (-z)) (restMomentum (-z)) = -z ^ 2 := by
    simp [Minkowski.dot_eq, restMomentum]
    ring
  have hc : Continuous fun z : ℝ => (pairY (restMomentum (-z)) (restMomentum (-z)) : Ext) := by
    have h0 : Continuous fun z : ℝ => restMomentum (-z) := by
      refine continuous_pi fun ν => ?_
      fin_cases ν <;> simp [restMomentum] <;> fun_prop
    refine continuous_pi fun s => ?_
    fin_cases s <;> exact h0
  have hn : ∀ᶠ x : ℝ in 𝓝 (-M), shellPart (fun p => total S z K p p μ) x = shellFun A B M x := by
    have h3 : Tendsto (fun z : ℝ => (pairY (restMomentum (-z)) (restMomentum (-z)) : Ext))
        (𝓝 (-M)) (𝓝 (rest M)) := by
      simpa [rest] using hc.tendsto (-M)
    have h4 : ∀ᶠ z : ℝ in 𝓝 (-M), -(M + r) ^ 2 < -z ^ 2 :=
      continuousAt_const.eventually_lt (by fun_prop) (by nlinarith)
    filter_upwards [h3.eventually h.near, h4] with x h5 h6
    refine shellPart_eq ?_
    ext α β
    have h7 := hl (restMomentum (-x)) (by rwa [hdot]) α β
    rw [hdot] at h7
    refine tendsto_nhds_unique (h5.2 μ α β) (h7.congr' ?_)
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε using hY ε hε _ α β
  constructor
  · rw [← h1, hn.self_of_nhds, ← hv]
    simp only [shellFun, neg_sq]
    rfl
  · exact hd.unique (h2.congr_of_eventuallyEq (hn.mono fun z hz => hz.symm))

/-- The charge of a vertex function of mass `m` at rest: the coefficient of the time component of
the current between the projections onto the mass shell. -/
noncomputable def restCharge (m : ℝ) (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  trace (massProj m (restMomentum m) * V 0 * massProj m (restMomentum m)) / (8 * (m : ℂ) ^ 2)

theorem restCharge_sum (m : ℝ) (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : restCharge m V =
    ∑ s, ∑ t, ((massProj m (restMomentum m) * massProj m (restMomentum m)) t s /
      (8 * (m : ℂ) ^ 2)) * V 0 s t := by
  rw [restCharge, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  simp only [trace, diag_apply, Matrix.mul_apply (M := V 0), Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

/-- The charge at rest of the limit goes under the integrals. -/
theorem RestLimit.charge (h : RestLimit m S z K Y) :
    (∀ i ∈ S, Integrable fun ℓ => restCharge m (K i ℓ (restMomentum m) (restMomentum m))) ∧
      restCharge m (total S z K (restMomentum m) (restMomentum m)) =
        ∑ i ∈ S, z i * ∫ ℓ, restCharge m (K i ℓ (restMomentum m) (restMomentum m)) := by
  have h0 : ∀ i ∈ S, ∀ μ s t, Integrable fun ℓ =>
      K i ℓ (restMomentum m) (restMomentum m) μ s t := h.near.self_of_nhds.1
  simp only [restCharge_sum]
  refine ⟨fun i hi => integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ =>
    (h0 i hi 0 s t).const_mul _, ?_⟩
  set N := massProj m (restMomentum m) * massProj m (restMomentum m)
  have h1 (i) (hi : i ∈ S) : ∫ ℓ, ∑ s, ∑ t, (N t s / (8 * (m : ℂ) ^ 2)) *
      K i ℓ (restMomentum m) (restMomentum m) 0 s t = ∑ s, ∑ t, (N t s / (8 * (m : ℂ) ^ 2)) *
        ∫ ℓ, K i ℓ (restMomentum m) (restMomentum m) 0 s t := by
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ =>
      (h0 i hi 0 s t).const_mul _]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_finsetSum _ fun t _ => (h0 i hi 0 s t).const_mul _]
    exact Finset.sum_congr rfl fun t _ => integral_const_mul _ _
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i hi => congrArg (z i * ·) (h1 i hi).symm)
  simp only [total, Matrix.of_apply, Finset.mul_sum]
  refine ((Finset.sum_congr rfl fun s _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => by ring

/-- **The charge of a selected vertex.** If the selected vertex is `Y` at rest, its charge at zero
momentum transfer is the sum of rotated integrals. -/
theorem RestLimit.chargeReading (h : RestLimit m S z K Y) (hm : 0 < m) (hf : Φ.mass f = m)
    {Sel : Selection 1 1} {c : ℝ} (hr : ChargeReading P Φ D Sel f c)
    (hY : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (p : Fin 4 → ℝ) (μ : Id),
      Graded.familyVertex { P with ε := ε } { Φ with openLine := f } D Sel 7 p p μ = Y ε p p μ) :
    (c : ℂ) = ∑ i ∈ S, z i * ∫ ℓ, restCharge m (K i ℓ (restMomentum m) (restMomentum m)) := by
  subst hf
  set M := Φ.mass f
  have hd : Minkowski.dot (restMomentum M) (restMomentum M) = -M ^ 2 := by
    simp [Minkowski.dot_eq, restMomentum]
    ring
  have hp : 0 < restMomentum M 0 := by simpa [restMomentum] using hm
  set T := total S z K (restMomentum M) (restMomentum M) with hT
  have hl : EntryLim Y (restMomentum M) (restMomentum M) T := h.near.self_of_nhds.2
  have key := (sameSpin_iff hm hd hd (X := T 0) (Y := (c : ℂ) • gamma 0)).2 fun u w hu hw => by
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
    refine tendsto_nhds_unique (f := fun ε => w ⬝ᵥ (Y ε (restMomentum M) (restMomentum M) 0 *ᵥ u))
      (l := 𝓝[>] 0) ?_ ?_
    · simp only [mulVec, dotProduct]
      exact tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun j _ =>
        (hl 0 i j).mul_const (u j)).const_mul (w i)
    · refine (hr (restMomentum M) hd hp 0 u w hu hw).congr' ?_
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
      rw [hY ε hε]
  rw [← h.charge.2, ← hT, restCharge]
  have h1 : trace (massProj M (restMomentum M) * T 0 * massProj M (restMomentum M)) =
      c * (8 * (M : ℂ) ^ 2) := by
    refine (congrArg trace key).trans ?_
    rw [mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
    exact congrArg _ (projector_norm M)
  have hM : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hm.ne'
  rw [h1, mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hM))]

end Readings

end QED.FourLoop.SetThree

end
