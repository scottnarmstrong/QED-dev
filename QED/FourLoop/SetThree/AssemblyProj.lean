/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.AssemblyRows
public import QED.FourLoop.SetThree.AssemblyBare
public import QED.FourLoop.SetThree.AssemblyGraph
public import QED.FourLoop.SetThree.ValueAll

/-!
# The value of the graphs of group III without counterterm

* `linkProj_add`, `linkProj_const_mul`: the soft Pauli projection is linear on functions that are
  differentiable at the rest pair.
* `HasRestValue.add_value`, `const_mul`, `sum`, `congr_near`: the same for the values
  `HasRestValue`.
* `hasRestValue_bare`: **the value of the metric rows of the 50 graphs without counterterm**. The
  photon with the vacuum polarization is each of the three photons in turn. The factor in front of
  the integrals is the one in `CounterFormula`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology
open QED.WickModel (Params)
open QED.OrderNine QED.Dirac
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.DimReg.DilVal (orth)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id light)
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.SetEFixed (VertexFun EntryLim)
open QED.ChainProof.SetECtSmooth (SmoothVertex)
open QED.ChainProof.SetECtNumLink (linkProj LinkDiff axis)
open QED.ChainProof.SetECtProj QED.ChainProof.SetEThree
open QED.ChainProof.SetECrossDom (bareRho)
open QED.ThreeLoopE
open QED.FourLoop.Link QED.FourLoop.Rows
open QED.ThreeLoop (noLoopRemainder)

namespace QED.FourLoop.SetThree

/-! ### The projection is linear -/

section Linear

variable {m : ℝ} {A B : VertexFun}

/-- The numbers from which the soft Pauli projection is computed: the entries at rest and the
derivatives in the transfer, times `m`. -/
private noncomputable def restJet (m : ℝ) (A : VertexFun) : ProjIx → ℂ := Sum.elim
  (fun k => A (restMomentum m) (restMomentum m) k.1 k.2.1 k.2.2)
  fun k => m * deriv (fun t : ℝ => A (restMomentum m + (t / 2) • axis k.1)
    (restMomentum m - (t / 2) • axis k.1) k.2.1 k.2.2.1 k.2.2.2) 0

private theorem linkProj_eq_jet : linkProj m A = seLin (restJet m A) :=
  linkProj_eq_seLin (fun _ _ _ => rfl) fun _ _ _ _ => rfl

private theorem differentiableAt_curve (hA : LinkDiff m A) (a : Fin 3) (μ i j : Fin 4) :
    DifferentiableAt ℝ (fun t : ℝ => A (restMomentum m + (t / 2) • axis a)
      (restMomentum m - (t / 2) • axis a) μ i j) 0 := by
  have hc : DifferentiableAt ℝ (fun t : ℝ => (restMomentum m + (t / 2) • axis a,
      restMomentum m - (t / 2) • axis a)) 0 := by fun_prop
  refine DifferentiableAt.comp (g := fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => A x.1 x.2 μ i j)
    (0 : ℝ) ?_ hc
  simpa using hA μ i j

/-- The soft Pauli projection of a sum. -/
theorem linkProj_add (hA : LinkDiff m A) (hB : LinkDiff m B) :
    linkProj m (fun p' p μ => A p' p μ + B p' p μ) = linkProj m A + linkProj m B := by
  rw [linkProj_eq_jet, linkProj_eq_jet, linkProj_eq_jet, ← map_add]
  congr 1
  funext k
  rcases k with ⟨μ, i, j⟩ | ⟨a, μ, i, j⟩
  · rfl
  · simp only [restJet, Sum.elim_inr, Pi.add_apply, Matrix.add_apply]
    rw [← mul_add]
    exact congrArg _
      (deriv_fun_add (differentiableAt_curve hA a μ i j) (differentiableAt_curve hB a μ i j))

/-- The soft Pauli projection of a multiple. -/
theorem linkProj_const_mul (hA : LinkDiff m A) (c : ℂ) :
    linkProj m (fun p' p μ => c • A p' p μ) = c * linkProj m A := by
  rw [linkProj_eq_jet, linkProj_eq_jet, ← smul_eq_mul, ← map_smul]
  congr 1
  funext k
  rcases k with ⟨μ, i, j⟩ | ⟨a, μ, i, j⟩
  · rfl
  · simp only [restJet, Sum.elim_inr, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    exact congrArg _ (deriv_const_mul c (differentiableAt_curve hA a μ i j))

theorem linkProj_zero : linkProj m (fun _ _ _ => 0) = 0 := by
  have h : LinkDiff m fun _ _ _ => 0 := fun _ _ _ => differentiableAt_const _
  have := linkProj_const_mul h 0
  simpa using this

end Linear

namespace HasRestValue

variable {X : Params} {Y Z : ℝ → VertexFun} {v w : ℂ}

theorem add_value (h : HasRestValue X Y v) (h' : HasRestValue X Z w) :
    HasRestValue X (fun ε p' p μ => Y ε p' p μ + Z ε p' p μ) (v + w) := by
  obtain ⟨V, hV, hL, rfl⟩ := h
  obtain ⟨W, hW, hM, rfl⟩ := h'
  refine ⟨fun p' p μ => V p' p μ + W p' p μ, fun μ i j => (hV μ i j).add (hW μ i j), ?_, ?_⟩
  · filter_upwards [hL, hM] with x h1 h2 μ i j using (h1 μ i j).add (h2 μ i j)
  · rw [linkProj_add hV hW, mul_add]

theorem const_mul (h : HasRestValue X Y v) (c : ℂ) :
    HasRestValue X (fun ε p' p μ => c • Y ε p' p μ) (c * v) := by
  obtain ⟨V, hV, hL, rfl⟩ := h
  refine ⟨fun p' p μ => c • V p' p μ, fun μ i j => (hV μ i j).const_mul c, ?_, ?_⟩
  · filter_upwards [hL] with x h1 μ i j using (h1 μ i j).const_mul c
  · rw [linkProj_const_mul hV]
    ring

theorem zero : HasRestValue X (fun _ _ _ _ => 0) 0 :=
  ⟨fun _ _ _ => 0, fun _ _ _ => differentiableAt_const _,
    .of_forall fun _ _ _ _ => tendsto_const_nhds, by rw [linkProj_zero, mul_zero]⟩

theorem sum {ι : Type*} (s : Finset ι) {Y : ι → ℝ → VertexFun} {v : ι → ℂ}
    (h : ∀ i ∈ s, HasRestValue X (Y i) (v i)) :
    HasRestValue X (fun ε p' p μ => ∑ i ∈ s, Y i ε p' p μ) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add_value
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Two functions that agree for small `ε > 0` have the same value. -/
theorem congr_near (h : HasRestValue X Y v) (e : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Y ε = Z ε) :
    HasRestValue X Z v := by
  obtain ⟨V, hV, hL, hv⟩ := h
  refine ⟨V, hV, ?_, hv⟩
  filter_upwards [hL] with x h1 μ i j
  exact (h1 μ i j).congr' (e.mono fun ε hε => by rw [hε])

end HasRestValue

/-! ### The graphs without counterterm -/

variable {X : Params} {D : Ct}

/-- A sum over the 50 graphs without counterterm is a sum over the ten families and their five
graphs. -/
theorem sum_bareGraphs (g : Fin 121 → ℂ) :
    ∑ x ∈ bareGraphs, g x = ∑ f : Fin 10, ∑ j : Fin 5, g (bareIndex f j) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij (fun a _ => bareIndex a.1 a.2) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨f, j⟩ -
    simp only [bareGraphs, Finset.mem_filter, Finset.mem_univ, true_and, bareIndex]
    omega
  · rintro ⟨f, j⟩ - ⟨f', j'⟩ - h
    simp only [bareIndex, Fin.mk.injEq] at h
    ext <;> simp only <;> omega
  · intro x hx
    simp only [bareGraphs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨(⟨x.val / 5, by omega⟩, ⟨x.val % 5, by omega⟩), Finset.mem_univ _, ?_⟩
    ext
    simp only [bareIndex]
    omega

/-- The photons of a graph without counterterm, with the metric part of the renormalized photon on
the photon `i`. -/
theorem onPhoton_metric (X : Params) (D : Ct) (ε : ℝ) (f : Fin 10) (j : Fin 5) (i c : Fin 3)
    (k : Momentum) (a b : Id) :
    (bareGraph f j).onPhoton { X with ε } i (metricPhoton { X with ε } D) c (-k) a b =
      1 / I * (PhotonFun.scalar (metricLine X D i c)).tensor ε (cv k) a b := by
  have hk : (Minkowski.dot (-k) (-k) : ℂ) = dotC (cv k) (cv k) := by
    rw [QED.TwoLoop.CountertermMirror.dot_neg_neg, dotC_cv]
  have h1 (s : ℂ) : photC { X with ε } ε s = photC X ε s := rfl
  have h2 (s : ℂ) : gainC { X with ε } D ε s = gainC X D ε s := rfl
  by_cases hc : c = i
  · subst hc
    simp only [LineGraph.onPhoton, Function.update_self, metricPhoton, light_eq, metricLine,
      PhotonFun.tensor, PhotonFun.scalar, ite_true, hk, h1, h2]
    ring
  · simp only [LineGraph.onPhoton, Function.update_of_ne hc, light_eq, metricLine,
      PhotonFun.tensor, PhotonFun.scalar, hc, ite_false, hk, h1]
    ring

/-- The marked rows of the graphs without counterterm, as rotated graphs. -/
theorem markedRows_bare (X : Params) (D E : Ct) (ε : ℝ) :
    markedRows bareGraphs X D E ε = fun p' p μ => ∑ f, ∑ i, ∑ j, (1 / I * openK X) •
      openAmp f j X.m (fun c => .scalar (metricLine X D i c)) ε p' p μ := by
  funext p' p μ
  ext α β
  have key (f : Fin 10) (j : Fin 5) (i : Fin 3) := value_bare f j { X with ε } E
    (fun c => .scalar (metricLine X D i c)) (onPhoton_metric X D ε f j i) p' p α β μ
  have hg (f : Fin 10) (j : Fin 5) := congrArg (fun g : LineGraph => ∑ k, g.value { X with ε } E
    (g.onPhoton { X with ε } k (metricPhoton { X with ε } D)) p' p (α, β, μ)) (graphThree_bare f j)
  simp only [markedRows, Matrix.of_apply, sum_bareGraphs, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (congrArg (1 / I * ·) (hg f j)).trans ((Finset.mul_sum _ _ _).trans ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (congrArg (1 / I * ·) (key f j i)).trans (mul_assoc _ _ _).symm

theorem raisedRows_bare (X : Params) (E : Ct) (ε : ℝ) :
    raisedRows bareGraphs X E ε = fun _ _ _ => 0 := by
  funext p' p μ
  ext α β
  have hg (f : Fin 10) (j : Fin 5) := congrArg (fun g : LineGraph => ∑ i ∈ g.ctSites,
    (g.raise i).value { X with ε } E (fun _ => light { X with ε }) p' p (α, β, μ))
      (graphThree_bare f j)
  simp only [bareGraph_ctSites, Finset.sum_empty] at hg
  simp only [raisedRows, Matrix.of_apply, sum_bareGraphs, hg, Finset.sum_const_zero, mul_zero,
    Matrix.zero_apply]

/-- The factors of a graph without counterterm. -/
theorem bare_factor (he : X.e ≠ 0) (x : ℂ) :
    I * (X.e : ℂ)⁻¹ * (1 / I * openK X * (I ^ 3 * ((X.e ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
      ((Real.pi : ℂ) ^ 6 / 48 * x))) =
        I * (4 * loopUnit X) * (loopUnit X : ℂ) ^ 3 / 48 * x := by
  have h1 : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 he
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := bare_constant he x
  have hc : 256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 8 h2)) (pow_ne_zero 8 h1)
  refine mul_left_cancel₀ hc (Eq.trans ?_ ((congrArg (I * ·) h).trans ?_))
  · ring
  · simp only [loopUnit]
    push_cast
    field_simp
    ring

/-- **The value of the metric rows of the 50 graphs without counterterm**: the integral of the ten
densities `bareRho 4 f`, for each of the three photons with the vacuum polarization. -/
theorem hasRestValue_bare (h : Physical X) (hd : lower X D) :
    HasRestValue X (metricRows bareGraphs X D)
      (I * (4 * loopUnit X) * (loopUnit X : ℂ) ^ 3 / 48 * ∑ f, ∑ i, ∫ a in orth (Fin 3),
        (photonRegulator Finset.univ (lineWeight X i ∘ photonNames f) a : ℂ) * bareRho 4 f a) := by
  have h1 (f : Fin 10) (i : Fin 3) : HasRestValue X (fun ε p' p μ => ∑ j, (1 / I * openK X) •
      openAmp f j X.m (fun c => .scalar (metricLine X D i c)) ε p' p μ)
      (I * (4 * loopUnit X) * (loopUnit X : ℂ) ^ 3 / 48 * ∫ a in orth (Fin 3),
        (photonRegulator Finset.univ (lineWeight X i ∘ photonNames f) a : ℂ) * bareRho 4 f a) := by
    have hs (j : Fin 5) := smooth_open (f := f) (j := j) h.hm (half_pos h.hγ)
      (A := fun c => .scalar (metricLine X D i c)) fun c =>
        PhotonFun.decays_scalar (fast_metricLine h D i c)
    choose V hV hL using fun j => (hs j).exists_linkDiff
    have hv := (bare_value h hd (familyValue f) i hL).2
    have k := HasRestValue.sum (X := X) Finset.univ fun j _ =>
      HasRestValue.const_mul (X := X) ⟨V j, hV j, hL j, rfl⟩ (1 / I * openK X)
    convert k using 1
    rw [← bare_factor h.he, ← hv, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 := HasRestValue.sum Finset.univ fun f _ => HasRestValue.sum Finset.univ fun i _ => h1 f i
  simp only [Finset.mul_sum]
  refine h2.congr_near (.of_forall fun ε => ?_)
  funext p' p μ
  rw [metricRows, markedRows_bare, raisedRows_bare, add_zero]

end QED.FourLoop.SetThree

end
