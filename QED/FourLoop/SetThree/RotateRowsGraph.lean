/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RotateRows
public import QED.FourLoop.SetThree.CounterVertexLimit

/-!
# The first-order change of an open-line graph, for all graphs of group III

* `LineGraph.Rotates x`: the integral of the graph `x` can be rotated near rest, for all
  counterterms and all photon functions of the class `PhotonFun.Decays`. `Fit.rotates`: this holds
  for the graphs with one or two photons that have the property `Fit`; `rotates_three`: it holds for
  all 121 graphs of `graphThree`. For the 50 graphs with three photons `ker_bare` compares
  `LineGraph.ker` with `openKer` at complex momenta.
* `LineGraph.changeValue x P E U G`: the sum over the photons of `x`, of the graph with the function
  `G` on this photon and the regulated propagator on the others, with the counterterms `E`, plus the
  sum over the counterterms of `x`, of the graph with the level of this counterterm raised by one,
  with the counterterms `U`. `LineGraph.changeKer` is the integrand at complex momenta.
* `restLimit_rows`: for a finite set of graphs the limit `ε → 0⁺` of the sum of `changeValue` as a
  sum of rotated integrals of `changeKer`, one integral for each graph.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology Set
open QED.WickModel QED.OrderNine QED.Dirac
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo Ends light)
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.ChainProof.SetEFixed
open QED.ChainProof.SetECtProj QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtSmooth
open QED.ChainProof.SetECtLine (lineProd)
open QED.ThreeLoopE.SetETrace
open QED.TwoLoop.PauliZero (restMomentum)
open QED.TwoLoop (jointEnergyFirstIntegral jointEnergyFirstIntegrable)
open QED.ChainProof.SetEThree
open QED.FourLoop.Link QED.FourLoop.SetThree

namespace QED.FourLoop.Rows

namespace LineGraph

/-! ### The graphs with three photons at complex momenta -/

/-- **The integral of the graph can be rotated near rest**, for all counterterms and all photon
functions that decay, on the contour of `lowPt`. -/
def Rotates (x : LineGraph) : Prop :=
  ∀ {P : Params} {G : ℝ} {A : Fin x.c → PhotonFun} {β : Fin x.c → ℝ}, 0 < P.m →
    (∀ k, (A k).Decays (G ^ 2)) → LowShift (G / P.m) β → ∀ D,
      ∃ ρ > 0, VTurns P.m (-(P.m • β)) ρ (x.ker P D A)

theorem Fit.rotates {x : LineGraph} (h : x.Fit) : x.Rotates := fun hm hA hβ D =>
  h.vturns hm hA hβ D

private theorem passed_ext : ∀ f j i, (bareGraph f j).passed i none = decide (j.val < i.val) := by
  decide +kernel

private theorem under_row : ∀ f j (i : Fin 6) (c : Fin 3),
    openRow f j i c = if (bareGraph f j).under i c then -1 else 0 := by decide +kernel

private theorem order_ends : ∀ f c, seTracePhotonOrder f (ends f c).1 = c ∧
    seTracePhotonOrder f (ends f c).2 = c ∧ (ends f c).1 ≠ (ends f c).2 := by decide

private theorem lineProd_six (V : Fin 7 → Matrix Id Id ℂ) (N : Fin 6 → Matrix Id Id ℂ) (x y : ℂ) :
    lineProd 6 (fun i => x • V i) (fun i => y • N i) = (x ^ 7 * y ^ 6) • line13 V N := by
  change line13 (fun i => x • V i) (fun i => y • N i) = _
  simp only [line13, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

/-- The complex momentum of an electron line in the two notations. -/
theorem momentumC_bare (f : Fin 10) (j : Fin 5) (p' p : Fin 4 → ℝ) (w : Fin 3 → Fin 4 → ℂ)
    (i : Fin 6) : (bareGraph f j).momentumC p' p (-w) i =
      lc (openRow f j i) (openExt j i p' p) w := by
  have h : (bareGraph f j).momentumC p' p (-w) i =
      cv (if decide (j.val < i.val) then p' else p) +
        ∑ k : Fin 3, if (bareGraph f j).under i k then (-w) k else 0 := by
    rw [← passed_ext f j i]; rfl
  have h2 : (if decide (j.val < i.val) = true then p' else p) = openExt j i p' p := by
    unfold openExt
    by_cases h : i.val ≤ j.val
    · simp [h, not_lt.2 h]
    · simp [h, not_le.1 h]
  rw [h, h2, lc, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [under_row f j i c]
  split_ifs <;> simp

/-- The photon function without the factor `1 / i` of the rules. -/
noncomputable def bareLine (A : PhotonFun) : PhotonFun :=
  ⟨fun ε s => I * A.metric ε s, fun ε s => I * A.long ε s⟩

theorem decays_bareLine {g : ℝ} {A : PhotonFun} (h : A.Decays g) : (bareLine A).Decays g :=
  ⟨h.1.const_mul I, h.2.const_mul I⟩

theorem bareLine_tensor (A : PhotonFun) (ε : ℝ) (k : Fin 4 → ℂ) (a b : Id) :
    A.tensor ε (-k) a b = 1 / I * (bareLine A).tensor ε k a b := by
  have h1 : dotC (-k) (-k) = dotC k k := by simp [dotC]
  have h2 (a : Id) : lowerC (-k) a = -lowerC k a := by simp [lowerC]
  simp only [PhotonFun.tensor, bareLine, h1, h2]
  field_simp

/-- **The integrand of a graph with three photons** at complex momenta in the notation of
`openKer`. -/
theorem ker_bare (f : Fin 10) (j : Fin 5) (P : Params) (D : Ct) (A : Fin 3 → PhotonFun) (ε : ℝ)
    (p' p : Fin 4 → ℝ) (μ : Id) (w : Fin 3 → Fin 4 → ℂ) :
    (bareGraph f j).ker P D A ε (-w) p' p μ =
      openK P • openKer f j P.m (fun c => bareLine (A c)) ε w p' p μ := by
  have hw (d : Fin 3 → Duo) : (bareGraph f j).wordC P D ε p' p (-w) μ d =
      ((I * (P.e : ℂ)) ^ 7 * (1 / I) ^ 6) •
        openLine f j P.m ε (endIndex f d) w p' p μ := by
    rw [openLine, ← lineProd_six]
    unfold LineGraph.wordC
    change lineProd 6 _ _ = _
    congr 1
    · funext i
      change vertexC P D ((bareGraph f j).index μ d) _ (bareStep f j i) = _
      unfold bareStep openVertex
      by_cases h : i.val = j.val + 1
      · simp only [h, ite_true]; rfl
      · simp only [h, ite_false]
        unfold endIndex
        split_ifs with h1 <;> rfl
    · funext i
      exact congrArg (fun k => (1 / I : ℂ) • epC P.m ε k) (momentumC_bare f j p' p w i)
  have hg (d : Fin 3 → Duo) : ∏ c, (A c).tensor ε ((-w) c) (d c).1 (d c).2 =
      (1 / I) ^ 3 * openPhotons f (fun c => bareLine (A c)) ε (endIndex f d) w := by
    simp only [Pi.neg_apply, bareLine_tensor, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, openPhotons]
    congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    obtain ⟨h1, h2, h3⟩ := order_ends f c
    simp only [endIndex, h1, h2, ite_true, h3.symm, ite_false]
  unfold LineGraph.ker openKer
  change Mixed.norm 3 • ∑ d : Fin 3 → Duo, (∏ c, (A c).tensor ε ((-w) c) (d c).1 (d c).2) • _ = _
  simp only [hg, hw]
  rw [← Equiv.sum_comp (endEquiv f)]
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun d _ => ?_
  change _ = (openK P * openPhotons f _ ε (endIndex f d) w) • openLine f j P.m ε (endIndex f d)
    w p' p μ
  congr 1
  simp only [Mixed.norm, openK]
  ring

theorem rotates_bare (f : Fin 10) (j : Fin 5) : (bareGraph f j).Rotates := by
  intro P G A β hm hA hβ D
  have hs : Shifts P.m G (P.m • β) := Shifts.of_unit hm hβ
  obtain ⟨k, b, e, hf, hF⟩ := hs.flow (fun c => decays_bareLine (hA c)) f j
  refine ⟨_, hs.radius_pos, fun μ s t => ?_⟩
  have h1 := ((hF μ s t).turns hf hs.radius_pos).neg
  have h2 := Turns.sum (Finset.univ : Finset (Fin 1)) (fun _ => openK P) hs.radius_pos
    fun _ _ => h1
  have e : (fun (ε : ℝ) (y : Ext) (w : Fin 3 → Fin 4 → ℂ) =>
      (bareGraph f j).ker P D A ε w (y 0) (y 1) μ s t) = fun ε y w => ∑ _i : Fin 1, openK P *
        openKer f j P.m (fun c => bareLine (A c)) ε (-w) (y 0) (y 1) μ s t := by
    funext ε y w
    have := ker_bare f j P D A ε (y 0) (y 1) μ (-w)
    rw [neg_neg] at this
    rw [this]
    simp
  exact e ▸ h2

end LineGraph

open LineGraph

theorem graphThree_cases (i : Fin 121) :
    (graphThree i).Fit ∨ ∃ f j, graphThree i = bareGraph f j := by
  by_cases h : 50 ≤ i.val
  · exact .inl (fit_three i h)
  · refine .inr ⟨⟨i.val / 5, by omega⟩, ⟨i.val % 5, by omega⟩, ?_⟩
    rw [← graphThree_bare]
    congr 1
    ext
    simp only [bareIndex]
    omega

/-- **All 121 graphs of order `e⁷`** can be rotated near rest, also with a raised counterterm. -/
theorem rotates_three (i : Fin 121) : (graphThree i).Rotates ∧
    ∀ j ∈ (graphThree i).ctSites, ((graphThree i).raise j).Rotates := by
  rcases graphThree_cases i with h | ⟨f, j, h⟩
  · exact ⟨h.rotates, fun j _ => (h.raise j).rotates⟩
  · rw [h, bareGraph_ctSites]
    exact ⟨rotates_bare f j, fun _ h => absurd h (Finset.notMem_empty _)⟩

theorem rotates_two (i : Fin 11) : (graphTwo i).Rotates ∧
    ∀ j ∈ (graphTwo i).ctSites, ((graphTwo i).raise j).Rotates :=
  ⟨(fit_two i).rotates, fun j _ => ((fit_two i).raise j).rotates⟩

theorem rotates_self (i : Fin 5) : (graphSelf i).Rotates ∧
    ∀ j ∈ (graphSelf i).ctSites, ((graphSelf i).raise j).Rotates :=
  ⟨(fit_self i).rotates, fun j _ => ((fit_self i).raise j).rotates⟩

/-! ### The first-order change of a graph -/

/-- The regulated photon as a photon function. -/
noncomputable abbrev lightLine (X : Params) : PhotonFun := .scalar (lightFun X)

namespace LineGraph

variable (x : LineGraph)

/-- The photon functions with `B` on the photon `k` and the regulated photon on the others. -/
noncomputable def mark (X : Params) (B : PhotonFun) (k : Fin x.c) : Fin x.c → PhotonFun :=
  Function.update (fun _ => lightLine X) k B

/-- **The first-order change of the graph**: the sum over the photons, with the function `G` on one
photon and the counterterms `E`, and the sum over the counterterms, with the level of one
counterterm raised by one and the counterterms `U`. All other photons are regulated propagators. -/
noncomputable def changeValue (P : Params) (E U : Ct) (G : Momentum → Id → Id → ℂ)
    (p' p : Momentum) (t : Ends) : ℂ :=
  ∑ k, x.value P E (x.onPhoton P k G) p' p t +
    ∑ j ∈ x.ctSites, (x.raise j).value P U (fun _ => light P) p' p t

/-- The integrand of `changeValue` at complex photon momenta, for the photon function `B`. The
prescription is `ε`; the prescription in `X` is not used. -/
noncomputable def changeKer (X : Params) (E U : Ct) (B : PhotonFun) (ε : ℝ)
    (w : Fin x.c → Fin 4 → ℂ) : VertexFun := fun p' p μ =>
  ∑ k, x.ker X E (x.mark X B k) ε w p' p μ +
    ∑ j ∈ x.ctSites, (x.raise j).ker X U (fun _ => lightLine X) ε w p' p μ

variable {x} {X : Params} {E U : Ct} {B : PhotonFun}

theorem mark_tensor {G : Momentum → Id → Id → ℂ} {ε : ℝ}
    (hG : ∀ q a b, G q a b = B.tensor ε (cv q) a b) (k i : Fin x.c) (q : Momentum) (a b : Id) :
    x.onPhoton { X with ε := ε } k G i q a b = (x.mark X B k i).tensor ε (cv q) a b := by
  unfold onPhoton mark
  rcases eq_or_ne i k with rfl | h
  · simp only [Function.update_self, hG]
  · simp only [Function.update_of_ne h, light_tensor]

theorem changeValue_eq {G : Momentum → Id → Id → ℂ} {ε : ℝ}
    (hG : ∀ q a b, G q a b = B.tensor ε (cv q) a b) (p' p : Momentum) (μ α β : Id) :
    x.changeValue { X with ε := ε } E U G p' p (α, β, μ) =
      ∑ k, x.amp X E (x.mark X B k) ε p' p μ α β +
        ∑ j ∈ x.ctSites, (x.raise j).amp X U (fun _ => lightLine X) ε p' p μ α β := by
  unfold changeValue
  congr 1
  · exact Finset.sum_congr rfl fun k _ =>
      (x.amp_eq X E _ ε (fun i q a b => mark_tensor hG k i q a b) p' p (α, β, μ)).symm
  · exact Finset.sum_congr rfl fun j _ =>
      ((x.raise j).amp_eq X U _ ε (fun _ q a b => light_tensor X ε q a b) p' p (α, β, μ)).symm

theorem decays_mark (h : Physical X) (hB : B.Decays ((X.mγ / 2) ^ 2)) (k i : Fin x.c) :
    (x.mark X B k i).Decays ((X.mγ / 2) ^ 2) := by
  unfold mark
  rcases eq_or_ne i k with rfl | hi
  · rwa [Function.update_self]
  · rw [Function.update_of_ne hi]
    exact decays_light h

/-- The integrand of the first-order change can be rotated, and its energy-first integral is the sum
of those of the terms. -/
theorem change_rotates (hx : x.Rotates ∧ ∀ j ∈ x.ctSites, (x.raise j).Rotates) (h : Physical X)
    (hB : B.Decays ((X.mγ / 2) ^ 2)) {β : Fin x.c → ℝ} (hβ : LowShift (X.mγ / 2 / X.m) β)
    (E U : Ct) : ∃ ρ > 0, VTurns X.m (-(X.m • β)) ρ (x.changeKer X E U B) ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Metric.closedBall (rest X.m) ρ, ∀ μ s t,
        efi (x.changeKer X E U B) ε (y 0) (y 1) μ s t =
          ∑ k, x.amp X E (x.mark X B k) ε (y 0) (y 1) μ s t +
            ∑ j ∈ x.ctSites, (x.raise j).amp X U (fun _ => lightLine X) ε (y 0) (y 1) μ s t := by
  let K : Fin x.c ⊕ Fin (x.m + 1) → ℝ → (Fin x.c → Fin 4 → ℂ) → VertexFun :=
    Sum.elim (fun k => x.ker X E (x.mark X B k))
      fun j => (x.raise j).ker X U fun _ => lightLine X
  have hK : ∀ i ∈ (Finset.univ : Finset (Fin x.c)).disjSum x.ctSites,
      ∃ ρ > 0, VTurns X.m (-(X.m • β)) ρ (K i) := by
    intro i hi
    rcases Finset.mem_disjSum.1 hi with ⟨k, -, rfl⟩ | ⟨j, hj, rfl⟩
    · exact hx.1 h.hm (decays_mark h hB k) hβ E
    · exact hx.2 j hj h.hm (fun _ => decays_light h) hβ U
  obtain ⟨ρ, hρ, h1⟩ := exists_common _ hK
  obtain ⟨h2, h3⟩ := VTurns.sum _ (fun _ => 1) hρ h1
  have e : (fun (ε : ℝ) (k : Fin x.c → Fin 4 → ℂ) (p' p : Fin 4 → ℝ) (μ : Fin 4) =>
      ∑ i ∈ (Finset.univ : Finset (Fin x.c)).disjSum x.ctSites, (1 : ℂ) • K i ε k p' p μ) =
        x.changeKer X E U B := by
    funext ε k p' p μ
    simp only [one_smul, Finset.sum_disjSum]
    rfl
  rw [e] at h2 h3
  refine ⟨ρ, hρ, h2, fun ε hε y hy μ s t => ?_⟩
  rw [h3 ε hε y hy]
  simp only [one_mul, Finset.sum_disjSum]
  rfl

end LineGraph

/-! ### Finite sets of graphs -/

section Rows

variable {ι : Type*}

/-- `1 / i` times the sum of the first-order changes of the graphs `y i`, `i ∈ S`. -/
noncomputable def rowsValue (y : ι → LineGraph) (S : Finset ι) (P : Params) (E U : Ct)
    (G : Momentum → Id → Id → ℂ) : VertexFun := fun p' p μ => Matrix.of fun α β =>
  (1 / I) * ∑ i ∈ S, (y i).changeValue P E U G p' p (α, β, μ)

variable {y : ι → LineGraph} {S : Finset ι} {X : Params} {B : PhotonFun}

/-- **The limit of a finite set of graphs near rest.** The marked photon has a function `G ε`
that is given by a photon function `B` of the class `PhotonFun.Decays`. The limit is a sum of
integrals over the contour `lowPt`, one for each graph. -/
theorem restLimit_rows
    (hy : ∀ i ∈ S, (y i).Rotates ∧ ∀ j ∈ (y i).ctSites, ((y i).raise j).Rotates)
    (h : Physical X) (hB : B.Decays ((X.mγ / 2) ^ 2)) {b : ∀ i, Fin (y i).c → ℝ}
    (hb : ∀ i ∈ S, LowShift (X.mγ / 2 / X.m) (b i)) {G : ℝ → Momentum → Id → Id → ℂ}
    (hG : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ q a b, G ε q a b = B.tensor ε (cv q) a b) (E U : Ct) :
    RestLimit X.m S (fun i => 1 / I * I ^ (y i).c)
      (fun i ℓ => (y i).changeKer X E U B 0 (lowPt X.m (b i) ℓ))
      fun ε => rowsValue y S { X with ε := ε } E U (G ε) := by
  have h1 (i) (hi : i ∈ S) := change_rotates (hy i hi) h hB (hb i hi) E U
  refine RestLimit.of_vturns (fun _ => 1 / I)
    (fun i hi => (h1 i hi).imp fun _ hρ => ⟨hρ.1, hρ.2.1⟩) ?_
  have h2 : ∀ᶠ y' : Ext in 𝓝 (rest X.m), ∀ i ∈ S, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ μ s t,
      efi ((y i).changeKer X E U B) ε (y' 0) (y' 1) μ s t =
        ∑ k, (y i).amp X E ((y i).mark X B k) ε (y' 0) (y' 1) μ s t +
          ∑ j ∈ (y i).ctSites,
            ((y i).raise j).amp X U (fun _ => lightLine X) ε (y' 0) (y' 1) μ s t := by
    refine (Finset.eventually_all S).2 fun i hi => ?_
    obtain ⟨ρ, hρ, -, h3⟩ := h1 i hi
    filter_upwards [Metric.closedBall_mem_nhds (rest X.m) hρ] with y' hy' ε hε using h3 ε hε y' hy'
  filter_upwards [h2] with y' h3 ε hε μ s t
  simp only [rowsValue, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by
    rw [changeValue_eq (hG ε hε), h3 i hi ε hε]

/-- Shifts of the contour for every graph. -/
theorem exists_shifts (h : Physical X) (y : ι → LineGraph) :
    ∃ b : ∀ i, Fin (y i).c → ℝ, ∀ i, LowShift (X.mγ / 2 / X.m) (b i) :=
  ⟨fun _ => (exists_lowShift (div_pos (half_pos h.hγ) h.hm)).choose,
    fun _ => (exists_lowShift (div_pos (half_pos h.hγ) h.hm)).choose_spec⟩

end Rows

end QED.FourLoop.Rows

end
