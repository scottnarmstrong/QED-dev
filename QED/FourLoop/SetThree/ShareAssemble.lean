/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.ShareHalves
public import QED.FourLoop.SetThree.RowsShares
public import QED.FourLoop.SetThree.CounterVertexLimit
import QED.TwoLoop.ClassLimitVP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The level-two share of group III from its two halves

`levelTwo_of_halves`: for physical parameters and counterterms renormalized on shell, the readings
`MetricHalf X D` and `LongHalf X D` imply `LevelTwoFormula X D`.

* `lineProd_add`: an open line is additive in the matrix of one vertex.
* `varied_split`: near the pair of external momenta at rest, the first-order change of a graph of
  `graphSelf` or `graphTwo` is the sum of its metric and its longitudinal part.
* `ShellReading.unique`, `ShellReading.of_onShell`, `RestReading.of_charge`: the on-shell conditions
  and the charge condition of the share give the readings zero.
-/

@[expose] public section

open Complex Filter Topology Matrix Set
open QED.WickModel QED.OrderNine QED.Dirac
open QED.Graded (IsOnShellSelAt IsChargeNormalizedSelAt familyVertex selfEnergySelPart)
open QED.ChainPilot.Mixed (Id Duo light)
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.RepsIntBB (cv dotC_cv)
open QED.ChainProof.SetEFixed (VertexFun)
open QED.ChainProof.SetECtLine (lineProd)
open QED.GradedProof.X1D (pairY)
open QED.TwoLoop (jointEnergyFirstIntegral jointEnergyFirstIntegrable)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.FourLoop.Rows QED.FourLoop.Link
open QED.FourLoop.Shares (withLineShares selfThree vertexThree)

namespace QED.FourLoop.Rows

/-! ### Linearity of a graph -/

/-- An open line is additive in the matrix of the vertex `j`. -/
theorem lineProd_add : ∀ {n : ℕ} (j : Fin (n + 1))
    {G A B : Fin (n + 1) → Matrix (Fin 4) (Fin 4) ℂ} (E : Fin n → Matrix (Fin 4) (Fin 4) ℂ),
    G j = A j + B j → (∀ i, i ≠ j → A i = G i ∧ B i = G i) →
      lineProd n G E = lineProd n A E + lineProd n B E
  | 0, j, G, A, B, E, h, _ => by
    obtain rfl : j = 0 := Fin.ext (by omega)
    exact h
  | n + 1, j, G, A, B, E, h, h' => by
    rw [lineProd, lineProd, lineProd]
    induction j using Fin.cases with
    | zero =>
      have ea : (fun i : Fin (n + 1) => A i.succ) = fun i => G i.succ :=
        funext fun i => (h' _ (Fin.succ_ne_zero i)).1
      have eb : (fun i : Fin (n + 1) => B i.succ) = fun i => G i.succ :=
        funext fun i => (h' _ (Fin.succ_ne_zero i)).2
      rw [ea, eb, h, mul_add]
    | succ j =>
      rw [lineProd_add j (A := fun i => A i.succ) (B := fun i => B i.succ) _ h fun i hi =>
        h' _ fun e => hi (Fin.succ_injective _ e), (h' 0 (Fin.succ_ne_zero j).symm).1,
        (h' 0 (Fin.succ_ne_zero j).symm).2, add_mul, add_mul]

namespace LineGraph

variable (x : LineGraph)

/-- All counterterms have level `0`, and there is at most one. -/
def Plain : Prop :=
  (∀ i, (x.step i).isCt = true → (x.step i).level = 0) ∧
    ∀ j ∈ x.ctSites, ∀ i, i ≠ j → (x.step i).isCt = false

instance : Decidable x.Plain := by unfold Plain; infer_instance

variable {x} {P : Params} {E D U V W : Ct}

private theorem vertex_zero {c : ℕ} {s : Step c} (hs : s.isCt = true → s.level = 0)
    (h : E.d₁ electron 0 = D.d₁ electron 0 ∧ E.d₂ electron 0 = D.d₂ electron 0 ∧
      E.dm electron 0 = D.dm electron 0) (l : Option (Fin c × Fin 2) → Id) (k : Momentum) :
    vertex P E l k s = vertex P D l k s := by
  cases s with
  | gauge a => rfl
  | current n a =>
    obtain rfl : n = 0 := hs rfl
    simp only [vertex, h.1]
  | kinetic n =>
    obtain rfl : n = 0 := hs rfl
    simp only [vertex, h.2.1, h.2.2]

private theorem vertex_gauge {c : ℕ} {s : Step c} (hs : s.isCt = false)
    (l : Option (Fin c × Fin 2) → Id) (k : Momentum) :
    vertex P E l k s = vertex P D l k s := by
  cases s with
  | gauge a => rfl
  | current n a => cases hs
  | kinetic n => cases hs

private theorem vertex_raise {c : ℕ} {s : Step c} (hc : s.isCt = true) (hs : s.level = 0)
    (h : U.d₁ electron 1 = V.d₁ electron 1 + W.d₁ electron 1 ∧
      U.d₂ electron 1 = V.d₂ electron 1 + W.d₂ electron 1 ∧
      U.dm electron 1 = V.dm electron 1 + W.dm electron 1)
    (l : Option (Fin c × Fin 2) → Id) (k : Momentum) :
    vertex P U l k s.raise = vertex P V l k s.raise + vertex P W l k s.raise := by
  cases s with
  | gauge a => cases hc
  | current n a =>
    obtain rfl : n = 0 := hs
    simp only [Step.raise, vertex, h.1, ← add_smul]
    congr 1
    push_cast
    ring
  | kinetic n =>
    obtain rfl : n = 0 := hs
    simp only [Step.raise, vertex, h.2.1, h.2.2, TwoLoop.Insertion.fermionCtMatrix, ← smul_add]
    congr 1
    push_cast
    module

/-- The integrand reads only the counterterms of level `0`. -/
theorem Plain.integrand (hx : x.Plain)
    (h : E.d₁ electron 0 = D.d₁ electron 0 ∧ E.d₂ electron 0 = D.d₂ electron 0 ∧
      E.dm electron 0 = D.dm electron 0) (G : Fin x.c → Momentum → Id → Id → ℂ)
    (p' p : Momentum) (μ : Id) : x.integrand P E G p' p μ = x.integrand P D G p' p μ := by
  funext ℓ
  simp only [LineGraph.integrand, word]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 2
  exact funext fun i => vertex_zero (hx.1 i) h _ _

/-- The graph with the raised counterterm is additive in the counterterms of level `1`. -/
theorem Plain.integrand_raise (hx : x.Plain) {j : Fin (x.m + 1)} (hj : j ∈ x.ctSites)
    (h : U.d₁ electron 1 = V.d₁ electron 1 + W.d₁ electron 1 ∧
      U.d₂ electron 1 = V.d₂ electron 1 + W.d₂ electron 1 ∧
      U.dm electron 1 = V.dm electron 1 + W.dm electron 1)
    (G : Fin x.c → Momentum → Id → Id → ℂ) (p' p : Momentum) (μ : Id) (ℓ : Fin x.c → Momentum) :
    (x.raise j).integrand P U G p' p μ ℓ =
      (x.raise j).integrand P V G p' p μ ℓ + (x.raise j).integrand P W G p' p μ ℓ := by
  have hc : (x.step j).isCt = true := (Finset.mem_filter.1 hj).2
  simp only [LineGraph.integrand, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  refine lineProd_add j _ ?_ fun i hi => ?_
  · have e : (x.raise j).step j = (x.step j).raise := Function.update_self _ _ _
    simp only [e]
    exact vertex_raise hc (hx.1 j hc) h _ _
  · have e : (x.raise j).step i = x.step i := Function.update_of_ne hi _ _
    simp only [e]
    exact ⟨vertex_gauge (hx.2 j hj i hi) _ _, vertex_gauge (hx.2 j hj i hi) _ _⟩

private theorem prod_onPhoton (k : Fin x.c) (G : Momentum → Id → Id → ℂ) (ℓ : Fin x.c → Momentum)
    (d : Fin x.c → Duo) : ∏ i, x.onPhoton P k G i (ℓ i) (d i).1 (d i).2 =
      G (ℓ k) (d k).1 (d k).2 * ∏ i ∈ Finset.univ.erase k, light P (ℓ i) (d i).1 (d i).2 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  congr 1
  · simp only [onPhoton, Function.update_self]
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp only [onPhoton, Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- The integrand is additive in the function of one photon. -/
theorem integrand_photon (k : Fin x.c) {G H K : Momentum → Id → Id → ℂ}
    (h : ∀ q a b, G q a b = H q a b + K q a b) (p' p : Momentum) (μ : Id)
    (ℓ : Fin x.c → Momentum) : x.integrand P E (x.onPhoton P k G) p' p μ ℓ =
      x.integrand P E (x.onPhoton P k H) p' p μ ℓ +
        x.integrand P E (x.onPhoton P k K) p' p μ ℓ := by
  simp only [LineGraph.integrand, ← smul_add, ← Finset.sum_add_distrib, prod_onPhoton, h, add_mul,
    add_smul]

end LineGraph

theorem plain_self : ∀ i, (graphSelf i).Plain := by decide +kernel

theorem plain_two : ∀ i, (graphTwo i).Plain := by decide +kernel

end QED.FourLoop.Rows

namespace QED.FourLoop.SetThree

variable {X : Params} {D : Ct}

/-! ### The change of a graph is the sum of its two parts -/

/-- The longitudinal photon as a photon function. -/
private noncomputable def longLine (X : Params) (D : Ct) : PhotonFun :=
  ⟨fun _ _ => 0, fun ε s => I * (photC X ε s ^ 2 * transC X D ε s)⟩

private theorem longLine_tensor (X : Params) (D : Ct) (ε : ℝ) (q : Momentum) (a b : Id) :
    longPhoton { X with ε := ε } D q a b = (longLine X D).tensor ε (cv q) a b := by
  have hl (a : Id) : lowerC (cv q) a = (Minkowski.lower q a : ℂ) := by
    simp [lowerC, cv, Minkowski.lower]
  rw [longPhoton, PhotonFun.tensor, dotC_cv, hl, hl]
  simp only [longLine]
  change I * photC X ε _ ^ 2 * transC X D ε _ * _ = _
  ring

private theorem longLine_decays (h : Physical X) (D : Ct) :
    (longLine X D).Decays ((X.mγ / 2) ^ 2) :=
  PhotonFun.decays_long ((fast_gauge h D).const_mul _)

/-- The energy-first integrals of a graph with `A` on one photon exist near rest. -/
private theorem integrable_marked (h : Physical X) {x : LineGraph} (hx : x.Fit) (E : Ct)
    {G : ℝ → Momentum → Id → Id → ℂ} {A : PhotonFun} (hA : A.Decays ((X.mγ / 2) ^ 2))
    (hG : ∀ ε q a b, G ε q a b = A.tensor ε (cv q) a b) (k : Fin x.c) :
    ∀ᶠ y in 𝓝 (rest X.m), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ μ s t, jointEnergyFirstIntegrable x.c fun ℓ =>
      x.integrand { X with ε := ε } E (x.onPhoton { X with ε := ε } k (G ε)) (y 0) (y 1) μ ℓ
        s t := by
  have hγ : 0 < X.mγ / 2 := half_pos h.hγ
  have hB (i : Fin x.c) : (Function.update (fun _ => PhotonFun.scalar (lightFun X)) k A i).Decays
      ((X.mγ / 2) ^ 2) := by
    rcases eq_or_ne i k with rfl | hi
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hi]
      exact decays_light h
  filter_upwards [x.integrable_low hx h.hm hγ hB E] with y hy ε hε μ s t
  have e : x.onPhoton { X with ε := ε } k (G ε) = fun i q a b =>
      (Function.update (fun _ => PhotonFun.scalar (lightFun X)) k A i).tensor ε (cv q) a b := by
    funext i q a b
    rcases eq_or_ne i k with rfl | hi
    · simp only [LineGraph.onPhoton, Function.update_self, hG]
    · simp only [LineGraph.onPhoton, Function.update_of_ne hi, light_tensor]
  rw [e]
  simpa only [LineGraph.ker_real] using hy ε hε μ s t

private theorem integrable_light (h : Physical X) {x : LineGraph} (hx : x.Fit) (E : Ct) :
    ∀ᶠ y in 𝓝 (rest X.m), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ μ s t, jointEnergyFirstIntegrable x.c fun ℓ =>
      x.integrand { X with ε := ε } E (fun _ => light { X with ε := ε }) (y 0) (y 1) μ ℓ s t := by
  filter_upwards [x.integrable_low hx h.hm (half_pos h.hγ)
    (A := fun _ => PhotonFun.scalar (lightFun X)) (fun _ => decays_light h) E] with y hy ε hε μ s t
  have e : (fun _ : Fin x.c => light { X with ε := ε }) = fun _ q a b =>
      (PhotonFun.scalar (lightFun X)).tensor ε (cv q) a b := by
    funext i q a b
    rw [light_tensor]
  rw [e]
  simpa only [LineGraph.ker_real] using hy ε hε μ s t

/-- The level-`1` counterterms are the sum of the metric and the longitudinal part. -/
private theorem level_split (X : Params) (D : Ct) :
    let E := withLineShares D (dressedLineShare X D).1 (dressedLineShare X D).2
    E.d₁ electron 1 = (metricLevel X D).d₁ electron 1 + (longLevel X D).d₁ electron 1 ∧
      E.d₂ electron 1 = (metricLevel X D).d₂ electron 1 + (longLevel X D).d₂ electron 1 ∧
      E.dm electron 1 = (metricLevel X D).dm electron 1 + (longLevel X D).dm electron 1 := by
  simp [metricLevel, longLevel, metricShares, withLineShares, Graded.Counterterms.withLevel]

/-- **The first-order change of a graph is the sum of the metric and the longitudinal part**, near
the pair of external momenta at rest and for `0 < ε ≤ 1`. -/
theorem varied_split (h : Physical X) (hd : lower X D) {x : LineGraph} (hx : x.Fit)
    (hp : x.Plain) :
    let E := withLineShares D (dressedLineShare X D).1 (dressedLineShare X D).2
    ∀ᶠ y in 𝓝 (rest X.m), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ μ s t,
      x.varied { X with ε := ε } E E D (y 0) (y 1) (s, t, μ) =
        change x { X with ε := ε } D (metricLevel X D) (metricPhoton { X with ε := ε } D)
            (y 0) (y 1) μ s t +
          change x { X with ε := ε } D (longLevel X D) (longPhoton { X with ε := ε } D)
            (y 0) (y 1) μ s t := by
  intro E
  have hz : E.d₁ electron 0 = D.d₁ electron 0 ∧ E.d₂ electron 0 = D.d₂ electron 0 ∧
      E.dm electron 0 = D.dm electron 0 := by
    simp [E, withLineShares, Graded.Counterterms.withLevel]
  have m1 := eventually_all.2 fun k => integrable_marked h hx D
    (G := fun ε => metricPhoton { X with ε := ε } D) (decays_metric h D)
    (fun ε q a b => metric_tensor X D ε q a b) k
  have m2 := eventually_all.2 fun k => integrable_marked h hx D
    (G := fun ε => longPhoton { X with ε := ε } D) (longLine_decays h D)
    (fun ε q a b => longLine_tensor X D ε q a b) k
  have r1 := eventually_all.2 fun j => integrable_light h (hx.raise j) (metricLevel X D)
  have r2 := eventually_all.2 fun j => integrable_light h (hx.raise j) (longLevel X D)
  filter_upwards [m1, m2, r1, r2] with y a1 a2 b1 b2 ε hε μ s t
  have h' : Physical { X with ε := ε } :=
    ⟨⟨h.he, h.hm, h.hγ, h.hΛ, h.h₁, h.h₂, h.ha, h.hb⟩, h.hL, h.ht⟩
  have hs (q : Momentum) (a b : Id) := renormalizedPhoton_split (P := { X with ε := ε }) h'
    (show lower { X with ε := ε } D from hd) hε.1 q a b
  have e1 (k : Fin x.c) : x.marked { X with ε := ε } E D (y 0) (y 1) (s, t, μ) k =
      x.value { X with ε := ε } D (x.onPhoton { X with ε := ε } k
          (metricPhoton { X with ε := ε } D)) (y 0) (y 1) (s, t, μ) +
        x.value { X with ε := ε } D (x.onPhoton { X with ε := ε } k
          (longPhoton { X with ε := ε } D)) (y 0) (y 1) (s, t, μ) := by
    refine Eq.trans ?_ (TwoLoop.ClassLimit.jointEnergyFirstIntegral_add (a1 k ε hε μ s t)
      (a2 k ε hε μ s t))
    rw [LineGraph.marked, LineGraph.value]
    congr 1
    funext ℓ
    rw [hp.integrand hz, x.integrand_photon k hs]
    rfl
  have e2 (j : Fin (x.m + 1)) (hj : j ∈ x.ctSites) :
      x.lifted { X with ε := ε } E (y 0) (y 1) (s, t, μ) j =
        (x.raise j).value { X with ε := ε } (metricLevel X D) (fun _ => light { X with ε := ε })
            (y 0) (y 1) (s, t, μ) +
          (x.raise j).value { X with ε := ε } (longLevel X D) (fun _ => light { X with ε := ε })
            (y 0) (y 1) (s, t, μ) := by
    refine Eq.trans ?_ (TwoLoop.ClassLimit.jointEnergyFirstIntegral_add (b1 j ε hε μ s t)
      (b2 j ε hε μ s t))
    rw [LineGraph.lifted, LineGraph.value]
    congr 1
    funext ℓ
    exact congrFun (congrFun (hp.integrand_raise hj (level_split X D) _ _ _ _ ℓ) s) t
  simp only [LineGraph.varied, change, Matrix.of_apply, e1, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl e2, Finset.sum_add_distrib]
  ring

/-! ### Readings of the total -/

/-- The readings are determined by the self-energy at small `ε`. -/
theorem ShellReading.unique {m : ℝ} {S T : ℝ → Momentum → Matrix Id Id ℂ} {s a s' a' : ℂ}
    (h : ShellReading m S s a) (h' : ShellReading m T s' a')
    (he : ∀ᶠ z in 𝓝 (-m), ∀ᶠ ε in 𝓝[>] (0 : ℝ), S ε (restMomentum (-z)) = T ε (restMomentum (-z))) :
    s = s' ∧ a = a' := by
  obtain ⟨f, h1, h2, h3⟩ := h
  obtain ⟨g, k1, k2, k3⟩ := h'
  have hfg : f =ᶠ[𝓝 (-m)] g := by
    filter_upwards [h1, k1, he] with z hf hg hz
    refine tendsto_nhds_unique (hf.congr' ?_) hg
    filter_upwards [hz] with ε hε
    simp only [shellPart, hε]
  exact ⟨h2.symm.trans (hfg.self_of_nhds.trans k2), h3.unique (k3.congr_of_eventuallyEq hfg)⟩

theorem RestReading.unique {m : ℝ} {V W : ℝ → VertexFun} {c c' : ℂ} (h : RestReading m V c)
    (h' : RestReading m W c') (he : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      V ε (restMomentum m) (restMomentum m) 0 = W ε (restMomentum m) (restMomentum m) 0) :
    c = c' := by
  refine tendsto_nhds_unique (h.congr' ?_) h'
  filter_upwards [he] with ε hε
  simp only [hε]

private theorem dot_rest (m : ℝ) : Minkowski.dot (restMomentum m) (restMomentum m) = -m ^ 2 := by
  rw [Minkowski.dot_eq]
  simp [restMomentum]
  ring

/-- The on-shell conditions are the readings zero. -/
theorem ShellReading.of_onShell {E : Ct} (h : 0 < X.m)
    (hS : IsOnShellSelAt X (electronFlavors X) E selfThree electron 3) :
    ShellReading X.m (fun ε p => selfEnergySelPart { X with ε := ε } (electronFlavors X) E
      selfThree electron 3 p) 0 0 := by
  obtain ⟨r, hr, A, B, hl, hv, hd⟩ := hS
  change ∀ p : Fin 4 → ℝ, -(X.m + r) ^ 2 < _ → _ at hl
  change A (-X.m ^ 2) * ((-X.m : ℝ) : ℂ) + B (-X.m ^ 2) * X.m = 0 at hv
  change HasDerivAt (fun z : ℝ => A (-z ^ 2) * (z : ℂ) + B (-z ^ 2) * X.m) 0 (-X.m) at hd
  refine ⟨fun z => A (-z ^ 2) * (z : ℂ) + B (-z ^ 2) * X.m, ?_, by simpa using hv, hd⟩
  have hn : ∀ᶠ z : ℝ in 𝓝 (-X.m), z ^ 2 < (X.m + r) ^ 2 := by
    have hc : Continuous fun z : ℝ => z ^ 2 := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simp only [neg_sq]; nlinarith)
  filter_upwards [hn] with z hz
  have hq : Minkowski.dot (restMomentum (-z)) (restMomentum (-z)) = -z ^ 2 := by
    rw [dot_rest, neg_sq]
  have hp := hl (restMomentum (-z)) (by rw [hq]; linarith)
  rw [hq] at hp
  have e := shellPart_eq (m := X.m) (a := A) (b := B) (z := z)
    (T := fun _ => A (-z ^ 2) • slash (restMomentum (-z)) +
      (B (-z ^ 2) * X.m) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) rfl
  rw [QED.GradedProof.GEx2.shellFun] at e
  rw [← e]
  simp only [shellPart_sum]
  exact tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun t _ => (hp t s).const_mul _

private theorem projector_mul (V : Matrix (Fin 4) (Fin 4) ℂ) : ((1 + gamma 0) * V).trace =
    1 / 2 * ∑ i, (1 + gamma 0) i ⬝ᵥ (V *ᵥ fun j => (1 + gamma 0) j i) := by
  have h : (1 + gamma 0) * (1 + gamma 0) = (2 : ℂ) • (1 + gamma 0) := by
    have : gamma 0 * gamma 0 = 1 := QED.ThreeLoopE.SetETrace.Check.gamma_zero_sq
    rw [add_mul, one_mul, mul_add, mul_one, this]
    module
  have h2 : ((1 + gamma 0) * V).trace = 1 / 2 * ((1 + gamma 0) * V * (1 + gamma 0)).trace := by
    rw [trace_mul_comm ((1 + gamma 0) * V), ← mul_assoc, h, smul_mul_assoc, trace_smul,
      smul_eq_mul]
    ring
  rw [h2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_assoc]
  rfl

/-- The charge condition is the reading zero. -/
theorem RestReading.of_charge {E : Ct} (h : 0 < X.m)
    (hV : IsChargeNormalizedSelAt X (electronFlavors X) E vertexThree electron 3) :
    RestReading X.m (fun ε => familyVertex { X with ε := ε } (electronFlavors X) E vertexThree 7)
      0 := by
  have hs : slash (restMomentum X.m) = (-(X.m : ℂ)) • gamma 0 := by
    simp [slash, restMomentum, Minkowski.lower, Fin.sum_univ_four, Minkowski.metric]
  have hg : gamma 0 * gamma 0 = 1 := QED.ThreeLoopE.SetETrace.Check.gamma_zero_sq
  have h1 : slash (restMomentum X.m) * (1 + gamma 0) = -((X.m : ℂ) • (1 + gamma 0)) := by
    rw [hs, smul_mul_assoc, mul_add, mul_one, hg]
    module
  have h2 : (1 + gamma 0) * slash (restMomentum X.m) = -((X.m : ℂ) • (1 + gamma 0)) := by
    rw [hs, mul_smul_comm, add_mul, one_mul, hg]
    module
  have key (i : Fin 4) := hV (restMomentum X.m) (dot_rest X.m) (by simpa [restMomentum] using h) 0
    (fun j => (1 + gamma 0) j i) ((1 + gamma 0) i)
    (funext fun j => congrFun (congrFun h1 j) i) (congrFun h2 i)
  have := (tendsto_finsetSum Finset.univ fun i _ => key i).const_mul (1 / 2 : ℂ) |>.div_const 4
  simp only [Finset.sum_const_zero, mul_zero, zero_div] at this
  refine this.congr fun ε => ?_
  rw [projector_mul]
  rfl

/-! ### The assembly -/

private theorem eventually_unit : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 :=
  Ioc_mem_nhdsGT one_pos

/-- **The level-two share from its two halves.** -/
theorem levelTwo_of_halves (h : Physical X) (hd : lower X D) (hM : MetricHalf X D)
    (hL : LongHalf X D) : LevelTwoFormula X D := by
  obtain ⟨-, hS, hV⟩ := (isDressedLineShareOnShell_iff h hd _).2 rfl
  unfold LevelTwoFormula
  intro σ
  have hm : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.2 h.hm.ne'
  have he : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 h.he
  have hs := (((ShellReading.tree X.m ((X.e ^ 6 * σ.2.1 : ℝ) : ℂ) ((X.e ^ 6 * σ.2.2 : ℝ) : ℂ)).add
    hM.1).add hL.1).unique (ShellReading.of_onShell h.hm hS) (by
      have hc : Tendsto (fun z : ℝ => pairY (restMomentum (-z)) (restMomentum (-z))) (𝓝 (-X.m))
          (𝓝 (rest X.m)) := by
        have h0 : Continuous fun z : ℝ => pairY (restMomentum (-z)) (restMomentum (-z)) := by
          refine continuous_pi fun i => continuous_pi fun μ => ?_
          fin_cases i <;> fin_cases μ <;> simp [pairY, restMomentum] <;> fun_prop
        simpa only [neg_neg] using h0.tendsto (-X.m)
      filter_upwards [hc.eventually (eventually_all.2 fun i =>
        varied_split h hd (fit_self i) (plain_self i))] with z hz
      filter_upwards [eventually_unit] with ε hε
      ext s t
      refine Eq.trans ?_ (selfThree_eq_varied h hd hε.1 hε.2 _ _ _ s t).symm
      have hz' (i : Fin 5) := hz i ε hε 0 s t
      simp only [pairY, Matrix.cons_val_zero, Matrix.cons_val_one] at hz'
      simp only [hz', Finset.sum_add_distrib, selfChange, Matrix.add_apply, Matrix.neg_apply,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      push_cast
      ring)
  have hc := (((RestReading.tree X.m ((X.e ^ 7 * σ.1 : ℝ) : ℂ)).add hM.2).add hL.2).unique
    (RestReading.of_charge h.hm hV) (by
      have hz := (eventually_all.2 fun i =>
        varied_split h hd (fit_two i) (plain_two i)).self_of_nhds
      filter_upwards [eventually_unit] with ε hε
      ext s t
      refine Eq.trans ?_ (vertexThree_eq_varied h hd hε.1 hε.2 _ _ _ _ 0 s t).symm
      have hz' (i : Fin 11) := hz i ε hε 0 s t
      simp only [rest, pairY, Matrix.cons_val_zero, Matrix.cons_val_one] at hz'
      simp only [hz', Finset.sum_add_distrib, vertexChange, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sum_apply, smul_eq_mul]
      push_cast
      ring)
  obtain ⟨h1, h2⟩ := hs
  push_cast at h1 h2 hc
  have k2 : ((X.e ^ 6 * σ.2.1 : ℝ) : ℂ) =
      4 * (loopUnit X : ℂ) ^ 3 * chargeTwo (plainWeight X) (metricWeight X) +
        longShare X * onShellδ₂ X := by
    push_cast
    linear_combination -h2
  have k1 : ((X.e ^ 6 * σ.1 : ℝ) : ℂ) =
      4 * (loopUnit X : ℂ) ^ 3 * chargeTwo (plainWeight X) (metricWeight X) +
        longShare X * onShellδ₂ X := by
    push_cast
    refine mul_left_cancel₀ he ?_
    linear_combination hc
  refine ⟨mul_left_cancel₀ (pow_ne_zero 6 h.he) (ofReal_injective (k1.trans k2.symm)), k2, ?_⟩
  push_cast
  refine mul_left_cancel₀ hm ?_
  linear_combination -h1

end QED.FourLoop.SetThree

end
