/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.AssemblyRows
public import QED.FourLoop.SetThree.RowsGroup
public import QED.FourLoop.SetThree.RotateRowsLimit
import QED.FourLoop.SetFour.LinkSplit

/-!
# The amplitude of group III is the sum of its metric and its longitudinal rows

`markedVertex_split`: for external momenta near the rest pair and `0 < ε ≤ 1`, the amplitude
`markedVertex` is the sum of the metric rows of the 50 graphs without counterterm, of those of the
71 graphs with counterterms, and of the longitudinal rows `longRows`.

By `markedVertex_eq_varied` the amplitude is the sum over the 121 graphs of their first-order
change. Two sums are taken apart:
* the renormalized photon is the sum of `metricPhoton` and `longPhoton` (`value_photon_add`);
* a graph is linear in its one raised counterterm, and the shares are the sums of `metricShares` and
  `longShares` (`value_raise_add`).
The energy-first integrals of the parts exist near rest, since the integrals can be rotated
(`Rotates.integrable`). For other external momenta the splitting is not claimed.
-/

@[expose] public section

open Complex Matrix Filter Topology Set
open QED.WickModel QED.OrderNine QED.Dirac
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo Ends light)
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.ChainProof.SetECtLine (lineProd)
open QED.TwoLoop (jointEnergyFirstIntegral jointEnergyFirstIntegrable)
open QED.ThreeLoop (noLoopRemainder)
open QED.FourLoop.Shares (withLineShares)
open QED.FourLoop.Ring (renormalizedPhoton)
open QED.FourLoop.Link QED.FourLoop.SetThree

namespace QED.FourLoop.Rows

/-! ### One vertex of an open line -/

/-- An open line is additive in one of its vertices. -/
theorem lineProd_split : ∀ (n : ℕ) (i : Fin (n + 1)) {V V₁ V₂ : Fin (n + 1) → Matrix Id Id ℂ}
    (E : Fin n → Matrix Id Id ℂ), V i = V₁ i + V₂ i → (∀ j ≠ i, V j = V₁ j ∧ V j = V₂ j) →
      lineProd n V E = lineProd n V₁ E + lineProd n V₂ E
  | 0, i, V, V₁, V₂, E, h, _ => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact h
  | n + 1, i, V, V₁, V₂, E, h, h' => by
    simp only [lineProd]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · have h1 : (fun j : Fin (n + 1) => V j.succ) = fun j => V₁ j.succ :=
        funext fun j => (h' _ (Fin.succ_ne_zero j)).1
      have h2 : (fun j : Fin (n + 1) => V j.succ) = fun j => V₂ j.succ :=
        funext fun j => (h' _ (Fin.succ_ne_zero j)).2
      rw [← h1, ← h2, h, Matrix.mul_add]
    · obtain ⟨h1, h2⟩ := h' 0 (Fin.succ_ne_zero k).symm
      rw [lineProd_split n k _ h fun j hj => h' _ fun e => hj (Fin.succ_injective _ e), ← h1, ← h2,
        Matrix.add_mul, Matrix.add_mul]

/-- The counterterms `U` are the sum of `U₁` and `U₂` at the levels `1` and `2` of the electron, and
the three agree at level `0`. -/
structure SplitCt (U U₁ U₂ : Ct) : Prop where
  low : (U.d₁ electron 0 = U₁.d₁ electron 0 ∧ U.d₁ electron 0 = U₂.d₁ electron 0) ∧
    (U.d₂ electron 0 = U₁.d₂ electron 0 ∧ U.d₂ electron 0 = U₂.d₂ electron 0) ∧
    U.dm electron 0 = U₁.dm electron 0 ∧ U.dm electron 0 = U₂.dm electron 0
  high : ∀ n, n = 1 ∨ n = 2 → U.d₁ electron n = U₁.d₁ electron n + U₂.d₁ electron n ∧
    U.d₂ electron n = U₁.d₂ electron n + U₂.d₂ electron n ∧
    U.dm electron n = U₁.dm electron n + U₂.dm electron n

namespace LineGraph

variable {c : ℕ} {P : Params} {U U₁ U₂ : Ct}

theorem vertex_low (h : SplitCt U U₁ U₂) (l : Option (Fin c × Fin 2) → Id) (k : Momentum)
    {s : Step c} (hs : s.isCt → s.level = 0) :
    vertex P U l k s = vertex P U₁ l k s ∧ vertex P U l k s = vertex P U₂ l k s := by
  obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, d, d'⟩ := h.low
  cases s with
  | gauge => exact ⟨rfl, rfl⟩
  | current n =>
    obtain rfl : n = 0 := hs rfl
    exact ⟨by simp only [vertex, a], by simp only [vertex, a']⟩
  | kinetic n =>
    obtain rfl : n = 0 := hs rfl
    exact ⟨by simp only [vertex, b, d], by simp only [vertex, b', d']⟩

theorem vertex_split (h : SplitCt U U₁ U₂) (l : Option (Fin c × Fin 2) → Id) (k : Momentum)
    {s : Step c} (hs : s.isCt) (hl : s.level = 1 ∨ s.level = 2) :
    vertex P U l k s = vertex P U₁ l k s + vertex P U₂ l k s := by
  cases s with
  | gauge => exact absurd hs (by simp [Step.isCt])
  | current n =>
    obtain ⟨a, -, -⟩ := h.high n hl
    simp only [vertex, a]
    push_cast
    module
  | kinetic n =>
    obtain ⟨-, b, d⟩ := h.high n hl
    simp only [vertex, b, d, QED.TwoLoop.Insertion.fermionCtMatrix]
    push_cast
    module

variable (x : LineGraph) (p' p : Momentum)

/-- The integrand of a graph with one counterterm of level `1` or `2`, and with all others of level
`0`, is additive in the counterterms of the levels `1` and `2`. -/
theorem integrand_ct_add (h : SplitCt U U₁ U₂) {j : Fin (x.m + 1)} (hj : (x.step j).isCt)
    (hl : (x.step j).level = 1 ∨ (x.step j).level = 2)
    (h0 : ∀ i ≠ j, (x.step i).isCt → (x.step i).level = 0)
    (G : Fin x.c → Momentum → Id → Id → ℂ) (μ : Id) (ℓ : Fin x.c → Momentum) :
    x.integrand P U G p' p μ ℓ = x.integrand P U₁ G p' p μ ℓ + x.integrand P U₂ G p' p μ ℓ := by
  have hw (d : Fin x.c → Duo) :
      x.word P U p' p ℓ μ d = x.word P U₁ p' p ℓ μ d + x.word P U₂ p' p ℓ μ d :=
    lineProd_split x.m j _ (vertex_split h _ _ hj hl) fun i hi => vertex_low h _ _ (h0 i hi)
  simp only [integrand, hw, smul_add, Finset.sum_add_distrib]

/-- The integrand is additive in the function of the marked photon. -/
theorem integrand_photon_add (D : Ct) (k : Fin x.c) {G G₁ G₂ : Momentum → Id → Id → ℂ}
    (hG : ∀ q a b, G q a b = G₁ q a b + G₂ q a b) (μ : Id) (ℓ : Fin x.c → Momentum) (a b : Id) :
    x.integrand P D (x.onPhoton P k G) p' p μ ℓ a b =
      x.integrand P D (x.onPhoton P k G₁) p' p μ ℓ a b +
        x.integrand P D (x.onPhoton P k G₂) p' p μ ℓ a b := by
  simp only [integrand_onPhoton, hG, mul_add, Finset.sum_add_distrib]

/-! ### The integrals of the parts -/

variable {x} {X : Params}

/-- **The energy-first integral of a graph exists near rest**, for photon functions that decay. -/
theorem Rotates.integrable (hx : x.Rotates) (h : Physical X) {A : Fin x.c → PhotonFun}
    (hA : ∀ k, (A k).Decays ((X.mγ / 2) ^ 2)) (E : Ct) :
    ∀ᶠ y : Ext in 𝓝 (rest X.m), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ G : Fin x.c → Momentum → Id → Id → ℂ,
      (∀ k q a b, G k q a b = (A k).tensor ε (cv q) a b) → ∀ t : Ends,
        jointEnergyFirstIntegrable x.c fun ℓ =>
          x.integrand { X with ε := ε } E G (y 0) (y 1) t.2.2 ℓ t.1 t.2.1 := by
  obtain ⟨β, hβ⟩ := exists_lowShift (n := x.c) (div_pos (half_pos h.hγ) h.hm)
  obtain ⟨ρ, hρ, hv⟩ := hx h.hm hA hβ E
  filter_upwards [Metric.closedBall_mem_nhds (rest X.m) hρ] with y hy ε hε G hG t
  obtain rfl : G = fun k q a b => (A k).tensor ε (cv q) a b := by
    funext k q a b
    exact hG k q a b
  have := (hv t.2.2 t.1 t.2.1).exist ε hε y hy
  simpa only [ker_real] using this

end LineGraph

open LineGraph

variable {X : Params} {D : Ct}

/-- **The renormalized photon on one line**: near rest the graph is the sum of the graphs with the
metric and with the longitudinal part. -/
theorem value_photon_add {x : LineGraph} (hx : x.Rotates) (h : Physical X) (hd : lower X D)
    (E : Ct) (k : Fin x.c) :
    ∀ᶠ y : Ext in 𝓝 (rest X.m), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t : Ends,
      x.marked { X with ε := ε } E D (y 0) (y 1) t k =
        x.value { X with ε := ε } E (x.onPhoton { X with ε := ε } k
          (metricPhoton { X with ε := ε } D)) (y 0) (y 1) t +
        x.value { X with ε := ε } E (x.onPhoton { X with ε := ε } k
          (longPhoton { X with ε := ε } D)) (y 0) (y 1) t := by
  filter_upwards [hx.integrable h (decays_mark h (decays_metric h D) k) E,
    hx.integrable h (decays_mark h (Part.long.decays h D) k) E] with y h1 h2 ε hε t
  have k1 := h1 ε hε _ (fun i q a b => mark_tensor (metric_tensor X D ε) k i q a b) t
  have k2 := h2 ε hε _ (fun i q a b => mark_tensor (long_tensor X D ε) k i q a b) t
  unfold LineGraph.marked LineGraph.value
  rw [← QED.TwoLoop.ClassLimit.jointEnergyFirstIntegral_add k1 k2]
  refine congrArg _ (funext fun ℓ => ?_)
  have hd' : lower { X with ε := ε } D := hd
  exact x.integrand_photon_add _ _ E k
    (fun q a b => renormalizedPhoton_split (physical_eps h ε) hd' hε.1 q a b) _ _ _ _

/-- The raised counterterms of the 121 graphs have level `1` or `2`, and the other counterterms of
the graph have level `0`. -/
theorem three_levels : ∀ i, ∀ j ∈ (graphThree i).ctSites,
    (((graphThree i).raise j).step j).isCt ∧
    ((((graphThree i).raise j).step j).level = 1 ∨ (((graphThree i).raise j).step j).level = 2) ∧
      ∀ k ≠ j, (((graphThree i).raise j).step k).isCt →
        (((graphThree i).raise j).step k).level = 0 := by
  decide +kernel

/-- **The raised counterterm of a graph**: near rest the value is additive in the counterterms of
the levels `1` and `2`. -/
theorem value_raise_add (h : Physical X) {U U₁ U₂ : Ct} (hU : SplitCt U U₁ U₂) (i : Fin 121)
    {j : Fin ((graphThree i).m + 1)} (hj : j ∈ (graphThree i).ctSites) :
    ∀ᶠ y : Ext in 𝓝 (rest X.m), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t : Ends,
      (graphThree i).lifted { X with ε := ε } U (y 0) (y 1) t j =
        ((graphThree i).raise j).value { X with ε := ε } U₁
          (fun _ => light { X with ε := ε }) (y 0) (y 1) t +
        ((graphThree i).raise j).value { X with ε := ε } U₂
          (fun _ => light { X with ε := ε }) (y 0) (y 1) t := by
  have hx : ((graphThree i).raise j).Rotates := (rotates_three i).2 j hj
  obtain ⟨h1, h2, h3⟩ := three_levels i j hj
  filter_upwards [hx.integrable h (fun _ => decays_light h) U₁,
    hx.integrable h (fun _ => decays_light h) U₂] with y k1 k2 ε hε t
  have k1 := k1 ε hε _ (fun _ q a b => light_tensor X ε q a b) t
  have k2 := k2 ε hε _ (fun _ q a b => light_tensor X ε q a b) t
  unfold LineGraph.lifted LineGraph.value
  rw [← QED.TwoLoop.ClassLimit.jointEnergyFirstIntegral_add k1 k2]
  refine congrArg _ (funext fun ℓ => ?_)
  have := LineGraph.integrand_ct_add (P := { X with ε := ε }) _ (y 0) (y 1) hU h1 h2 h3
    (fun _ => light { X with ε := ε }) t.2.2 ℓ
  exact congrFun (congrFun this _) _

/-- The shares of group III are the sum of their metric and their longitudinal part. -/
theorem splitCt_shares (X : Params) (D : Ct) :
    SplitCt (withLineShares D (dressedLineShare X D).1 (dressedLineShare X D).2)
      (withLineShares D (metricShares X D).1 (metricShares X D).2)
      (withLineShares D (longShares X D).1 (longShares X D).2) := by
  refine ⟨?_, ?_⟩
  · simp [withLineShares, Graded.Counterterms.withLevel]
  · rintro n (rfl | rfl) <;>
      simp [withLineShares, Graded.Counterterms.withLevel, metricShares, longShares]

/-- The sums over the 121 graphs, with the first two parts divided into the graphs without and with
counterterms. -/
private theorem sum_parts {v a b c d : Fin 121 → ℂ} (h : ∀ i, v i = a i + b i + (c i + d i)) :
    (1 / I) * ∑ i, v i = (1 / I) * ∑ i ∈ bareGraphs, a i + (1 / I) * ∑ i ∈ bareGraphs, c i +
      ((1 / I) * ∑ i ∈ counterGraphs, a i + (1 / I) * ∑ i ∈ counterGraphs, c i) +
        (1 / I) * ∑ i, (b i + d i) := by
  have hu (f : Fin 121 → ℂ) : ∑ i, f i = ∑ i ∈ bareGraphs, f i + ∑ i ∈ counterGraphs, f i := by
    rw [bareGraphs_union.1, Finset.sum_union bareGraphs_union.2]
  simp only [h, Finset.sum_add_distrib, hu a, hu c]
  ring

/-- **The amplitude of group III near rest**: the metric rows of the 50 graphs without counterterm,
those of the 71 graphs with counterterms, and the longitudinal rows. -/
theorem markedVertex_split (h : Physical X) (hd : lower X D) :
    ∀ᶠ y : Ext in 𝓝 (rest X.m), ∀ ε ∈ Ioc (0 : ℝ) 1, markedVertex X D (y 0) (y 1) ε =
      metricBare X D (y 0) (y 1) ε + metricCounter X D (y 0) (y 1) ε +
        longRows X D (y 0) (y 1) ε := by
  have h1 := eventually_all.2 fun i : Fin 121 => eventually_all.2 fun k =>
    value_photon_add (rotates_three i).1 h hd (noLoopRemainder D (dressedLineShare X D).1) k
  have h2 := eventually_all.2 fun i : Fin 121 =>
    (Finset.eventually_all (graphThree i).ctSites).2 fun j hj =>
      value_raise_add h (splitCt_shares X D) i hj
  filter_upwards [h1, h2] with y h1 h2 ε hε
  funext μ
  ext α β
  refine (markedVertex_eq_varied h hd hε.1 hε.2 (y 0) (y 1) μ α β).trans (sum_parts fun i => ?_)
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (Finset.sum_congr rfl fun k _ => h1 i k ε hε (α, β, μ)).trans Finset.sum_add_distrib
  · exact (Finset.sum_congr rfl fun j hj => h2 i j hj ε hε (α, β, μ)).trans Finset.sum_add_distrib

end QED.FourLoop.Rows

end
