/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.LevelLongVertex
public import QED.FourLoop.SetThree.WardVertex

/-!
# The limit of the first-order change of a graph as an integral over the contour

* `plainLoop`: the regulated photon of `X` on the contour with the energy offset `-(m β)`, as the
  photon of one loop.
* `matInt_pairs`, `matInt_one`: an integral over two photon momenta with the momentum of one of
  them last, and an integral over one momentum.
* `changeInt`: the sum of the rotated integrals of the first-order change of a graph with the
  longitudinal photon. `change_limit`: it is the limit `ε → 0⁺` near rest.
* `changeInt_two`, `changeInt_one`: the same for an explicit graph with two photons, and with one
  photon and one counterterm.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology
open QED.WickModel QED.OrderNine QED.Dirac
open QED.ChainPilot
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.FourLoop.Rows QED.FourLoop.Link

namespace QED.FourLoop.SetThree.Ward

variable {X : Params} {β : ℝ}

/-! ### The photon of one loop -/

/-- The regulated photon on the contour, with the counterterms of level `0` of `E`. -/
noncomputable def plainLoop (h : Physical X) (hs : Small X β) (E : Ct) : Loop₁ Duo where
  m := X.m
  b₀ := X.m * (1 - β / 2)
  d := -(X.m * β)
  D y := plainPhi X 0 (dotC (turn (-(X.m * β)) y) (turn (-(X.m * β)) y))
  c i := loopFactor X * (Minkowski.metric i.1 i.2 : ℂ)
  A i := gamma i.2
  B i := gamma i.1
  d₁ := ct₁ X E 0
  dm := ctₘ X E 0
  nonneg := (lineField h hs).nonneg
  lt := (lineField h hs).lt
  tame := (lineField h hs).tame

theorem plain_loop (h : Physical X) (hs : Small X β) {E : Ct} (hE : ct₁ X E 0 = ct₂ X E 0) :
    Plain (plainLoop h hs E) X E :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, hE, rfl⟩

/-! ### Integrals over one and two momenta -/

/-- An integral over two momenta, the momentum `j` last. -/
theorem integral_at2 (j : Fin 2) {F : (Fin 2 → Pt) → ℂ} (hF : Integrable F) :
    (∀ᵐ z, Integrable fun y => F (at2 j z y)) ∧ Integrable (fun z => ∫ y, F (at2 j z y)) ∧
      ∫ ℓ, F ℓ = ∫ z, ∫ y, F (at2 j z y) := by
  have mp := (volume_preserving_finTwoArrow Pt).symm
  have he := (MeasurableEquiv.finTwoArrow (α := Pt)).symm.measurableEmbedding
  have hi := (mp.integrable_comp_emb he).mpr hF
  have h0 (a b : Pt) : (MeasurableEquiv.finTwoArrow (α := Pt)).symm (a, b) = at2 0 a b :=
    funext fun i => by fin_cases i <;> rfl
  have h1 (a b : Pt) : (MeasurableEquiv.finTwoArrow (α := Pt)).symm (a, b) = at2 1 b a :=
    funext fun i => by fin_cases i <;> rfl
  rw [← mp.integral_comp he]
  fin_cases j
  · have := hi.prod_right_ae
    simp only [Function.comp_apply, h0] at this
    have h3 := hi.integral_prod_left
    simp only [Function.comp_apply, h0] at h3
    have h4 := integral_prod _ hi
    simp only [Function.comp_apply, h0] at h4
    exact ⟨this, h3, Eq.trans (integral_congr_ae (.of_forall fun x => congrArg F (h0 x.1 x.2))) h4⟩
  · have := hi.prod_left_ae
    simp only [Function.comp_apply, h1] at this
    have h3 := hi.integral_prod_right
    simp only [Function.comp_apply, h1] at h3
    have h4 := integral_prod_symm _ hi
    simp only [Function.comp_apply, h1] at h4
    exact ⟨this, h3, Eq.trans (integral_congr_ae (.of_forall fun x => congrArg F (h1 x.1 x.2))) h4⟩

/-- A finite sum of integrals over two momenta, in each of which one momentum is integrated last. -/
theorem matInt_pairs {J : Type*} [Fintype J] (j : J → Fin 2) {F : J → (Fin 2 → Pt) → Mat}
    (hF : ∀ a, MatIntegrable volume (F a)) :
    (∀ᵐ z, MatIntegrable volume fun y => ∑ a, F a (at2 (j a) z y)) ∧
      MatIntegrable volume (fun z => matInt volume fun y => ∑ a, F a (at2 (j a) z y)) ∧
      ∑ a, matInt volume (F a) =
        matInt volume fun z => matInt volume fun y => ∑ a, F a (at2 (j a) z y) := by
  have h (a s t) := integral_at2 (j a) (hF a s t)
  have h1 : ∀ᵐ z : Pt, ∀ a s t, Integrable fun y => F a (at2 (j a) z y) s t :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun s => ae_all_iff.2 fun t => (h a s t).1
  have h2 (s t) : (fun z => ∑ a, ∫ y, F a (at2 (j a) z y) s t) =ᵐ[volume]
      fun z => ∫ y, (∑ a, F a (at2 (j a) z y)) s t := by
    filter_upwards [h1] with z hz
    simp only [Matrix.sum_apply]
    exact (integral_finsetSum _ fun a _ => hz a s t).symm
  have h3 (s t) : Integrable fun z => ∑ a, ∫ y, F a (at2 (j a) z y) s t :=
    integrable_finsetSum _ fun a _ => (h a s t).2.1
  refine ⟨h1.mono fun z hz s t => ?_, fun s t => (h3 s t).congr (h2 s t),
    Matrix.ext fun s t => ?_⟩
  · simp only [Matrix.sum_apply]
    exact integrable_finsetSum _ fun a _ => hz a s t
  · refine Eq.trans ?_ (integral_congr_ae (h2 s t))
    rw [integral_finsetSum _ fun a _ => (h a s t).2.1]
    simp only [Matrix.sum_apply]
    exact Finset.sum_congr rfl fun a _ => (h a s t).2.2

/-- An integral over one momentum. -/
theorem matInt_one {F : (Fin 1 → Pt) → Mat} (hF : MatIntegrable volume F) :
    MatIntegrable volume (fun z => F fun _ => z) ∧
      matInt volume F = matInt volume fun z => F fun _ => z := by
  have mp := (volume_preserving_funUnique (Fin 1) Pt).symm
  have he := (MeasurableEquiv.funUnique (Fin 1) Pt).symm.measurableEmbedding
  exact ⟨fun s t => (mp.integrable_comp_emb he).mpr (hF s t),
    Matrix.ext fun s t => (mp.integral_comp he fun ℓ => F ℓ s t).symm⟩

/-! ### The limit of a graph -/

section Limit

/-- The integrand of a graph on the contour with the energy offset `-(m β)`. -/
noncomputable def onContour (X : Params) (β : ℝ) (x : LineGraph) (E : Ct)
    (A : Fin x.c → PhotonFun) (p' p : Fin 4 → ℝ) (μ : Id) (ℓ : Fin x.c → Pt) : Mat :=
  x.ker X E A 0 (fun i => turn (-(X.m * β)) (ℓ i)) p' p μ

theorem graph_limit (h : Physical X) (hs : Small X β) {x : LineGraph} (hx : x.Fit)
    {A : Fin x.c → PhotonFun} (hA : ∀ k, (A k).Decays ((X.mγ / 2) ^ 2)) (E : Ct) :
    ∀ᶠ y : Ext in 𝓝 (rest X.m), ∀ μ,
      MatIntegrable volume (onContour X β x E A (y 0) (y 1) μ) ∧
        ∀ s t, Tendsto (fun ε => x.amp X E A ε (y 0) (y 1) μ s t) (𝓝[>] 0)
          (𝓝 ((I ^ x.c • matInt volume (onContour X β x E A (y 0) (y 1) μ)) s t)) := by
  have hb : LowShift (X.mγ / 2 / X.m) fun _ : Fin x.c => β := by
    refine ⟨fun _ => ⟨hs.pos, hs.photon⟩, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases hx.photons with e | e <;> rw [e] <;> push_cast <;> linarith [hs.quarter]
  have hv (ℓ : Fin x.c → Pt) :
      lowPt X.m (fun _ => β) ℓ = fun i => turn (-(X.m * β)) (ℓ i) := by
    have e : -(X.m • fun _ : Fin x.c => β) = fun _ => -(X.m * β) := by
      funext k
      simp
    rw [lowPt, e]
    rfl
  filter_upwards [x.tendsto_low hx h.hm hA hb E] with y hy μ
  simp only [hv] at hy
  exact ⟨fun s t => (hy μ s t).1, fun s t => (hy μ s t).2⟩

/-- The sum of the integrals of the first-order change of the graph `x` with the longitudinal
photon, with the factor `1 / i`. -/
noncomputable def changeInt (X : Params) (D : Ct) (β : ℝ) (E U : Ct) (x : LineGraph)
    (p' p : Fin 4 → ℝ) (μ : Id) : Mat :=
  (1 / I * I ^ x.c : ℂ) • (
    ∑ k, matInt volume (onContour X β x E (x.mark X (Part.long.line X D) k) p' p μ) +
      ∑ j ∈ x.ctSites, matInt volume (onContour X β (x.raise j) U (fun _ => lightLine X) p' p μ))

/-- **The limit of the first-order change of a graph** with the longitudinal photon. -/
theorem change_limit (h : Physical X) (D : Ct) (hs : Small X β) {x : LineGraph} (hx : x.Fit)
    (E U : Ct) : ∀ᶠ y : Ext in 𝓝 (rest X.m), ∀ μ,
      (∀ k, MatIntegrable volume
        (onContour X β x E (x.mark X (Part.long.line X D) k) (y 0) (y 1) μ)) ∧
      (∀ j, MatIntegrable volume
        (onContour X β (x.raise j) U (fun _ => lightLine X) (y 0) (y 1) μ)) ∧
      ∀ s t, Tendsto (fun ε => (1 / I) * change x { X with ε := ε } E U
          (longPhoton { X with ε := ε } D) (y 0) (y 1) μ s t) (𝓝[>] 0)
        (𝓝 (changeInt X D β E U x (y 0) (y 1) μ s t)) := by
  have h1 (k : Fin x.c) := graph_limit h hs hx
    (LineGraph.decays_mark h (Part.long.decays h D) k) E
  have h2 (j : Fin (x.m + 1)) := graph_limit (x := x.raise j) h hs (hx.raise j)
    (fun _ => decays_light h) U
  filter_upwards [eventually_all.2 h1, eventually_all.2 h2] with y a b μ
  refine ⟨fun k => (a k μ).1, fun j => (b j μ).1, fun s t => ?_⟩
  have e (ε : ℝ) : change x { X with ε := ε } E U (longPhoton { X with ε := ε } D) (y 0) (y 1)
      μ s t = ∑ k, x.amp X E (x.mark X (Part.long.line X D) k) ε (y 0) (y 1) μ s t +
        ∑ j ∈ x.ctSites, (x.raise j).amp X U (fun _ => lightLine X) ε (y 0) (y 1) μ s t :=
    LineGraph.changeValue_eq (fun q i j => long_tensor X D ε q i j) (y 0) (y 1) μ s t
  simp only [e]
  have hl := ((tendsto_finsetSum Finset.univ fun k _ => (a k μ).2 s t).add
    (tendsto_finsetSum x.ctSites fun j _ => (b j μ).2 s t)).const_mul (1 / I)
  refine hl.trans (le_of_eq (congrArg 𝓝 ?_))
  rw [changeInt, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply,
    smul_eq_mul, mul_assoc]
  congr 1
  rw [mul_add (I ^ x.c), Finset.mul_sum, Finset.mul_sum]
  rfl

/-- The sum for a graph with two photons and no counterterm. -/
theorem changeInt_two {m : ℕ} (s : Fin (m + 1) → Rows.Step 2) (D E U : Ct)
    (hc : (⟨m, 2, s⟩ : LineGraph).ctSites = ∅) (p' p : Fin 4 → ℝ) (μ : Id) :
    changeInt X D β E U ⟨m, 2, s⟩ p' p μ = (1 / I * I ^ 2 : ℂ) • ∑ k : Fin 2,
      matInt volume (onContour X β ⟨m, 2, s⟩ E
        ((⟨m, 2, s⟩ : LineGraph).mark X (Part.long.line X D) k) p' p μ) := by
  rw [changeInt, hc, Finset.sum_empty, add_zero]

/-- The sum for a graph with one photon and one counterterm. -/
theorem changeInt_one {m : ℕ} (s s' : Fin (m + 1) → Rows.Step 1) (j : Fin (m + 1)) (D E U : Ct)
    (hc : (⟨m, 1, s⟩ : LineGraph).ctSites = {j}) (hr : (⟨m, 1, s⟩ : LineGraph).raise j = ⟨m, 1, s'⟩)
    (p' p : Fin 4 → ℝ) (μ : Id) :
    changeInt X D β E U ⟨m, 1, s⟩ p' p μ = (1 / I * I ^ 1 : ℂ) • (
      matInt volume (onContour X β ⟨m, 1, s⟩ E
        ((⟨m, 1, s⟩ : LineGraph).mark X (Part.long.line X D) (0 : Fin 1)) p' p μ) +
      matInt volume (onContour X β ⟨m, 1, s'⟩ U (fun _ => lightLine X) p' p μ)) := by
  rw [changeInt, hc, Finset.sum_singleton]
  congr 2
  · exact Fin.sum_univ_one _
  · rw [hr]

end Limit

end QED.FourLoop.SetThree.Ward

end
