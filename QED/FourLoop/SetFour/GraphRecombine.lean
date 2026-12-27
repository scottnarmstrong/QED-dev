/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphLimitC
public import QED.FourLoop.SetFour.GraphMoved
public import QED.FourLoop.SetFour.GraphEuclidC

/-!
# Group IV(c): the pieces of the difference of two loops put together again

* `sum_proj_pieces`: the sum of the projected pieces of a graph, with the weights of the flavours,
  is the projection of `movedKer`, where no denominator vanishes. The kernel with the mass of the
  electron on the loop drops out, since the weights have the sum zero;
* `host_rest`: the integral over the contour without shift, for one graph;
* `linkProj_IVc_moved`: the projection of the limit of IV(c) as a sum over the graphs of the
  integrals of `movedKer` over Euclidean momenta, if the contours can be moved back to the one
  without shift;
* `linkProj_IVc_graphs`: the same without this hypothesis, by `settles_chordC` and
  `settles_massC`.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof.RepsIntBB (denC)
open QED.ChainProof.SetECtNumLink (axis linkProj)
open QED.ChainProof.SetECtProj
open QED.ChainProof.SetEFixed (EntryLim VertexFun)
open QED.FourLoop.QuenchedLoop.Rows (massShift)
open QED.PowerCounting (Packed)
open Complex MeasureTheory Filter Topology

namespace QED.FourLoop.Ring

/-! ### Denominators -/

theorem slide_zero {L : ℕ} (u : Fin L → ℝ) (a : Fin 3) (w : Fin L → Fin 4 → ℂ) :
    slide u a 0 w = w := by
  funext s μ
  simp [slide]

theorem slide_none {L : ℕ} (a : Fin 3) (t : ℂ) (w : Fin L → Fin 4 → ℂ) :
    slide (fun _ => 0) a t w = w := by
  funext s μ
  simp [slide]

/-- Denominators which do not vanish at rest do not vanish for small transfers. -/
theorem eventually_den_ne {L : ℕ} {ι : Type*} [Finite ι] (S : ProjLines L ι) (u : Fin L → ℝ)
    {w : Fin L → Fin 4 → ℂ} (hD : ∀ x, S.den 0 0 0 w x ≠ 0) (a : Fin 3) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x, S.den a 0 t (slide u a t w) x ≠ 0 := by
  refine eventually_all.2 fun x => ContinuousAt.eventually_ne (g := fun t : ℝ =>
    S.den a 0 t (slide u a t w) x) ?_ ?_
  · have h : ContinuousAt (fun t : ℂ => S.den a 0 t (slide u a t w) x) ((0 : ℝ) : ℂ) :=
      (ProjLines.analyticAt_den 0 x _).continuousAt.comp
        (f := fun t : ℂ => (t, slide u a t w)) (by
          unfold slide
          fun_prop)
    exact h.comp (f := fun t : ℝ => (t : ℂ)) continuous_ofReal.continuousAt
  · rw [ofReal_zero, slide_zero, den_axis]
    exact hD x

/-- The denominators of a piece are denominators of the graph with one of the two loop masses. -/
theorem den_pieceLines_ne {H : Host} {s : Fin (H.c + 1)} {m M μ Λ : ℝ} {a : Fin 3} {ε : ℝ} {t : ℂ}
    {v : Fin H.l → Fin 4 → ℂ} (h : ∀ x, (hostLines H m M μ Λ).den a ε t v x ≠ 0)
    (h' : ∀ x, (hostLines H m m μ Λ).den a ε t v x ≠ 0) :
    ∀ two x, (pieceLines H s m M μ Λ two).den a ε t v x ≠ 0 := by
  have h1 : ∀ x, (firstLines H s m M μ Λ).den a ε t v x ≠ 0 := by
    rintro (j | j | j)
    · exact h (.inl j)
    · by_cases hj : j < s
      · have e : (firstLines H s m M μ Λ).den a ε t v (.inr (.inl j)) =
            (hostLines H m m μ Λ).den a ε t v (.inr (.inl j)) := by
          simp only [ProjLines.den, firstLines, Sum.elim_inr, Sum.elim_inl, loopMass, hj, ite_true]
          rfl
        rw [e]
        exact h' _
      · have e : (firstLines H s m M μ Λ).den a ε t v (.inr (.inl j)) =
            (hostLines H m M μ Λ).den a ε t v (.inr (.inl j)) := by
          simp only [ProjLines.den, firstLines, Sum.elim_inr, Sum.elim_inl, loopMass, hj, ite_false]
          rfl
        rw [e]
        exact h _
    · exact h (.inr (.inr j))
  rintro (_ | _)
  · exact h1
  · rintro (j | j)
    · exact h1 j
    · exact h' (.inr (.inl s))

/-- On the contour without shift almost everywhere no denominator vanishes. -/
theorem ae_den_ne {H : Host} {b : Fin H.l → ℤ} (hb : Lowers H b) {X : Params} {M : ℝ}
    (hm : 0 < X.m) (hM : 0 < M) (hμ : 0 < X.mγ) (hΛ : 0 < X.Λ) :
    ∀ᵐ ℓ : Fin H.l → Fin 4 → ℝ, ∀ x,
      (hostLines H X.m M X.mγ X.Λ).den 0 0 0 (shiftPt I 0 ℓ) x ≠ 0 := by
  obtain ⟨β₀, hT⟩ := touches_host hb hm hM hμ hΛ
  obtain ⟨K, -, hK⟩ := hT.bound (numer_hostNum (H := H) X M 0 0 0 0)
  filter_upwards [hT.ae_ne] with ℓ hℓ
  have h3 := (hK 0 le_rfl hT.pos.le ℓ hℓ).1
  simp only [zero_mul] at h3
  exact h3

/-! ### One graph -/

/-- Loop momenta which do not move. -/
theorem proj_reroute_zero (F : Integrand) (m : ℝ) (w : Fin F.L → Fin 4 → ℂ) :
    (F.reroute fun _ => 0).proj m w = F.proj m w := by
  have e (a : Fin 3) (μ i j : Fin 4) (t : ℂ) (v : Fin F.L → Fin 4 → ℂ) :
      (F.reroute fun _ => 0).entry a μ i j 0 t v = F.entry a μ i j 0 t v := by
    rw [Integrand.entry_reroute, slide_none]
  refine congrArg seLin (funext fun k => ?_)
  rcases k with ⟨μ, i, j⟩ | ⟨a, μ, i, j⟩
  · exact e 0 μ i j 0 w
  · refine congrArg ((m : ℂ) * ·) ?_
    have h : (fun x : ℂ × (Fin F.L → Fin 4 → ℂ) =>
        (F.reroute fun _ => 0).entry a μ i j 0 x.1 x.2) = fun x => F.entry a μ i j 0 x.1 x.2 :=
      funext fun x => e a μ i j x.1 x.2
    exact congrArg (fun g : ℂ × (Fin F.L → Fin 4 → ℂ) → ℂ => fderiv ℂ g (0, w) (1, 0)) h

section Host

variable {H : Host} {X : Params} (h : ∀ s, Packed (lineRow H) (decaysAt H 1 s)) (u : Fin H.l → ℝ)

/-- **The pieces of a graph put together**, where no denominator vanishes. -/
theorem sum_proj_pieces (hX : Regulated X) {w : Fin H.l → Fin 4 → ℂ}
    (hD : ∀ f x, (hostLines H X.m ((flavors X).mass f) X.mγ X.Λ).den 0 0 0 w x ≠ 0)
    (hD' : ∀ x, (hostLines H X.m X.m X.mγ X.Λ).den 0 0 0 w x ≠ 0) :
    ∑ x : PieceKey H, -((flavors X).coeff x.1 : ℂ) * ((pieceOf H X h x).reroute u).proj X.m w =
      linkProj X.m (movedKer H X u w) := by
  let F (x : PieceKey H) := (pieceOf H X h x).reroute u
  let c (x : PieceKey H) : ℂ := -((flavors X).coeff x.1 : ℂ)
  have key (a : Fin 3) : ∀ᶠ t : ℝ in 𝓝 0, ∀ μ i j,
      movedKer H X u w (restMomentum X.m + (t / 2) • axis a) (restMomentum X.m - (t / 2) • axis a)
        μ i j = ∑ x, c x * (F x).entry a μ i j 0 t w := by
    filter_upwards [eventually_all.2 fun f => eventually_den_ne _ u (hD f) a,
      eventually_den_ne _ u hD' a] with t h1 h2 μ i j
    have hr (A : ℝ) (hA : ∀ x, (hostLines H X.m A X.mγ X.Λ).den a 0 t (slide u a t w) x ≠ 0)
        (r : Fin (H.c + 1)) : denC A 0 (momC (restMomentum X.m + (t / 2) • axis a)
          (restMomentum X.m - (t / 2) • axis a) (slide u a t w) (H.ring r)) ≠ 0 := by
      rw [momC_ring A]
      exact hA (.inr (.inl r))
    rw [movedKer_axis, sum_hostKer (coeff_zero hX) (fun f => hr _ (h1 f)) (hr X.m h2)]
    simp only [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun two _ => ?_
    rw [loopKer_piece _ s (h s) two (den_pieceLines_ne (h1 f) h2 two), ← neg_mul]
    exact congrArg (c (f, s, two) * ·)
      ((pieceOf H X h (f, s, two)).entry_reroute u a μ i j 0 t w).symm
  have hF (x) (a : Fin 3) (y) : (F x).lines.den a 0 0 w y ≠ 0 := by
    let S := pieceLines H x.2.1 X.m ((flavors X).mass x.1) X.mγ X.Λ x.2.2
    have e (y) : (S.reroute u).den a 0 0 w y = S.den 0 0 0 w y := by
      rw [den_reroute, slide_zero, den_axis]
    exact fun hy => den_pieceLines_ne (hD x.1) hD' x.2.2 y ((e y).symm.trans hy)
  have hs : linkProj X.m (movedKer H X u w) = seLin (∑ x, c x • (F x).vec X.m w) := by
    refine linkProj_eq_seLin (fun μ i j => ?_) fun a μ i j => ?_
    · have := (key 0).self_of_nhds μ i j
      rw [ofReal_zero] at this
      simp only [zero_div, zero_smul, add_zero, sub_zero] at this
      rw [Finset.sum_apply]
      exact this
    · have d1 : HasDerivAt (fun t : ℝ => ∑ x, c x * (F x).entry a μ i j 0 t w)
          (∑ x, c x * (F x).lines.dratF a ((F x).num a μ i j) w) 0 :=
        HasDerivAt.fun_sum fun x _ => ((ProjLines.hasDerivAt_ratF_point
          ((F x).numer a μ i j) (hF x a)).comp_ofReal (z := 0)).const_mul _
      rw [(d1.congr_of_eventuallyEq ((key a).mono fun t ht => ht μ i j)).deriv, Finset.sum_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
  rw [hs, map_sum]
  exact Finset.sum_congr rfl fun x _ => (map_smul seLin (c x) _).symm

/-- The integral of a weighted sum which is known almost everywhere. -/
theorem weighted_integral {α κ : Type*} [MeasurableSpace α] {ν : Measure α} [Fintype κ] {c : κ → ℂ}
    {G : κ → α → ℂ} {K : α → ℂ} (hi : ∀ x, Integrable (G x) ν)
    (e : ∀ᵐ y ∂ν, ∑ x, c x * G x y = K y) :
    Integrable K ν ∧ ∑ x, c x * ∫ y, G x y ∂ν = ∫ y, K y ∂ν := by
  have hj (x) := (hi x).const_mul (c x)
  refine ⟨(integrable_finsetSum _ fun x _ => hj x).congr e, ?_⟩
  rw [← integral_congr_ae e, integral_finsetSum _ fun x _ => hj x]
  exact Finset.sum_congr rfl fun x _ => (integral_const_mul _ _).symm

/-- **One graph on the contour without shift.** If the projected pieces are absolutely integrable,
the projection of `movedKer` is, and its integral is the weighted sum of the integrals of the
pieces. -/
theorem host_rest (hX : Regulated X) {b : Fin H.l → ℤ} (hb : Lowers H b)
    (hi : ∀ x, Integrable fun ℓ => ((pieceOf H X h x).reroute u).proj X.m (shiftPt I 0 ℓ)) :
    Integrable (fun ℓ => linkProj X.m (movedKer H X u (shiftPt I 0 ℓ))) ∧
      ∑ x : PieceKey H, -((flavors X).coeff x.1 : ℂ) *
        ∫ ℓ, ((pieceOf H X h x).reroute u).proj X.m (shiftPt I 0 ℓ) =
          ∫ ℓ, linkProj X.m (movedKer H X u (shiftPt I 0 ℓ)) := by
  refine weighted_integral (c := fun x : PieceKey H => -((flavors X).coeff x.1 : ℂ))
    (G := fun x (ℓ : Fin H.l → Fin 4 → ℝ) =>
      ((pieceOf H X h x).reroute u).proj X.m (shiftPt I 0 ℓ)) hi ?_
  filter_upwards [ae_all_iff.2 fun f => ae_den_ne hb hX.hm (mass_pos hX f) hX.hγ hX.hΛ,
    ae_den_ne hb hX.hm hX.hm hX.hγ hX.hΛ] with ℓ h1 h2
  exact sum_proj_pieces h u hX (w := shiftPt I 0 ℓ) h1 h2

end Host

/-! ### The group -/

section Group

variable {X : Params} {D : Ct}

/-- The integrals of the terms of a graph over Euclidean momenta, with the weights of the
flavours. -/
noncomputable def termsAt (X : Params) (g : GraphC) : ℂ :=
  ∑ x : Fields × Fin 4 × Bool, -((flavors X).coeff x.1 : ℂ) *
    (I ^ (termC X (g, x)).L * ∫ ℓ, (termC X (g, x)).proj X.m (shiftPt I 0 ℓ))

theorem rest_chordC (hp : Regulated X) (i : Fin 6) (c : Fin 8)
    (hi : ∀ x, Integrable fun ℓ => (termC X (.inl (i, c), x)).proj X.m (shiftPt I 0 ℓ)) :
    (Integrable fun ℓ =>
      linkProj X.m (movedKer (chordC i c) X ![1 / 2, 0, 0, 0] (shiftPt I 0 ℓ))) ∧
      termsAt X (.inl (i, c)) = I ^ 4 *
        ∫ ℓ, linkProj X.m (movedKer (chordC i c) X ![1 / 2, 0, 0, 0] (shiftPt I 0 ℓ)) := by
  obtain ⟨h1, h2⟩ := host_rest (packed_chordC i c) (![1 / 2, 0, 0, 0] : Fin 4 → ℝ) hp
    (gap_chordC i c) hi
  refine ⟨h1, Eq.trans ?_ (congrArg (I ^ 4 * ·) h2)⟩
  rw [termsAt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem rest_massC (hp : Regulated X) (i : Fin 6) (v : Fin 2) (hi : ∀ x, Integrable fun ℓ =>
      (termC X (.inr (.inr (.inl (i, v))), x)).proj X.m (shiftPt I 0 ℓ)) :
    (Integrable fun ℓ => linkProj X.m (movedKer (massC i v) X ![1 / 2, 0, 0] (shiftPt I 0 ℓ))) ∧
      termsAt X (.inr (.inr (.inl (i, v)))) = I ^ 3 *
        ∫ ℓ, linkProj X.m (movedKer (massC i v) X ![1 / 2, 0, 0] (shiftPt I 0 ℓ)) := by
  obtain ⟨h1, h2⟩ := host_rest (packed_massC i v) (![1 / 2, 0, 0] : Fin 3 → ℝ) hp
    (gap_massC i v) hi
  refine ⟨h1, Eq.trans ?_ (congrArg (I ^ 3 * ·) h2)⟩
  rw [termsAt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem rest_plainC (hp : Regulated X) (i : Fin 6) :
    (Integrable fun ℓ => linkProj X.m (movedKer (plain i) X 0 (shiftPt I 0 ℓ))) ∧
      termsAt X (.inr (.inl i)) = I ^ 3 *
        ∫ ℓ, linkProj X.m (movedKer (plain i) X 0 (shiftPt I 0 ℓ)) := by
  have e (x) (ℓ : Fin 3 → Fin 4 → ℝ) := proj_reroute_zero (pieceOf (plain i) X (packed_plainC i) x)
    X.m (shiftPt I 0 ℓ)
  obtain ⟨h1, h2⟩ := host_rest (packed_plainC i) (fun _ => 0) hp (gap_plain i) fun x =>
    (settles_plain hp i x).1.congr (.of_forall fun ℓ => (e x ℓ).symm)
  refine ⟨h1, Eq.trans ?_ (congrArg (I ^ 3 * ·) h2)⟩
  rw [termsAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => (mul_left_comm _ _ _).trans ?_
  exact congrArg (fun z => I ^ 3 * (-((flavors X).coeff x.1 : ℂ) * z))
    (integral_congr_ae (.of_forall fun ℓ => (e x ℓ).symm))

/-- **The projection of the limit of IV(c) over Euclidean momenta**, graph by graph, with the sum
over the flavours under the integrals. -/
theorem linkProj_IVc_moved (hp : Regulated X) (hd : lower X D) {V : VertexFun}
    (hV : ∀ᶠ x in 𝓝 (restMomentum X.m, restMomentum X.m),
      EntryLim (fun ε p' p => amplitudeIVc X D p' p ε) x.1 x.2 (V x.1 x.2))
    (hc : ∀ g x, Settles (termC X (.inl g, x)) X.m (shiftC X (.inl g, x)))
    (hm : ∀ g x, Settles (termC X (.inr (.inr (.inl g)), x)) X.m
      (shiftC X (.inr (.inr (.inl g)), x))) :
    (∀ i c, Integrable fun ℓ =>
      linkProj X.m (movedKer (chordC i c) X ![1 / 2, 0, 0, 0] (shiftPt I 0 ℓ))) ∧
    (∀ i, Integrable fun ℓ => linkProj X.m (movedKer (plain i) X 0 (shiftPt I 0 ℓ))) ∧
    (∀ i v, Integrable fun ℓ =>
      linkProj X.m (movedKer (massC i v) X ![1 / 2, 0, 0] (shiftPt I 0 ℓ))) ∧
    linkProj X.m V = (1 / I) * (
      (∑ i, ∑ c, I ^ 4 *
        ∫ ℓ, linkProj X.m (movedKer (chordC i c) X ![1 / 2, 0, 0, 0] (shiftPt I 0 ℓ))) +
      waveC X D * (∑ i, I ^ 3 * ∫ ℓ, linkProj X.m (movedKer (plain i) X 0 (shiftPt I 0 ℓ))) +
      massShift D * (-I * ((X.e ^ 2 * X.m : ℝ) : ℂ)) * ∑ i, ∑ v, I ^ 3 *
        ∫ ℓ, linkProj X.m (movedKer (massC i v) X ![1 / 2, 0, 0] (shiftPt I 0 ℓ))) := by
  have r1 (i c) := rest_chordC hp i c fun x => (hc (i, c) x).1
  have r3 (i v) := rest_massC hp i v fun x => (hm (i, v) x).1
  refine ⟨fun i c => (r1 i c).1, fun i => (rest_plainC hp i).1, fun i v => (r3 i v).1, ?_⟩
  have e (g : GraphC) : ∑ x : Fields × Fin 4 × Bool, mainC X D (g, x) *
      (I ^ (termC X (g, x)).L * ∫ ℓ, (termC X (g, x)).proj X.m (shiftPt I 0 ℓ)) =
        (1 / I) * (graphCoeff X D g * termsAt X g) := by
    rw [termsAt, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mainC, mul_assoc]
  rw [linkProj_IVc_rest hp hd hV hc hm, Fintype.sum_prod_type, Finset.sum_congr rfl fun g _ => e g,
    ← Finset.mul_sum]
  simp only [← (r1 _ _).2, ← (r3 _ _).2, ← (rest_plainC hp _).2]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, graphCoeff, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero, Finset.mul_sum, add_assoc]

/-- **The projection of the limit of IV(c) over Euclidean momenta**, without a hypothesis on the
contours. -/
theorem linkProj_IVc_graphs (hp : Regulated X) (hd : lower X D) {V : VertexFun}
    (hV : ∀ᶠ x in 𝓝 (restMomentum X.m, restMomentum X.m),
      EntryLim (fun ε p' p => amplitudeIVc X D p' p ε) x.1 x.2 (V x.1 x.2)) :
    (∀ i c, Integrable fun ℓ =>
      linkProj X.m (movedKer (chordC i c) X ![1 / 2, 0, 0, 0] (shiftPt I 0 ℓ))) ∧
    (∀ i, Integrable fun ℓ => linkProj X.m (movedKer (plain i) X 0 (shiftPt I 0 ℓ))) ∧
    (∀ i v, Integrable fun ℓ =>
      linkProj X.m (movedKer (massC i v) X ![1 / 2, 0, 0] (shiftPt I 0 ℓ))) ∧
    linkProj X.m V = (1 / I) * (
      (∑ i, ∑ c, I ^ 4 *
        ∫ ℓ, linkProj X.m (movedKer (chordC i c) X ![1 / 2, 0, 0, 0] (shiftPt I 0 ℓ))) +
      waveC X D * (∑ i, I ^ 3 * ∫ ℓ, linkProj X.m (movedKer (plain i) X 0 (shiftPt I 0 ℓ))) +
      massShift D * (-I * ((X.e ^ 2 * X.m : ℝ) : ℂ)) * ∑ i, ∑ v, I ^ 3 *
        ∫ ℓ, linkProj X.m (movedKer (massC i v) X ![1 / 2, 0, 0] (shiftPt I 0 ℓ))) :=
  linkProj_IVc_moved hp hd hV (settles_chordC hp) (settles_massC hp)

end Group

end QED.FourLoop.Ring

end
