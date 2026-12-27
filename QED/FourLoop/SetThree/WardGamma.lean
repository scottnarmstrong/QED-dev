/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardVertex
public import QED.FourLoop.SetThree.WardRaise
public import QED.FourLoop.SetThree.AssemblyGroup
public import QED.GradedProof.WI2Final
public import QED.ChainProof.SetCLinkFinal

/-!
# The longitudinal rows contribute to the form factor `F₁` only

`longGamma_of_rows`: if the identity `LongRows 2` holds for the 121 graphs of order `e⁷`, then
`LongGamma X D` holds. **The identity `LongRows 2` is a hypothesis of this file**; it is proved as
`longRows_two` in LongRows.lean.

The limit of the longitudinal rows near rest is a sum of integrals over the rotated contour. In the
graphs with a longitudinal photon the integral over this photon is done last (`marked_slice`), and
`LongRows` and `long_two` give the vertex graphs of order `e⁵` with their counterterms times
`-longShare X`. The graphs with a raised counterterm give `longShare X` times the same graphs
without the tree graph (`raised_sum`). There remains the vertex counterterm of level `1`, a multiple
of `γ^μ`.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology
open QED.WickModel QED.OrderNine QED.OrderNine.Campaign QED.Dirac QED.OneLoop
open QED.ChainPilot
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof (IsPairQ)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.TwoLoop.PauliZero (restMomentum)
open QED.GradedProof.X1D (pairY)
open QED.GradedProof.RPi4
open QED.ThreeLoop (noLoopRemainder IsVPShareOnShell)
open QED.FourLoop.Shares (withLineShares)
open QED.FourLoop.Rows QED.FourLoop.Link

namespace QED.FourLoop.SetThree.Ward

/-! ### The integral over one photon last -/

/-- The momentum of the photon `k` and the momenta of the others. -/
theorem integral_joinAt {c : ℕ} (k : Fin c) {F : (Fin c → Pt) → ℂ} (hF : Integrable F) :
    Integrable (fun z => ∫ y, F (joinAt k z y)) ∧ ∫ ℓ, F ℓ = ∫ z, ∫ y, F (joinAt k z y) := by
  have m1 := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin c => Pt) fun j => j = k).symm
  have m2 := (volume_preserving_funUnique {j : Fin c // j = k} Pt).symm
  have m4 : MeasurePreserving (Prod.map (MeasurableEquiv.funUnique {j : Fin c // j = k} Pt).symm
      (id : ({j // ¬ j = k} → Pt) → _)) volume volume := m2.prod (MeasurePreserving.id volume)
  have m3 : MeasurePreserving ((MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : Fin c => Pt) fun j => j = k).symm ∘ Prod.map
        (MeasurableEquiv.funUnique {j : Fin c // j = k} Pt).symm id) volume volume := by
    refine m1.comp ?_
    convert m4
  have e : ∀ a : Pt × ({j // j ≠ k} → Pt), ((MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : Fin c => Pt) fun j => j = k).symm ∘ Prod.map
        (MeasurableEquiv.funUnique {j : Fin c // j = k} Pt).symm id) a = joinAt k a.1 a.2 := by
    intro a
    funext j
    by_cases h : j = k
    · simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, joinAt, h]
    · simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, joinAt, h]
  rw [funext e] at m3
  have he : MeasurableEmbedding fun a : Pt × ({j // j ≠ k} → Pt) => joinAt k a.1 a.2 := by
    rw [← funext e]
    exact (MeasurableEquiv.measurableEmbedding _).comp
      ((MeasurableEquiv.measurableEmbedding _).prodMap MeasurableEmbedding.id)
  have hi := (m3.integrable_comp_emb he).mpr hF
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [← m3.integral_comp he]
  exact integral_prod _ hi

section Marked
variable (x : LineGraph) (P : Params) (D : Ct) (Φ B : ℝ → ℂ → ℂ) (d : ℝ) (p' p : Fin 4 → ℝ)
  (μ : Id) (k : Fin x.c)

/-- The integrand of the graph with the function `B` in the longitudinal part of the photon `k`. -/
noncomputable def longKer (ℓ : Fin x.c → Pt) : Mat :=
  x.ker P D (Function.update (fun _ => .scalar Φ) k ⟨fun _ _ => 0, B⟩) 0
    (shiftPt I (fun _ => d) ℓ) p' p μ

theorem longKer_join (z : Pt) (y : {j // j ≠ k} → Pt) :
    I ^ (x.c - 1) • longKer x P D Φ B d p' p μ k (joinAt k z y) =
      B 0 (dotC (turn d z) (turn d z)) • slashed x P D Φ d d p' p μ k z y := by
  have e : ∀ j, (if j = k then d else d) = d := fun j => ite_self d
  have h (t : Fin x.c → Duo) :
      ∏ j, (Function.update (fun _ => PhotonFun.scalar Φ) k ⟨fun _ _ => 0, B⟩ j).tensor 0
        (turn d (joinAt k z y j)) (t j).1 (t j).2 = B 0 (dotC (turn d z) (turn d z)) *
      ∏ j, (Function.update (fun _ => PhotonFun.scalar Φ) k slashPhoton j).tensor 0
        (turn d (joinAt k z y j)) (t j).1 (t j).2 := by
    have hk : joinAt k z y k = z := by simp [joinAt]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ (fun j => (Function.update (fun _ =>
        PhotonFun.scalar Φ) k slashPhoton j).tensor 0 _ _ _) (Finset.mem_univ k), ← mul_assoc]
    congr 1
    · simp only [Function.update_self, PhotonFun.tensor, slashPhoton, hk]
      ring
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [slashed, smul_comm]
  congr 1
  simp only [e]
  rw [longKer, LineGraph.ker, LineGraph.ker, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_smul]
  exact congrArg (· • _) (h t)

/-- **The integral over the marked photon last.** -/
theorem marked_slice (hi : ∀ s t, Integrable fun ℓ => longKer x P D Φ B d p' p μ k ℓ s t) :
    MatIntegrable volume (fun z => (I * B 0 (dotC (turn d z) (turn d z))) •
        sliced x P D Φ d d p' p μ k z) ∧
      (Matrix.of fun s t => I ^ x.c * ∫ ℓ, longKer x P D Φ B d p' p μ k ℓ s t) =
        matInt volume fun z => (I * B 0 (dotC (turn d z) (turn d z))) •
          sliced x P D Φ d d p' p μ k z := by
  have hc : I ^ x.c = I * I ^ (x.c - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_of_lt k.isLt)]
  have key (s t : Fin 4) (z : Pt) : ((I * B 0 (dotC (turn d z) (turn d z))) •
      sliced x P D Φ d d p' p μ k z) s t =
        I ^ x.c * ∫ y, longKer x P D Φ B d p' p μ k (joinAt k z y) s t := by
    rw [hc, mul_assoc, ← integral_const_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    congr 1
    rw [sliced, matInt, Matrix.of_apply, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    exact (congrFun (congrFun (longKer_join x P D Φ B d p' p μ k z y) s) t).symm
  have hj (s t : Fin 4) := integral_joinAt k (hi s t)
  refine ⟨fun s t => ?_, Matrix.ext fun s t => ?_⟩
  · simp only [key]
    exact (hj s t).1.const_mul _
  · change _ = ∫ z, _
    simp only [key]
    rw [integral_const_mul, Matrix.of_apply, (hj s t).2]

end Marked

/-! ### The counterterms -/

section Counterterms
variable {X : Params} {D : Ct}

theorem share_onShell (h : Physical X) (hd : lower X D) :
    IsVPShareOnShell X (flavors X) D (dressedLineShare X D).1 :=
  ((Shares.dressedLine_iff _).mp ((isDressedLineShareOnShell_iff h hd _).mpr rfl)).1

/-- The counterterms at the vertex and on the line agree at the levels `0` and `1`. -/
theorem ward_levels (h : Physical X) (hd : lower X D) : ∀ l ≤ 1,
    (noLoopRemainder D (dressedLineShare X D).1).d₁ electron l =
      (noLoopRemainder D (dressedLineShare X D).1).d₂ electron l := by
  have hr := h.toRegulated
  have hb₁ := leptonFlavors_blockPV₁ X noHeavy hr.ha fun j => j.elim0
  have hb₂ := leptonFlavors_blockPV₂ X noHeavy hr.hb fun j => j.elim0
  have hi := leptonRep_idem (n := 0)
  have h₁ := QED.GradedProof.GEx2.sum_eq_zero_of_blocks Graded.leptonRep hi _ hb₁
  have h₂ := QED.GradedProof.GEx2.sum_eq_zero_of_blocks Graded.leptonRep hi _ hb₂
  have hmass : ∀ g, X.m ≤ (flavors X).mass g :=
    le_leptonFlavors_mass X noHeavy hr.h₁ hr.h₂ (fun j => j.elim0) (fun j => j.elim0)
      fun j => j.elim0
  obtain ⟨on1, ch1⟩ := (hd.2 1 le_rfl one_le_two).1 electron rfl
  obtain ⟨on2, ch2⟩ := (hd.2 2 one_le_two le_rfl).1 electron rfl
  have w1 := QED.GradedProof.WI2.d₁_eq_d₂_one' X (flavors X) D electron h.he
    (fun g => h.hm.trans_le (hmass g)) h.hγ h.hΛ h₁ h₂ on1 ch1 on2 ch2
  have w2 := QED.ChainProof.SetCLink.isVPShareOnShell_d₁_eq_d₂_c X (flavors X) D Graded.leptonRep
    X.m h.he h.hm hmass h.hγ h.hΛ hi hb₁ hb₂
    ⟨fun f k hk => hd.1 f k (by omega), fun j a b => hd.2 j a (by omega)⟩ _ (share_onShell h hd)
  have w0 := d₁_eq_d₂_of_renormalized X (flavors X) D one_le_two h.he
    (fun g => h.hm.trans_le (hmass g)) h.hγ h.hΛ hi hd electron
  intro l hl
  obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
  · simpa [noLoopRemainder, Graded.Counterterms.withLevel] using w0
  · simp only [noLoopRemainder, Graded.Counterterms.withLevel, ite_true]
    exact congrArg₂ (· - ·) w1 w2

/-- The shares of the longitudinal part have the form of `Shared`. -/
theorem shared_long (h : Physical X) (D : Ct) (s : ℝ × ℝ × ℝ) :
    Shared X (noLoopRemainder D s) (withLineShares D (longShares X D).1 (longShares X D).2)
      (longShare X) := by
  have he := h.he
  constructor
  · simp [noLoopRemainder, withLineShares, Graded.Counterterms.withLevel]
  · simp only [withLineShares, longShares, Graded.Counterterms.withLevel]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> field_simp
  · simp only [noLoopRemainder, withLineShares, longShares, Graded.Counterterms.withLevel]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> field_simp

end Counterterms

/-- The tree graph with the vertex counterterm. -/
theorem contour_ct (P : Params) (D : Ct) (Φ : ℝ → ℂ → ℂ) (n : ℕ) (d : ℝ) (p' p : Fin 4 → ℝ)
    (μ : Id) : contour (vertCt n) P D Φ d p' p μ =
      (I * ((P.e ^ (2 * (n + 1)) * D.d₁ electron n * P.e : ℝ) : ℂ)) • gamma μ := by
  have hk (w : Fin (vertCt n).c → Fin 4 → ℂ) : (vertCt n).ker P D (fun _ => .scalar Φ) 0 w p' p μ =
      (I * ((P.e ^ (2 * (n + 1)) * D.d₁ electron n * P.e : ℝ) : ℂ)) • gamma μ := by
    have : IsEmpty (Fin (vertCt n).c) := inferInstanceAs (IsEmpty (Fin 0))
    have h0 : Mixed.norm (vertCt n).c = 1 := by simp [Mixed.norm, vertCt]
    rw [LineGraph.ker, h0, one_smul,
      Fintype.sum_eq_single (fun k => k.elim0) fun b hb => absurd (funext fun k => k.elim0) hb,
      Finset.univ_eq_empty, Finset.prod_empty, one_smul, LineGraph.wordC]
    rfl
  refine Matrix.ext fun s t => ?_
  simp only [contour, Matrix.of_apply, hk]
  exact (one_mul _).trans (integral_none _)

theorem matInt_sum {ι : Type*} (S : Finset ι) {F : ι → Pt → Mat}
    (h : ∀ i ∈ S, MatIntegrable volume (F i)) :
    ∑ i ∈ S, matInt volume (F i) = matInt volume fun z => ∑ i ∈ S, F i z := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.sum_apply, matInt, Matrix.of_apply]
  exact (integral_finsetSum _ fun i hi => h i hi a b).symm

/-! ### The limit of the longitudinal rows -/

section Limit
variable {X : Params} {D : Ct} {β : ℝ}

/-- The integral of the graph `i` with the longitudinal photon at the place `k`, over the rotated
contour. -/
noncomputable def markedInt (X : Params) (D E : Ct) (d : ℝ) (p' p : Fin 4 → ℝ) (μ : Id)
    (i : Fin 121) (k : Fin (graphThree i).c) : Mat := Matrix.of fun s t =>
  I ^ (graphThree i).c * ∫ ℓ, longKer (graphThree i) X E (plainPhi X) (gaugeFun X D) d p' p μ k
    ℓ s t

/-- All integrals of the longitudinal rows converge near rest. -/
theorem rows_integrable (h : Physical X) (D E U : Ct) (hs : Small X β) :
    ∀ᶠ y : Ext in 𝓝 (rest X.m), ∀ i,
      (∀ k μ s t, Integrable fun ℓ => longKer (graphThree i) X E (plainPhi X) (gaugeFun X D)
        (-(X.m * β)) (y 0) (y 1) μ k ℓ s t) ∧
      ∀ j ∈ (graphThree i).ctSites, ∀ μ s t, Integrable fun ℓ =>
        ((graphThree i).raise j).ker X U (fun _ => .scalar (plainPhi X)) 0
          (shiftPt I (fun _ => -(X.m * β)) ℓ) (y 0) (y 1) μ s t := by
  refine eventually_all.mpr fun i => ?_
  have hc : (graphThree i).c ≤ 3 := by
    have : ∀ i, (graphThree i).c ≤ 3 := by decide +kernel
    exact this i
  have hb : LowShift (X.mγ / 2 / X.m) fun _ : Fin (graphThree i).c => β := by
    refine ⟨fun _ => ⟨hs.pos, hs.photon⟩, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : ((graphThree i).c : ℝ) ≤ 3 := by exact_mod_cast hc
    nlinarith [hs.pos, hs.quarter]
  have hv : -(X.m • fun _ : Fin (graphThree i).c => β) = fun _ => -(X.m * β) := by
    funext k
    simp
  have hr := rotates_three i
  refine Filter.Eventually.and (eventually_all.mpr fun k => ?_) ?_
  · obtain ⟨ρ, hρ, ht⟩ := hr.1 h.hm (LineGraph.decays_mark h (Part.long.decays h D) k) hb E
    filter_upwards [Metric.closedBall_mem_nhds (rest X.m) hρ] with y hy μ s t
    have := (ht μ s t).flat 0 ⟨le_rfl, zero_le_one⟩ y hy
    rwa [hv] at this
  · refine (Filter.eventually_all_finset _).mpr fun j hj => ?_
    obtain ⟨ρ, hρ, ht⟩ := hr.2 j hj h.hm (fun _ => decays_light h) hb U
    filter_upwards [Metric.closedBall_mem_nhds (rest X.m) hρ] with y hy μ s t
    have hv' : -(X.m • fun _ : Fin ((graphThree i).raise j).c => β) = fun _ => -(X.m * β) := hv
    have := (ht μ s t).flat 0 ⟨le_rfl, zero_le_one⟩ y hy
    rw [← hv']
    exact this

/-- **The limit of the longitudinal rows near rest** as a sum of integrals over the contour. -/
theorem longRows_limit (h : Physical X) (hd : lower X D) (hs : Small X β) :
    ∀ᶠ y : Ext in 𝓝 (rest X.m), Approaches (longRows X D (y 0) (y 1)) fun μ => (1 / I) •
      (∑ i, ∑ k, markedInt X D (noLoopRemainder D (dressedLineShare X D).1) (-(X.m * β)) (y 0)
        (y 1) μ i k + ∑ i, ∑ j ∈ (graphThree i).ctSites, contour ((graphThree i).raise j) X
          (withLineShares D (longShares X D).1 (longShares X D).2) (plainPhi X) (-(X.m * β)) (y 0)
            (y 1) μ) := by
  set E := noLoopRemainder D (dressedLineShare X D).1
  set U := withLineShares D (longShares X D).1 (longShares X D).2
  have hb (i : Fin 121) : LowShift (X.mγ / 2 / X.m) fun _ : Fin (graphThree i).c => β := by
    have hc : ∀ i, (graphThree i).c ≤ 3 := by decide +kernel
    refine ⟨fun _ => ⟨hs.pos, hs.photon⟩, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : ((graphThree i).c : ℝ) ≤ 3 := by exact_mod_cast hc i
    nlinarith [hs.pos, hs.quarter]
  have hv (i : Fin 121) (ℓ : Fin (graphThree i).c → Pt) :
      lowPt X.m (fun _ => β) ℓ = shiftPt I (fun _ => -(X.m * β)) ℓ := by
    have e : -(X.m • fun _ : Fin (graphThree i).c => β) = fun _ => -(X.m * β) := by
      funext k
      simp
    rw [lowPt, e]
  filter_upwards [(limit_longRows h hd hb).near, rows_integrable h D E U hs] with y h1 h2 μ s t
  refine (h1.2 μ s t).trans (le_of_eq (congrArg 𝓝 ?_))
  simp only [SetThree.total, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun ℓ => (graphThree i).changeKer X E U ⟨fun _ _ => 0, gaugeFun X D⟩ 0
      (lowPt X.m (fun _ => β) ℓ) (y 0) (y 1) μ s t) = fun ℓ =>
        (∑ k, longKer (graphThree i) X E (plainPhi X) (gaugeFun X D) (-(X.m * β)) (y 0) (y 1) μ k
          ℓ s t) + ∑ j ∈ (graphThree i).ctSites, ((graphThree i).raise j).ker X U
            (fun _ => .scalar (plainPhi X)) 0 (shiftPt I (fun _ => -(X.m * β)) ℓ) (y 0) (y 1) μ
              s t := by
    funext ℓ
    rw [hv]
    simp only [LineGraph.changeKer, Matrix.add_apply, Matrix.sum_apply]
    rfl
  rw [e, integral_add (integrable_finsetSum _ fun k _ => (h2 i).1 k μ s t)
    (integrable_finsetSum _ fun j hj => (h2 i).2 j hj μ s t),
    integral_finsetSum _ fun k _ => (h2 i).1 k μ s t,
    integral_finsetSum _ fun j hj => (h2 i).2 j hj μ s t, mul_assoc]
  congr 1
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  rfl

/-- The function of the marked photon is the longitudinal photon of `WardPhoton`. -/
theorem gauge_long (X : Params) (D : Ct) (d : ℝ) (z : Pt) :
    I * gaugeFun X D 0 (dotC (turn d z) (turn d z)) = longFun X D d z := by
  rw [gaugeFun, longFun, longScalarFun, ← mul_assoc, I_mul_I, neg_one_mul]

/-- **The form factors of the longitudinal rows are `(c, 0)`** near rest, if `LongRows 2` holds for
the graphs of order `e⁷`. Here `c = -longShare X * e ^ 4 * d₁`, with the vertex counterterm `d₁` of
level `1` without the graphs with a closed loop. -/
theorem longGamma_of_rows (h : Physical X) (hd : lower X D)
    (hR : LongRows 2 (List.ofFn graphThree)) : LongGamma X D := by
  obtain ⟨β, hs⟩ := exists_small h
  set E := noLoopRemainder D (dressedLineShare X D).1 with hE
  set U := withLineShares D (longShares X D).1 (longShares X D).2 with hU
  have hc : Continuous fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (pairY x.1 x.2 : Ext) := by
    refine continuous_pi fun s => ?_
    fin_cases s
    · exact continuous_fst
    · exact continuous_snd
  have ht : Tendsto _ _ (𝓝 (rest X.m)) := hc.tendsto (restMomentum X.m, restMomentum X.m)
  filter_upwards [ht.eventually (longRows_limit h hd hs),
    ht.eventually (rows_integrable h D E U hs), offsets_near h hs,
    long_two h hd (share_onShell h hd) hs le_rfl] with x hV hi ho hF hp
  obtain ⟨p', p⟩ := x
  refine ⟨_, -(longShare X * X.e ^ 4 * E.d₁ electron 1 : ℝ), hV, fun μ u w hu hw => ?_⟩
  set d := -(X.m * β) with hdd
  set Y := lineBlocks X E μ
  let C : ℂ := (X.e : ℂ) ^ 2 * Mixed.norm 1
  -- the marked graphs
  have hm (i) (k) := marked_slice (graphThree i) X E (plainPhi X) (gaugeFun X D) d p' p μ k
    ((hi i).1 k μ)
  simp only [gauge_long] at hm
  have hrow (z : Pt) : ∑ i, ∑ k, sliced (graphThree i) X E (plainPhi X) d d p' p μ k z =
      C • Y.graphs (lineField h hs) 2 (turn d z) (ext p' p) := by
    rw [← (hR X E (plainPhi X) (lineField h hs) d p' p μ (ward_levels h hd) rfl (fun _ => rfl) ho
      z).2, List.map_ofFn, List.sum_ofFn]
    rfl
  have e1 : (fun z => ∑ i, ∑ k, longFun X D d z •
      sliced (graphThree i) X E (plainPhi X) d d p' p μ k z) = fun z => longFun X D d z •
        (C • Y.graphs (lineField h hs) 2 (turn d z) (ext p' p)) := by
    funext z
    simp only [← hrow, Finset.smul_sum]
  have a0 : MatIntegrable volume fun z => longFun X D d z •
      (C • Y.graphs (lineField h hs) 2 (turn d z) (ext p' p)) := by
    rw [← e1]
    exact MatIntegrable.sum fun i _ => MatIntegrable.sum fun k _ => (hm i k).1
  have a1 : ∑ i, ∑ k, markedInt X D E d p' p μ i k = matInt volume fun z => longFun X D d z •
      (C • Y.graphs (lineField h hs) 2 (turn d z) (ext p' p)) := by
    rw [← e1, ← matInt_sum _ fun i _ => MatIntegrable.sum fun k _ => (hm i k).1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← matInt_sum _ fun k _ => (hm i k).1]
    exact Finset.sum_congr rfl fun k _ => (hm i k).2
  have a2 : rowMat w * (∑ i, ∑ k, markedInt X D E d p' p μ i k) * colMat u =
      (C * ∫ z, longFun X D d z) • (rowMat w * Y.vertVal (lineField h hs) 2 (ext p' p) *
        colMat u) := by
    rw [a1, ← matInt_mul a0, mul_smul,
      ← (hF hp.1 hp.2.1 μ w u hu hw _ (longFun_longitudinal h D (hs.offset h))).2]
    refine Matrix.ext fun s t => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    simp only [matInt, Matrix.of_apply]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul]
    ring
  have a3 : C * ∫ z, longFun X D d z = -(longShare X : ℂ) := by
    rw [← longFun_total h hd (hs.offset h)]
    simp only [C, Mixed.norm]
    push_cast
    ring
  -- the raised counterterms
  have a4 : ∑ i, ∑ j ∈ (graphThree i).ctSites, contour ((graphThree i).raise j) X U (plainPhi X) d
      p' p μ = (longShare X : ℂ) • ∑ b, contour (graphTwo b) X E (plainPhi X) d p' p μ := by
    refine raised_sum (shared_long h D _) (plainPhi X) μ fun c y o S h1 h2 => ?_
    rw [ext_pair]
    exact den_ne _ (lineField h hs).nonneg (lineField h hs).lt (ho.value o _ h1 h2) y
  have a5 : Y.vertVal (lineField h hs) 2 (ext p' p) =
      (I * ((X.e ^ (2 * (1 + 1)) * E.d₁ electron 1 * X.e : ℝ) : ℂ)) • gamma μ +
        ∑ b, contour (graphTwo b) X E (plainPhi X) d p' p μ := by
    rw [vertVal_eq h hs, vertList, List.map_cons, List.sum_cons, contour_ct, List.map_ofFn,
      List.sum_ofFn]
    rfl
  -- the sum
  have key : rowMat w * ((1 / I) • (∑ i, ∑ k, markedInt X D E d p' p μ i k +
      ∑ i, ∑ j ∈ (graphThree i).ctSites, contour ((graphThree i).raise j) X U (plainPhi X) d p' p
        μ)) * colMat u = (X.e * -(longShare X * X.e ^ 4 * E.d₁ electron 1 : ℝ) : ℂ) •
          (rowMat w * gamma μ * colMat u) := by
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, a2, a3, a4, a5]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul, neg_smul,
      mul_neg, neg_mul]
    simp only [smul_neg, smul_smul]
    rw [add_assoc, neg_add_cancel, add_zero]
    congr 2
    push_cast
    field_simp
  have k1 := congrFun (congrFun key 0) 0
  rw [row_mul_col, Matrix.smul_apply, row_mul_col] at k1
  refine k1.trans ?_
  rw [mul_zero, zero_smul, sub_zero, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mul_assoc]

end Limit

end QED.FourLoop.SetThree.Ward

end
