/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.RingPhoton
public import QED.FourLoop.SetFour.RingCheck8
public import QED.FourLoop.SetFour.RingCheck9
public import QED.FourLoop.SetOne.MixMatch
public import QED.FourLoop.Groups.LabelsL
public import QED.FourLoop.Results.GroupLimits

/-!
# Group IV(a) and the light-by-light diagrams with one renormalized photon

* `shapeAmplitude_eq_sum`: at every value of the regulators and of `ε`, the amplitude of group IV(a)
  is the sum of 54 energy-first integrals, one for each light-by-light diagram `i`, photon `j` and
  insertion `a`. The integrands are given by `raw_piece`.
* `sum_insertion`: the electron bubble, integrated over its loop momentum, and the two pairings of
  the photon counterterm add up to the one-loop vacuum polarization with its counterterm, which is
  renormalized if the counterterms are renormalized on shell (`lower P D`). In a photon line they
  give `renormalizedPhoton`: propagator, polarization, propagator.
* `shapeAmplitude_eq_photon`: if the integral over the loop momentum of the bubble can be done first
  (`Separated`), the amplitude is the sum over `i` and `j` of the three-loop diagrams with
  `renormalizedPhoton` in place of the propagator of the photon `j`.
* `isOrderNineLimit_IVa_iff`: if this replacement is correct in the limit `ε → 0⁺`
  (`AlwaysReplaced`), the coefficient of group IV(a) is `A` if and only if the three-loop amplitude
  `photonAmplitude` has the coefficient `A`.

The conditions `Separated` and `AlwaysReplaced` are statements about the convergence of integrals.
They are proved in
`QED.FourLoop.SetFour.RingSeparated`.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel
open QED.ChainPilot
open QED.ChainPilot.Mixed (Piece Id Duo Ends light input)
open QED.ChainPilot.KS (Physical VertexValue vp)
open QED.OrderNine QED.OrderNine.Campaign QED.TwoLoop
open QED.OrderNine.Campaign.Ledger (roster)
open Complex Filter Topology

namespace QED.FourLoop.Ring

/-! ### The amplitude as a sum of 54 integrals -/

theorem no_rows : ∀ n ∈ Finset.range 8, ((roster.rows n).all fun r => !decide (r.job = .IVa)) := by
  decide +kernel

theorem places : (list8 ++ list9).Nodup ∧ ∀ x : Place, x ∈ list8 ++ list9 := by decide +kernel

theorem packs8 : Pack (roster.rows 8) list8 := pack8

theorem packs9 : Pack (roster.rows 9) list9 := pack9

theorem only_rows (T : Roster) (j : Job) (n : ℕ) :
    (only T j).rows n = (T.rows n).filter fun r => decide (r.job = j) := rfl

variable {P : Params} {D : Ct} {p' p : Momentum}

/-- **Group IV(a) at finite regulators**: the sum over the six light-by-light diagrams, the three
photons and the three insertions. -/
theorem shapeAmplitude_eq_sum (P : Params) (D : Ct) (p' p : Momentum) (ε : ℝ) (μ α β : Fin 4) :
    shapeAmplitude (fun C g => IsSetIVa C g) P D p' p ε μ α β =
      (1 / I) * ∑ x : Place, term { P with ε } D p' p (α, β, μ) x := by
  rw [← raw_IVa, by_rows roster (by decide) (by decide)]
  simp only [signed, Matrix.of_apply]
  refine congrArg _ ?_
  have h0 (n : ℕ) (hn : n ∈ Finset.range 8) : (only roster .IVa).rows n = [] := by
    change (roster.rows n).filter _ = []
    rw [List.filter_eq_nil_iff]
    intro r hr
    have := List.all_eq_true.mp (no_rows n hn) r hr
    simpa using this
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero fun n hn => by
    rw [h0 n hn]; rfl, zero_add]
  rw [only_rows, only_rows]
  have h8 := congrArg List.sum (packs8.values { P with ε } D p' p (α, β, μ))
  have h9 := congrArg List.sum (packs9.values { P with ε } D p' p (α, β, μ))
  refine (congrArg₂ (· + ·) h8 h9).trans ?_
  rw [← List.sum_append, ← List.map_append, ← List.sum_toFinset _ places.1]
  exact Finset.sum_congr (Finset.eq_univ_iff_forall.mpr fun x =>
    List.mem_toFinset.mpr (places.2 x)) fun _ _ => rfl

/-! ### The insertion on one photon -/

/-- A photon line with the piece `A`, integrated over the loop momentum of the piece. -/
noncomputable def insertedPhoton (P : Params) (D : Ct) (A : Piece) : Momentum → Id → Id → ℂ :=
  dressed P fun k c => I * input P D k A c

/-- A photon line with the one-loop vacuum polarization and its counterterm: regulated propagator,
polarization at the prescription `P.ε`, regulated propagator. The counterterm is the coefficient
`D.d₃ 0`. The polarization is renormalized, as the name says, only if `D` is renormalized on shell
(`lower P D`). For other `D` the counterterm is arbitrary. -/
noncomputable def renormalizedPhoton (P : Params) (D : Ct) : Momentum → Id → Id → ℂ :=
  dressed P fun k c => I * vp P D 1 P.ε k c.1 c.2

/-- **The three insertions add up to the renormalized vacuum polarization.** -/
theorem sum_insertion (h : Physical P) (hd : lower P D) (he : 0 < P.ε) (h1 : P.ε ≤ 1)
    (k : Momentum) (a b : Id) :
    ∑ s, insertedPhoton P D (Mixed.first s) k a b = renormalizedPhoton P D k a b := by
  unfold insertedPhoton renormalizedPhoton dressed
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  beta_reduce
  rw [show vp P D 1 P.ε k c.1 c.2 = _ from (Mixed.first_sum h hd he h1 k c).symm]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]

/-- `photonGraph` with the function `G` on the photon `j` and the regulated propagator on the two
other photons. -/
noncomputable def onPhoton (P : Params) (D : Ct) (i : Fin 6) (j : Fin 3)
    (G : Momentum → Id → Id → ℂ) (p' p : Momentum) (t : Ends) (k : Fin 3 → Momentum) : ℂ :=
  photonGraph P D i (Function.update (fun _ => light P) j G) p' p t k

theorem onPhoton_eq (P : Params) (D : Ct) (i : Fin 6) (j : Fin 3) (G : Momentum → Id → Id → ℂ)
    (p' p : Momentum) (t : Ends) (k : Fin 3 → Momentum) :
    onPhoton P D i j G p' p t k =
      ∑ d : Fin 6 → Id, (Mixed.norm 3 *
        (openChain P D (plainHost i) p' p k t (d, fun j => j.elim0) *
          ringLoop P D (plainHost i) p' p k t.2.2 (d, fun j => j.elim0)) *
        ∏ e ∈ Finset.univ.erase j, light P (photonMomentum p' p k e) (d (e.castAdd 3))
          (d ((partner i e).natAdd 3))) *
        G (photonMomentum p' p k j) (d (j.castAdd 3)) (d ((partner i j).natAdd 3)) := by
  unfold onPhoton photonGraph
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self,
    Finset.prod_congr rfl fun e he => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]]
  ring

/-- The diagram is linear in the photon function. -/
theorem onPhoton_sum {ι : Type*} (s : Finset ι) (i : Fin 6) (j : Fin 3)
    (G : ι → Momentum → Id → Id → ℂ) (t : Ends) (k : Fin 3 → Momentum) :
    ∑ a ∈ s, onPhoton P D i j (G a) p' p t k =
      onPhoton P D i j (fun k a b => ∑ x ∈ s, G x k a b) p' p t k := by
  simp only [onPhoton_eq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm

/-- The condition under which the loop momentum of the bubble can be integrated first, for the
diagram `i` with the insertion on the photon `j`: the three-loop integrands with the integrated
insertions are integrable in the energy-first sense, and the four-loop integral of the diagram with
the bubble is the iterated integral. -/
structure Separated (P : Params) (D : Ct) (i : Fin 6) (j : Fin 3) (p' p : Momentum) (t : Ends) :
    Prop where
  integrable : ∀ a, jointEnergyFirstIntegrable 3
    (onPhoton P D i j (insertedPhoton P D (Mixed.first a)) p' p t)
  iterated : jointEnergyFirstIntegral 4 (raw P D (pieceHost i j .bubble) p' p t) =
    jointEnergyFirstIntegral 3 (onPhoton P D i j (insertedPhoton P D .bubble) p' p t)

/-- A photon counterterm has no loop momentum, and its diagram is a three-loop integral. -/
theorem term_tree (P : Params) (D : Ct) (i : Fin 6) (j : Fin 3) (w : Fin 2) (p' p : Momentum)
    (t : Ends) : jointEnergyFirstIntegral 3 (raw P D (pieceHost i j (.tree 0 w)) p' p t) =
      jointEnergyFirstIntegral 3 (onPhoton P D i j (insertedPhoton P D (.tree 0 w)) p' p t) := by
  refine congrArg _ (funext fun k => ?_)
  refine (raw_piece P D i j (.tree 0 w) p' p t k).trans ?_
  unfold onPhoton insertedPhoton
  simp only [Mixed.input_tree, Mixed.tree_eq]
  rfl

/-- **The insertions on the photon `j` of the diagram `i`** replace the propagator of this photon by
`renormalizedPhoton`. -/
theorem sum_term (h : Physical P) (hd : lower P D) (he : 0 < P.ε) (h1 : P.ε ≤ 1)
    {i : Fin 6} {j : Fin 3} {t : Ends} (hs : Separated P D i j p' p t) :
    ∑ a, term P D p' p t (i, j, a) =
      jointEnergyFirstIntegral 3 (onPhoton P D i j (renormalizedPhoton P D) p' p t) := by
  have e (a : Fin 3) : term P D p' p t (i, j, a) = jointEnergyFirstIntegral 3
      (onPhoton P D i j (insertedPhoton P D (Mixed.first a)) p' p t) := by
    fin_cases a
    · exact hs.iterated
    · exact term_tree P D i j 0 p' p t
    · exact term_tree P D i j 1 p' p t
  simp only [e]
  rw [← QED.GradedProof.X1C.jointEnergyFirstIntegral_finsetSum _ _ fun a _ => hs.integrable a]
  refine congrArg _ (funext fun k => ?_)
  rw [onPhoton_sum]
  refine congrArg (fun G => onPhoton P D i j G p' p t k) ?_
  funext k a b
  exact sum_insertion h hd he h1 k a b

/-! ### The group -/

/-- The six three-loop light-by-light diagrams with the one-loop vacuum polarization in one photon,
summed over the three photons. In the diagram `i`, the propagator of the photon `j` is replaced by
`renormalizedPhoton`, which has a propagator on both sides of the polarization; the polarization is
renormalized if `lower P D` holds. The prefactor is `1 / i`.

With the plain propagators in all three photons, the integral for `i` is the signed value of the
contraction `repSD i` (`value_repSD`). In the namespace `QED.ChainProof.SetDLink`, the theorems
`sum_setD`, `exists_rep_setD` and `relabelK_repSD_inj` say that the six contractions `repSD i` are
the one-particle-irreducible graphs of the three-loop set (d), `QED.ThreeLoop.IsSetD`, at order
`e⁷`, each once up to renumbering of the vertices. -/
noncomputable def photonAmplitude : Amplitude := fun P D p' p ε μ => Matrix.of fun α β =>
  (1 / I) * ∑ i : Fin 6, ∑ j : Fin 3, jointEnergyFirstIntegral 3
    (onPhoton { P with ε } D i j (renormalizedPhoton { P with ε } D) p' p (α, β, μ))

/-- **Group IV(a) at finite regulators is the group (d) with one renormalized photon**, where the
bubble can be integrated first. -/
theorem shapeAmplitude_eq_photon (h : Physical P) (hd : lower P D) {ε : ℝ} (he : 0 < ε)
    (h1 : ε ≤ 1) (hs : ∀ i j t, Separated { P with ε } D i j p' p t) :
    shapeAmplitude (fun C g => IsSetIVa C g) P D p' p ε = photonAmplitude P D p' p ε := by
  have h' : Physical { P with ε } :=
    ⟨⟨h.he, h.hm, h.hγ, h.hΛ, h.h₁, h.h₂, h.ha, h.hb⟩, h.hL, h.ht⟩
  have hd' : lower { P with ε } D := hd
  funext μ
  ext α β
  rw [shapeAmplitude_eq_sum, photonAmplitude, Matrix.of_apply, Fintype.sum_prod_type]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => sum_term h' hd' he h1 (hs i j _)

/-- In the limit `ε → 0⁺` the three insertions on each photon of each diagram have the effect of
`renormalizedPhoton`: the difference between the sum of the three integrals and the integral of the
diagram with `renormalizedPhoton` tends to zero. -/
def Replaced (P : Params) (D : Ct) (p' p : Momentum) : Prop :=
  ∀ i j t, Tendsto (fun ε => (∑ a, term { P with ε } D p' p t (i, j, a)) -
    jointEnergyFirstIntegral 3 (onPhoton { P with ε } D i j
      (renormalizedPhoton { P with ε } D) p' p t)) (𝓝[>] 0) (𝓝 0)

/-- `Replaced` follows if the bubble can be integrated first for all sufficiently small `ε > 0`. -/
theorem replaced_of_separated (h : Physical P) (hd : lower P D)
    (hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j t, Separated { P with ε } D i j p' p t) :
    Replaced P D p' p := by
  intro i j t
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hs, self_mem_nhdsWithin, Ioc_mem_nhdsGT one_pos] with ε hs he h1
  have h' : Physical { P with ε } :=
    ⟨⟨h.he, h.hm, h.hγ, h.hΛ, h.h₁, h.h₂, h.ha, h.hb⟩, h.hL, h.ht⟩
  have hd' : lower { P with ε } D := hd
  exact (sub_eq_zero.mpr (sum_term h' hd' he h1.2 (hs i j t))).symm

/-- `Replaced` for all regulators of the limit, near the mass shell. -/
def AlwaysReplaced : Prop :=
  ∀ (P : Params) (D : Ct), Physical P → lower P D → ∃ Q > 0, ∀ p' p, shell P.m Q p' p →
    Replaced P D p' p

theorem approaches_iff (h : Replaced P D p' p) (V : Vertex) :
    Approaches (shapeAmplitude (fun C g => IsSetIVa C g) P D p' p) V ↔
      Approaches (photonAmplitude P D p' p) V := by
  refine forall_congr' fun μ => forall_congr' fun α => forall_congr' fun β => ?_
  have e : Tendsto (fun ε => shapeAmplitude (fun C g => IsSetIVa C g) P D p' p ε μ α β -
      photonAmplitude P D p' p ε μ α β) (𝓝[>] 0) (𝓝 0) := by
    have hl := (tendsto_finsetSum (Finset.univ : Finset (Fin 6)) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ => h i j (α, β, μ)).const_mul (1 / I)
    simp only [Finset.sum_const_zero, mul_zero] at hl
    refine hl.congr fun ε => ?_
    rw [shapeAmplitude_eq_sum, photonAmplitude, Matrix.of_apply, Fintype.sum_prod_type,
      ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  constructor
  · intro hV
    simpa using hV.sub e
  · intro hV
    simpa using e.add hV

theorem vertexValue_congr {Y Z : Amplitude} (he : P.e ≠ 0) (hm : 0 < P.m)
    (h : ∀ X D, Physical X → lower X D → ∃ Q > 0, ∀ p' p, shell X.m Q p' p →
      ∀ V, Approaches (Y X D p' p) V ↔ Approaches (Z X D p' p) V) {A : ℝ}
    (hY : VertexValue Y P A) : VertexValue Z P A := by
  intro η hη
  refine (KS.physical he hm).zip (hY η hη) fun X _ _ hX hc => ⟨hc.1, fun D hD => ?_⟩
  obtain ⟨Q, hQ, hq⟩ := hc.2 D hD
  obtain ⟨R, hR, hr⟩ := h X D hX.1 hD
  refine ⟨min Q R, lt_min hQ hR, fun p' p hp => ?_⟩
  obtain ⟨a, b, c, d, e, f⟩ := hp
  obtain ⟨h₁, h₂⟩ := hq p' p ⟨a, b, c, d, e, f.trans_le (min_le_left _ _)⟩
  have hr := hr p' p ⟨a, b, c, d, e, f.trans_le (min_le_right _ _)⟩
  exact ⟨h₁.imp fun V => (hr V).mp, fun V hV => h₂ V ((hr V).mpr hV)⟩

/-- **What group IV(a) needs from group (d).** Under `AlwaysReplaced` the coefficient of group IV(a)
is `A` if and only if the light-by-light diagrams of group (d), with the renormalized one-loop
vacuum polarization in one photon and summed over the three photons, have the coefficient `A` in the
same limit. -/
theorem isOrderNineLimit_IVa_iff (hs : AlwaysReplaced) {A : ℝ} :
    IsOrderNineLimit (fun C g => IsSetIVa C g) A ↔
      ∀ P : Params, P.e ≠ 0 → 0 < P.m → VertexValue photonAmplitude P A := by
  rw [isOrderNineLimit_iff]
  refine forall_congr' fun P => forall_congr' fun he => forall_congr' fun hm => ?_
  constructor
  · refine vertexValue_congr he hm fun X D hX hD => ?_
    obtain ⟨Q, hQ, hq⟩ := hs X D hX hD
    exact ⟨Q, hQ, fun p' p hp V => approaches_iff (hq p' p hp) V⟩
  · refine vertexValue_congr he hm fun X D hX hD => ?_
    obtain ⟨Q, hQ, hq⟩ := hs X D hX hD
    exact ⟨Q, hQ, fun p' p hp V => (approaches_iff (hq p' p hp) V).symm⟩

end QED.FourLoop.Ring

end
