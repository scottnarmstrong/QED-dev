/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.SpectrumFlow
public import QED.FourLoop.SetOneC.SpectrumLines
public import QED.FourLoop.PowerCounting.FlowRotation
public import QED.FourLoop.PowerCounting.FrameReal
public import QED.FourLoop.Roster.SourcePairs
import QED.ChainProof.SetDCovParam

/-!
# The spectral representation of a photon graph

`graph_spectrum`: every one-particle irreducible graph with two external photons and at least two
vertices, of order at most `e ^ 6`, has a spectral representation for `0 < ε ≤ 1`. The vertices may
be counterterms of any level. The number of loops is not restricted otherwise.

The integrand is a sum, over the spin and polarization indices and over the terms of the flavour
sum, of products of lines. Each product satisfies the conditions of `Sound`, so the integrand is
fitting. The integral is covariant under reflections.
-/

@[expose] public section

open MeasureTheory Filter QED.WickModel QED.PowerCounting
open QED.GradedProof.X0 QED.TwoLoop QED.TwoLoop.Routing QED.Graded
open QED.ChainPilot.Dispersion
open scoped Classical

namespace QED.FourLoop.DressedLoop.Spectrum

noncomputable section

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}

/-! ### Counting -/

/-- The number of additional letters which a vertex can cause. -/
def extra (k : Wick.VertexKind) : ℕ :=
  match k with
  | .gauge => 0
  | .gaugeCt => 0
  | .fermionCt => 1
  | .photonCt => 2

theorem extra_le (k : Wick.VertexKind) : extra k ≤ k.order := by
  cases k <;> simp [extra, Wick.VertexKind.order]

/-- **At order `e ^ 6` there are at most four additional letters.** -/
theorem extra_sum (hc : IsOnePI C) (hN : 2 ≤ N) {g : Grading κ} (ho : gradedOrder κ g ≤ 6) :
    ∑ t, extra (κ t) ≤ 4 := by
  obtain ⟨a, ha⟩ := photon_slot hc.1 0
  obtain ⟨b, hb⟩ := photon_slot hc.1 1
  have hab := ends_ne hc hN ha hb
  have hone : ∀ {j : Fin 2} {a : Wick.PhotonSlot κ}, C.1.2 (.inl j) = .inr a →
      extra (κ a.1) + 1 ≤ (κ a.1).order := by
    intro j a ha
    have h1 := ct_inner hc hN ha
    have h2 := a.2.2
    cases hk : κ a.1 <;> simp_all [extra, Wick.VertexKind.order, Wick.VertexKind.photonSlots]
  have h1 : ∑ t, (extra (κ t) + ((if t = a.1 then 1 else 0) + if t = b.1 then 1 else 0)) ≤
      ∑ t, (κ t).order := by
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases h2 : t = a.1
    · have h3 : t ≠ b.1 := fun h => hab (h2.symm.trans h)
      subst h2
      simpa [h3] using hone ha
    · by_cases h3 : t = b.1
      · subst h3
        simpa [h2] using hone hb
      · simpa [h2, h3] using extra_le (κ t)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  unfold gradedOrder at ho
  omega

variable {α β : Wick.FermionVertex κ → Fin 4}

theorem spare_spin (ha : Permitted α β C) :
    ∑ f : FermionLine C, (spinOrder α β f - 1) ≤ ∑ t, if κ t = .fermionCt then 1 else 0 := by
  have h1 : ∀ f : FermionLine C, spinOrder α β f - 1 ≤ if κ f.1.1 = .fermionCt then 1 else 0 := by
    intro f
    have := spin_exact α β ha f
    unfold atSpin at this
    split_ifs at this ⊢ <;> omega
  refine (Finset.sum_le_sum fun f _ => h1 f).trans ?_
  have hinj : Function.Injective fun f : FermionLine C => f.1.1 := fun f f' h =>
    Subtype.ext (Subtype.ext h)
  rw [← Finset.sum_image (f := fun t => if κ t = .fermionCt then 1 else 0) hinj.injOn]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem spare_light :
    ∑ u : PhotonLine C, (lightOrder u - 2) ≤ ∑ t, if κ t = .photonCt then 2 else 0 := by
  let w : Wick.PhotonSlot κ → ℕ := fun a => if κ a.1 = .photonCt then 1 else 0
  have h1 : ∀ u : PhotonLine C, lightOrder u - 2 ≤ w u.head + w u.1 := by
    intro u
    unfold lightOrder lightDegree atSlot
    simp only [w]
    split_ifs <;> omega
  refine (Finset.sum_le_sum fun u _ => h1 u).trans ?_
  have h2 : ∑ u : PhotonLine C, (w u.head + w u.1) = ∑ a : PhotonLine C ⊕ PhotonLine C,
      w (side a) := by
    rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    rfl
  rw [h2, ← Finset.sum_image (f := w) side_inj.injOn]
  refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun t _ => ?_
  simp only [w]
  split_ifs with h
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, h]
    simp [Wick.VertexKind.photonSlots]
  · simp

/-! ### The conditions on the lines -/

theorem flow_int (i : Line C) : ∃ z : ℤ, flow C i = z := by
  have h1 : ∀ v, ∃ z : ℤ, entry C v = z := fun v => by
    unfold entry
    split_ifs
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨0, by simp⟩
  choose z hz using h1
  unfold flow
  split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨∑ v ∈ edgeSide (Enumeration.lineData C) (edgeOf i), z v, by
      push_cast
      exact Finset.sum_congr rfl fun v _ => hz v⟩

theorem loops_pos (hc : IsOnePI C) (hN : 2 ≤ N) : 0 < n C := by
  by_contra h0
  have h0 : n C = 0 := by omega
  have hemp : IsEmpty (Fin (n C)) := by rw [h0]; infer_instance
  obtain ⟨u, hu⟩ := flow_half hc
  obtain ⟨i, hi⟩ := flow_ne hc hN u
  have h1 := hu i
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1 hi
  obtain ⟨z, hz⟩ := flow_int (C := C) i
  rw [hz] at h1 hi
  have h2 : (1 : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast Int.one_le_abs (by exact_mod_cast hi : z ≠ 0)
  linarith

/-- **The lines of a graph satisfy the conditions of power counting and of the flow.** -/
theorem graph_sound (P : Params) (hc : IsOnePI C) (hN : 2 ≤ N) (ha : Permitted α β C)
    {g : Grading κ} (ho : gradedOrder κ g ≤ 6) {a : Masses (FermionLine C)}
    (h : paid (massCount α β) a) :
    Sound (coefficients C) (flow C) (full P a) (degrees α β C) := by
  have hi := both (.of_one hc (by decide)) (adequate P α β ha h)
  refine ⟨loops_pos hc hN, fun u hu => ?_, ?_, proper P α β ha h, hi.1, hi.2, flow_ne hc hN,
    fun b hb => ?_, ?_⟩
  · refine separate C (funext fun i => ?_)
    rw [evaluate_eq, hu i, evaluate_eq]
    simp
  · rintro (f | u)
    · exact h.1 f
    · simp [full]
  · obtain ⟨u, hu⟩ := flow_half hc
    exact ⟨u, fun i => (hu i).trans hb.le⟩
  · rw [Fintype.sum_sum_type]
    have h1 : ∑ f : FermionLine C, (degrees α β C (.inl f) - (full P a (.inl f)).length) ≤
        ∑ f : FermionLine C, (spinOrder α β f - 1) := by
      refine Finset.sum_le_sum fun f _ => ?_
      have := h.1 f
      change spinOrder α β f - (a f).length ≤ _
      omega
    have h2 : ∑ u : PhotonLine C, (degrees α β C (.inr u) - (full P a (.inr u)).length) =
        ∑ u : PhotonLine C, (lightOrder u - 2) := rfl
    have h3 := extra_sum hc hN ho
    have h4 : ∑ t, extra (κ t) = ∑ t, ((if κ t = .fermionCt then 1 else 0) +
        if κ t = .photonCt then 2 else 0) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      cases κ t <;> simp [extra]
    rw [Finset.sum_add_distrib] at h4
    have h5 := spare_spin ha
    have h6 := spare_light (C := C)
    omega

/-! ### The integrand -/

variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
variable (α β) (lor : Wick.PhotonSlot κ → Fin 4)

/-- The external vertices do not depend on the momenta. -/
theorem lightBoundary_one (hc : IsOnePI C) (hN : 2 ≤ N) (q : Fin 2 → Fin 4 → ℝ) :
    lightBoundary P Φ D g α β lor q C = 1 := by
  unfold lightBoundary outside
  refine Finset.prod_eq_one fun b hb => ?_
  have hb' : ∀ s : PhotonLine C ⊕ PhotonLine C, side s ≠ b := fun s hs =>
    Finset.mem_compl.mp hb (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩)
  have hk : κ b.1 ≠ .photonCt := by
    cases hd : C.1.2 (.inr b) with
    | inl j =>
      have h1 : C.1.2 (.inl j) = .inr b := by rw [← hd]; exact (C.2 _).1
      exact ct_inner hc hN h1
    | inr d =>
      have h1 : C.1.2 (.inr d) = .inr b := by rw [← hd]; exact (C.2 _).1
      have hne : b ≠ d := fun h => (C.2 (.inr b)).2 (by rw [hd, h])
      rcases lt_trichotomy (Wick.photonKey b) (Wick.photonKey d) with hlt | heq | hlt
      · exact absurd rfl (hb' (.inr ⟨b, d, hd, hlt⟩))
      · exact absurd (Chord.photonKey_injective heq) hne
      · refine absurd ?_ (hb' (.inl ⟨d, b, h1, hlt⟩))
        exact Sum.inr.inj ((photon (C := C) ⟨d, b, h1, hlt⟩).symm.trans h1)
  unfold lightAt lightVertex
  rw [ite_eq_right fun h => hk h.2]

variable [Fintype F]

/-- **One term of the integrand is fitting.** -/
theorem fit_term {P : Params} (hP : 0 < floor P) (hv : PV Φ.mass Φ.coeff)
    (hM : ∀ f, floor P ≤ Φ.mass f) (hc : IsOnePI C) (hN : 2 ≤ N) (ho : gradedOrder κ g ≤ 6) :
    Fit (floor P) (coefficients C) (flow C)
      fun ε K => PowerCounting.term { P with ε } Φ D g α β lor K := by
  by_cases ha : Permitted α β C
  · obtain ⟨W⟩ := closed Φ hv (massCount (C := C) α β) (parity α β)
    have hm : ∀ r, ∀ i, ∀ M ∈ full P (particle Φ (W.den r)) i, floor P ≤ M := by
      rintro r (f | u) M hM'
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hM'
        exact hM x
      · change M ∈ [P.mγ, P.Λ] at hM'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hM'
        rcases hM' with rfl | rfl
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
    refine (Fit.sum Finset.univ (fun r ε K => W.weight r * ∏ i,
      (numerators P Φ D g α β lor C i (K i) *
        dProd ε (full P (particle Φ (W.den r)) i) (K i))) fun r _ =>
      (fit_lines (graph_sound P hc hN ha ho (paid_map Φ (W.pass r)))
        (polynomial P Φ D g α β lor) hP.le (hm r)).times _).congr fun ε hε _ K => ?_
    rw [PowerCounting.term, value_real Φ W (ε := ({ P with ε } : Params).ε) hε, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_left_comm, pieces]
    rfl
  · refine Fit.zero.congr fun ε _ _ K => ?_
    rw [PowerCounting.term, skeleton, forbidden { P with ε } Φ D g α β lor ha (fun f => K (.inl f)),
      zero_mul, zero_mul]

variable [DecidableEq F]

/-- **The integrand of a graph**, as a function of its line momenta. -/
theorem fit_graph {P : Params} (hP : 0 < floor P) (hv : PV Φ.mass Φ.coeff)
    (hM : ∀ f, floor P ≤ Φ.mass f) (hc : IsOnePI C) (hN : 2 ≤ N) (hd : Shared Φ D g C)
    (ho : gradedOrder κ g ≤ 6) (μ : Fin 2 → Fin 4) :
    ∃ f : ℝ → (Line C → Fin 4 → ℝ) → ℂ, Fit (floor P) (coefficients C) (flow C) f ∧
      ∀ ε : ℝ, 0 < ε → ∀ (q : Fin 2 → Fin 4 → ℝ) K,
        Graded.regulatedAmplitude { P with ε } Φ D C g ![] q K ![] ![] μ = f ε K := by
  refine ⟨_, Fit.sum Finset.univ _ fun a _ => Fit.sum Finset.univ _ fun b _ =>
    Fit.sum Finset.univ _ fun l _ => (fit_term (α := a) (β := b) (lor := l)
      Φ D g hP hv hM hc hN ho).times
      (matchLegs a b l ![] ![] μ C * spinBoundary P Φ D g a b l ![] C), fun ε hε q K => ?_⟩
  rw [combine { P with ε } Φ D g ![] q K ![] ![] μ hd hε.ne']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [PowerCounting.boundary, lightBoundary_one (α := a) (β := b) (lor := l) _ Φ D g hc hN, mul_one]
  rfl

/-- **The spectral representation of a graph.** -/
theorem graph_spectrum {P : Params} (hP : 0 < floor P) (hv : PV Φ.mass Φ.coeff)
    (hM : ∀ f, floor P ≤ Φ.mass f) (hc : IsOnePI C) (hN : 2 ≤ N) (hd : Shared Φ D g C)
    (ho : gradedOrder κ g ≤ 6) :
    HasSpectrum P 1 fun ε k u v =>
      Graded.contractionValue { P with ε } Φ D C g ![] ![] ![k, -k] ![] ![] ![u, v] := by
  choose f hf he using fun μ => fit_graph Φ D g hP hv hM hc hN hd ho μ
  set z : ℂ := (((2 * Real.pi) ^ (4 * loopCount C) : ℝ) : ℂ)⁻¹ with hz
  have hval : ∀ ε : ℝ, 0 < ε → ∀ (k : Fin 4 → ℝ) u v,
      Graded.contractionValue { P with ε } Φ D C g ![] ![] ![k, -k] ![] ![] ![u, v] =
        z * jointEnergyFirstIntegral (n C) fun ℓ => f ![u, v] ε fun i =>
          momentum (coefficients C i) (flow C i • k) ℓ := by
    intro ε hε k u v
    unfold Graded.contractionValue
    rw [QED.TwoLoop.ClassLimit.jointEnergyFirstIntegral_const_mul]
    congr 2
    funext ℓ
    rw [he _ ε hε]
    congr 1
    funext i
    rw [PowerCounting.momentum_eq, extPart_flow]
  refine Laurent.spectrum (fun u v => ((hf ![u, v]).laurent.times z).congr
    fun ε hε _ k => (hval ε hε k u v).symm) fun ε hε h1 a ha k => ?_
  have hS := QED.TwoLoop.ReflCovariance.isSpinLift_reflect ha
  set M := QED.Dirac.reflectMatrix a with hMd
  have hL : Lorentz M := ⟨QED.ChainProof.SetDCov.wickCovMetric_map hS, fun p => by
    rw [hMd, QED.Dirac.reflectMatrix_mulVec, QED.Dirac.dot_reflect ha]⟩
  funext u v
  have hk : QED.Dirac.reflect a k = M.mulVec k := (QED.Dirac.reflectMatrix_mulVec a k).symm
  have hamp : ∀ K : Line C → Fin 4 → ℝ, f ![u, v] ε (fun i => M.mulVec (K i)) =
      ∑ p : Frame.Pair, ((M u p.1 : ℝ) : ℂ) * ((M v p.2 : ℝ) : ℂ) * f ![p.1, p.2] ε K := by
    intro K
    have h2 := Frame.real_law { P with ε } Φ D g ![] ![k, -k] K hc.1 hS
      (Source.lightPair (u, v))
    rw [← Equiv.sum_comp Source.lightPair] at h2
    simp only [Source.light_action] at h2
    rw [← he _ ε hε (Frame.act M ![k, -k])]
    simp only [← he _ ε hε ![k, -k]]
    have h3 : Frame.act M (![] : Fin 0 → Fin 4 → ℝ) = ![] := funext fun i => i.elim0
    unfold Frame.weighted at h2
    rw [h3] at h2
    exact h2
  simp only [hval ε hε, hk]
  rw [(hf ![u, v]).covariant ε hε h1 M hL]
  simp only [hamp]
  rw [QED.GradedProof.SE2.jointEnergyFirstIntegral_sum Finset.univ
    (fun p : Frame.Pair => ((M u p.1 : ℝ) : ℂ) * ((M v p.2 : ℝ) : ℂ)) _
    fun p _ => (hf ![p.1, p.2]).regular ε hε h1 k]
  unfold QED.GradedProof.VP2.rAct
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  ring

end

end QED.FourLoop.DressedLoop.Spectrum

end
