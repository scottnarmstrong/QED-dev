/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.PowerCounting.BendPhoton
public import QED.FourLoop.PowerCounting.CutSolve

/-!
# The external flow through a one-particle irreducible photon graph

Let `C` be a one-particle irreducible graph with two external photons and at least two vertices.

* The external photons are attached to two different vertices, and these are not photon
  counterterms (`ends_ne`, `ct_inner`).
* The external momentum on line `i` is `flow C i • k` with a number `flow C i` (`extPart_flow`).
* No shift of the loop momenta removes the external momentum from all lines (`flow_ne`).
* A shift reduces it to at most `k / 2` on every line (`flow_half`), since every cut between the
  external vertices contains at least two lines.
-/

@[expose] public section

open MeasureTheory Filter QED.WickModel QED.PowerCounting QED.PowerCounting.Network
open QED.GradedProof.X0 QED.TwoLoop QED.TwoLoop.Routing
open scoped Classical

namespace QED.FourLoop.DressedLoop.Spectrum

noncomputable section

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}

/-- Two photon lines at a photon counterterm with an external leg coincide. -/
theorem ct_unique {j : Fin 2} {a : Wick.PhotonSlot κ} (ha : C.1.2 (.inl j) = .inr a)
    (hk : κ a.1 = .photonCt) {e e' : Line C} (he : e.ends.1 = a.1 ∨ e.ends.2 = a.1)
    (he' : e'.ends.1 = a.1 ∨ e'.ends.2 = a.1) : e = e' := by
  have hfer : ∀ f : FermionLine C, ¬ ((Line.ends (.inl f)).1 = a.1 ∨
      (Line.ends (.inl f)).2 = a.1) := by
    rintro f (h | h)
    · exact f.tail.2 ((congrArg κ h).trans hk)
    · exact f.1.2 ((congrArg κ h).trans hk)
  have hslot : ∀ b d : Wick.PhotonSlot κ, b.1 = a.1 → d.1 = a.1 → b ≠ a → d ≠ a → b = d := by
    rintro ⟨t, i⟩ ⟨s, j⟩ h h' hb hd
    obtain ⟨u, l⟩ := a
    change t = u at h
    change s = u at h'
    subst h
    subst h'
    have h2 : (κ s).photonSlots = 2 := by
      change κ s = _ at hk
      rw [hk]
      rfl
    have hi : i ≠ l := fun h => hb (by rw [h])
    have hj : j ≠ l := fun h => hd (by rw [h])
    congr 1
    refine Fin.ext ?_
    have h3 := i.2
    have h4 := j.2
    have h5 := l.2
    have h6 : i.val ≠ l.val := fun h => hi (Fin.ext h)
    have h7 : j.val ≠ l.val := fun h => hj (Fin.ext h)
    omega
  have hhead : ∀ g : PhotonLine C, g.head ≠ a := fun g h => by
    have hh := C.1.2.injective (((photon g).trans (congrArg Sum.inr h)).trans ha.symm)
    cases hh
  have hfoot : ∀ g : PhotonLine C, g.1 ≠ a := fun g h => by
    have hh := C.1.2.injective (((back g).trans (congrArg Sum.inr h)).trans ha.symm)
    cases hh
  have hmix : ∀ g g' : PhotonLine C, g.1 = g'.head → False := by
    intro g g' h
    have h1 : g.head = g'.1 := by
      have h2 := (photon g).symm.trans ((congrArg (fun b => C.1.2 (.inr b)) h).trans (back g'))
      exact Sum.inr.inj h2
    have hlt := key_lt g
    have hlt' := key_lt g'
    rw [h1, h] at hlt
    exact lt_asymm hlt hlt'
  rcases e with f | g
  · exact absurd he (hfer f)
  rcases e' with f | g'
  · exact absurd he' (hfer f)
  congr 1
  rcases he with he | he <;> rcases he' with he' | he'
  · exact Subtype.ext (hslot _ _ he he' (hfoot g) (hfoot g'))
  · exact (hmix g g' (hslot _ _ he he' (hfoot g) (hhead g'))).elim
  · exact (hmix g' g (hslot _ _ he' he (hfoot g') (hhead g))).elim
  · have h1 := hslot _ _ he he' (hhead g) (hhead g')
    have h2 := (back g).symm.trans ((congrArg (fun b => C.1.2 (.inr b)) h1).trans (back g'))
    exact Subtype.ext (Sum.inr.inj h2)

/-- A flow from `u` to `v` uses a line at `u`. -/
theorem drain_uses {u v : Fin N} (huv : u ≠ v) {f : Line C → ℝ}
    (h : drain C f = delta v - delta u) :
    ∃ e : Line C, (e.ends.1 = u ∨ e.ends.2 = u) ∧ f e ≠ 0 := by
  by_contra! h0
  have h1 : drain C f u = -1 := by
    rw [h]
    simp [delta, huv.symm]
  have h2 : drain C f u = 0 := by
    change (∑ e : Line C, _) = _
    refine Finset.sum_eq_zero fun e _ => ?_
    split_ifs with h3 h4 h4
    · rw [h0 e (Or.inl h4)]; ring
    · rw [h0 e (Or.inr h3)]; ring
    · rw [h0 e (Or.inl h4)]; ring
    · ring
  linarith

/-- **External photons are not attached to photon counterterms.** -/
theorem ct_inner (hc : IsOnePI C) (hN : 2 ≤ N) {j : Fin 2} {a : Wick.PhotonSlot κ}
    (ha : C.1.2 (.inl j) = .inr a) : κ a.1 ≠ .photonCt := by
  intro hk
  obtain ⟨v, hv⟩ : ∃ v : Fin N, a.1 ≠ v := by
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
    obtain ⟨v, hv⟩ := exists_ne a.1
    exact ⟨v, hv.symm⟩
  obtain ⟨f, hf⟩ := path (hc.2.1 a.1 v)
  obtain ⟨e, he, -⟩ := drain_uses hv hf.1
  obtain ⟨f', hf'⟩ := detour hc e a.1 v
  obtain ⟨e', he', hne⟩ := drain_uses hv hf'.1
  rw [ct_unique ha hk he' he] at hne
  exact hne (hf'.2.1 e rfl)

/-- **The external photons are attached to different vertices.** -/
theorem ends_ne (hc : IsOnePI C) (hN : 2 ≤ N) {a b : Wick.PhotonSlot κ}
    (ha : C.1.2 (.inl 0) = .inr a) (hb : C.1.2 (.inl 1) = .inr b) : a.1 ≠ b.1 := by
  intro h
  have hk := ct_inner hc hN ha
  have hab : a = b := by
    rcases a with ⟨t, i⟩
    rcases b with ⟨s, j⟩
    change t = s at h
    subst h
    congr 1
    refine Fin.ext ?_
    have h1 := i.2
    have h2 := j.2
    have h3 : (κ t).photonSlots ≤ 1 := by
      change κ t ≠ _ at hk
      cases hh : κ t <;> simp_all [Wick.VertexKind.photonSlots]
    omega
  have := C.1.2.injective (ha.trans ((congrArg Sum.inr hab).trans hb.symm))
  exact absurd (Sum.inl_injective this) (by decide)

/-! ### The flow -/

/-- The external momentum entering a vertex, in units of `k`. -/
def entry (C : Contraction 0 2 κ) (v : Fin N) : ℝ :=
  (if ∃ a : Wick.PhotonSlot κ, a.1 = v ∧ C.1.2 (.inl 0) = .inr a then 1 else 0) -
    if ∃ a : Wick.PhotonSlot κ, a.1 = v ∧ C.1.2 (.inl 1) = .inr a then 1 else 0

theorem external_entry (k : Fin 4 → ℝ) (v : Fin N) :
    externalMomentum C ![] ![] ![k, -k] v = entry C v • k := by
  simp only [externalMomentum, Finset.univ_eq_empty, Finset.sum_empty, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, sub_zero, entry]
  split_ifs <;> simp

/-- The external momentum on a line, in units of `k`. -/
def flow (C : Contraction 0 2 κ) (i : Line C) : ℝ :=
  if edgeChord (Enumeration.lineData C) (edgeOf i) then 0 else
    ∑ v ∈ edgeSide (Enumeration.lineData C) (edgeOf i), entry C v

theorem extPart_flow (k : Fin 4 → ℝ) (i : Line C) :
    extPart C ![] ![] ![k, -k] i = flow C i • k := by
  unfold extPart flow
  split_ifs
  · simp
  · rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun v _ => external_entry k v

theorem entry_eq {a b : Wick.PhotonSlot κ}
    (ha : C.1.2 (.inl 0) = .inr a) (hb : C.1.2 (.inl 1) = .inr b) :
    entry C = delta a.1 - delta b.1 := by
  funext v
  simp only [entry, photon_port ha, photon_port hb, Pi.sub_apply, delta]

theorem drain_flow (hc : IsOnePI C) : drain C (flow C) = -entry C := by
  have h := supply_origin (C := C) (po := ![]) (pi := ![])
    (q := ![Pi.single 0 1, -Pi.single 0 1]) (.of_one hc (by decide))
    (by simp [Fin.sum_univ_two]) 0
  funext v
  have h1 := h v
  have h2 : (fun i : Line C => PowerCounting.residual 0
      (extPart C ![] ![] ![Pi.single 0 1, -Pi.single 0 1] i)) =
      flow C := by
    funext i
    rw [extPart_flow]
    simp [PowerCounting.residual, project]
  rw [h2, external_entry] at h1
  have h3 : PowerCounting.residual 0 (entry C v • (Pi.single 0 1 : Fin 4 → ℝ)) = entry C v := by
    simp [PowerCounting.residual, project]
  rw [h3] at h1
  simp only [Pi.neg_apply]
  linarith

/-- The value of a row at a vector of numbers. -/
theorem evaluate_eq (u : Fin (n C) → ℝ) (i : Line C) :
    evaluate C u i = ∑ s, (coefficients C i s : ℝ) * u s := by
  simp [evaluate, reading]

theorem drain_evaluate (hc : IsOnePI C) (u : Fin (n C) → ℝ) : drain C (evaluate C u) = 0 :=
  funext fun v => routing hc.2.1 u v

/-- **The external flow cannot be removed.** -/
theorem flow_ne (hc : IsOnePI C) (hN : 2 ≤ N) (u : Fin (n C) → ℝ) :
    ∃ i, flow C i + ∑ s, (coefficients C i s : ℝ) * u s ≠ 0 := by
  by_contra! h
  have h1 : flow C + evaluate C u = 0 := funext fun i => by
    rw [Pi.add_apply, evaluate_eq, h i, Pi.zero_apply]
  have h2 := congrArg (drain C) h1
  rw [map_add, drain_flow hc, drain_evaluate hc, map_zero, add_zero] at h2
  obtain ⟨a, ha⟩ := photon_slot hc.1 0
  obtain ⟨b, hb⟩ := photon_slot hc.1 1
  have h3 := congrFun h2 a.1
  have h4 := ends_ne hc hN ha hb
  rw [entry_eq ha hb] at h3
  simp [delta, h4.symm] at h3

theorem drain_sign (f : Line C → ℝ) (v : Fin N) :
    ∑ i, sign Line.ends {v} i * f i = drain C f v := by
  change _ = ∑ e : Line C, _
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [sign, bit, Finset.mem_singleton]
  split_ifs <;> ring

theorem drain_cut (f : Line C → ℝ) (S : Finset (Fin N)) :
    ∑ i, sign Line.ends S i * f i = ∑ v ∈ S, drain C f v := by
  simp only [← drain_sign]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Network.boundary, Finset.sum_mul]

/-- Every cut between two vertices contains two lines. -/
theorem two_lines (hc : IsOnePI C) {u v : Fin N} {S : Finset (Fin N)}
    (h : ∑ w ∈ S, (delta v - delta u) w ≠ 0) :
    ∃ e e' : Line C, e ≠ e' ∧ sign Line.ends S e ≠ 0 ∧ sign Line.ends S e' ≠ 0 := by
  have h1 : ∀ f : Line C → ℝ, drain C f = delta v - delta u →
      ∃ e, sign Line.ends S e ≠ 0 ∧ f e ≠ 0 := by
    intro f hf
    by_contra! h0
    apply h
    rw [← hf, ← drain_cut]
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases hs : sign Line.ends S e = 0
    · rw [hs, zero_mul]
    · rw [h0 e hs, mul_zero]
  obtain ⟨f, hf⟩ := path (hc.2.1 u v)
  obtain ⟨e, he, -⟩ := h1 f hf.1
  obtain ⟨f', hf'⟩ := detour hc e u v
  obtain ⟨e', he', hne⟩ := h1 f' hf'.1
  exact ⟨e, e', fun h => hne (h ▸ hf'.2.1 e rfl), he, he'⟩

/-- **The external flow can be shifted to at most one half on every line.** -/
theorem flow_half (hc : IsOnePI C) :
    ∃ u : Fin (n C) → ℝ, ∀ i, |flow C i + ∑ s, (coefficients C i s : ℝ) * u s| ≤ 1 / 2 := by
  obtain ⟨a, ha⟩ := photon_slot hc.1 0
  obtain ⟨b, hb⟩ := photon_slot hc.1 1
  have he : -entry C = delta b.1 - delta a.1 := by rw [entry_eq ha hb, neg_sub]
  have hle : ∀ S : Finset (Fin N), ∑ w ∈ S, (delta b.1 - delta a.1) w ≤ 1 := by
    intro S
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, delta, Finset.sum_ite_eq]
    split_ifs <;> norm_num
  have hf : ∀ _x : Unit, feasible (Line.ends (C := C)) (-entry C) (fun _ => 1 / 2)
      Finset.univ := by
    intro _ S
    rw [he]
    by_cases h0 : ∑ w ∈ S, (delta b.1 - delta a.1) w = 0
    · rw [h0]
      exact Finset.sum_nonneg fun _ _ => by positivity
    · obtain ⟨e, e', hne, h1, h2⟩ := two_lines hc h0
      refine (hle S).trans ?_
      have h3 := abs_eq h1 (cases_sign _ _ _)
      have h4 := abs_eq h2 (cases_sign _ _ _)
      have h5 : ∑ i ∈ {e, e'}, |sign Line.ends S i| * (1 / 2 : ℝ) ≤
          capacity Line.ends (fun _ : Line C => 1 / 2) Finset.univ S :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => by positivity
      rw [Finset.sum_pair hne, h3, h4] at h5
      linarith
  obtain ⟨f, -, hk, hb'⟩ := solve (X := Unit) (b := fun _ => -entry C)
    (w := fun _ (_ : Line C) => 1 / 2) Line.ends Finset.univ (fun _ => continuous_const)
    (fun _ _ => by norm_num) (fun _ => continuous_const) (fun _ => by
      rw [he]
      simp [delta]) hf
  have hd : drain C (f () - flow C) = 0 := by
    rw [map_sub, drain_flow hc, sub_eq_zero]
    funext v
    rw [← drain_sign]
    exact hb' () v
  obtain ⟨u, hu⟩ := free_coordinates _ hd
  refine ⟨u, fun i => ?_⟩
  rw [← evaluate_eq, hu, Pi.sub_apply, add_sub_cancel]
  exact hk () i

end

end QED.FourLoop.DressedLoop.Spectrum

end
