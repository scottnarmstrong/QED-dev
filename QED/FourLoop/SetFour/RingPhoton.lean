/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.RingEntry

/-!
# The light-by-light diagrams with general photon functions

`photonGraph P D i G` is the integrand of the three-loop light-by-light diagram `i` in the routing
`SetDNest.sdMom`, where `G j` is written in place of the propagator of the photon that ends at the
open vertex `j`.

* `raw_plain`: with the regulated propagators it is the integrand of the diagram without insertion,
  and `value_repSD` says that its integral is the signed value of the contraction `repSD i`.
* `raw_piece`: with an insertion on the photon `j`, the integrand is the same expression with
  `G j = light · insertion · light`. This is an identity at every loop momentum.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
open QED.ChainPilot
open QED.ChainPilot.Mixed (Piece Id Duo Ends Linear basis realize light inner)
open QED.ChainPilot.Marked (Rule Tip openNode one applyAt atProbe)
open QED.Graded QED.OrderNine QED.TwoLoop
open Complex QED.Dirac

namespace QED.FourLoop.Ring

/-- The light-by-light diagram `i` without an insertion. -/
abbrev plainHost (i : Fin 6) : Host where
  m := 2
  c := 3
  b := 6
  w := 3
  r := 0
  s := 3
  l := 3 + 0
  A := fun j => j.elim0
  rule := ![.gauge (some 2), .gauge (some 1), .gauge (some 0)]
  ringRule := ![.gauge none, .gauge (some 3), .gauge (some 4), .gauge (some 5)]
  probe := .inr 0
  start := ![.inl 0, .inl 1, .inl 2]
  stop := fun k => .inl ((partner i k).natAdd 3)
  electron := ![basis (.inr false) + absorbed 0 2,
    basis (.inr false) + absorbed 0 2 + absorbed 0 1]
  ring := ![basis (.inl (Fin.castAdd _ 2)) - basis (.inr true) + basis (.inr false),
    basis (.inl (Fin.castAdd _ 2)) - absorbed 0 (source i 2) - absorbed 0 (source i 1),
    basis (.inl (Fin.castAdd _ 2)) - absorbed 0 (source i 2),
    basis (.inl (Fin.castAdd _ 2))]
  light := fun k => -absorbed 0 k
  feed := fun j => j.elim0
  mainLoop := Fin.castAdd _
  localLoop := fun j => j.elim0

/-- The momentum that the photon `j` brings to the open line. -/
noncomputable def photonMomentum (p' p : Momentum) (k : Fin 3 → Momentum) : Fin 3 → Momentum :=
  ![k 0, k 1, p' - p - k 0 - k 1]

/-- The light-by-light diagram `i` with the function `G j` in place of the propagator of the photon
that ends at the open vertex `j`. The indices `0, 1, 2` belong to the open vertices, and
`3, 4, 5` to the loop vertices. -/
noncomputable def photonGraph (P : Params) (D : Ct) (i : Fin 6)
    (G : Fin 3 → Momentum → Id → Id → ℂ) (p' p : Momentum) (t : Ends)
    (k : Fin 3 → Momentum) : ℂ :=
  ∑ d : Fin 6 → Id, Mixed.norm 3 * (openChain P D (plainHost i) p' p k t (d, fun j => j.elim0) *
      ringLoop P D (plainHost i) p' p k t.2.2 (d, fun j => j.elim0)) *
    ∏ j, G j (photonMomentum p' p k j) (d (j.castAdd 3)) (d ((partner i j).natAdd 3))

/-- A photon line with the insertion `Y`: propagator, insertion, propagator. -/
noncomputable def dressed (P : Params) (Y : Momentum → Duo → ℂ) (k : Momentum) (a b : Id) : ℂ :=
  ∑ c : Duo, light P k a c.1 * Y k c * light P k c.2 b

/-! ### Momenta -/

section Momenta

variable {l : ℕ} (p' p : Momentum) (ℓ : Fin l → Momentum)

theorem realize_loop (i : Fin l) : realize p' p ℓ (basis (.inl i)) = ℓ i := by
  simp [realize, basis]

theorem realize_in : realize p' p ℓ (basis (.inr false)) = p := by simp [realize, basis]

theorem realize_out : realize p' p ℓ (basis (.inr true)) = p' := by simp [realize, basis]

theorem realize_absorbed {d : ℕ} (ℓ : Fin (3 + d) → Momentum) (j : Fin 3) :
    realize p' p ℓ (absorbed d j) = photonMomentum p' p (ℓ ∘ Fin.castAdd d) j := by
  fin_cases j
  · exact realize_loop ..
  · exact realize_loop ..
  · change realize p' p ℓ (basis (.inr true) - basis (.inr false) - basis (.inl (Fin.castAdd d 0)) -
      basis (.inl (Fin.castAdd d 1))) = p' - p - ℓ (Fin.castAdd d 0) - ℓ (Fin.castAdd d 1)
    simp only [map_sub, realize_loop, realize_in, realize_out]

end Momenta

variable (P : Params) (D : Ct) (i : Fin 6) (j : Fin 3) (A : Piece) (p' p : Momentum) (t : Ends)

theorem electron_eq (ℓ : Fin (3 + A.d) → Momentum) (e : Fin 2) :
    realize p' p ℓ ((pieceHost i j A).electron e) =
      realize p' p (ℓ ∘ Fin.castAdd A.d) ((plainHost i).electron e) := by
  fin_cases e
  · change realize p' p ℓ (basis (.inr false) + absorbed A.d 2) =
      realize (l := 3 + 0) p' p (ℓ ∘ Fin.castAdd A.d) (basis (.inr false) + absorbed 0 2)
    simp only [map_add, realize_in, realize_absorbed]
    rfl
  · change realize p' p ℓ (basis (.inr false) + absorbed A.d 2 + absorbed A.d 1) =
      realize (l := 3 + 0) p' p (ℓ ∘ Fin.castAdd A.d)
        (basis (.inr false) + absorbed 0 2 + absorbed 0 1)
    simp only [map_add, realize_in, realize_absorbed]
    rfl

theorem ring_eq (ℓ : Fin (3 + A.d) → Momentum) (e : Fin 4) :
    realize p' p ℓ ((pieceHost i j A).ring e) =
      realize p' p (ℓ ∘ Fin.castAdd A.d) ((plainHost i).ring e) := by
  fin_cases e
  · change realize p' p ℓ (basis (.inl (Fin.castAdd _ 2)) - basis (.inr true) +
        basis (.inr false)) = realize (l := 3 + 0) p' p (ℓ ∘ Fin.castAdd A.d)
      (basis (.inl (Fin.castAdd _ 2)) - basis (.inr true) + basis (.inr false))
    simp only [map_add, map_sub, realize_loop, realize_in, realize_out]
    rfl
  · change realize p' p ℓ (basis (.inl (Fin.castAdd _ 2)) - absorbed A.d (source i 2) -
        absorbed A.d (source i 1)) = realize (l := 3 + 0) p' p (ℓ ∘ Fin.castAdd A.d)
      (basis (.inl (Fin.castAdd _ 2)) - absorbed 0 (source i 2) - absorbed 0 (source i 1))
    simp only [map_sub, realize_loop, realize_absorbed]
    rfl
  · change realize p' p ℓ (basis (.inl (Fin.castAdd _ 2)) - absorbed A.d (source i 2)) =
      realize (l := 3 + 0) p' p (ℓ ∘ Fin.castAdd A.d)
      (basis (.inl (Fin.castAdd _ 2)) - absorbed 0 (source i 2))
    simp only [map_sub, realize_loop, realize_absorbed]
    rfl
  · change realize p' p ℓ (basis (.inl (Fin.castAdd _ 2))) =
      realize (l := 3 + 0) p' p (ℓ ∘ Fin.castAdd A.d) (basis (.inl (Fin.castAdd _ 2)))
    simp only [realize_loop]
    rfl

/-- The open line does not see the insertion. -/
theorem openChain_eq (ℓ : Fin (3 + A.d) → Momentum) (d : Keys (pieceHost i j A)) :
    openChain P D (pieceHost i j A) p' p ℓ t d =
      openChain P D (plainHost i) p' p (ℓ ∘ Fin.castAdd A.d) t (d.1, fun j => j.elim0) := by
  have h : incoming (pieceHost i j A) p' p ℓ =
      incoming (plainHost i) p' p (ℓ ∘ Fin.castAdd A.d) := by
    funext e
    cases e using Fin.cases with
    | zero => rfl
    | succ e => exact electron_eq i j A p' p ℓ e
  unfold openChain
  refine Finset.sum_congr rfl fun y _ => congrArg₂ _ (Finset.prod_congr rfl fun e _ => ?_)
    (Finset.prod_congr rfl fun e _ => ?_)
  · unfold atOpen
    rw [h]
  · exact congrArg (fun u => (1 / I) * QED.OneLoop.electronPropagator P.m P.ε u (y.2 e) (y.1 e))
      (electron_eq i j A p' p ℓ e)

/-- The light-by-light loop does not see the insertion. -/
theorem ringLoop_eq (ℓ : Fin (3 + A.d) → Momentum) (μ : Id) (d : Keys (pieceHost i j A)) :
    ringLoop P D (pieceHost i j A) p' p ℓ μ d =
      ringLoop P D (plainHost i) p' p (ℓ ∘ Fin.castAdd A.d) μ (d.1, fun j => j.elim0) := by
  unfold ringLoop ringTrace
  refine congrArg Neg.neg (Finset.sum_congr rfl fun f _ => congrArg _ ?_)
  refine Finset.sum_congr rfl fun y _ => congrArg₂ _ (Finset.prod_congr rfl fun e _ => ?_)
    (Finset.prod_congr rfl fun e _ => ?_)
  · unfold atRing
    exact congrArg (fun u => openNode P D f (fun a => a.elim μ d.1) u (y.1 e) (y.2 e)
      ((plainHost i).ringRule e)) (ring_eq i j A p' p ℓ e)
  · exact congrArg (fun u => (1 / I) * QED.OneLoop.electronPropagator ((flavors P).mass f) P.ε u
      (y.2 e) (y.1 (e + 1))) (ring_eq i j A p' p ℓ e)

theorem photon_link {l : ℕ} (ℓ : Fin (3 + l) → Momentum) (e : Fin 3) (a b : Id) :
    light P (realize p' p ℓ (-absorbed l e)) a b =
      light P (photonMomentum p' p (ℓ ∘ Fin.castAdd l) e) a b := by
  rw [map_neg, Mixed.light_neg, realize_absorbed]

/-- **The diagram without an insertion.** -/
theorem raw_plain (k : Fin 3 → Momentum) :
    raw P D (plainHost i) p' p t k = photonGraph P D i (fun _ => light P) p' p t k := by
  unfold raw photonGraph
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_eq_single (fun j => j.elim0) (fun x hx => (hx (funext fun j => j.elim0)).elim),
    Fin.prod_univ_zero, mul_one, ← mul_assoc (Mixed.norm _)]
  have h : Ring.links P (plainHost i) p' p k (d, fun j => j.elim0) =
      ∏ j, light P (photonMomentum p' p k j) (d (j.castAdd 3)) (d ((partner i j).natAdd 3)) := by
    unfold Ring.links
    refine Finset.prod_congr rfl fun e _ => ?_
    refine (photon_link P p' p (l := 0) k e _ _).trans ?_
    fin_cases e <;> rfl
  exact congrArg (Mixed.norm 3 * (openChain P D (plainHost i) p' p k t (d, fun j => j.elim0) *
    ringLoop P D (plainHost i) p' p k t.2.2 (d, fun j => j.elim0)) * ·) h

/-! ### The six contractions of the three-loop set (d) -/

section Rep

open QED.ChainProof.SetDLink QED.ChainProof.SetDNest

/-- The sites, ports and lines of `repSD i`. -/
def plainData (i : Fin 6) : Data (repSD i) (plainHost i) where
  v := Sum.elim ![fvSD 2, fvSD 1, fvSD 0]
    (Sum.elim ![fvSD 3, fvSD 4, fvSD 5, fvSD 6] fun x => x.1.elim0)
  z := fun x => x.1.elim0
  a := Sum.elim (atProbe (psSD 3) ![psSD 0, psSD 1, psSD 2, psSD 4, psSD 5, psSD 6])
    fun x => x.1.elim0
  e := Sum.elim ![sdFermion i 1, sdFermion i 0]
    (Sum.elim ![sdFermion i 2, sdFermion i 3, sdFermion i 4, sdFermion i 5] fun x => x.1.elim0)
  g := Sum.elim (sdPhoton i) fun x => x.1.elim0
  rev := fun _ => false
  labels := ![.inl 1, .inl 0, .inr (.inl 0)]

theorem plain_valid : ∀ i, Valid (plainData i) 0 := by
  intro i
  constructor <;> revert i <;> decide +kernel

theorem plain_wired (i : Fin 6) : Wired (plainHost i) := fun x => x.1.elim0

theorem plain_conserved : ∀ i, Conserved (plainData i) := by
  unfold Conserved
  decide +kernel

theorem plain_invertible (i : Fin 6) : Invertible (plainData i) := by
  refine ⟨Matrix.of ![![-1, 0, 0], ![1, -1, 0], ![0, 0, 1]], ?_⟩
  simp only [Matrix.mul_apply, Matrix.one_apply]
  revert i
  decide +kernel

/-- `photonGraph` with the regulated propagators is the three-loop diagram: its energy-first
integral is the signed value of the contraction `repSD i`. -/
theorem value_repSD (i : Fin 6) (P : Params) (D : Ct) (p' p : Momentum) (t : Ends) :
    (fermionSign (repSD i) : ℂ) *
      Graded.contractionValue P (flavors P) D (repSD i) 0 (fun _ => p') (fun _ => p)
        (fun _ => p' - p) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      jointEnergyFirstIntegral 3 (photonGraph P D i (fun _ => light P) p' p t) := by
  rw [(plain_valid i).value (plain_wired i) (plain_conserved i) (plain_invertible i)]
  exact congrArg (jointEnergyFirstIntegral 3) (funext (raw_plain P D i p' p t))

end Rep

/-- **An insertion on one photon.** At every value of the loop momenta, the integrand of the
light-by-light diagram `i` with the piece `A` on the photon `j` is the integrand of the diagram with
the propagator of this photon replaced by propagator, insertion, propagator. The loop momenta of the
piece appear only there. -/
theorem raw_piece (ℓ : Fin (3 + A.d) → Momentum) :
    raw P D (pieceHost i j A) p' p t ℓ =
      photonGraph P D i (Function.update (fun _ => light P) j
        (dressed P fun k c => I * inner P D A k (ℓ ∘ Fin.natAdd 3) c)) p' p t
        (ℓ ∘ Fin.castAdd A.d) := by
  unfold raw photonGraph
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [openChain_eq, ringLoop_eq, Fin.prod_univ_one]
  set K := photonMomentum p' p (ℓ ∘ Fin.castAdd A.d)
  have hf : feed (pieceHost i j A) p' p ℓ 0 = K j := realize_absorbed p' p ℓ j
  have h (x : Fin 1 → Duo) : Ring.links P (pieceHost i j A) p' p ℓ (d, x) =
      (∏ e, if e = j then light P (K e) (d (e.castAdd 3)) (x 0).1
        else light P (K e) (d (e.castAdd 3)) (d ((partner i e).natAdd 3))) *
      light P (K j) (x 0).2 (d ((partner i j).natAdd 3)) := by
    unfold Ring.links
    rw [Fin.prod_univ_castSucc]
    refine congrArg₂ _ (Finset.prod_congr rfl fun e _ => ?_) ?_
    · simp only [Fin.snoc_castSucc, photon_link]
      fin_cases e <;> split_ifs <;> rfl
    · simp only [Fin.snoc_last, photon_link]
      rfl
  have hp (Y : Id → Id → ℂ) : (∏ e, Function.update (fun _ => light P) j (fun _ => Y) e (K e)
        (d (e.castAdd 3)) (d ((partner i e).natAdd 3))) =
      Y (d (j.castAdd 3)) (d ((partner i j).natAdd 3)) *
        ∏ e ∈ Finset.univ.erase j, light P (K e) (d (e.castAdd 3))
          (d ((partner i e).natAdd 3)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    refine congrArg _ (Finset.prod_congr rfl fun e he => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  have hu : (∏ e, Function.update (fun _ => light P) j
        (dressed P fun k c => I * inner P D A k (ℓ ∘ Fin.natAdd 3) c) e (K e)
        (d (e.castAdd 3)) (d ((partner i e).natAdd 3))) =
      dressed P (fun k c => I * inner P D A k (ℓ ∘ Fin.natAdd 3) c) (K j)
        (d (j.castAdd 3)) (d ((partner i j).natAdd 3)) *
        ∏ e ∈ Finset.univ.erase j, light P (K e) (d (e.castAdd 3))
          (d ((partner i e).natAdd 3)) := by
    rw [← hp]
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : e = j
    · subst he
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne he, Function.update_of_ne he]
  have hq (c : Duo) : (∏ e, if e = j then light P (K e) (d (e.castAdd 3)) c.1
        else light P (K e) (d (e.castAdd 3)) (d ((partner i e).natAdd 3))) =
      light P (K j) (d (j.castAdd 3)) c.1 * ∏ e ∈ Finset.univ.erase j,
        light P (K e) (d (e.castAdd 3)) (d ((partner i e).natAdd 3)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl]
    exact congrArg _ (Finset.prod_congr rfl fun e he =>
      ite_eq_right (Finset.ne_of_mem_erase he))
  rw [hu, dressed, Finset.sum_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Duo) _ _ fun x => ?_
  rw [h, hq, hf]
  change _ * (I * inner P D A (K j) (ℓ ∘ Fin.natAdd 3) (x 0)) = _
  change _ = _ * (light P (K j) (d (j.castAdd 3)) (x 0).1 *
    (I * inner P D A (K j) (ℓ ∘ Fin.natAdd 3) (x 0)) * light P (K j) (x 0).2 _ * _)
  ring

end QED.FourLoop.Ring

end
