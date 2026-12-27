/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RowsGraph
public import QED.FourLoop.SetThree.RowsLevel
public import QED.FourLoop.SetFour.RingGroup

/-!
# An insertion on one photon of an open-line graph

`rawAt_host`: at every value of the loop momenta, the integrand of the graph `x` with the piece `A`
on the photon `k` is `x.integrand` with the propagator of this photon replaced by propagator,
insertion, propagator. The loop momenta of the piece occur only there. `rawAt_plain` is the same for
the graph without an insertion.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.TwoLoop QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.ChainPilot
open QED.ChainPilot.Mixed (Piece Id Duo Ends Linear basis light realize inner)
open QED.ChainPilot.Marked (Host Rule Tip Keys Spin openNode atOpen)
open QED.ChainProof.SetECtLine (lineProd)
open QED.FourLoop.Ring (dressed realize_loop realize_in realize_out)
open Complex

namespace QED.FourLoop.Rows.LineGraph

variable (x : LineGraph) (P : Params) (D : Ct) (p' p : Momentum)

/-! ### Momenta -/

theorem realize_form (d : ℕ) (ℓ : Fin (x.c + d) → Momentum) (j : Fin x.m) :
    realize p' p ℓ (x.form d j) = x.momentum p' p (ℓ ∘ Fin.castAdd d) j := by
  unfold form momentum
  rw [map_add, map_sum]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun k _ => ?_)
  · cases x.passed j none
    · exact realize_in ..
    · exact realize_out ..
  · split
    · exact realize_loop ..
    · exact map_zero _

/-! ### The vertices -/

/-- The indices of the photon ends, two for each photon. -/
def ends {c : ℕ} (u : Fin (c * 2) → Id) (k : Fin c) : Duo :=
  (u (Step.slot (k, 0)), u (Step.slot (k, 1)))

theorem index_ends (μ : Id) (u : Fin (x.c * 2) → Id) (a : Option (Fin x.c × Fin 2)) :
    (a.map Step.slot).elim μ u = x.index μ (ends u) a := by
  rcases a with _ | ⟨k, e⟩
  · rfl
  · fin_cases e <;> rfl

theorem mass_electron : (flavors P).mass (.inl 0) = P.m := rfl

theorem openNode_eq (μ : Id) (u : Fin (x.c * 2) → Id) (q : Momentum) (i j : Id) (s : Step x.c) :
    openNode P (down P D s.level) (.inl 0) (fun a => a.elim μ u) q i j s.rule =
      vertex P D (x.index μ (ends u)) q s i j := by
  cases s with
  | gauge a =>
    simp only [Step.rule, openNode, vertex, index_ends, Matrix.smul_apply, smul_eq_mul]
  | current l a =>
    simp only [Step.rule, openNode, vertex, index_ends, Matrix.smul_apply, smul_eq_mul, down,
      Step.level, Nat.zero_add]
    rw [show P.e ^ 2 * (P.e ^ (2 * l) * D.d₁ (.inl 0) l) = P.e ^ (2 * (l + 1)) * D.d₁ electron l
      from by rw [← mul_assoc]; congr 1; ring]
  | kinetic l =>
    simp only [Step.rule, openNode, vertex, Matrix.smul_apply, smul_eq_mul, down,
      Step.level, Nat.zero_add, mass_electron]
    rw [show P.e ^ 2 * (P.e ^ (2 * l) * D.d₂ (.inl 0) l) = P.e ^ (2 * (l + 1)) * D.d₂ electron l
      from by rw [← mul_assoc]; congr 1; ring,
      show P.e ^ 2 * (P.e ^ (2 * l) * D.dm (.inl 0) l) = P.e ^ (2 * (l + 1)) * D.dm electron l
      from by rw [← mul_assoc]; congr 1; ring]

variable (k : Fin x.c) (A : Piece) (t : Ends)

/-- The open line does not see the insertion. -/
theorem openSum_host (ℓ : Fin (x.c + A.d) → Momentum) (d : Keys (x.host k A)) :
    openSum P (x.host k A) (fun i => down P D (x.step i).level) p' p ℓ t d =
      x.word P D p' p (ℓ ∘ Fin.castAdd A.d) t.2.2 (ends d.1) t.1 t.2.1 := by
  have h : Marked.incoming (x.host k A) p' p ℓ = x.incoming p' p (ℓ ∘ Fin.castAdd A.d) := by
    funext e
    cases e using Fin.cases with
    | zero => rfl
    | succ e => exact x.realize_form p' p A.d ℓ e
  unfold openSum word
  rw [← Marked.Coil.Panel.Ports.contract]
  refine Finset.sum_congr rfl fun y _ => congrArg₂ _ (Finset.prod_congr rfl fun e _ => ?_)
    (Finset.prod_congr rfl fun e _ => ?_)
  · unfold atOpen
    rw [h]
    exact x.openNode_eq P D _ _ _ _ _ _
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact congrArg (fun u => (1 / I) * electronPropagator P.m P.ε u (y.2 e) (y.1 e))
      (x.realize_form p' p A.d ℓ e)

theorem openSum_plain (ℓ : Fin (x.c + 0) → Momentum) (d : Keys x.plain) :
    openSum P x.plain (fun i => down P D (x.step i).level) p' p ℓ t d =
      x.word P D p' p (ℓ ∘ Fin.castAdd 0) t.2.2 (ends d.1) t.1 t.2.1 := by
  have h : Marked.incoming x.plain p' p ℓ = x.incoming p' p (ℓ ∘ Fin.castAdd 0) := by
    funext e
    cases e using Fin.cases with
    | zero => rfl
    | succ e => exact x.realize_form p' p 0 ℓ e
  unfold openSum word
  rw [← Marked.Coil.Panel.Ports.contract]
  refine Finset.sum_congr rfl fun y _ => congrArg₂ _ (Finset.prod_congr rfl fun e _ => ?_)
    (Finset.prod_congr rfl fun e _ => ?_)
  · unfold atOpen
    rw [h]
    exact x.openNode_eq P D _ _ _ _ _ _
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact congrArg (fun u => (1 / I) * electronPropagator P.m P.ε u (y.2 e) (y.1 e))
      (x.realize_form p' p 0 ℓ e)

/-! ### The photons -/

/-- The indices of all photon ends as one pair for each photon. -/
def endsEquiv (c : ℕ) : (Fin (c * 2) → Id) ≃ (Fin c → Duo) where
  toFun := ends
  invFun d a := let b := finProdFinEquiv.symm a; if b.2 = 0 then (d b.1).1 else (d b.1).2
  left_inv u := by
    funext a
    obtain ⟨⟨k, e⟩, rfl⟩ := finProdFinEquiv.surjective a
    simp only [Equiv.symm_apply_apply]
    fin_cases e <;> rfl
  right_inv d := by
    funext k
    simp only [ends, Step.slot, Equiv.symm_apply_apply]
    rfl

theorem light_link {d : ℕ} (ℓ : Fin (x.c + d) → Momentum) (e : Fin x.c) (a b : Id) :
    light P (realize p' p ℓ (-basis (.inl (Fin.castAdd d e)))) a b =
      light P (ℓ (Fin.castAdd d e)) a b := by
  rw [map_neg, Mixed.light_neg, realize_loop]

theorem integrand_apply (G : Fin x.c → Momentum → Id → Id → ℂ) (μ : Id)
    (ℓ : Fin x.c → Momentum) (i j : Id) :
    x.integrand P D G p' p μ ℓ i j = ∑ d : Fin x.c → Duo,
      Mixed.norm x.c * x.word P D p' p ℓ μ d i j * ∏ k, G k (ℓ k) (d k).1 (d k).2 := by
  rw [integrand, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

/-- **The graph without an insertion.** -/
theorem rawAt_plain (ℓ : Fin (x.c + 0) → Momentum) :
    rawAt P D x.plain (fun i => down P D (x.step i).level) p' p t ℓ =
      x.integrand P D (fun _ => light P) p' p t.2.2 (ℓ ∘ Fin.castAdd 0) t.1 t.2.1 := by
  rw [integrand_apply, ← (endsEquiv x.c).sum_comp]
  unfold rawAt
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_eq_single (fun j => j.elim0) (fun y hy => (hy (funext fun j => j.elim0)).elim),
    Fin.prod_univ_zero, mul_one, openSum_plain, ← mul_assoc (Mixed.norm _)]
  refine congrArg _ (Finset.prod_congr rfl fun e _ => ?_)
  exact x.light_link P p' p ℓ e _ _

/-- **An insertion on one photon.** The propagator of the photon `k` is replaced by propagator,
insertion, propagator; all else is as in the graph without the insertion. -/
theorem rawAt_host (ℓ : Fin (x.c + A.d) → Momentum) :
    rawAt P D (x.host k A) (fun i => down P D (x.step i).level) p' p t ℓ =
      x.integrand P D (x.onPhoton P k (dressed P fun q c =>
        I * inner P D A q (ℓ ∘ Fin.natAdd x.c) c)) p' p t.2.2 (ℓ ∘ Fin.castAdd A.d) t.1 t.2.1 := by
  rw [integrand_apply, ← (endsEquiv x.c).sum_comp]
  unfold rawAt
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [openSum_host, Fin.prod_univ_one]
  set K := ℓ ∘ Fin.castAdd A.d
  set u := ends d
  have hf : Marked.feed (x.host k A) p' p ℓ 0 = K k := realize_loop ..
  have hl (y : Fin 1 → Duo) : Marked.links P (x.host k A) p' p ℓ (d, y) =
      (light P (K k) (u k).1 (y 0).1 * ∏ e ∈ Finset.univ.erase k, light P (K e) (u e).1 (u e).2) *
      light P (K k) (y 0).2 (u k).2 := by
    unfold Marked.links
    rw [Fin.prod_univ_castSucc]
    refine congrArg₂ _ ?_ ?_
    · simp only [Fin.snoc_castSucc, light_link]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ite_eq_left rfl]
      exact congrArg _ (Finset.prod_congr rfl fun e he => by
        rw [ite_eq_right (Finset.ne_of_mem_erase he)]; rfl)
    · simp only [Fin.snoc_last, light_link]
      rfl
  have hu : (∏ e, x.onPhoton P k (dressed P fun q c =>
        I * inner P D A q (ℓ ∘ Fin.natAdd x.c) c) e (K e) (u e).1 (u e).2) =
      dressed P (fun q c => I * inner P D A q (ℓ ∘ Fin.natAdd x.c) c) (K k) (u k).1 (u k).2 *
        ∏ e ∈ Finset.univ.erase k, light P (K e) (u e).1 (u e).2 := by
    unfold onPhoton
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
    refine congrArg _ (Finset.prod_congr rfl fun e he => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  refine Eq.trans ?_ (congrArg (Mixed.norm x.c * x.word P D p' p K t.2.2 u t.1 t.2.1 * ·) hu).symm
  rw [dressed, Finset.sum_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Duo) _ _ fun y => ?_
  rw [hl, hf]
  change _ * (I * inner P D A (K k) (ℓ ∘ Fin.natAdd x.c) (y 0)) = _
  change _ = _ * (light P (K k) (u k).1 (y 0).1 *
    (I * inner P D A (K k) (ℓ ∘ Fin.natAdd x.c) (y 0)) * light P (K k) (y 0).2 _ * _)
  ring

end QED.FourLoop.Rows.LineGraph

end
