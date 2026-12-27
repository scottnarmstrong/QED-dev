/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.RingPhoton

/-!
# The light-by-light diagrams as traces

`photonGraph_eq_trace`: for arbitrary photon functions `G`, the integrand `photonGraph` of the
light-by-light diagram `i` is the sum over the indices `a` of the open line of the open line times
a flavour sum of traces. Each trace contains four propagators and four vertex matrices; the vertex
of the photon `e` is `∑ β, G e (K e) (a e) β • γ β`, where `K e` is the momentum of the photon.
-/

@[expose] public section

open QED.WickModel QED.ChainProof
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Ends basis realize)
open QED.OrderNine QED.TwoLoop
open Complex QED.Dirac
open QED.OneLoop (electronPropagator)

namespace QED.FourLoop.Ring

/-! ### Sums over indices -/

/-- Four indices as a function. -/
def fourEquiv : Id × Id × Id × Id ≃ (Fin 4 → Id) where
  toFun x := ![x.1, x.2.1, x.2.2.1, x.2.2.2]
  invFun f := (f 0, f 1, f 2, f 3)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

theorem sum_four (f : (Fin 4 → Id) → ℂ) :
    ∑ x, f x = ∑ a, ∑ b, ∑ c, ∑ d, f ![a, b, c, d] := by
  rw [← fourEquiv.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

/-- Three indices as a function. -/
def threeEquiv : Id × Id × Id ≃ (Fin 3 → Id) where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

theorem sum_three (f : (Fin 3 → Id) → ℂ) : ∑ x, f x = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  rw [← threeEquiv.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The trace of a closed loop with four vertices `A` and four propagators `B`. -/
noncomputable def loopWord (A B : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  (A 0 * B 0 * (A 1 * B 1) * (A 2 * B 2) * (A 3 * B 3)).trace

theorem trace_four (C : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    (C 0 * C 1 * C 2 * C 3).trace = ∑ x : Fin 4 → Id, ∏ i, C i (x i) (x (i + 1)) := by
  rw [sum_four, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum, Fin.prod_univ_four]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  change _ = C 0 a b * C 1 b c * C 2 c d * C 3 d a
  ring

theorem loopWord_eq (A B : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    loopWord A B = ∑ y : (Fin 4 → Id) × (Fin 4 → Id),
      (∏ i, A i (y.1 i) (y.2 i)) * ∏ i, B i (y.2 i) (y.1 (i + 1)) := by
  refine (trace_four fun i => A i * B i).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib]

/-! ### The loop -/

variable (P : Params) (D : Ct) (i : Fin 6) (p' p : Momentum) (t : Ends) (k : Fin 3 → Momentum)

/-- The momenta of the four lines of the closed loop. -/
noncomputable def ringMomentum : Fin 4 → Momentum :=
  let K := photonMomentum p' p k
  ![k 2 - (p' - p), k 2 - K (source i 2) - K (source i 1), k 2 - K (source i 2), k 2]

theorem realize_photon (s : Fin 3) :
    realize p' p k (absorbed 0 s) = photonMomentum p' p k s := realize_absorbed (d := 0) p' p k s

theorem realize_ring (e : Fin 4) :
    realize p' p k ((plainHost i).ring e) = ringMomentum i p' p k e := by
  fin_cases e
  · change realize p' p k (basis (.inl (Fin.castAdd _ 2)) - basis (.inr true) +
      basis (.inr false)) = k 2 - (p' - p)
    simp only [map_add, map_sub, realize_loop, realize_in, realize_out]
    exact sub_add _ _ _
  · change realize p' p k (basis (.inl (Fin.castAdd _ 2)) - absorbed 0 (source i 2) -
      absorbed 0 (source i 1)) = _
    simp only [map_sub, realize_loop, realize_photon]
    rfl
  · change realize p' p k (basis (.inl (Fin.castAdd _ 2)) - absorbed 0 (source i 2)) = _
    simp only [map_sub, realize_loop, realize_photon]
    rfl
  · exact realize_loop ..

/-- The propagators of the closed loop. -/
noncomputable def ringLine (M : ℝ) (e : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  electronPropagator M P.ε (ringMomentum i p' p k e)

theorem ringTrace_eq (μ : Id) (d : Fin 6 → Id) (f : Fields) :
    ringTrace P D (plainHost i) p' p k μ (d, fun j => j.elim0) f =
      (P.e : ℂ) ^ 4 * loopWord ![gamma μ, gamma (d 3), gamma (d 4), gamma (d 5)]
        (ringLine P i p' p k ((flavors P).mass f)) := by
  rw [loopWord_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : (∏ j, atRing P D (plainHost i) p' p k μ (d, fun j => j.elim0) f y j) =
      (I * P.e) ^ 4 * ∏ j, (![gamma μ, gamma (d 3), gamma (d 4), gamma (d 5)] : Fin 4 →
        Matrix (Fin 4) (Fin 4) ℂ) j (y.1 j) (y.2 j) := by
    refine (Fin.prod_univ_four fun j => atRing P D (plainHost i) p' p k μ
      (d, fun j => j.elim0) f y j).trans ?_
    rw [Fin.prod_univ_four]
    change I * P.e * gamma μ _ _ * (I * P.e * gamma (d 3) _ _) * (I * P.e * gamma (d 4) _ _) *
      (I * P.e * gamma (d 5) _ _) = (I * P.e) ^ 4 * (gamma μ _ _ * gamma (d 3) _ _ *
        gamma (d 4) _ _ * gamma (d 5) _ _)
    ring
  have h2 : ringSpine P (plainHost i) p' p k f y = (1 / I) ^ 4 *
      ∏ e, ringLine P i p' p k ((flavors P).mass f) e (y.2 e) (y.1 (e + 1)) := by
    refine (Finset.prod_congr rfl fun e _ => congrArg (fun u => (1 / I) *
      electronPropagator ((flavors P).mass f) P.ε u (y.2 e) (y.1 (e + 1)))
      (realize_ring i p' p k e)).trans ?_
    refine Finset.prod_mul_distrib.trans (congrArg₂ _ ?_ rfl)
    exact Fin.prod_const 4 _
  rw [h1, h2]
  have hI : I ^ 4 * (1 / I) ^ 4 = 1 := by
    rw [← mul_pow, mul_one_div_cancel I_ne_zero, one_pow]
  linear_combination ((P.e : ℂ) ^ 4 * (∏ j, (![gamma μ, gamma (d 3), gamma (d 4), gamma (d 5)] :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) j (y.1 j) (y.2 j)) *
      ∏ e, ringLine P i p' p k ((flavors P).mass f) e (y.2 e) (y.1 (e + 1))) * hI

/-! ### The open line -/

/-- The propagators of the open line. -/
noncomputable def openLine : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![electronPropagator P.m P.ε (p + photonMomentum p' p k 2),
    electronPropagator P.m P.ε (p + photonMomentum p' p k 2 + photonMomentum p' p k 1)]

/-- The open line with the propagators `N` and the photon indices `a`. -/
noncomputable def openWord (e : ℝ) (t : Ends) (a : Fin 3 → Id)
    (N : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  ∑ y : (Fin 2 → Id) × (Fin 2 → Id),
    (∏ j : Fin 3, I * e * gamma (![a 2, a 1, a 0] j) ((Fin.snoc y.1 t.1 : Fin 3 → Id) j)
      ((Fin.cons t.2.1 y.2 : Fin 3 → Id) j)) * ∏ i, (1 / I) * N i (y.2 i) (y.1 i)

theorem openChain_eq_word (d : Fin 6 → Id) :
    openChain P D (plainHost i) p' p k t (d, fun j => j.elim0) =
      openWord P.e t ![d 0, d 1, d 2] (openLine P p' p k) := by
  refine Finset.sum_congr rfl fun y _ => congrArg₂ _ ?_ ?_
  · refine Finset.prod_congr rfl fun j _ => ?_
    fin_cases j <;> rfl
  · refine Finset.prod_congr rfl fun j _ => ?_
    fin_cases j
    · change (1 / I) * electronPropagator P.m P.ε (realize p' p k (basis (.inr false) +
        absorbed 0 2)) _ _ = _
      simp only [map_add, realize_in, realize_photon]
      rfl
    · change (1 / I) * electronPropagator P.m P.ε (realize p' p k (basis (.inr false) +
        absorbed 0 2 + absorbed 0 1)) _ _ = _
      simp only [map_add, realize_in, realize_photon]
      rfl

/-! ### The diagram -/

/-- The vertex matrix of a photon with the function `G`, contracted with its open index `a`. -/
noncomputable def feedMatrix (G : Id → Id → ℂ) (a : Id) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ b, G a b • gamma b

theorem source_partner : ∀ i j, source i (partner i j) = j := by decide

/-- The photons in the order of the loop vertices. -/
def order (i : Fin 6) : Fin 3 ≃ Fin 3 := ⟨source i, partner i, partner_source i, source_partner i⟩

/-- The indices of a diagram: the open ones and the ones of the loop. -/
def sixEquiv : (Fin 3 → Id) × (Fin 3 → Id) ≃ (Fin 6 → Id) where
  toFun x := ![x.1 0, x.1 1, x.1 2, x.2 0, x.2 1, x.2 2]
  invFun d := (![d 0, d 1, d 2], ![d 3, d 4, d 5])
  left_inv x := by
    ext j <;> fin_cases j <;> rfl
  right_inv d := by ext j; fin_cases j <;> rfl

/-- A trace is linear in the three photon vertices. -/
theorem loopWord_sum (A : Matrix (Fin 4) (Fin 4) ℂ) (g : Fin 3 → Id → ℂ)
    (B : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    loopWord ![A, ∑ b, g 0 b • gamma b, ∑ b, g 1 b • gamma b, ∑ b, g 2 b • gamma b] B =
      ∑ c : Fin 3 → Id, (∏ n, g n (c n)) *
        loopWord ![A, gamma (c 0), gamma (c 1), gamma (c 2)] B := by
  have h0 (X Y Z : Matrix (Fin 4) (Fin 4) ℂ) (u : Id → ℂ) :
      loopWord ![A, ∑ b, u b • gamma b, Y, Z] B = ∑ b, u b * loopWord ![A, gamma b, Y, Z] B := by
    simp [loopWord, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  have h1 (X Y Z : Matrix (Fin 4) (Fin 4) ℂ) (u : Id → ℂ) :
      loopWord ![A, X, ∑ b, u b • gamma b, Z] B = ∑ b, u b * loopWord ![A, X, gamma b, Z] B := by
    simp [loopWord, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  have h2 (X Y Z : Matrix (Fin 4) (Fin 4) ℂ) (u : Id → ℂ) :
      loopWord ![A, X, Y, ∑ b, u b • gamma b] B = ∑ b, u b * loopWord ![A, X, Y, gamma b] B := by
    simp [loopWord, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  rw [sum_three, h0 0]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h1 _ 0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h2 _ _ 0, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Fin.prod_univ_three, Matrix.cons_val]
  ring

/-- **The light-by-light diagram as a flavour sum of traces**, for arbitrary photon functions. -/
theorem photonGraph_eq_trace (G : Fin 3 → Momentum → Id → Id → ℂ) :
    photonGraph P D i G p' p t k = ∑ a : Fin 3 → Id,
      Mixed.norm 3 * openWord P.e t a (openLine P p' p k) * -(P.e : ℂ) ^ 4 *
        ∑ f : Fields, ((flavors P).coeff f : ℂ) * loopWord
          ![gamma t.2.2, feedMatrix (G (source i 0) (photonMomentum p' p k (source i 0)))
              (a (source i 0)),
            feedMatrix (G (source i 1) (photonMomentum p' p k (source i 1))) (a (source i 1)),
            feedMatrix (G (source i 2) (photonMomentum p' p k (source i 2))) (a (source i 2))]
          (ringLine P i p' p k ((flavors P).mass f)) := by
  unfold photonGraph
  rw [← sixEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha : ![a 0, a 1, a 2] = a := by ext j; fin_cases j <;> rfl
  have hg (c : Fin 3 → Id) : (∏ j, G j (photonMomentum p' p k j) (sixEquiv (a, c) (j.castAdd 3))
      (sixEquiv (a, c) ((partner i j).natAdd 3))) = ∏ n, G (source i n)
        (photonMomentum p' p k (source i n)) (a (source i n)) (c n) := by
    rw [← (order i).prod_comp]
    refine Finset.prod_congr rfl fun n _ => ?_
    change G (source i n) _ (sixEquiv (a, c) ((source i n).castAdd 3))
      (sixEquiv (a, c) ((partner i (source i n)).natAdd 3)) = _
    rw [partner_source]
    congr 1
    · generalize source i n = s
      fin_cases s <;> rfl
    · fin_cases n <;> rfl
  set O := openWord P.e t a (openLine P p' p k)
  let L (c : Fin 3 → Id) (f : Fields) := loopWord ![gamma t.2.2, gamma (c 0), gamma (c 1),
    gamma (c 2)] (ringLine P i p' p k ((flavors P).mass f))
  have ho (c : Fin 3 → Id) : openChain P D (plainHost i) p' p k t
      (sixEquiv (a, c), fun j => j.elim0) = O :=
    (openChain_eq_word P D i p' p t k _).trans (congrArg (fun a => openWord P.e t a _) ha)
  have hr (c : Fin 3 → Id) : ringLoop P D (plainHost i) p' p k t.2.2
      (sixEquiv (a, c), fun j => j.elim0) =
        -∑ f : Fields, ((flavors P).coeff f : ℂ) * ((P.e : ℂ) ^ 4 * L c f) :=
    congrArg Neg.neg (Finset.sum_congr rfl fun f _ => congrArg _
      (ringTrace_eq P D i p' p k t.2.2 _ f))
  set g : Fin 3 → Id → ℂ := fun n => G (source i n) (photonMomentum p' p k (source i n))
    (a (source i n)) with hgdef
  have hl (f : Fields) := loopWord_sum (gamma t.2.2) g (ringLine P i p' p k ((flavors P).mass f))
  refine (Finset.sum_congr rfl fun c _ => congrArg₂ (· * ·) (congrArg (Mixed.norm 3 * ·)
    (congrArg₂ (· * ·) (ho c) (hr c))) (hg c)).trans ?_
  have hf : (∑ f : Fields, ((flavors P).coeff f : ℂ) * loopWord ![gamma t.2.2,
      ∑ b, g 0 b • gamma b, ∑ b, g 1 b • gamma b, ∑ b, g 2 b • gamma b]
        (ringLine P i p' p k ((flavors P).mass f))) =
      ∑ c : Fin 3 → Id, (∏ n, g n (c n)) * ∑ f : Fields, ((flavors P).coeff f : ℂ) * L c f := by
    simp only [hl, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun f _ => by ring
  refine Eq.trans ?_ (congrArg (Mixed.norm 3 * O * -(P.e : ℂ) ^ 4 * ·) hf.symm)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h4 : ∑ f : Fields, ((flavors P).coeff f : ℂ) * ((P.e : ℂ) ^ 4 * L c f) =
      (P.e : ℂ) ^ 4 * ∑ f : Fields, ((flavors P).coeff f : ℂ) * L c f := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [h4]
  ring

end QED.FourLoop.Ring

end
