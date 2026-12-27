/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussMove
public import QED.DimReg.GaussSlopeVal

/-!
# Derivatives of labels with numerators

* `GaussForm.hasDerivAt_val_mass`: **the derivative in a parameter of the constants**
  `m h + r h (t - T)`: `d/dt val n = -∑ h, r h n h val (n + e_h)`;
* `GaussForm.hasDerivAt_val_ext`: **the derivative in the squared external momentum** `s`, from a
  move that scales the external momentum: `d/ds val n = -moveSum / (2 s)`.
-/

@[expose] public section

open Filter Topology Matrix Set QED.DimReg.Sector QED.DimReg.DilVal QED.DimReg.F3cJet
open QED.DimReg.ThreeLoop QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussForm

variable {L K N : ℕ} {g : Fin N ↪ Fin K} {d s : ℝ}

theorem Family.exists_of_eq {E E' : GaussForm L K} {s s' : ℝ} (hE : E = E') (hs : s = s')
    (A : E.Family g s) : ∃ A' : E'.Family g s', A'.W.F = A.W.F := by
  subst hE hs
  exact ⟨A, rfl⟩

/-- **The derivative in a parameter of the constants.** -/
theorem hasDerivAt_val_mass {E : ℝ → GaussForm L K} {r : Fin K → ℝ} {T : ℝ} (hd : Irr d)
    (h0 : 0 < d) (hT : 0 < T) (hl : ∀ t, 0 < t → (E t).Lines g s)
    (hB : ∀ t, (E t).B = (E T).B) (hm : ∀ t h, (E t).m h = (E T).m h + r h * (t - T))
    (A : ∀ t, 0 < t → (E t).Family g s)
    (hA : ∀ t ht t' ht', (A t ht).W.F = (A t' ht').W.F) {n : Fin K → ℤ} (hn : Off g n) :
    HasDerivAt (fun t => (E t).val g d s n)
      (-∑ h, (r h : ℂ) * n h * (E T).val g d s (n + Pi.single h 1)) T := by
  obtain ⟨E₀, rfl⟩ : ∃ E₀ : GaussForm L K, E = fun t => E₀.aff r t := by
    refine ⟨⟨(E T).B, fun h => (E T).m h - r h * T⟩, funext fun t => ?_⟩
    have h1 := hB t
    have h2 : (E t).m = fun h => (E T).m h - r h * T + r h * t := by
      funext h
      rw [hm t h]
      ring
    revert h1 h2
    cases E t
    rintro rfl rfl
    rfl
  have hs (t : ℝ) : s = s + 0 * t := by ring
  obtain ⟨k, hk⟩ := exists_lift hn
  obtain ⟨A₀, h₀⟩ := (A T hT).exists_of_eq rfl (hs T)
  obtain ⟨A₁, h₁⟩ := (A (T + 1) (by linarith)).exists_of_eq rfl (hs (T + 1))
  have hpos : ∀ᶠ t in 𝓝 T, 0 < t := lt_mem_nhds hT
  have hv (t : ℝ) (ht : 0 < t) : (E₀.aff r t).Valued g d s := (A t ht).valued (hl t ht) hd
  have hsm := (E₀.aff r T).smooth_gauss d s
  have hw : HasVal (densOf g n k fun y =>
      -(∑ h, (r h : ℂ) * (y h * (E₀.aff r T).gauss d (s + 0 * T) y) +
        ((0 * schur (E₀.Q y) : ℝ) : ℂ) * (E₀.aff r T).gauss d (s + 0 * T) y))
      (-∑ h, (r h : ℂ) * n h * (E₀.aff r T).val g d s (n + Pi.single h 1)) := by
    have h2 := (HasVal.finset_sum Finset.univ fun h _ =>
      (hasVal_coord (hl T hT) (hv T hT) hn hk h 1).const_mul (r h)).const_mul (-1)
    have h3 (h : Fin K) : (E₀.aff r T).polyVal g d s (n + Pi.single h 1) 1 =
        (E₀.aff r T).val g d s (n + Pi.single h 1) := by
      have := polyVal_linear (E := E₀.aff r T) (g := g) (d := d) (s := s) (n + Pi.single h 1) 0 1
      simpa using this
    have h4 (y : Fin K → ℝ) : insPoly (fun y => ((E₀.aff r T).gauss d s y : ℂ)) y 1 =
        (E₀.aff r T).gauss d s y := by
      rw [show (1 : MvPolynomial (Fin K) ℝ) = MvPolynomial.monomial 0 1 from rfl,
        insPoly_monomial, Complex.ofReal_one, one_mul]
      exact congrFun (insPow_zero _) y
    simp only [h3, h4, neg_one_mul, ← mul_assoc] at h2
    refine h2.congr fun x hx => ?_
    have hx' := (hl T hT).mem_dom (mem_orth.1 hx)
    have h5 : (fun y : Fin K → ℝ =>
        -(∑ h, (r h : ℂ) * (y h * (E₀.aff r T).gauss d (s + 0 * T) y) +
          ((0 * schur (E₀.Q y) : ℝ) : ℂ) * (E₀.aff r T).gauss d (s + 0 * T) y)) =
        fun y => (-1 : ℂ) * ∑ h, (r h : ℂ) * (y h * (E₀.aff r T).gauss d s y) := by
      funext y
      rw [← hs T]
      simp
    rw [h5, densOf, insPow_const_mul]
    dsimp only
    rw [insPow_sum Finset.univ hsm.isOpen (fun h =>
      ⟨hsm.isOpen, contDiffOn_const.mul (hsm.mul_coord h).contDiffOn⟩) k hx', neg_one_mul,
      mul_neg, Finset.mul_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun h _ => ?_)
    rw [insPow_const_mul, densOf]
    ring
  have key := hasDerivAt_val_of_dens hd h0
    (hpos.mono fun t ht => by rw [← hs t]; exact hl t ht)
    (hpos.mono fun t ht => by rw [← hs t]; exact hv t ht) A₀ A₁
    (h₁.trans ((hA _ _ _ _).trans h₀.symm)) (by simp) hn hk hw
  simpa only [← hs] using key

/-- **The derivative in the squared external momentum.** -/
theorem hasDerivAt_val_ext {E : GaussForm L K} {c : Fin K → Fin K → ℝ} {e m : Fin K → ℝ}
    (hd : Irr d) (h0 : 0 < d) (hs : 0 < s) (hl : E.Lines g s) (A : ∀ t, 0 < t → E.Family g t)
    (hA : ∀ t ht t' ht', (A t ht).W.F = (A t' ht').W.F) (C : E.Move (extSq L) c e m)
    {n : Fin K → ℤ} (hn : Off g n) :
    HasDerivAt (fun t => E.val g d t n) (-(E.moveSum g d s c e m n) / (2 * s)) s := by
  have hE (t : ℝ) : E = E.aff 0 t := by
    cases E
    simp [aff]
  have ht (t : ℝ) : t = 0 + 1 * t := by ring
  obtain ⟨k, hk⟩ := exists_lift hn
  obtain ⟨A₀, h₀⟩ := (A s hs).exists_of_eq (hE s) (ht s)
  obtain ⟨A₁, h₁⟩ := (A (s + 1) (by linarith)).exists_of_eq (hE (s + 1)) (ht (s + 1))
  have hpos : ∀ᶠ t in 𝓝 s, 0 < t := lt_mem_nhds hs
  have hl' (t : ℝ) (_ : 0 < t) : E.Lines g t := ⟨hl.symm, hl.line, hl.mass, hl.det⟩
  have hv (t : ℝ) (h : 0 < t) : E.Valued g d t := (A t h).valued (hl' t h) hd
  have hsm := E.smooth_gauss d s
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hw : HasVal (densOf g n k fun y =>
      -(∑ h, (((0 : Fin K → ℝ) h : ℝ) : ℂ) * (y h * (E.aff 0 s).gauss d (0 + 1 * s) y) +
        ((1 * schur (E.Q y) : ℝ) : ℂ) * (E.aff 0 s).gauss d (0 + 1 * s) y))
      (-(E.moveSum g d s c e m n) / (2 * s)) := by
    have h2 := (Move.hasVal_sum (c := c) (e := e) (m := m) hl (hv s hs) hn hk).const_mul
      (-1 / (2 * s) : ℂ)
    rw [show -(E.moveSum g d s c e m n) / (2 * s) =
      (-1 / (2 * s) : ℂ) * E.moveSum g d s c e m n by ring]
    refine h2.congr fun x hx => ?_
    have hx' := hl.mem_dom (mem_orth.1 hx)
    rw [← hE s, ← ht s, densOf, densOf, mul_left_comm]
    congr 1
    refine Eq.trans (Eq.symm (congrFun (insPow_const_mul _ _ k) _)) ?_
    refine insPow_congr hsm.isOpen (fun y hy => ?_) k hx'
    rw [C.gauss_eq hl.symm hy]
    have h3 : ∑ i : Fin L, extSq L i.castSucc i.castSucc = 0 :=
      Finset.sum_eq_zero fun i _ => by
        simp [extSq, (Fin.castSucc_lt_last i).ne']
    have h4 : extSq L (Fin.last L) (Fin.last L) = 1 := by simp [extSq]
    rw [h3, h4]
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add]
    push_cast
    field_simp
    ring
  have key := hasDerivAt_val_of_dens hd h0
    (hpos.mono fun t h => by rw [← hE t, ← ht t]; exact hl' t h)
    (hpos.mono fun t h => by rw [← hE t, ← ht t]; exact hv t h) A₀ A₁
    (h₁.trans ((hA _ _ _ _).trans h₀.symm)) (by simp) hn hk hw
  simpa only [← hE, ← ht] using key

end QED.DimReg.GaussForm
