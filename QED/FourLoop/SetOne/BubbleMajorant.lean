/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.BubbleBound

/-! # The two dominating functions for an arbitrary chain monomial -/

@[expose] public section
open Complex QED.WickModel QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
namespace QED.ChainPilot.Energy
noncomputable section
variable {n r h : ℕ} (D : Data n r) (P : Params)

theorem rect (deg : r+n+2 ≤ 4*h) (hε : 0 < P.ε) (v : Fin (n+1) → Spatial) {u : ℝ} (hu : u ≤ 1)
    (hp : u * D.p 0 ^ 2 ≤ P.ε / 4) (hp' : u * (D.p 0 + D.transfer 0) ^ 2 ≤ P.ε / 4) :
    ∃ C, ∀ z ∈ rotRect u, ∀ τ, ‖term D P h (rotate z τ v)‖ ≤ C * energyBound n τ := by
  obtain ⟨B,_,hb⟩ := spin_rect D P hε (v 0) hu hp hp'
  obtain ⟨A,ha,hd⟩ := del_rect P hε (v 0) u
  choose c hc hv using fun i : Fin n => exists_vpC_rect P hε hu (v i.succ) (v 0)
  refine ⟨B * A^h * (3+‖v 0‖)^r * ∏ i,c i,fun z hz τ => ?_⟩
  rw [energyBound, Fin.prod_univ_succ]
  refine bound D P deg (ℓ := rotate z τ v) (B:=B) (A:=A) (C:=3+‖v 0‖) (c:=c) (R := 1+|τ 0|) (w := fun i => axis (τ i.succ))
    (le_add_of_nonneg_right (abs_nonneg _)) (hb z hz (τ 0)) ha (by positivity)
    hc (fun _ => by unfold axis; positivity) (hd z hz (τ 0)) ?_ ?_
  · intro j
    refine (norm_mk_le (z * ↑(τ 0) + ↑(0:ℝ)) (v 0) (D.monomial j)).trans ?_
    rw [ofReal_zero,add_zero,norm_mul,norm_real,Real.norm_eq_abs]
    have ht := mul_le_mul_of_nonneg_right (norm_le_of_mem_rotRect hz hu) (abs_nonneg (τ 0))
    nlinarith [mul_nonneg (norm_nonneg (v 0)) (abs_nonneg (τ 0))]
  · intro i
    refine (hv i z hz (τ i.succ) (τ 0) (D.left i) (D.right i)).trans ?_
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (inv_one_add_abs_add_le' (τ i.succ) (τ 0))
        (inv_nonneg.mpr (show 0 ≤ 1+|τ i.succ| by positivity))) (hc i)
    refine this.trans (le_of_eq ?_)
    rw [axis,← inv_pow]
    ring

def turned {m : ℕ} (s : ℝ) (ℓ : Fin m → Vec) :=
  rotate (1+s*I) (fun i => ℓ i 0) (fun i => Fin.tail (ℓ i))

theorem axis_jb (x : Vec) : ((sig (x 0) (Fin.tail x))⁻¹)^5 ≤ jb 5 x := by
  have hi := inv_sig_pow_le (x 0) (Fin.tail x) 5
  rwa [Fin.cons_self_tail] at hi

theorem add_jb (x y : Vec) :
    ((sig (x 0 + y 0) (Fin.tail x + Fin.tail y))⁻¹)^5 ≤ jb 5 (x+y) := by
  have hi := inv_sig_pow_le (x 0 + y 0) (Fin.tail x + Fin.tail y) 5
  rwa [cons_add_cons,Fin.cons_self_tail,Fin.cons_self_tail] at hi

theorem rot (deg : r+n+5 ≤ 4*h) (hε : 0 < P.ε) (h₁ : 1 + P.c₁ + P.c₂ = 0)
    (h₂ : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hp : s * D.p 0 ^ 2 ≤ P.ε / 4) (hp' : s * (D.p 0 + D.transfer 0) ^ 2 ≤ P.ε / 4) :
    ∃ C, ∀ ℓ, ‖term D P h (turned s ℓ)‖ ≤ C * weight n ℓ := by
  obtain ⟨B,hB,hb⟩ := spin_rot D P hε hs hs1 hp hp'
  obtain ⟨A,ha,hd⟩ := del_rot P hε hs
  obtain ⟨c,hc,hv⟩ := exists_vpC_rot P hε h₁ h₂ hs hs1
  refine ⟨B * A^h * 2^r * ∏ _ : Fin n,c,fun ℓ => ?_⟩
  let R := sig (ℓ 0 0) (Fin.tail (ℓ 0))
  let w := fun i : Fin n => shift (ℓ 0) (ℓ i.succ)
  have hw (i) : 0 ≤ w i := shift_nonneg _ _
  have hR : 1 ≤ R := one_le_sig _ _
  refine (bound D P deg (ℓ := turned s ℓ) (A := A) (R := R) (B := B) (C := 2) (w := w) (c := fun _ => c) hR
    (hb (ℓ 0 0) (Fin.tail (ℓ 0))) ha (by norm_num) (fun _ => hc) hw (hd (ℓ 0 0) (Fin.tail (ℓ 0)))
    (fun j => norm_mk_rot_le hs.le hs1 (ℓ 0 0) (Fin.tail (ℓ 0)) (D.monomial j)) ?_).trans ?_
  · intro i
    refine (hv (ℓ i.succ 0) (ℓ 0 0) (Fin.tail (ℓ i.succ)) (Fin.tail (ℓ 0)) (D.left i) (D.right i)).trans ?_
    have hsum := add_le_add (add_jb (ℓ i.succ) (ℓ 0)) (axis_jb (ℓ i.succ))
    exact (mul_le_mul_of_nonneg_left hsum hc).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc hR) (hw i))
  · have hu : (R^5)⁻¹ ≤ jb 5 (ℓ 0) := by rw [← inv_pow]; exact axis_jb _
    have hc' : 0 ≤ ∏ _ : Fin n,c := Finset.prod_nonneg fun _ _ => hc
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hu (Finset.prod_nonneg fun i _ => hw i)) (by positivity)

end
end QED.ChainPilot.Energy
end
