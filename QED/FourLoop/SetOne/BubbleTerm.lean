/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.BubbleWeight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Terms in the unintegrated chain at fixed prescription

Loop 0 carries the photon. The two open electron propagators are part of
the full spinor matrix entry. Each vpC includes the PV sum under the trace.
h counts powers of the subtracted photon propagator and r is the degree
of the extra momentum monomial. A finite product of photon counterterms
can be expanded in such monomials.
-/

@[expose] public section
open Complex QED.WickModel QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
namespace QED.ChainPilot.Energy
noncomputable section

structure Data (n r : ℕ) where
  p : Vec
  transfer : Vec
  α : Fin 4
  β : Fin 4
  μ : Fin 4
  ρ : Fin 4
  ν : Fin 4
  monomial : Fin r → Fin 4
  left : Fin n → Fin 4
  right : Fin n → Fin 4

variable {n r : ℕ} (D : Data n r) (P : Params)

def delta (k : Mom) := (denC P.mγ P.ε k)⁻¹ - (denC P.Λ P.ε k)⁻¹

def spin (k : Mom) :=
  outerChainC P (cv D.p) (cv D.transfer) k D.μ D.ρ D.ν D.α D.β

def term (h : ℕ) (ℓ : Fin (n+1) → Mom) :=
  spin D P (ℓ 0) * delta P (ℓ 0)^h * (∏ j, ℓ 0 (D.monomial j)) *
    ∏ i, vpC P (ℓ 0) (ℓ i.succ) (D.left i) (D.right i)

def realTerm (h : ℕ) (ℓ : Fin (n+1) → Vec) := term D P h (cv ∘ ℓ)

def arg (z : ℂ) (t : ℝ) (y : Spatial) := mk (z * t + (↑(0:ℝ):ℂ)) y

def rotate {m : ℕ} (z : ℂ) (τ : Fin m → ℝ) (v : Fin m → Spatial) : Fin m → Mom :=
  fun i => arg z (τ i) (v i)

theorem scale {R : ℝ} (hR : 1 ≤ R) {d j k : ℕ} (h : j+k ≤ 4*d) :
    (R⁻¹ ^ 4)^d * R^j ≤ (R^k)⁻¹ := by
  have hp : 0 < R := by linarith
  rw [← pow_mul,inv_pow,inv_mul_eq_div,div_le_iff₀ (by positivity),
    ← div_eq_inv_mul,le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ hR h

theorem bound {h k : ℕ} (deg : r+n+k ≤ 4*h) {ℓ : Fin (n+1) → Mom}
    {R B A C : ℝ} {c w : Fin n → ℝ} (hR : 1 ≤ R)
    (hb : ‖spin D P (ℓ 0)‖ ≤ B) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hci : ∀ i, 0 ≤ c i) (hwi : ∀ i, 0 ≤ w i)
    (hd : ‖delta P (ℓ 0)‖ ≤ A * (R⁻¹)^4)
    (hx : ∀ j, ‖ℓ 0 (D.monomial j)‖ ≤ C * R)
    (hv : ∀ i, ‖vpC P (ℓ 0) (ℓ i.succ) (D.left i) (D.right i)‖ ≤ c i * R * w i) :
    ‖term D P h ℓ‖ ≤ (B * A^h * C^r * ∏ i, c i) * ((R^k)⁻¹ * ∏ i, w i) := by
  have hB := (norm_nonneg _).trans hb
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hcp : 0 ≤ ∏ i, c i := Finset.prod_nonneg fun i _ => hci i
  have hwp : 0 ≤ ∏ i, w i := Finset.prod_nonneg fun i _ => hwi i
  rw [term,norm_mul,norm_mul,norm_mul,norm_pow,norm_prod,norm_prod]
  refine (mul_le_mul (mul_le_mul (mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) hd h)
    (by positivity) hB)
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hx j))
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity))
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hv i))
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))).trans ?_
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
  refine le_trans (b := (B*A^h*C^r*∏ i,c i) * (((R⁻¹^4)^h * R^(r+n)) * ∏ i,w i)) ?_ ?_
  · rw [pow_add]
    exact le_of_eq (by ring)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (scale hR deg) hwp) (by positivity)

theorem delta_bound {k : Mom} (hne : NZ P.ε k) {u a b : ℝ} (ha : 0 ≤ a)
    (hx : ‖(denC P.mγ P.ε k)⁻¹‖ ≤ a*u^2) (hy : ‖(denC P.Λ P.ε k)⁻¹‖ ≤ b*u^2) :
    ‖delta P k‖ ≤ (‖(P.Λ:ℂ)^2 - (P.mγ:ℂ)^2‖ * a * b) * u^4 := by
  have e : delta P k =
      ((P.Λ:ℂ)^2-(P.mγ:ℂ)^2) * (denC P.mγ P.ε k)⁻¹ * (denC P.Λ P.ε k)⁻¹ := by
    have hx' := hne P.mγ
    have hy' := hne P.Λ
    unfold delta
    field_simp
    unfold denC
    ring
  rw [e,norm_mul,norm_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) hy
    (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  ring

end
end QED.ChainPilot.Energy
end
