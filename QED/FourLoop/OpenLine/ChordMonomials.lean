/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.ChordRouting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three monomials per incidence suffice for a convergence region

For photon j crossing electron segment i write p for its parameter, z for
the electron parameter and P for the product of all photon parameters.
Then G dominates P, P z/p and P z²/p individually. Differences of their
exponents span the two coordinate axes. We use these estimates on the full
orthant, with no sector decomposition or coefficient sign assumptions.
-/

@[expose] public section

open Real Matrix MvPolynomial QED.DimReg
namespace QED.OpenPilot

variable {L E : ℕ}

theorem scalar_mono {p z b : ℝ} (hp : 0 < p) (hz : 0 < z) (hb : z ≤ b) :
    z^2/(p+z) ≤ b^2/(p+b) := by
  have hb' := hz.trans_le hb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ p*(b+z)+z*b by positivity)]

theorem lower_F (B : Incidence E L) {x : Fin (L+E) → ℝ} (hx : x ∈ posOrthant (L+E))
    (i : Fin E) (j : Fin L) (hij : B i j = true) :
    photonProduct (L := L) (E := E) x * x (e L i)^2 / x (p E j) ≤ eval x (graph B).symF := by
  have hu := (graph B).eval_symU_pos (routing B).spans hx
  have low := (sandwich (graph B) (routing B) hx).1 j
  rw [scale,diag_eq] at low
  have hp := (mem_posOrthant (N := L+E)).mp hx
  have hb : x (e L i) ≤ (graph B).evalβ x j := by
    rw [beta_eq]
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun k : Fin E => if B k j then x (e L k) else 0)
      (fun k _ => by split <;> first | exact (hp _).le | exact le_rfl) (Finset.mem_univ i)
    simpa [hij] using h
  have ht := (scalar_mono (hp (p E j)) (hp (e L i)) hb).trans low
  have hu' := lower_U B hx i j hij
  have h := (mul_le_mul_of_nonneg_right hu'
    (div_nonneg (sq_nonneg (x (e L i))) (add_pos (hp _) (hp _)).le)).trans
    (mul_le_mul_of_nonneg_left ht hu.le)
  rw [mul_div_cancel₀ _ hu.ne'] at h
  refine le_trans (le_of_eq ?_) h
  have h1 := hp (p E j)
  have h2 := hp (e L i)
  field_simp

theorem three_logs (B : Incidence E L) {x : Fin (L+E) → ℝ} (hx : x ∈ posOrthant (L+E))
    (i : Fin E) (j : Fin L) (hij : B i j = true) :
    let a := ∑ k : Fin L, log (x (p E k))
    let y := log (x (e L i))
    let z := log (x (p E j))
    let g := log ((graph B).toFamily.lpPoly x)
    a ≤ g ∧ a + y - z ≤ g ∧ a + 2*y - z ≤ g := by
  dsimp only
  have hp := (mem_posOrthant (N := L+E)).mp hx
  let P := photonProduct (L := L) (E := E) x
  have hP : 0 < P := Finset.prod_pos fun _ _ => hp _
  have hp1 := hp (e L i)
  have hp2 := hp (p E j)
  have hG : (graph B).toFamily.lpPoly x =
      eval x (graph B).symU + eval x (graph B).symF := map_add (eval x) _ _
  have hu := (lower_U B hx i j hij).trans
    ((le_add_of_nonneg_right ((graph B).eval_symF_nonneg (routing B).spans hx)).trans_eq hG.symm)
  have hf := (lower_F B hx i j hij).trans
    ((le_add_of_nonneg_left ((graph B).eval_symU_pos (routing B).spans hx).le).trans_eq hG.symm)
  have h1 : P ≤ (graph B).toFamily.lpPoly x :=
    (le_mul_of_one_le_right hP.le (le_add_of_nonneg_right (div_nonneg hp1.le hp2.le))).trans hu
  have h2 : P * x (e L i) / x (p E j) ≤ (graph B).toFamily.lpPoly x := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hP.le).trans hu
  have h3 : P * x (e L i)^2 / x (p E j) ≤ (graph B).toFamily.lpPoly x := hf
  have hl : log P = ∑ k : Fin L, log (x (p E k)) := log_prod fun k _ => (hp _).ne'
  rw [← hl, ← log_mul hP.ne' hp1.ne', ← log_div (by positivity) hp2.ne']
  have hz : 2 * log (x (e L i)) = log (x (e L i) ^ 2) := by rw [log_pow]; norm_num
  rw [hz, ← log_mul hP.ne' (by positivity), ← log_div (by positivity) hp2.ne']
  exact ⟨log_le_log hP h1,log_le_log (by positivity) h2,log_le_log (by positivity) h3⟩

/-- One incident pair selected for each parameter. Choices may repeat. -/
structure Cover (B : Incidence E L) where
  wire : Fin (L+E) → Fin E
  chord : Fin (L+E) → Fin L
  hit : ∀ k, B (wire k) (chord k) = true
  covers : ∀ k, k = e L (wire k) ∨ k = p E (chord k)

variable {B : Incidence E L}

def block (c : Cover B) (k r : Fin (L+E)) : ℕ :=
  (∑ j : Fin L, if r = p E j then (if j = c.chord k then 1 else 3) else 0) +
    (if r = e L (c.wire k) then 3 else 0)

def weight (c : Cover B) (r : Fin (L+E)) := ∑ k, block c k r

theorem block_eval (c : Cover B) (k : Fin (L+E)) (f : Fin (L+E) → ℝ) :
    (∑ r, (block c k r:ℝ) * f r) =
      3 * (∑ j : Fin L, f (p E j)) + 3 * f (e L (c.wire k)) - 2 * f (p E (c.chord k)) := by
  have h : ∀ j : Fin L, ((if j = c.chord k then 1 else 3) : ℝ) * f (p E j) =
      3 * f (p E j) - (if j = c.chord k then 2 * f (p E j) else 0) := by
    intro j
    split <;> ring
  simp only [block,Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_ofNat,
    Nat.cast_one,add_mul, Finset.sum_add_distrib,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [ite_mul] at h
  simp_rw [h]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  simp
  ring

theorem block_slack (c : Cover B) (k : Fin (L+E)) {x : Fin (L+E) → ℝ}
    (hx : x ∈ posOrthant (L+E)) :
    2 * (∑ r, (block c k r:ℝ) * log (x r)) + |log (x k)| ≤
      6 * log ((graph B).toFamily.lpPoly x) := by
  obtain ⟨h1,h2,h3⟩ := three_logs B hx (c.wire k) (c.chord k) (c.hit k)
  rw [block_eval c k (fun r => log (x r))]
  have he : log (x k) = log (x (e L (c.wire k))) ∨ log (x k) = log (x (p E (c.chord k))) :=
    (c.covers k).imp (congrArg (fun t => log (x t))) (congrArg (fun t => log (x t)))
  rcases he with h|h <;> rw [h,abs_eq_max_neg,add_max] <;> exact max_le (by linarith) (by linarith)

/-- A quantitative interior point of the Lee–Pomeransky convergence region. -/
theorem log_slack (c : Cover B) {x : Fin (L+E) → ℝ} (hx : x ∈ posOrthant (L+E)) :
    (∑ r, (weight c r:ℝ) * log (x r)) + (∑ r, |log (x r)|) / 2 ≤
      3 * ((L+E:ℕ):ℝ) * log ((graph B).toFamily.lpPoly x) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => block_slack c k hx)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  simp only [weight,Nat.cast_sum,Finset.sum_mul]
  linarith

end QED.OpenPilot
end
