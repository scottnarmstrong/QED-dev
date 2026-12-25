/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblTraceMerge
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
# The contraction with the electron line

`partElectron`: the contraction of the electron line at rest with a tensor given by chiral words is
computed by `parts`. At rest the projector `m - p̸` is `m` times the matrix all of whose `2 × 2`
blocks are `1`, so the line is a sum of traces of `2 × 2` blocks (`lineNum_eq`). The words of these
traces are contracted with the tensor by `contracts_spec`.
-/

public section

open Matrix Complex

namespace QED.TotalProof.Lbl.Tr

/-! ### Block matrices -/

private abbrev M4 := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

/-- The off-diagonal matrix of a block. -/
private noncomputable def off (X : M2) : M4 := fromBlocks 0 X X.adjugate 0

private noncomputable def allOne : M4 := fromBlocks 1 1 1 1

/-- The sum of the four blocks. -/
private noncomputable def sm (N : M4) : M2 :=
  N.toBlocks₁₁ + N.toBlocks₁₂ + N.toBlocks₂₁ + N.toBlocks₂₂

private theorem sm_add (N P : M4) : sm (N + P) = sm N + sm P := by
  ext i j; simp [sm, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]; ring

private theorem sm_smul (c : ℂ) (N : M4) : sm (c • N) = c • sm N := by
  ext i j; simp [sm, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]; ring

private theorem sm_mul (N P : M4) : sm (N * (allOne * P)) = sm N * sm P := by
  rw [← fromBlocks_toBlocks N, ← fromBlocks_toBlocks P]
  simp only [allOne, sm, fromBlocks_multiply, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.one_mul]
  noncomm_ring

private theorem trace_blocks (P Q R S : M2) : trace (fromBlocks P Q R S) = trace P + trace S := by
  simp [trace, Fintype.sum_sum_type]

private theorem trace_allOne (N G : M4) :
    trace (N * (allOne * (G * allOne))) = trace (sm N * sm G) := by
  rw [← fromBlocks_toBlocks N, ← fromBlocks_toBlocks G]
  simp only [allOne, sm, fromBlocks_multiply, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.one_mul, Matrix.mul_one,
    trace_blocks, ← trace_add]
  congr 1
  noncomm_ring

private theorem adj2 (X : M2) : X.adjugate = !![X 1 1, -X 0 1; -X 1 0, X 0 0] :=
  adjugate_fin_two X

private theorem adj_adj (X : M2) : X.adjugate.adjugate = X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj2]

private theorem add_adj (X : M2) : X + X.adjugate = trace X • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj2, trace_fin_two, add_comm]

private theorem mul_adj_add (X Y : M2) :
    X * Y.adjugate + Y * X.adjugate = trace (X * Y.adjugate) • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj2, trace_fin_two, mul_apply, Fin.sum_univ_two] <;> ring

private theorem trace_mul_adj (X Y : M2) :
    trace (X.adjugate * Y) = trace (X * Y.adjugate) := by
  simp only [adj2, trace_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one]
  ring

private theorem sm_off (X : M2) : sm (off X) = trace X • (1 : M2) := by
  rw [← add_adj]
  simp [sm, off]

private theorem sm_off_three (X Y Z : M2) : sm (off X * (off Y * off Z)) =
    X * (Y.adjugate * Z) + X.adjugate * (Y * Z.adjugate) := by
  simp [sm, off, fromBlocks_multiply]

private theorem sm_off_five (X Y Z V W : M2) :
    sm (off X * (off Y * (off Z * (off V * off W)))) =
      X * (Y.adjugate * (Z * (V.adjugate * W))) +
        X.adjugate * (Y * (Z.adjugate * (V * W.adjugate))) := by
  simp [sm, off, fromBlocks_multiply]

/-- The closing factor of the electron line. -/
private noncomputable def clos (r u r' u' : M2) : M2 :=
  (2 : ℂ) • (r * u' + r' * u) - (2 * trace (r * u')) • (1 : M2)

private theorem sm_comm (R U : M2) :
    sm (off R * off U - off U * off R) = clos R U R.adjugate U.adjugate := by
  have h1 := mul_adj_add R U
  have h2 := mul_adj_add R.adjugate U.adjugate
  rw [adj_adj, adj_adj, trace_mul_adj] at h2
  have h : sm (off R * off U - off U * off R) =
      R * U.adjugate + R.adjugate * U - (U * R.adjugate + U.adjugate * R) := by
    simp only [off, fromBlocks_multiply, sm, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
      toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, neg_zero]
    abel
  rw [h, clos, eq_sub_of_add_eq' h1, eq_sub_of_add_eq' h2, two_smul, two_mul, add_smul]
  abel

private theorem clos_swap (R U : M2) :
    clos R.adjugate U.adjugate R U = clos R U R.adjugate U.adjugate := by
  rw [clos, clos, trace_mul_adj, add_comm (R.adjugate * U)]

private theorem trace_clos (R U : M2) : trace (clos R U R.adjugate U.adjugate) = 0 := by
  rw [clos, trace_sub, trace_smul, trace_smul, trace_add, trace_mul_adj]
  simp
  ring

/-- One half of the electron line, without the factor `m ^ 2`. -/
private noncomputable def halfLine (m : ℂ) (a b c k₁ k₃ s : M2) : ℂ :=
  trace (a * (k₁ * (b * (k₃ * c))) * s) + m * (trace a * trace (b * (k₃ * c) * s) +
    trace c * trace (a * (k₁ * b) * s))

private theorem block_line (m : ℂ) (a b c k₁ k₃ R U : M2) :
    trace (off a * (m • allOne + off k₁) * off b * (m • allOne + off k₃) * off c *
      ((m • allOne) * (off R * off U - off U * off R) * (m • allOne))) =
      m ^ 2 * (halfLine m a b c k₁.adjugate k₃.adjugate (clos R U R.adjugate U.adjugate) +
        halfLine m a.adjugate b.adjugate c.adjugate k₁ k₃
          (clos R U R.adjugate U.adjugate)) := by
  set G := off R * off U - off U * off R with hG
  set s := clos R U R.adjugate U.adjugate with hs
  set N := off a * (m • allOne + off k₁) * off b * (m • allOne + off k₃) * off c with hN
  have h1 : trace (N * ((m • allOne) * G * (m • allOne))) = m ^ 2 * trace (sm N * s) := by
    rw [hs, ← sm_comm, ← trace_allOne]
    simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_assoc]
    ring
  have h2 : N = off a * (off k₁ * (off b * (off k₃ * off c))) +
      m • (off a * (allOne * (off b * (off k₃ * off c)))) +
      m • ((off a * (off k₁ * off b)) * (allOne * off c)) +
      (m * m) • (off a * (allOne * (off b * (allOne * off c)))) := by
    simp only [hN, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, smul_add, smul_smul]
    abel
  have h3 : trace s = 0 := trace_clos R U
  have ht := trace_adjugate_two
  rw [h1, h2]
  simp only [sm_add, sm_smul, sm_mul, sm_off, sm_off_three, sm_off_five]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    trace_add, trace_smul, smul_eq_mul, h3, halfLine, ht, smul_smul, smul_add]
  ring

/-! ### The electron line in blocks -/

private def e4 : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun := ![.inl 0, .inl 1, .inr 0, .inr 1]
  invFun := Sum.elim ![0, 1] ![2, 3]
  left_inv := by decide
  right_inv := by decide

private theorem e4_zero : e4 0 = .inl 0 := rfl
private theorem e4_one : e4 1 = .inl 1 := rfl
private theorem e4_two : e4 2 = .inr 0 := rfl
private theorem e4_three : e4 3 = .inr 1 := rfl

/-- A `4 × 4` matrix from its blocks. -/
private noncomputable def bl (N : M4) : Matrix (Fin 4) (Fin 4) ℂ := N.submatrix e4 e4

private theorem bl_mul (N P : M4) : bl N * bl P = bl (N * P) := submatrix_mul_equiv _ _ _ _ _

private theorem bl_add (N P : M4) : bl N + bl P = bl (N + P) := rfl

private theorem bl_sub (N P : M4) : bl N - bl P = bl (N - P) := rfl

private theorem bl_smul (c : ℂ) (N : M4) : c • bl N = bl (c • N) := rfl

private theorem trace_bl (N : M4) : trace (bl N) = trace N := by
  simp only [trace, diag_apply, bl, submatrix_apply]
  exact Equiv.sum_comp e4 fun i => N i i

private theorem gammaE_bl (μ : Fin 4) : gammaE μ = bl (off (sig μ)) := by
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [gammaE, bl, off, e4_zero, e4_one, e4_two, e4_three, sig, Dirac.gamma]

private theorem off_sum (v : Fin 4 → ℂ) :
    ∑ μ, v μ • off (sig μ) = off (∑ μ, v μ • sig μ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [off, Fin.sum_univ_four, adj2] <;> ring

private theorem slashE_bl (v : Fin 4 → ℂ) : slashE v = bl (off (∑ μ, v μ • sig μ)) := by
  rw [← off_sum, slashE]
  simp only [gammaE_bl, bl_smul]
  ext i j
  simp [bl, Matrix.sum_apply]

private theorem numE_rest (m : ℝ) : numE m (restE m) = bl ((m : ℂ) • allOne) := by
  rw [numE, slashE_bl]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bl, off, allOne, restE, e4_zero, e4_one, e4_two, e4_three, sig, Fin.sum_univ_four,
      mul_right_comm _ (m : ℂ)]

private theorem numE_line (m : ℝ) (k : Fin 4 → ℝ) :
    numE m (restE m - castE k) = bl ((m : ℂ) • allOne + off (blk k)) := by
  have h : numE m (restE m - castE k) = numE m (restE m) + slashE (castE k) := by
    simp only [numE, slashE, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [h, numE_rest, slashE_bl, bl_add]
  rfl

/-- The electron line as a sum of traces of `2 × 2` blocks. -/
private theorem lineNum_eq (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    lineNum m k₁ k₃ a u ρ = (m : ℂ) ^ 2 *
      (halfLine m (sig (a 0)) (sig (a 1)) (sig (a 2)) (blk k₁).adjugate (blk k₃).adjugate
          (clos (sig ρ) (sig u) (sig ρ).adjugate (sig u).adjugate) +
        halfLine m (sig (a 0)).adjugate (sig (a 1)).adjugate (sig (a 2)).adjugate (blk k₁) (blk k₃)
          (clos (sig ρ) (sig u) (sig ρ).adjugate (sig u).adjugate)) := by
  rw [← block_line, lineNum, pauliE]
  simp only [numE_line, numE_rest, gammaE_bl, bl_mul, bl_sub, trace_bl]

private theorem trace_sig_mul (r u : Fin 4) :
    trace (sig r * (sig u).adjugate) = -2 * if u = r then 1 else 0 := by
  fin_cases r <;> fin_cases u <;>
    simp [sig, trace_fin_two] <;> norm_num

private theorem halfLine_clos (m : ℂ) (a b c k₁ k₃ r u r' u' : M2) (δ : ℂ)
    (h : trace (r * u') = -2 * δ) :
    halfLine m a b c k₁ k₃ (clos r u r' u') =
      2 * trace (a * (k₁ * (b * (k₃ * c))) * (r * u')) +
        2 * trace (a * (k₁ * (b * (k₃ * c))) * (r' * u)) +
        4 * (δ * trace (a * (k₁ * (b * (k₃ * c))))) +
      m * (trace a * (2 * trace (b * (k₃ * c) * (r * u')) + 2 * trace (b * (k₃ * c) * (r' * u)) +
          4 * (δ * trace (b * (k₃ * c)))) +
        trace c * (2 * trace (a * (k₁ * b) * (r * u')) + 2 * trace (a * (k₁ * b) * (r' * u)) +
          4 * (δ * trace (a * (k₁ * b))))) := by
  simp only [halfLine, clos, h, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, trace_sub,
    trace_smul, trace_add, smul_eq_mul, Matrix.mul_one]
  ring

/-! ### Sums over the summation indices -/

/-- Fixed values of the five indices of the electron line. -/
private def idx (φ : ℕ → Fin 4) (a b c u r : Fin 4) : ℕ → Fin 4
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => u
  | 4 => r
  | n + 5 => φ (n + 5)

private theorem idx_self (φ : ℕ → Fin 4) : idx φ (φ 0) (φ 1) (φ 2) (φ 3) (φ 4) = φ := by
  funext n
  rcases n with _ | _ | _ | _ | _ | n <;> rfl

section
variable (φ : ℕ → Fin 4) (a b c u r x : Fin 4)

private theorem upd0 : Function.update (idx φ a b c u r) 0 x = idx φ x b c u r := by
  funext n
  rcases n with _ | _ | _ | _ | _ | n <;> simp [idx]

private theorem upd1 : Function.update (idx φ a b c u r) 1 x = idx φ a x c u r := by
  funext n
  rcases n with _ | _ | _ | _ | _ | n <;> simp [idx]

private theorem upd2 : Function.update (idx φ a b c u r) 2 x = idx φ a b x u r := by
  funext n
  rcases n with _ | _ | _ | _ | _ | n <;> simp [idx]

private theorem upd3 : Function.update (idx φ a b c u r) 3 x = idx φ a b c x r := by
  funext n
  rcases n with _ | _ | _ | _ | _ | n <;> simp [idx]

private theorem upd4 : Function.update (idx φ a b c u r) 4 x = idx φ a b c u x := by
  funext n
  rcases n with _ | _ | _ | _ | _ | n <;> simp [idx]

end

/-- The sum over the five indices. -/
private noncomputable def S5 (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) : ℂ :=
  ∑ r, ∑ u, ∑ c, ∑ b, ∑ a, f a b c u r

section
variable (f g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ)

private theorem S5_congr (h : ∀ a b c u r, f a b c u r = g a b c u r) : S5 f = S5 g := by
  simp only [S5, h]

private theorem S5_add : S5 f + S5 g = S5 fun a b c u r => f a b c u r + g a b c u r := by
  simp only [S5, Finset.sum_add_distrib]

private theorem S5_mul (z : ℂ) : z * S5 f = S5 fun a b c u r => z * f a b c u r := by
  simp only [S5, Finset.mul_sum]

private theorem sum3 (h : Fin 4 → Fin 4 → Fin 4 → ℂ) :
    ∑ b, ∑ a, ∑ c, h a b c = ∑ c, ∑ b, ∑ a, h a b c := by
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]

private theorem S5_delta : S5 (fun a b c u r => (if u = r then (1 : ℂ) else 0) * f a b c u r) =
    ∑ c, ∑ b, ∑ a, ∑ x, f a b c x x := by
  have h1 : ∀ r u, ∑ c, ∑ b, ∑ a, (if u = r then (1 : ℂ) else 0) * f a b c u r =
      if u = r then ∑ c, ∑ b, ∑ a, f a b c u r else 0 := by
    intro r u
    split_ifs <;> simp
  simp only [S5, h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

private theorem sum_functions (F : (Fin 3 → Fin 4) → Fin 4 → Fin 4 → ℂ) :
    ∑ a, ∑ u, ∑ r, F a u r = S5 fun a b c u r => F ![a, b, c] u r := by
  let e : (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ ((Fin 3 → Fin 4) × Fin 4 × Fin 4) :=
    { toFun := fun q => (![q.2.2.2.2, q.2.2.2.1, q.2.2.1], q.2.1, q.1)
      invFun := fun p => (p.2.2, p.2.1, p.1 2, p.1 1, p.1 0)
      left_inv := fun _ => rfl
      right_inv := fun p => by
        refine Prod.ext ?_ rfl
        funext i
        fin_cases i <;> rfl }
  have h := e.sum_comp fun p => F p.1 p.2.1 p.2.2
  simp only [Fintype.sum_prod_type] at h
  rw [← h]
  rfl

end

section
variable (φ : ℕ → Fin 4) (F : (ℕ → Fin 4) → ℂ)

private theorem over_all : sumOver [0, 1, 2, 3, 4] F φ =
    S5 fun a b c u r => F (idx φ a b c u r) := by
  conv_lhs => rw [← idx_self φ]
  simp only [sumOver, upd0, upd1, upd2, upd3, upd4, S5]

private theorem over_1234 : sumOver [1, 2, 3, 4] F φ =
    ∑ r, ∑ u, ∑ c, ∑ b, F (idx φ (φ 0) b c u r) := by
  conv_lhs => rw [← idx_self φ]
  simp only [sumOver, upd1, upd2, upd3, upd4]

private theorem over_0134 : sumOver [0, 1, 3, 4] F φ =
    ∑ r, ∑ u, ∑ b, ∑ a, F (idx φ a b (φ 2) u r) := by
  conv_lhs => rw [← idx_self φ]
  simp only [sumOver, upd0, upd1, upd3, upd4]

private theorem over_012 : sumOver [0, 1, 2] F φ =
    ∑ c, ∑ b, ∑ a, F (idx φ a b c (φ 3) (φ 4)) := by
  conv_lhs => rw [← idx_self φ]
  simp only [sumOver, upd0, upd1, upd2]

private theorem over_12 : sumOver [1, 2] F φ =
    ∑ c, ∑ b, F (idx φ (φ 0) b c (φ 3) (φ 4)) := by
  conv_lhs => rw [← idx_self φ]
  simp only [sumOver, upd1, upd2]

private theorem over_01 : sumOver [0, 1] F φ =
    ∑ b, ∑ a, F (idx φ a b (φ 2) (φ 3) (φ 4)) := by
  conv_lhs => rw [← idx_self φ]
  simp only [sumOver, upd0, upd1]

end

private theorem sumOver_add : ∀ (is : List ℕ) (F G : (ℕ → Fin 4) → ℂ) (φ : ℕ → Fin 4),
    sumOver is (fun φ => F φ + G φ) φ = sumOver is F φ + sumOver is G φ
  | [], _, _, _ => rfl
  | i :: is, F, G, φ => by
    simp only [sumOver, Finset.sum_add_distrib]
    exact sumOver_add is _ _ φ

private theorem sumOver_zero : ∀ (is : List ℕ) (φ : ℕ → Fin 4), sumOver is (fun _ => 0) φ = 0
  | [], _ => rfl
  | i :: is, φ => by
    simp only [sumOver, Finset.sum_const_zero]
    exact sumOver_zero is φ

/-! ### Soundness of the operations on sums -/

private theorem intMul (x y : ℤ) : Int.mul x y = x * y := rfl

section
variable (ε : ℕ) (A : ℕ → M2)

private theorem pair_spec {is : List ℕ} (hi : ∀ i ∈ is, i < 7) (c : ℤ) (w : Word)
    (φ : ℕ → Fin 4) : ∀ {l : TSum} {rs : List TSum}, pair is c w l = rs.map some →
      (rs.map (tVal ε A φ)).sum =
        c * sumOver is (fun φ => trace (wordM ε A φ w) * tVal ε A φ l) φ
  | [], rs, h => by
    have h' : rs = [] := by simpa [pair] using h.symm
    simp [h', sumOver_zero]
  | t :: l, [], h => by simp [pair] at h
  | t :: l, r :: rs, h => by
    simp only [pair, List.map_cons, List.cons.injEq] at h
    obtain ⟨c', ws, h1, h2⟩ := term_spec h.1
    have h3 := contracts_spec ε A φ hi h1
    have h4 := pair_spec hi c w φ (l := l) (rs := rs) h.2
    simp only [tVal_cons, mul_add, sumOver_add, List.map_cons, List.sum_cons, h4, h2, ← h3,
    trP_cons,
      intMul]
    have h5 : (fun φ => trace (wordM ε A φ w) * ((t.2 : ℂ) * trP ε A φ t.1)) =
        fun φ => (t.2 : ℂ) * (trace (wordM ε A φ w) * trP ε A φ t.1) := by
      funext φ; ring
    rw [h5, sumOver_mul]
    push_cast
    ring

private theorem delWs_spec {i : ℕ} (hi : i < 7) {ws vs : List Word} (h : delWs i ws = some vs)
    (φ : ℕ → Fin 4) : ∑ μ, trace (sig μ) * trP ε A (Function.update φ i μ) ws =
      -2 * trP ε A φ vs := by
  rw [delWs] at h
  split at h
  · simp at h
  · rename_i r f us h1
    obtain ⟨hf, h1⟩ := findWs_spec ε A h1
    cases hb : freeW i r && freeWs i us
    · simp [hb] at h
    · rw [hb, Bool.cond_true, Option.some.injEq] at h
      rw [Bool.and_eq_true] at hb
      have hl (μ : Fin 4) : letM ε A (Function.update φ i μ) f = flag (f + ε) (sig μ) := by
        rw [letM, hf, ite_eq_left hi, Function.update_self]
      have h2 := sum_tr_tr 0 (f + ε) 1 (wordM ε A φ r)
      have h0 (X : M2) : flag 0 X = X := rfl
      simp only [h0, Matrix.mul_one, adjugate_one, ite_self, Matrix.one_mul] at h2
      subst h
      simp only [h1, hl, wordM_free ε A φ _ hb.1, trP_free ε A φ _ hb.2, ← mul_assoc,
        ← Finset.sum_mul, h2, trP_cons]

private theorem gather_map {f : List Word × ℤ → Option TSum} {l r : TSum}
    (h : gather (l.map f) = some r) (V : List Word × ℤ → ℂ) (φ : ℕ → Fin 4)
    (hf : ∀ t s, f t = some s → tVal ε A φ s = V t) :
    tVal ε A φ r = (l.map V).sum := by
  obtain ⟨rs, h1, h2⟩ := gather_spec h
  rw [h2]
  clear h h2
  induction l generalizing rs with
  | nil =>
    have h' : rs = [] := by simpa using h1.symm
    simp [h']
  | cons t l ih =>
    cases rs with
    | nil => simp at h1
    | cons s rs =>
      simp only [List.map_cons, List.cons.injEq] at h1
      simp only [List.map_cons, List.sum_cons, ih rs h1.2, hf t s h1.1]

private theorem list_sum_swap (l : TSum) (g : Fin 4 → ℂ) (V : Fin 4 → List Word × ℤ → ℂ) :
    ∑ μ, g μ * (l.map (V μ)).sum = (l.map fun t => ∑ μ, g μ * V μ t).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]

private theorem del_spec {i : ℕ} (hi : i < 7) {l r : TSum} (h : del i l = some r)
    (φ : ℕ → Fin 4) :
    tVal ε A φ r = ∑ μ, trace (sig μ) * tVal ε A (Function.update φ i μ) l := by
  simp only [tVal.eq_1 ε A (Function.update φ i _) l, list_sum_swap]
  refine gather_map ε A h _ φ fun t s ht => ?_
  split at ht
  · simp at ht
  · rename_i ws hw
    obtain ⟨c, vs, h1, h2⟩ := term_spec ht
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have h3 := delWs_spec ε A hi hw φ
    have h4 (μ : Fin 4) : trace (sig μ) * ((t.2 : ℂ) * trP ε A (Function.update φ i μ) t.1) =
        t.2 * (trace (sig μ) * trP ε A (Function.update φ i μ) t.1) := by ring
    simp only [h2, h4, ← Finset.mul_sum, h3, intMul]
    push_cast
    ring

private theorem dlt_spec {l r : TSum} (h : dlt l = some r) (φ : ℕ → Fin 4) :
    tVal ε A φ r = ∑ x, tVal ε A (Function.update (Function.update φ 4 x) 3 x) l := by
  have h0 : ∑ x, tVal ε A (Function.update (Function.update φ 4 x) 3 x) l =
      ∑ x, 1 * tVal ε A (Function.update (Function.update φ 4 x) 3 x) l := by simp
  rw [h0]
  simp only [tVal.eq_1 ε A (Function.update _ _ _) l, list_sum_swap]
  refine gather_map ε A h _ φ fun t s ht => ?_
  obtain ⟨c, vs, h1, h2⟩ := term_spec ht
  have h3 := contracts_spec ε A φ (by simp) h1
  have h4 (ψ : ℕ → Fin 4) (k : ℕ) : letM ε A ψ
      (bif Nat.beq (Nat.div k 2) 3 then Nat.add k 2 else k) =
        letM ε A (Function.update ψ 3 (ψ 4)) k := by
    cases hb : Nat.beq (Nat.div k 2) 3
    · have hk : k / 2 ≠ 3 := Nat.ne_of_beq_eq_false hb
      rw [Bool.cond_false, letM, letM, Function.update_of_ne hk]
    · have hk : k / 2 = 3 := Nat.eq_of_beq_eq_true hb
      have hk' : (k + 2) / 2 = 4 := by omega
      have hp : (k + 2 + ε) % 2 = (k + ε) % 2 := by omega
      rw [Bool.cond_true]
      change letM ε A ψ (k + 2) = _
      rw [letM, letM, hk, hk', Function.update_self]
      simp only [flag, hp]
      rfl
  have h5 (ψ : ℕ → Fin 4) (ws : List Word) : trP ε A ψ (ws.map fun w => w.map fun k =>
      bif Nat.beq (Nat.div k 2) 3 then Nat.add k 2 else k) =
        trP ε A (Function.update ψ 3 (ψ 4)) ws := by
    simp only [trP, wordM, List.map_map, Function.comp_def, h4]
  rw [h2, ← h3]
  simp only [sumOver, h5, Function.update_self, Finset.mul_sum, one_mul]

/-! ### The words of the electron line -/

private theorem flag_congr {f g : ℕ} (h : f % 2 = g % 2) (X : M2) : flag f X = flag g X := by
  rw [flag, flag, h]

private theorem trace_flag (f : ℕ) (X : M2) : trace (flag f X) = trace X := by
  rw [flag]
  split_ifs
  exacts [rfl, trace_adjugate_two X]

section
variable (φ : ℕ → Fin 4)

private theorem let_0 : letM ε A φ 0 = flag ε (sig (φ 0)) := flag_congr (by omega) _
private theorem let_2 : letM ε A φ 2 = flag ε (sig (φ 1)) := flag_congr (by omega) _
private theorem let_4 : letM ε A φ 4 = flag ε (sig (φ 2)) := flag_congr (by omega) _
private theorem let_6 : letM ε A φ 6 = flag ε (sig (φ 3)) := flag_congr (by omega) _
private theorem let_7 : letM ε A φ 7 = flag (ε + 1) (sig (φ 3)) := flag_congr (by omega) _
private theorem let_8 : letM ε A φ 8 = flag ε (sig (φ 4)) := flag_congr (by omega) _
private theorem let_9 : letM ε A φ 9 = flag (ε + 1) (sig (φ 4)) := flag_congr (by omega) _
private theorem let_15 : letM ε A φ 15 = flag (ε + 1) (A 7) := flag_congr (by omega) _
private theorem let_17 : letM ε A φ 17 = flag (ε + 1) (A 8) := flag_congr (by omega) _

end

private theorem map_append_split {α β : Type} {f : α → β} {k l : List β} {r : List α}
    (h : k ++ l = r.map f) : ∃ s t, r = s ++ t ∧ k = s.map f ∧ l = t.map f := by
  obtain ⟨s, t, h1, h2, h3⟩ := List.map_eq_append_iff.mp h.symm
  exact ⟨s, t, h1, h2.symm, h3.symm⟩

private theorem part₀_spec {l d p : TSum} (hd : dlt l = some d) (hp : part₀ l d = some p)
    (φ : ℕ → Fin 4) (e e' : Fin 4 → M2) (K Q : M2) (he : ∀ i, e i = flag ε (sig i))
    (he' : ∀ i, e' i = flag (ε + 1) (sig i)) (hK : K = flag (ε + 1) (A 7))
    (hQ : Q = flag (ε + 1) (A 8)) (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ)
    (ht : ∀ a b c u r, t a b c u r = tVal ε A (idx φ a b c u r) l) :
    tVal ε A φ p = S5 fun a b c u r =>
      (4 * trace (e a * (K * (e b * (Q * e c))) * (e r * e' u)) +
        4 * trace (e a * (K * (e b * (Q * e c))) * (e' r * e u)) +
        8 * ((if u = r then 1 else 0) * trace (e a * (K * (e b * (Q * e c)))))) * t a b c u r := by
  obtain ⟨rs, h1, h2⟩ := gather_spec hp
  obtain ⟨r₁, r₂, rfl, h3, g4⟩ := map_append_split h1
  obtain ⟨r₂, r₃, rfl, h4, h5⟩ := map_append_split g4
  simp only [h2, List.map_append, List.sum_append, pair_spec ε A (by simp) _ _ φ h3,
    pair_spec ε A (by simp) _ _ φ h4, pair_spec ε A (by simp) _ _ φ h5, over_all, over_012,
    dlt_spec ε A hd, upd4, upd3, wordM_cons, wordM_nil, Matrix.mul_one, let_0, let_2, let_4, let_6,
    let_7, let_8, let_9, let_15, let_17, ← he, ← he', ← hK, ← hQ, ← ht, idx]
  have h6 : S5 (fun a b c u r => (if u = r then (1 : ℂ) else 0) *
      (trace (e a * (K * (e b * (Q * e c)))) * t a b c u r)) =
        ∑ c, ∑ b, ∑ a, trace (e a * (K * (e b * (Q * e c)))) * ∑ x, t a b c x x := by
    rw [S5_delta]
    simp only [Finset.mul_sum]
  rw [← h6, S5_mul, S5_mul, S5_mul, S5_add, S5_add]
  refine S5_congr _ _ fun a b c u r => ?_
  simp only [Matrix.mul_assoc]
  push_cast
  ring

private theorem part₁_spec {l d la lc da dc q : TSum} (hd : dlt l = some d) (hla : del 0 l = some
    la)
    (hlc : del 2 l = some lc) (hda : del 0 d = some da) (hdc : del 2 d = some dc)
    (hq : part₁ la lc da dc = some q)
    (φ : ℕ → Fin 4) (e e' : Fin 4 → M2) (K Q : M2) (he : ∀ i, e i = flag ε (sig i))
    (he' : ∀ i, e' i = flag (ε + 1) (sig i)) (hK : K = flag (ε + 1) (A 7))
    (hQ : Q = flag (ε + 1) (A 8)) (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ)
    (ht : ∀ a b c u r, t a b c u r = tVal ε A (idx φ a b c u r) l) :
    tVal ε A φ q = S5 fun a b c u r =>
      (trace (e a) * (4 * trace (e b * (Q * e c) * (e r * e' u)) +
          4 * trace (e b * (Q * e c) * (e' r * e u)) +
          8 * ((if u = r then 1 else 0) * trace (e b * (Q * e c)))) +
        trace (e c) * (4 * trace (e a * (K * e b) * (e r * e' u)) +
          4 * trace (e a * (K * e b) * (e' r * e u)) +
          8 * ((if u = r then 1 else 0) * trace (e a * (K * e b))))) * t a b c u r := by
  have hT (i : Fin 4) : trace (sig i) = trace (e i) := by rw [he, trace_flag]
  obtain ⟨rs, h1, h2⟩ := gather_spec hq
  obtain ⟨r₁, r₂, rfl, h3, g4⟩ := map_append_split h1
  obtain ⟨r₂, r₃, rfl, h4, g5⟩ := map_append_split g4
  obtain ⟨r₃, r₄, rfl, h5, g6⟩ := map_append_split g5
  obtain ⟨r₄, r₅, rfl, h6, g7⟩ := map_append_split g6
  obtain ⟨r₅, r₆, rfl, h7, h8⟩ := map_append_split g7
  simp only [h2, List.map_append, List.sum_append, pair_spec ε A (by simp) _ _ φ h3,
    pair_spec ε A (by simp) _ _ φ h4, pair_spec ε A (by simp) _ _ φ h5,
    pair_spec ε A (by simp) _ _ φ h6, pair_spec ε A (by simp) _ _ φ h7,
    pair_spec ε A (by simp) _ _ φ h8, over_1234, over_0134, over_12, over_01,
    del_spec ε A (by norm_num) hla, del_spec ε A (by norm_num) hlc, del_spec ε A (by norm_num) hda,
    del_spec ε A (by norm_num) hdc, dlt_spec ε A hd, upd0, upd2, upd4, upd3, wordM_cons, wordM_nil,
    Matrix.mul_one, let_0, let_2, let_4, let_6,
    let_7, let_8, let_9, let_15, let_17, ← he, ← he', ← hK, ← hQ, ← ht, idx, hT]
  have k1 : S5 (fun a b c u r => (if u = r then (1 : ℂ) else 0) *
      (trace (e b * (Q * e c)) * (trace (e a) * t a b c u r))) =
        ∑ c, ∑ b, trace (e b * (Q * e c)) * ∑ a, trace (e a) * ∑ x, t a b c x x := by
    rw [S5_delta]
    simp only [Finset.mul_sum]
  have k2 : S5 (fun a b c u r => (if u = r then (1 : ℂ) else 0) *
      (trace (e a * (K * e b)) * (trace (e c) * t a b c u r))) =
        ∑ b, ∑ a, trace (e a * (K * e b)) * ∑ c, trace (e c) * ∑ x, t a b c x x := by
    rw [S5_delta, ← sum3 fun a b c => ∑ x, trace (e a * (K * e b)) * (trace (e c) * t a b c x x)]
    simp only [Finset.mul_sum]
  have k3 (w : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
      ∑ r, ∑ u, ∑ b, ∑ a, w a b u r * ∑ c, trace (e c) * t a b c u r =
        S5 fun a b c u r => w a b u r * (trace (e c) * t a b c u r) := by
    simp only [Finset.mul_sum, S5]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ =>
      sum3 fun a b c => w a b u r * (trace (e c) * t a b c u r)
  have k4 (w : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
      ∑ r, ∑ u, ∑ c, ∑ b, w b c u r * ∑ a, trace (e a) * t a b c u r =
        S5 fun a b c u r => w b c u r * (trace (e a) * t a b c u r) := by
    simp only [Finset.mul_sum, S5]
  rw [k4 fun b c u r => trace (e b * (Q * (e c * (e r * e' u)))),
    k4 fun b c u r => trace (e b * (Q * (e c * (e' r * e u)))),
    k3 fun a b u r => trace (e a * (K * (e b * (e r * e' u)))),
    k3 fun a b u r => trace (e a * (K * (e b * (e' r * e u))))]
  rw [← k1, ← k2]
  simp only [S5_mul, S5_add]
  refine S5_congr _ _ fun a b c u r => ?_
  simp only [Matrix.mul_assoc]
  push_cast
  ring

/-- The two outputs of `parts` for one assignment of the flags. -/
private theorem parts_spec {l p q : TSum} (h : parts l = some (p, q)) (m : ℂ) (φ : ℕ → Fin 4) :
    2 * S5 (fun a b c u r => halfLine m (flag ε (sig a)) (flag ε (sig b)) (flag ε (sig c))
      (flag (ε + 1) (A 7)) (flag (ε + 1) (A 8))
      (clos (sig r) (sig u) (sig r).adjugate (sig u).adjugate) *
        tVal ε A (idx φ a b c u r) l) = tVal ε A φ p + m * tVal ε A φ q := by
  rw [parts] at h
  split at h
  · simp at h
  rename_i d hd
  split at h
  · simp at h
  rename_i p' hp
  split at h
  swap
  · simp at h
  rename_i la lc da dc hla hlc hda hdc
  split at h
  · simp at h
  rename_i q' hq
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hc (r u : Fin 4) : clos (sig r) (sig u) (sig r).adjugate (sig u).adjugate =
      clos (flag ε (sig r)) (flag ε (sig u)) (flag (ε + 1) (sig r)) (flag (ε + 1) (sig u)) := by
    simp only [flag_adj]
    rcases Nat.mod_two_eq_zero_or_one ε with h | h
    · simp [flag, h]
    · simp only [flag, h, one_ne_zero, ite_false, adj_adj]
      rw [← clos_swap]
  have hδ (r u : Fin 4) : trace (flag ε (sig r) * flag (ε + 1) (sig u)) =
      -2 * if u = r then 1 else 0 := by
    rw [flag_adj, ← trace_sig_mul]
    rcases Nat.mod_two_eq_zero_or_one ε with h | h
    · simp [flag, h]
    · simp only [flag, h, one_ne_zero, ite_false, adj_adj]
      exact trace_mul_adj _ _
  rw [part₀_spec ε A hd hp φ _ _ _ _ (fun _ => rfl) (fun _ => rfl) rfl rfl _ fun _ _ _ _ _ => rfl,
    part₁_spec ε A hd hla hlc hda hdc hq φ _ _ _ _ (fun _ => rfl) (fun _ => rfl) rfl rfl _
      fun _ _ _ _ _ => rfl, S5_mul, S5_mul, S5_add]
  refine S5_congr _ _ fun a b c u r => ?_
  rw [hc, halfLine_clos _ _ _ _ _ _ _ _ _ _ _ (hδ r u)]
  ring

end

/-- **The contraction of the electron line with a tensor given by chiral words.** -/
theorem partElectron : PartElectron := by
  intro l p q h m k₁ k₃ A h7 h8 T hT φ
  have h0 := parts_spec 0 A h m φ
  have h1 := parts_spec 1 A h m φ
  have hT' (ε : ℕ) (a b c u r : Fin 4) : tVal ε A (idx φ a b c u r) l = T ![a, b, c] u r :=
    (hT ε (idx φ a b c u r)).symm
  have f0 (X : M2) : flag 0 X = X := rfl
  have f1 (X : M2) : flag 1 X = X.adjugate := rfl
  have f2 (X : M2) : flag 2 X = X := rfl
  simp only [hT', zero_add, Nat.reduceAdd, f0, f1, f2, h7, h8] at h0 h1
  rw [← h0, ← h1, sum_functions]
  simp only [lineNum_eq]
  rw [← mul_add, S5_add, ← mul_assoc, S5_mul]
  refine S5_congr _ _ fun a b c u r => ?_
  simp only [cons_val_zero, cons_val_one, cons_val]
  ring

end QED.TotalProof.Lbl.Tr

end
