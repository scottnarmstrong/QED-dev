/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.Convergence
import QED.FourLoop.LoopA.LaplacePower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Limits of the functions for `T → 0`

If the integral of a label converges at `T = 0`, also with the power `n + 1 / 4` of the line with
the constant `T`, then the label has a limit for `T → 0`, with an error of at most `C T ^ (1 / 4)`.
The limit is the integral at `T = 0`. This is the value of a label without the constant `T`: of the
other family, or of the same family after the exchange of the momenta `k₀` and `k₁`.

* `gauss_congr`: the integral over the loop momenta does not change under a permutation of the
  momenta, and under changes of the signs of the lines;
* `labInt_zero_congr`: the same for the labels at `T = 0`;
* `decays_zero_lim`: **the four limits at `T = 0`**, and the bounds of the derivatives.
-/

public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.GaussCert QED.DimReg.DilVal QED.DimReg.ThreeLoop QED.DimReg.LineCone
open QED.DimReg.GaussForm
open QED.Algebra.CompactCert (dgt)

namespace QED.FourLoop.LoopA

/-! ### Permutations of the loop momenta -/

variable {L K K' m : ℕ} {E : GaussForm L K} {E' : GaussForm L K'} {g : Fin m ↪ Fin K}
  {g' : Fin m ↪ Fin K'}

private theorem quad_submatrix (σ : Equiv.Perm (Fin L)) (A : Matrix (Fin L) (Fin L) ℝ)
    (v : Fin L → ℝ) : v ∘ σ ⬝ᵥ (A.submatrix σ σ)⁻¹ *ᵥ (v ∘ σ) = v ⬝ᵥ A⁻¹ *ᵥ v := by
  rw [inv_submatrix_equiv, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id, comp_equiv_dotProduct_comp_equiv]

/-- **A permutation of the loop momenta** does not change the integral. -/
theorem gauss_congr (σ : Equiv.Perm (Fin L))
    (h1 : ∀ i a b, E'.B (g' i) (Fin.castSucc a) (Fin.castSucc b) =
      E.B (g i) (Fin.castSucc (σ a)) (Fin.castSucc (σ b)))
    (h2 : ∀ i a, E'.B (g' i) (Fin.castSucc a) (Fin.last L) =
      E.B (g i) (Fin.castSucc (σ a)) (Fin.last L))
    (h3 : ∀ i, E'.B (g' i) (Fin.last L) (Fin.last L) = E.B (g i) (Fin.last L) (Fin.last L))
    (hm : ∀ i, E'.m (g' i) = E.m (g i)) (d c : ℝ) (x : Fin m → ℝ) :
    E'.gauss d c (mellinZeroExtend g' x) = E.gauss d c (mellinZeroExtend g x) := by
  have hQ (j j' l l' : Fin (L + 1)) (h : ∀ i, E'.B (g' i) j j' = E.B (g i) l l') :
      E'.Q (mellinZeroExtend g' x) j j' = E.Q (mellinZeroExtend g x) l l' := by
    rw [Q_extend, Q_extend, Matrix.sum_apply, Matrix.sum_apply]
    exact sum_congr rfl fun i _ => by rw [Matrix.smul_apply, Matrix.smul_apply, h i]
  have h4 : loopBlock (E'.Q (mellinZeroExtend g' x)) =
      (loopBlock (E.Q (mellinZeroExtend g x))).submatrix σ σ :=
    Matrix.ext fun a b => hQ _ _ _ _ fun i => h1 i a b
  have h5 : (fun a => E'.Q (mellinZeroExtend g' x) (Fin.castSucc a) (Fin.last L)) =
      (fun a => E.Q (mellinZeroExtend g x) (Fin.castSucc a) (Fin.last L)) ∘ σ :=
    funext fun a => hQ _ _ _ _ fun i => h2 i a
  have h6 : schur (E'.Q (mellinZeroExtend g' x)) = schur (E.Q (mellinZeroExtend g x)) := by
    rw [schur, schur, h4, h5, hQ _ _ _ _ h3, quad_submatrix]
  rw [gauss, gauss, h4, h6, det_submatrix_equiv_self, sum_extend_mul, sum_extend_mul]
  simp only [hm]

/-! ### The labels at `T = 0` -/

/-- The condition that a line of the family `k'` is a line of the family `k` at `T = 0`, after a
permutation of the momenta. -/
@[expose] def LineEq (P : Prob) (σ : Equiv.Perm (Fin P.L)) (v v' : Var) : Prop :=
  v'.a = v.a ∧ v'.u.getD P.L 0 * v'.u.getD P.L 0 = v.u.getD P.L 0 * v.u.getD P.L 0 ∧
    (∀ a : Fin P.L, v'.u.getD a 0 * v'.u.getD P.L 0 = v.u.getD (σ a) 0 * v.u.getD P.L 0) ∧
      ∀ a b : Fin P.L, v'.u.getD a 0 * v'.u.getD b 0 = v.u.getD (σ a) 0 * v.u.getD (σ b) 0

instance (P : Prob) (σ : Equiv.Perm (Fin P.L)) (v v' : Var) : Decidable (LineEq P σ v v') := by
  unfold LineEq
  infer_instance

variable {P : Prob} {k k' : ℕ} {D D' : ℤ} {κ κ' : ℕ}

theorem lineDens_congr (hP : P.Shell k 0 D) (hP' : P.Shell k' 0 D') {f : Fin m ↪ Fin (P.sec k).N}
    {f' : Fin m ↪ Fin (P.sec k').N} (σ : Equiv.Perm (Fin P.L))
    (h : ∀ i, LineEq P σ ((P.sec k).var (f i)) ((P.sec k').var (f' i))) (ν : Fin m → ℝ) (d : ℝ)
    (x : Fin m → ℝ) : lineDens P k' f' ν d x = lineDens P k f ν d x := by
  have hB (i : Fin m) (a b) : ((P.sec k).form P.L 0).B ((P.sec k).lines (f i)) a b =
      (((P.sec k).var (f i)).u.getD a 0 * ((P.sec k).var (f i)).u.getD b 0 : ℤ) := by
    rw [Int.cast_mul]
    exact congrFun (congrFun (hP.shell.form_eq (t := 0) (f i)) a) b
  have hB' (i : Fin m) (a b) : ((P.sec k').form P.L 0).B ((P.sec k').lines (f' i)) a b =
      (((P.sec k').var (f' i)).u.getD a 0 * ((P.sec k').var (f' i)).u.getD b 0 : ℤ) := by
    rw [Int.cast_mul]
    exact congrFun (congrFun (hP'.shell.form_eq (t := 0) (f' i)) a) b
  rw [lineDens, lineDens]
  refine congrArg _ (gauss_congr σ (fun i a b => ?_) (fun i a => ?_) (fun i => ?_)
    (fun i => ?_) d (-1) x)
  · rw [Function.Embedding.trans_apply, Function.Embedding.trans_apply, hB, hB']
    simp only [Fin.val_castSucc, (h i).2.2.2 a b]
  · rw [Function.Embedding.trans_apply, Function.Embedding.trans_apply, hB, hB']
    simp only [Fin.val_castSucc, Fin.val_last, (h i).2.2.1 a]
  · rw [Function.Embedding.trans_apply, Function.Embedding.trans_apply, hB, hB']
    simp only [Fin.val_last, (h i).2.1]
  · change (((P.sec k').var (f' i)).a : ℝ) + ((P.sec k').var (f' i)).b * 0 =
      ((P.sec k).var (f i)).a + ((P.sec k).var (f i)).b * 0
    rw [(h i).1, mul_zero, mul_zero]

/-- The integrand with a larger power of one line. -/
theorem lineDens_add {f : Fin m ↪ Fin (P.sec k).N} {ν ν' : Fin m → ℝ} {i₀ : Fin m} {a d : ℝ}
    (h : ∀ i, ν' i = ν i + if i = i₀ then a else 0) {x : Fin m → ℝ} (hx : x ∈ orth (Fin m)) :
    lineDens P k f ν' d x = x i₀ ^ a * lineDens P k f ν d x := by
  have h1 : x i₀ ^ a = ∏ i, x i ^ (if i = i₀ then a else 0) := by
    rw [prod_eq_single i₀ (fun i _ hi => by rw [ite_eq_right hi, Real.rpow_zero]) (by simp),
      ite_eq_left rfl]
  rw [lineDens, lineDens, ← mul_assoc, h1, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_add (mem_orth.1 hx i), h i]
  congr 1
  ring

/-- **Two labels with the same integral at `T = 0`.** -/
theorem labInt_zero_congr (hP : P.Shell k 0 D) (hP' : P.Shell k' 0 D') {m' : ℕ} (hm : m' = m)
    {f : Fin m ↪ Fin (P.sec k).N} {f' : Fin m' ↪ Fin (P.sec k').N} (σ : Equiv.Perm (Fin P.L))
    (h : ∀ i, dgt κ' (f' i) = dgt κ (f (Fin.cast hm i)) ∧
      LineEq P σ ((P.sec k).var (f (Fin.cast hm i))) ((P.sec k').var (f' i))) :
    labInt P k' κ' f' 0 = labInt P k κ f 0 := by
  subst hm
  have h1 : powers κ' f' = powers κ f := funext fun i => by rw [powers, powers, (h i).1]; rfl
  have h2 : labFac κ' f' = labFac κ f := prod_congr rfl fun i _ => by rw [(h i).1]; rfl
  rw [labInt, labInt, h1, h2]
  simp only [zero_mul, lineDens_congr hP hP' σ fun i => (h i).2]

/-! ### The certificates -/

/-- The data for a limit at zero: the numbers of the two functions, whether `k₀` and `k₁` are
exchanged, the lines of both labels, and the certificates with the powers `n` and, for the line
with the constant `T`, `n + 1 / 4`. -/
structure LimCert where
  /-- The function. -/
  src : ℕ
  /-- The function which is the limit. -/
  dst : ℕ
  /-- Whether the momenta `k₀` and `k₁` are exchanged. -/
  swap : Bool
  /-- The lines of the first label. -/
  on : List ℕ
  /-- The lines of the second label. -/
  on' : List ℕ
  /-- The powers. -/
  nu : List ℕ
  /-- The bases for large momenta. -/
  uv : List (ℕ × ℕ)
  /-- The bases for small momenta. -/
  ir : List (ℕ × ℕ)
  /-- The powers with the denominator `4` and the larger power of the first line. -/
  nu1 : List ℕ
  /-- The bases for large momenta. -/
  uv1 : List (ℕ × ℕ)
  /-- The bases for small momenta. -/
  ir1 : List (ℕ × ℕ)

namespace LimCert

/-- The permutation of the momenta. -/
@[expose] def perm (c : LimCert) : Equiv.Perm (Fin prob.L) :=
  bif c.swap then Equiv.swap (0 : Fin 4) (1 : Fin 4) else 1

/-- **The check of the data for a limit.** -/
@[expose] def Ok (c : LimCert) : Prop :=
  certOk (labels.getD c.src 0) (⟨c.on, 1, c.nu, c.uv, c.ir⟩, 0) = true ∧
    certOk (labels.getD c.dst 0) (⟨c.on', 1, c.nu, c.uv, c.ir⟩, 0) = true ∧
      c.on'.length = c.on.length ∧ ∀ k k' : Fin 2, labels.getD c.src 0 / 16 ^ 14 = k →
        labels.getD c.dst 0 / 16 ^ 14 = k' → convOk prob k ⟨c.on, 4, c.nu1, c.uv1, c.ir1⟩ = true ∧
          ((prob.sec k).var (c.on.getD 0 0)).b = 1 ∧ ((prob.sec k').var (c.on'.getD 0 0)).b ≠ 1 ∧
            (∀ i < c.on.length, c.nu1.getD i 0 = 4 * c.nu.getD i 0 + if i = 0 then 1 else 0) ∧
              ∀ i < c.on.length, dgt (labels.getD c.dst 0) (c.on'.getD i 0) =
                dgt (labels.getD c.src 0) (c.on.getD i 0) ∧
                  LineEq prob c.perm ((prob.sec k).var (c.on.getD i 0))
                    ((prob.sec k').var (c.on'.getD i 0))

instance (c : LimCert) : Decidable c.Ok := by
  unfold Ok
  infer_instance

/-- **What the check gives.** -/
theorem Ok.exists_le {c : LimCert} (h : c.Ok) : ∃ C : ℝ, ∀ T : ℝ, 0 < T →
    |labVal T (labels.getD c.src 0) - labVal T (labels.getD c.dst 0)| ≤ C * T ^ (1 / 4 : ℝ) ∧
      |deriv (fun T => labVal T (labels.getD c.src 0)) T| ≤ C * T ^ (1 / 4 - 1 : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k, hl, hk, hc, hlab, h5⟩ := labVal_eq_of_certOk h1
  obtain ⟨k', hl', hk', -, hlab', h5'⟩ := labVal_eq_of_certOk h2
  obtain ⟨h6, h7, h8, h9, h10⟩ := h4 k k' hk hk'
  have hP := Families.shell k
  -- the limit
  have h11 : ∀ x, massSum prob k' (lineEmb hl') x = 0 := by
    obtain ⟨hm, h | h⟩ := massSum_of_labelOk hl' hlab'
    · refine absurd h.1 ?_
      rw [lineEmb_val, ← getD_line (on := c.on') ⟨0, hm⟩]
      exact h8
    · exact h.2
  have h12 (T : ℝ) (hT : 0 < T) : labVal T (labels.getD c.dst 0) =
      labInt prob k (labels.getD c.src 0) (lineEmb hl) 0 := by
    rw [(h5' T hT).2, ← labInt_zero_congr hP (Families.shell k') h3 c.perm fun i => by
      have h := h10 i (h3 ▸ i.2)
      have h13 : c.on.getD i 0 = lineEmb hl (Fin.cast h3 i) := getD_line (Fin.cast h3 i)
      have h14 : c.on'.getD i 0 = lineEmb hl' i := getD_line i
      rw [h13, h14] at h
      exact h]
    simp only [labInt, h11, mul_zero]
  -- the integrals
  obtain ⟨hm, h13⟩ := massSum_of_labelOk hl hlab
  replace h13 : ∀ x, massSum prob k (lineEmb hl) x = x ⟨0, hm⟩ := by
    refine h13.elim (fun h => h.2) fun h => ?_
    have h14 := h.2 (Pi.single ⟨0, hm⟩ 1)
    have h15 : c.on.getD 0 0 = lineEmb hl ⟨0, hm⟩ := getD_line ⟨0, hm⟩
    rw [h15] at h7
    simp [massSum, Pi.single_apply, h7] at h14
  have h14 (T : ℝ) := labInt_eq_laplace hl hlab T
  simp only [Nat.cast_zero, zero_div] at h14
  have hw := ((conv0_of_convOk hP hl hc).integrable hP (sec_ab k)).const_mul
    (labFac (labels.getD c.src 0) (lineEmb hl))
  have hw1 := ((conv0_of_convOk hP (c := ⟨c.on, 4, c.nu1, c.uv1, c.ir1⟩) hl h6).integrable hP
    (sec_ab k)).const_mul (labFac (labels.getD c.src 0) (lineEmb hl))
  obtain ⟨C, -, h15⟩ := exists_laplace_zero (a := 1 / 4) (by norm_num) (by norm_num)
    (measurable_massSum (P := prob) (k := k) (f := lineEmb hl))
    ((ae_restrict_mem measurableSet_orth).mono fun _ hx => massSum_nonneg hP hx) hw
    (hw1.congr ((ae_restrict_mem measurableSet_orth).mono fun x hx => by
      change _ * _ = _ * (_ * _)
      rw [lineDens_add (i₀ := ⟨0, hm⟩) (a := 1 / 4) (fun i => ?_) hx, h13]
      · ring
      · have h := h9 i i.2
        simp only [ConvCert.pow, h, Fin.ext_iff]
        push_cast
        split <;> ring))
  refine ⟨C, fun T hT => ?_⟩
  obtain ⟨h16, h17⟩ := h15 T hT
  have h18 : (fun T => labVal T (labels.getD c.src 0)) =ᶠ[𝓝 T] laplace _ _ _ 0 :=
    (lt_mem_nhds hT).mono fun S hS => ((h5 S hS).2).trans (h14 S)
  have h19 : labInt prob k (labels.getD c.src 0) (lineEmb hl) 0 = ∫ x, _ ∂_ :=
    (h14 0).trans (integral_congr_ae (.of_forall fun x => by
      simp only [Real.rpow_zero, zero_mul, neg_zero, Real.exp_zero, one_mul]; rfl))
  rw [h18.deriv_eq, h12 T hT, h19, (h5 T hT).2, h14 T]
  exact ⟨h16, h17⟩

end LimCert

/-- **The data for the limits.** -/
def limTable : List LimCert := [
  ⟨23, 45, false, [1, 3, 4, 5, 6, 7, 8], [1, 3, 4, 5, 6, 7, 8], [1, 1, 1, 2, 1, 1, 3], [(3, 25360),
  (2, 25376), (1, 25889), (1, 25905), (2, 25650), (3, 25923)], [(1, 25872), (1, 25888)], [5, 4, 4,
  8, 4, 4, 12], [(1, 25360), (1, 25872), (1, 25376), (1, 25650), (1, 25923)], [(1, 25872),
  (1, 25888)]⟩,
  ⟨8, 7, true, [0, 1, 3, 4, 5, 6, 7, 8], [2, 1, 4, 3, 5, 7, 6, 8], [1, 1, 1, 1, 1, 1, 1, 3],
  [(1, 29968), (1, 30256), (1, 30288), (1, 30241), (1, 30017), (2, 29746)], [(1, 30224), (1, 30256),
  (1, 30241)], [5, 4, 4, 4, 4, 4, 4, 12], [(1, 29712), (2, 29968), (1, 30256), (2, 30288),
  (1, 30241), (3, 29746)], [(1, 30224), (1, 30256), (1, 30241)]⟩,
  ⟨13, 7, true, [1, 0, 3, 4, 5, 6, 7, 8], [1, 2, 4, 3, 5, 7, 6, 8], [1, 1, 1, 1, 1, 1, 1, 3],
  [(1, 29968), (1, 30240), (1, 30000), (1, 29745), (1, 30289), (1, 29746), (1, 30274)], [(1, 30224),
  (1, 30240), (1, 30257)], [5, 4, 4, 4, 4, 4, 4, 12], [(1, 29968), (1, 30240), (1, 30000),
  (1, 30273), (1, 29746)], [(1, 30224), (1, 30240), (1, 30257)]⟩,
  ⟨10, 21, false, [0, 2, 3, 4, 5, 6, 7, 8], [0, 2, 3, 4, 5, 6, 7, 8], [1, 1, 1, 1, 1, 1, 1, 3],
  [(2, 29968), (2, 30224), (4, 29746), (1, 30290), (1, 30291), (1, 30292)], [(1, 30224), (1, 30256),
  (1, 30241)], [5, 4, 4, 4, 4, 4, 4, 12], [(1, 29968), (2, 30224), (1, 30288), (3, 29746)],
  [(1, 30224), (1, 30256), (1, 30241)]⟩]

theorem limTable_ok : ∀ c ∈ limTable, c.Ok := by decide +kernel

/-- **The limits at `T = 0`.** -/
theorem decays_zero_lim (e : Fin 57 × Fin 57) (he : e ∈ [(23, 45), (8, 7), (13, 7), (10, 21)]) :
    Decays (𝓝[>] 0) (fun T => labVal T (label e.1) - labVal T (label e.2)) (-(1 / 4)) ∧
      Decays (𝓝[>] 0) (deriv fun T => labVal T (label e.1)) (3 / 4) := by
  have h : ∀ e : Fin 57 × Fin 57, e ∈ [(23, 45), (8, 7), (13, 7), (10, 21)] →
      ∃ c ∈ limTable, c.src = e.1 ∧ c.dst = e.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl | rfl) <;> decide
  obtain ⟨c, hc, h1, h2⟩ := h e he
  obtain ⟨C, h3⟩ := (limTable_ok c hc).exists_le
  rw [h1, h2] at h3
  refine ⟨⟨C, ?_⟩, ⟨C, ?_⟩⟩ <;> filter_upwards [self_mem_nhdsWithin] with T hT
  · rw [neg_neg]
    exact (h3 T hT).1
  · rw [show (-(3 / 4) : ℝ) = 1 / 4 - 1 by norm_num]
    exact (h3 T hT).2

end QED.FourLoop.LoopA

end
