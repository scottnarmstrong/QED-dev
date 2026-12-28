/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.NumBound
public import QED.DimReg.GaussCert.NumIntegral
import QED.DimReg.GaussExist
import QED.DimReg.GaussSub
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Explicit bounds for packed labels with one or two numerators

* `NumLab`: a certificate for such a label, with a choice of the bounds for each region;
* `oneOk`, `twoOk`: **the checks** of the certificates for one and for two numerators;
* `Prob.Shell.serLe_packVal_one`, `Prob.Shell.serLe_packVal_two`: **the value of the label is a
  power series in `d - 4`** for `|d - 4| ≤ 2 q / Dd`, and the sum of the absolute values of its
  terms is at most `B t ^ (-pw)` for `t ≥ 1`.

The constants of the numerators must be natural numbers, without a multiple of `t`.
-/

@[expose] public section

open Matrix Finset MeasureTheory QED.DimReg.DilVal QED.DimReg.ThreeLoop QED.DimReg.LineCone
open QED.DimReg.GaussForm QED.DimReg.F3cJet
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt idx)
open scoped ENNReal

namespace QED.DimReg.GaussCert

/-- **A certificate for the bound** of a packed label with numerators. -/
structure NumLab (A : Type) where
  /-- The packed label. -/
  key : ℕ
  /-- The lines with positive powers. -/
  on : List ℕ
  /-- The variables of the numerators. -/
  bs : List ℕ
  /-- The power of `1 / t`. -/
  pw : ℕ
  /-- The bound. -/
  B : ℕ
  /-- The regions. -/
  rs : List (NumReg A)

namespace NumLab

variable {A : Type} (P : Prob) (K k q Dd den : ℕ) (e : NumLab A)

/-- The vectors of the lines. -/
def V : List (List ℤ) := e.on.map fun i => ((P.sec k).var i).u

/-- Twice the powers of the lines. -/
def h (i : ℕ) : ℕ := 2 * (dgt e.key (e.on.getD i 0) - 6)

/-- The part of the check that does not use the regions. -/
def lineOk : Bool :=
  let S := P.sec k
  Nat.beq (e.key / 16 ^ K) k && (incr e.on && (e.on.all (fun i => Nat.blt i S.N &&
    (Nat.ble 7 (dgt e.key i) && ((S.var i).normal P.L && Nat.beq (cntL i e.bs) 0))) &&
      (List.range K).all (fun i => e.on.any (Nat.beq i) ||
        Nat.beq (dgt e.key i + cntL i e.bs) 6)))

/-- The kinds of the lines. -/
def bk : List ℕ := e.on.map fun i => ((P.sec k).var i).bk P.L

/-- The sum of the two numbers for the coefficient `j`. -/
def two (T : ℕ → A → List NumTerm) (j : ℕ) : Option ℕ :=
  (numAll P.L e.on.length (e.V P k) e.rs (T j) e.h (2 * Dd - q) Dd e.pw j).bind fun v =>
    (numAll P.L e.on.length (e.V P k) e.rs (T j) e.h (2 * Dd + q) Dd e.pw j).map (v + ·)

/-- **The check of the certificate** for lists of terms `T`. The factor of the numerators is
divided by `den`. -/
def ok (T : ℕ → A → List NumTerm) : Bool :=
  let S := P.sec k
  let m := e.on.length
  let bk := e.on.map fun i => (S.var i).bk P.L
  Nat.beq (e.key / 16 ^ K) k && (incr e.on && (e.on.all (fun i => Nat.blt i S.N &&
    (Nat.ble 7 (dgt e.key i) && ((S.var i).normal P.L && Nat.beq (cntL i e.bs) 0))) &&
  ((List.range K).all (fun i => e.on.any (Nat.beq i) ||
    Nat.beq (dgt e.key i + cntL i e.bs) 6) &&
  (geoAll P.L m (e.V P k) bk (e.rs.map (·.c)) && (e.rs.all (·.ok P.L m (e.V P k) bk) &&
  (match e.two P k q Dd T 0, e.two P k q Dd T 1, e.two P k q Dd T 2 with
    | some a, some b, some c => Nat.ble (Dd ^ 2 * a + 2 * q * Dd * b + 4 * q ^ 2 * c)
        (Dd ^ 2 * (e.B * unit * (facProd ⟨e.key, e.on, 0, 0, []⟩ * den)))
    | _, _, _ => false))))))

end NumLab

/-- The constant of a numerator is a natural number. -/
def Var.natOk (w : Var) : Bool := isZ w.b && decide (((w.a.toNat : ℕ) : ℤ) = w.a)

/-- The lists of terms for one numerator. -/
def oneT (L m : ℕ) (V : List (List ℤ)) (b : Var) (j : ℕ) (o : NumOne) : List NumTerm :=
  match j with
  | 0 => o.main L m V b.a.toNat b.u b.v
  | 1 => o.p.terms L m V b.u b.v
  | _ => []

/-- **The check of the certificate** of a label with one numerator. -/
def oneOk (P : Prob) (K k q Dd : ℕ) (e : NumLab NumOne) : Bool :=
  let b := (P.sec k).var (e.bs.getD 0 0)
  let V := e.V P k
  Nat.beq e.bs.length 1 && (Nat.blt (e.bs.getD 0 0) K && (b.natOk &&
    (e.rs.all (fun r => r.o.ok P.L e.on.length V b.u b.v) &&
      e.ok P K k q Dd 2 (oneT P.L e.on.length V b))))

/-- The lists of terms for two numerators. -/
def twoT (L m : ℕ) (V : List (List ℤ)) (b c : Var) (j : ℕ) (o : NumTwo) : List NumTerm :=
  match j with
  | 0 => o.main₀ L m V b.a.toNat c.a.toNat b.u b.v c.u c.v
  | 1 => o.main₁ L m V b.a.toNat c.a.toNat b.u b.v c.u c.v
  | _ => o.main₂ L m V b.u b.v c.u c.v

/-- **The check of the certificate** of a label with two numerators. -/
def twoOk (P : Prob) (K k q Dd : ℕ) (e : NumLab NumTwo) : Bool :=
  let b := (P.sec k).var (e.bs.getD 0 0)
  let c := (P.sec k).var (e.bs.getD 1 0)
  let V := e.V P k
  Nat.beq e.bs.length 2 && (Nat.blt (e.bs.getD 0 0) K && (Nat.blt (e.bs.getD 1 0) K &&
    (b.natOk && (c.natOk &&
      (e.rs.all (fun r => r.o.ok P.L e.on.length V b.u b.v c.u c.v) &&
        e.ok P K k q Dd 4 (twoT P.L e.on.length V b c))))))

section Measurable

variable {L m : ℕ} {V : List (List ℤ)}

theorem measurable_inv_lineSum (i j : Fin L) :
    Measurable fun x => (loopBlock (lineSum L m V x))⁻¹ i j := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine measurable_det_lineSum.inv.mul (Continuous.measurable ?_)
  exact (Continuous.matrix_adjugate (continuous_lineSum.matrix_submatrix _ _)).matrix_elem i j

theorem measurable_loopPair_lineSum (w z : Fin (L + 1) → ℝ) :
    Measurable fun x => loopPair (lineSum L m V x) w z := by
  simp only [loopPair, dotProduct, mulVec]
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul
    (Finset.measurable_sum _ fun j _ => (measurable_inv_lineSum i j).mul measurable_const)

theorem measurable_centerVal_lineSum (w : Fin (L + 1) → ℝ) :
    Measurable fun x => centerVal (lineSum L m V x) w := by
  have h (i j : Fin (L + 1)) : Measurable fun x => lineSum L m V x i j :=
    (continuous_lineSum.matrix_elem i j).measurable
  simp only [centerVal, dotProduct, mulVec]
  exact measurable_const.sub (Finset.measurable_sum _ fun i _ => measurable_const.mul
    (Finset.measurable_sum _ fun j _ => (measurable_inv_lineSum i j).mul (h _ _)))

end Measurable

variable {P : Prob} {k : ℕ} {c D : ℤ}

/-- **The bound for one label**, for any formula for the factor of the numerators, from bounds for
the integrals of its coefficients. -/
theorem Prob.Shell.serLe_packVal_core (hP : P.Shell k c D) (hc : (c : ℝ) / D < 1) {K q Dd den : ℕ}
    (hK : (P.sec k).K = K) (hDd : 0 < Dd) (hden : 0 < den) {A : Type}
    {e : NumLab A} (hline : e.lineOk P K k = true)
    (h5 : ∃ b : Fin P.L → Fin e.on.length,
      1 ≤ (of fun j => loopVec (lineVec P.L e.on.length (e.V P k) (b j))).det ^ 2)
    {G : ℕ → Matrix (Fin (P.L + 1)) (Fin (P.L + 1)) ℝ → ℝ} {t θ : ℝ} (ht : 1 ≤ t) {a : ℕ → ℕ}
    (hj : ∀ j < 3, SerLe (2 * q / Dd) (fun y => ∫ x in orth (Fin e.on.length),
      G j (lineSum P.L e.on.length (e.V P k) x) * dens P.L e.on.length (e.V P k) (e.bk P k) e.h 1
        (((2 * Dd : ℕ) : ℝ) / Dd + y / 2) t x) (ofUnit (a j) * t ^ (-θ)) ∧
      ∀ y : ℝ, |y| ≤ 2 * q / Dd → IntegrableOn (fun x =>
        G j (lineSum P.L e.on.length (e.V P k) x) * dens P.L e.on.length (e.V P k) (e.bk P k) e.h 1
          (((2 * Dd : ℕ) : ℝ) / Dd + y / 2) t x) (orth (Fin e.on.length)))
    (hle : Dd ^ 2 * a 0 + 2 * q * Dd * a 1 + 4 * q ^ 2 * a 2 ≤
      Dd ^ 2 * (e.B * unit * (facProd ⟨e.key, e.on, 0, 0, []⟩ * den)))
    (hins : ∀ (d : ℝ) (y : Fin ((P.sec k).N + (P.sec k).M) → ℝ),
      y ∈ ((P.sec k).form P.L t).dom → insPow (fun b => cntL b e.bs)
        (fun y => (((P.sec k).form P.L t).gauss d (-1) y : ℂ)) y =
          (((G 0 (((P.sec k).form P.L t).Q y) + (d - 4) * (G 1 (((P.sec k).form P.L t).Q y) +
            (d - 4) * G 2 (((P.sec k).form P.L t).Q y))) / den *
              ((P.sec k).form P.L t).gauss d (-1) y : ℝ) : ℂ)) :
    ∃ F : ℝ → ℝ, SerLe (2 * q / Dd) F (e.B * t ^ (-θ)) ∧
      ∀ d : ℝ, |d - 4| ≤ 2 * q / Dd → Irr d → 0 < d → P.packVal K d t e.key = F (d - 4) := by
  classical
  have ht0 : 0 < t := by linarith
  have hD0 : (0 : ℝ) < Dd := by exact_mod_cast hDd
  simp only [NumLab.lineOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    List.mem_range] at hline
  obtain ⟨h1, h2, h3, h4⟩ := hline
  replace h1 := Nat.eq_of_beq_eq_true h1
  let S := P.sec k
  let m := e.on.length
  set V := e.V P k with hV
  set bk := e.bk P k with hbk
  set h : ℕ → ℕ := e.h with hh
  -- the lines of the label
  have hon (i : Fin m) := h3 _ (List.getElem_mem i.2)
  let f : Fin m ↪ Fin S.N := ⟨fun i => ⟨e.on[i], Nat.le_of_ble_eq_true (hon i).1⟩, fun i j hij =>
    Fin.ext ((incr_sound h2).getElem_inj_iff.1 (congrArg Fin.val hij))⟩
  let g : Fin m ↪ Fin (S.N + S.M) := f.trans S.lines
  have hf (i : Fin m) : ((f i : Fin S.N) : ℕ) = e.on[i] := rfl
  let u := lineVec P.L m V
  have hu (i : Fin m) : u i = (S.var (f i)).vec P.L := by
    funext j
    simp only [u, lineVec, hV, NumLab.V, Var.vec, hf]
    rw [List.getD_eq_getElem?_getD (l := List.map _ _),
      List.getElem?_eq_getElem (by rw [List.length_map]; exact i.2)]
    simp
    rfl
  have hbki (i : Fin m) : bk.getD i 0 = (S.var (f i)).bk P.L := by
    rw [hbk, NumLab.bk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_map]; exact i.2)]
    simp [hf]
    rfl
  have hpow (i : Fin m) : 7 ≤ dgt e.key (f i) := Nat.le_of_ble_eq_true (hon i).2.1
  have hhi (i : Fin m) : h i = 2 * (dgt e.key (f i) - 6) := by
    simp only [hh, NumLab.h, hf]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
    rfl
  let n : Fin (S.N + S.M) → ℤ := idx _ e.key
  have hn (i : Fin m) : n (g i) = (dgt e.key (f i) : ℤ) - 6 := rfl
  have hn1 (i : Fin m) : 1 ≤ n (g i) := by have := hpow i; rw [hn]; omega
  have hK' : S.N + S.M = K := hK
  have hoff : ∀ b ∉ Set.range g, n b + cntL b e.bs = 0 := fun b hb => by
    rcases h4 b (hK' ▸ b.2) with h7 | h7
    · obtain ⟨i, hi, h8⟩ := List.getElem_of_mem (RegCert.any_beq h7)
      exact absurd ⟨⟨i, hi⟩, Fin.ext h8⟩ hb
    · change (dgt e.key b : ℤ) - 6 + _ = 0
      have h8 := Nat.eq_of_beq_eq_true h7
      omega
  have hon0 (i : Fin m) : cntL (g i) e.bs = 0 := Nat.eq_of_beq_eq_true (hon i).2.2.2
  -- the kinds of the lines
  have hnor (i : Fin m) : (S.var (f i)).normal P.L = true := (hon i).2.2.1
  have hext0 (i : Fin m) (hi : (S.var (f i)).u.getD P.L 0 = 0) :
      (S.var (f i)).a = 0 ∧ ((S.var (f i)).b = 0 ∧ bk.getD i 0 = 1 ∨
        (S.var (f i)).b = 1 ∧ bk.getD i 0 = 0) := by
    have h7 := hnor i
    rw [Var.normal, isZ_eq, decide_eq_true hi, Bool.cond_true, Bool.and_eq_true, Bool.or_eq_true,
      isZ_eq, isZ_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h7
    refine ⟨h7.1, h7.2.imp (fun h => ⟨h, ?_⟩) fun h => ⟨h, ?_⟩⟩ <;>
      simp [hbki, Var.bk, isZ_eq, hi, h, -List.getD_eq_getElem?_getD]
  have hext1 (i : Fin m) (hi : (S.var (f i)).u.getD P.L 0 ≠ 0) :
      (S.var (f i)).u.getD P.L 0 = 1 ∧ (S.var (f i)).a = 1 ∧ (S.var (f i)).b = 0 ∧
        bk.getD i 0 = 3 := by
    have h7 := hnor i
    rw [Var.normal, isZ_eq, decide_eq_false hi, Bool.cond_false, decide_eq_true_eq] at h7
    obtain ⟨h8, h9⟩ := (hP.shell.kind (f i)).resolve_left hi
    refine ⟨h7, ?_, h8, ?_⟩
    · rw [h9]
      change (S.var (f i)).u.getD P.L 0 * (S.var (f i)).u.getD P.L 0 = 1
      rw [h7, one_mul]
    · rw [hbki, Var.bk, isZ_eq, decide_eq_false hi, Bool.cond_false]
  let E := S.form P.L t
  have hB (i : Fin m) : E.B (g i) = vecMulVec (u i) (u i) := by
    rw [hu]
    exact hP.shell.form_eq (f i)
  have hQ (x : Fin m → ℝ) : E.Q (mellinZeroExtend g x) = lineSum P.L m V x := by
    rw [GaussForm.Q_extend]
    exact sum_congr rfl fun i _ => by rw [hB]
  have hexp (x : Fin m → ℝ) : ∑ i, x i * E.m (g i) - schur (lineSum P.L m V x) =
      ∑ i ∈ (elec m bk)ᶜ, (if bk.getD i 0 = 0 then t else 0) * x i +
        1 * shellExp (lineSum P.L m V x) := by
    have h7 : lineSum P.L m V x (Fin.last P.L) (Fin.last P.L) =
        ∑ i, x i * if bk.getD i 0 = 3 then 1 else 0 := by
      simp only [lineSum, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      refine sum_congr rfl fun i _ => congrArg _ ?_
      change u i _ * u i _ = _
      rw [hu, Var.vec, Fin.val_last]
      by_cases hi : (S.var (f i)).u.getD P.L 0 = 0
      · rcases (hext0 i hi).2 with h | h <;> rw [hi, h.2] <;> simp
      · rw [(hext1 i hi).1, (hext1 i hi).2.2.2]
        simp
    have h8 : ∑ i ∈ (elec m bk)ᶜ, (if bk.getD i 0 = 0 then t else 0) * x i =
        ∑ i : Fin m, (if bk.getD i 0 = 0 then t else 0) * x i :=
      sum_subset (subset_univ _) fun i _ hi => by
        rw [mem_compl, not_not, elec, mem_filter] at hi
        rw [hi.2]
        simp
    rw [shellExp, h7, h8, one_mul, ← add_sub_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have h9 : E.m (g i) = (S.var (f i)).a + (S.var (f i)).b * t := rfl
    rw [h9]
    by_cases hi : (S.var (f i)).u.getD P.L 0 = 0
    · obtain ⟨ha, ⟨hb, hk⟩ | ⟨hb, hk⟩⟩ := hext0 i hi
      · rw [ha, hb, hk]
        simp
      · rw [ha, hb, hk]
        simp
        ring
    · obtain ⟨-, ha, hb, h⟩ := hext1 i hi
      rw [ha, hb, h]
      simp
  have hgauss (d : ℝ) (x : Fin m → ℝ) (hx : x ∈ orth (Fin m)) :
      (∏ i, x i ^ (n (g i) - 1)) * E.gauss d (-1) (mellinZeroExtend g x) =
        dens P.L m V bk h 1 (((2 * Dd : ℕ) : ℝ) / Dd + (d - 4) / 2) t x := by
    have h7 : ((2 * Dd : ℕ) : ℝ) / Dd + (d - 4) / 2 = d / 2 := by
      push_cast
      field_simp
      ring
    have h8 : ∏ i, x i ^ (n (g i) - 1) = ∏ i : Fin m, x i ^ ((h i : ℝ) / 2 - 1) := by
      refine prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_intCast, hhi, hn]
      congr 1
      rw [Nat.cast_mul, Nat.cast_sub (by have := hpow i; omega)]
      push_cast
      ring
    rw [dens, h7, h8, GaussForm.gauss, sum_extend_mul, hQ, neg_one_mul, sub_neg_eq_add, mul_assoc,
      neg_div]
    congr 3
    have := hexp x
    simp only [lineSum] at this ⊢
    linarith
  -- the bounds for the integrals
  let I (j : ℕ) (y : ℝ) : ℝ := ∫ x in orth (Fin m), G j (lineSum P.L m V x) *
    dens P.L m V bk h 1 (((2 * Dd : ℕ) : ℝ) / Dd + y / 2) t x
  obtain ⟨s₀, i₀⟩ := hj 0 (by norm_num)
  obtain ⟨s₁, i₁⟩ := hj 1 (by norm_num)
  obtain ⟨s₂, i₂⟩ := hj 2 (by norm_num)
  set a₀ := a 0
  set a₁ := a 1
  set a₂ := a 2
  let A₀ : ℝ := ∏ i, (Real.Gamma (n (g i)))⁻¹
  let fc : ℕ := facProd ⟨e.key, e.on, 0, 0, []⟩
  have hA : A₀ = (fc : ℝ)⁻¹ := by
    simp only [fc]
    rw [facProd, ← Fin.prod_univ_fun_getElem, Nat.cast_prod, ← prod_inv_distrib]
    refine prod_congr rfl fun i _ => ?_
    have h7 := hpow i
    have h8 : ((n (g i) : ℤ) : ℝ) = ((dgt e.key (f i) - 7 : ℕ) : ℝ) + 1 := by
      rw [hn, Nat.cast_sub h7]
      push_cast
      ring
    rw [h8, Real.Gamma_nat_eq_factorial]
    rfl
  have hfac : (0 : ℝ) < fc := by
    have h7 : 0 < fc := by
      simp only [fc]
      rw [facProd, ← Fin.prod_univ_fun_getElem]
      exact prod_pos fun i _ => Nat.factorial_pos _
    exact_mod_cast h7
  have hden0 : (0 : ℝ) < den := by exact_mod_cast hden
  have hq0 : (0 : ℝ) ≤ 2 * q / Dd := by positivity
  refine ⟨fun y => A₀ / den * (I 0 y + y * (I 1 y + y * I 2 y)),
    ((s₀.add ((s₁.add (s₂.mul_self hq0) hq0).mul_self hq0) hq0).const_mul (A₀ / den)).mono ?_,
      fun d hd hdI hd0 => ?_⟩
  · have h7 : (Dd : ℝ) ^ 2 * a₀ + 2 * q * Dd * a₁ + 4 * q ^ 2 * a₂ ≤
        Dd ^ 2 * (e.B * unit * (fc * den)) := by exact_mod_cast hle
    have h8 : 0 ≤ t ^ (-θ) := Real.rpow_nonneg ht0.le _
    rw [hA, abs_of_pos (div_pos (inv_pos.2 hfac) hden0)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (?_ :
      ((Dd : ℝ) ^ 2 * a₀ + 2 * q * Dd * a₁ + 4 * q ^ 2 * a₂) / (Dd ^ 2 * unit * (fc * den)) ≤ _)
        h8)
    · have := unit_pos
      rw [ofUnit, ofUnit, ofUnit]
      field_simp
      ring
    · have := unit_pos
      rw [div_le_iff₀ (by positivity)]
      linarith
  · have hr : Set.range g ⊆ Set.range S.lines := by
      rintro _ ⟨j, rfl⟩
      exact ⟨_, rfl⟩
    obtain ⟨hL, hV⟩ := hP.fine hdI (hc.trans_le ht)
    rw [hP.sq t] at hL hV
    have hbase : ∃ b, IsBase (loopPart u) b := by
      obtain ⟨b, hb⟩ := h5
      refine ⟨b, fun h7 => ?_⟩
      have h8 : (of fun k => loopVec (lineVec P.L m V (b k))).det = 0 := h7
      rw [h8] at hb
      norm_num at hb
    have hu' : u = (fun i : Fin S.N => (S.var i).vec P.L) ∘ f := funext hu
    have hL' : E.Lines g (-1) :=
      OnShell.lines (u := u) (g := g) (hu' ▸ (hP.shell.onShell ht0.le).comp f)
        (S.form_symm P.L t) hB hbase (-1)
    have hsub {n' : Fin (S.N + S.M) → ℤ} (hn' : Off g n') {z : ℂ}
        (h7 : E.IsVal S.lines d (-1) n' z) : E.IsVal g d (-1) n' z :=
      h7.sub hd0 hL' hn' hL hr
    have hV' : E.Valued g d (-1) := fun n' hn' => by
      obtain ⟨z, h7⟩ := hV n' fun b hb => hn' b fun h => hb (hr h)
      exact ⟨z, hsub hn' h7⟩
    let κ : Fin (S.N + S.M) → ℕ := fun b => cntL b e.bs
    have hlift : Lift g n κ := by
      refine ⟨fun i => ?_, hoff⟩
      have := hn1 i
      omega
    have hog : Off g n := fun b hb => by
      have := hoff b hb
      omega
    have hoS : Off S.lines n := fun b hb => hog b fun h => hb (hr h)
    have hO : MeasurableSet (orth (Fin m)) := measurableSet_posOrthant m
    let Φ (x : Fin m → ℝ) : ℝ := A₀ / den * (G 0 (lineSum P.L m V x) *
        dens P.L m V bk h 1 (((2 * Dd : ℕ) : ℝ) / Dd + (d - 4) / 2) t x +
      (d - 4) * (G 1 (lineSum P.L m V x) *
          dens P.L m V bk h 1 (((2 * Dd : ℕ) : ℝ) / Dd + (d - 4) / 2) t x +
        (d - 4) * (G 2 (lineSum P.L m V x) *
          dens P.L m V bk h 1 (((2 * Dd : ℕ) : ℝ) / Dd + (d - 4) / 2) t x)))
    have j₂ := (i₂ (d - 4) hd).const_mul (d - 4)
    have j₁ := ((i₁ (d - 4) hd).add j₂).const_mul (d - 4)
    have hΦ : IntegrableOn Φ (orth (Fin m)) := ((i₀ (d - 4) hd).add j₁).const_mul (A₀ / den)
    have hval : ∫ x in orth (Fin m), Φ x =
        A₀ / den * (I 0 (d - 4) + (d - 4) * (I 1 (d - 4) + (d - 4) * I 2 (d - 4))) := by
      simp only [Φ, I]
      rw [integral_const_mul]
      congr 1
      refine (integral_add (i₀ (d - 4) hd) j₁).trans (congrArg _ ?_)
      rw [integral_const_mul]
      congr 1
      refine (integral_add (i₁ (d - 4) hd) j₂).trans (congrArg _ ?_)
      rw [integral_const_mul]
    have h7 : HasVal (E.dens g d (-1) n κ) ((∫ x in orth (Fin m), Φ x : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine (HasVal.of_integrableOn hΦ.ofReal).congr fun x hx => ?_
      have h8 : insPow κ (fun y => (E.gauss d (-1) y : ℂ)) (mellinZeroExtend g x) =
          (((G 0 (E.Q (mellinZeroExtend g x)) + (d - 4) * (G 1 (E.Q (mellinZeroExtend g x)) +
            (d - 4) * G 2 (E.Q (mellinZeroExtend g x)))) / den *
              E.gauss d (-1) (mellinZeroExtend g x) : ℝ) : ℂ) :=
        hins d (mellinZeroExtend g x) (hL'.mem_dom (mem_orth.1 hx))
      have h9 : (∏ i, (x i : ℂ) ^ (n (g i) + κ (g i) - 1) *
          (Complex.Gamma (n (g i) + κ (g i)))⁻¹) =
            ((A₀ * ∏ i, x i ^ (n (g i) - 1) : ℝ) : ℂ) := by
        simp only [A₀, κ, hon0, Nat.cast_zero, add_zero, prod_mul_distrib]
        push_cast [← Complex.Gamma_ofReal]
        ring
      rw [GaussForm.dens, h9, h8]
      refine (congrArg Complex.ofReal ?_).trans (Complex.ofReal_mul _ _)
      change Φ x = _
      simp only [Φ]
      rw [← hgauss d x hx, hQ]
      ring
    rw [P.packVal_eq hK h1, Prob.val, hP.sq t]
    refine ((hsub hog (hV.isVal hoS)).val_eq hog).symm.trans ?_
    rw [((hV'.isVal hog) κ hlift).unique h7, hval]

/-- **The bound for one certificate**, for any formula for the factor of the numerators whose
coefficients are bounded by the lists of terms. -/
theorem Prob.Shell.serLe_packVal_num (hP : P.Shell k c D) (hc : (c : ℝ) / D < 1) {K q Dd den : ℕ}
    (hK : (P.sec k).K = K) (hDd : 0 < Dd) (hq : q ≤ 2 * Dd) (hden : 0 < den) {A : Type}
    {e : NumLab A} {T : ℕ → A → List NumTerm}
    (he : e.ok P K k q Dd den T = true) {G : ℕ → Matrix (Fin (P.L + 1)) (Fin (P.L + 1)) ℝ → ℝ}
    (hGm : ∀ j < 3, Measurable fun x => G j (lineSum P.L e.on.length (e.V P k) x))
    (hG : ∀ j < 3, ∀ r ∈ e.rs, ∀ x ∈ r.c.region e.on.length,
      |G j (lineQ P.L e.on.length (e.V P k) x)| ≤ lval (extY e.on.length x)
        (loopBlock (lineQ P.L e.on.length (e.V P k) x)).det (T j r.o)) {t : ℝ} (ht : 1 ≤ t)
    (hins : ∀ (d : ℝ) (y : Fin ((P.sec k).N + (P.sec k).M) → ℝ),
      y ∈ ((P.sec k).form P.L t).dom → insPow (fun b => cntL b e.bs)
        (fun y => (((P.sec k).form P.L t).gauss d (-1) y : ℂ)) y =
          (((G 0 (((P.sec k).form P.L t).Q y) + (d - 4) * (G 1 (((P.sec k).form P.L t).Q y) +
            (d - 4) * G 2 (((P.sec k).form P.L t).Q y))) / den *
              ((P.sec k).form P.L t).gauss d (-1) y : ℝ) : ℂ)) :
    ∃ F : ℝ → ℝ, SerLe (2 * q / Dd) F (e.B * t ^ (-(e.pw : ℝ))) ∧
      ∀ d : ℝ, |d - 4| ≤ 2 * q / Dd → Irr d → 0 < d → P.packVal K d t e.key = F (d - 4) := by
  simp only [NumLab.ok, Bool.and_eq_true] at he
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := he
  have hj (j : ℕ) (hj : j < 3) (a : ℕ) (ha : e.two P k q Dd T j = some a) :=
    show SerLe (2 * q / Dd) (fun y => ∫ x in orth (Fin e.on.length),
      G j (lineSum P.L e.on.length (e.V P k) x) * dens P.L e.on.length (e.V P k) (e.bk P k) e.h 1
        (((2 * Dd : ℕ) : ℝ) / Dd + y / 2) t x) (ofUnit a * t ^ (-(e.pw : ℝ))) ∧
      ∀ y : ℝ, |y| ≤ 2 * q / Dd → IntegrableOn (fun x =>
        G j (lineSum P.L e.on.length (e.V P k) x) * dens P.L e.on.length (e.V P k) (e.bk P k) e.h 1
          (((2 * Dd : ℕ) : ℝ) / Dd + y / 2) t x) (orth (Fin e.on.length)) by
    simp only [NumLab.two, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
    obtain ⟨v, hv, w, hw, rfl⟩ := ha
    exact serLe_num h5 h6 hDd hq hv hw (hGm j hj) (hG j hj) ht
  obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hle⟩ : ∃ a₀ a₁ a₂, e.two P k q Dd T 0 = some a₀ ∧
      e.two P k q Dd T 1 = some a₁ ∧ e.two P k q Dd T 2 = some a₂ ∧
        Dd ^ 2 * a₀ + 2 * q * Dd * a₁ + 4 * q ^ 2 * a₂ ≤
          Dd ^ 2 * (e.B * unit * (facProd ⟨e.key, e.on, 0, 0, []⟩ * den)) := by
    split at h7
    · next a b c ha hb hc => exact ⟨a, b, c, ha, hb, hc, Nat.le_of_ble_eq_true h7⟩
    · simp at h7
  refine hP.serLe_packVal_core hc hK hDd hden
    (by simp only [NumLab.lineOk, h1, h2, h3, h4, Bool.and_self]) (exists_base_of_geoAll h5) ht
      (a := fun j => match j with | 0 => a₀ | 1 => a₁ | _ => a₂) (fun j hj' => ?_) hle hins
  interval_cases j
  · exact hj 0 hj' a₀ ha₀
  · exact hj 1 hj' a₁ ha₁
  · exact hj 2 hj' a₂ ha₂

theorem Var.natOk_sound {w : Var} (h : w.natOk = true) (t : ℝ) :
    (w.a : ℝ) + w.b * t = (w.a.toNat : ℕ) := by
  simp only [Var.natOk, Bool.and_eq_true, isZ_eq, decide_eq_true_eq] at h
  rw [h.1, Int.cast_zero, zero_mul, add_zero]
  exact_mod_cast h.2.symm

theorem Sec.form_eq_symProd (S : Sec) (L : ℕ) (t : ℝ) (b : Fin (S.N + S.M)) :
    (S.form L t).B b = symProd (toVec L (S.var b).u) (toVec L (S.var b).v) := by
  ext i j
  simp only [Sec.form, symProd, Matrix.of_apply, Var.mat, toVec]
  push_cast
  ring

/-- The coefficients of the powers of `d - 4` in twice the factor of one numerator. -/
noncomputable def oneG (L : ℕ) (b : Var) (j : ℕ) (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) : ℝ :=
  match j with
  | 0 => oneMain Q b.a.toNat (toVec L b.u) (toVec L b.v)
  | 1 => loopPair Q (toVec L b.u) (toVec L b.v)
  | _ => 0

theorem measurable_oneG {L m : ℕ} (V : List (List ℤ)) (b : Var) {j : ℕ} (hj : j < 3) :
    Measurable fun x => oneG L b j (lineSum L m V x) := by
  have m1 := measurable_loopPair_lineSum (m := m) (V := V) (toVec L b.u) (toVec L b.v)
  have m2 := measurable_centerVal_lineSum (m := m) (V := V) (toVec L b.u)
  have m3 := measurable_centerVal_lineSum (m := m) (V := V) (toVec L b.v)
  interval_cases j
  · simp only [oneG, oneMain]
    fun_prop
  · exact m1
  · exact measurable_const

theorem abs_oneG_le {L m : ℕ} {V : List (List ℤ)} {b : Var} {o : NumOne} {x : Fin m → ℝ}
    (hx0 : ∀ i, 0 < x i) (hU : 0 < (loopBlock (lineQ L m V x)).det)
    (h6 : o.ok L m V b.u b.v = true) {j : ℕ} (hj : j < 3) : |oneG L b j (lineQ L m V x)| ≤
      lval (extY m x) (loopBlock (lineQ L m V x)).det (oneT L m V b j o) := by
  interval_cases j
  · exact NumOne.abs_le hx0 (extY_val x) (extY_pos hx0) hU h6
  · simp only [NumOne.ok, Bool.and_eq_true] at h6
    exact PAlt.abs_le hx0 (extY_val x) (extY_pos hx0) hU h6.1
  · simp [oneG, oneT, lval]

/-- The factor of one numerator. -/
theorem insPow_oneG {K b : ℕ} (hK : (P.sec k).K = K) (hbK : Nat.blt b K = true)
    (h3 : ((P.sec k).var b).natOk = true) (t d : ℝ) (y : Fin ((P.sec k).N + (P.sec k).M) → ℝ)
    (hy : y ∈ ((P.sec k).form P.L t).dom) : insPow (fun i => cntL i [b])
      (fun y => (((P.sec k).form P.L t).gauss d (-1) y : ℂ)) y =
        (((oneG P.L ((P.sec k).var b) 0 (((P.sec k).form P.L t).Q y) +
          (d - 4) * (oneG P.L ((P.sec k).var b) 1 (((P.sec k).form P.L t).Q y) +
            (d - 4) * oneG P.L ((P.sec k).var b) 2 (((P.sec k).form P.L t).Q y))) / (2 : ℕ) *
              ((P.sec k).form P.L t).gauss d (-1) y : ℝ) : ℂ) := by
  let w := toVec P.L ((P.sec k).var b).u
  let w' := toVec P.L ((P.sec k).var b).v
  let a := ((P.sec k).var b).a.toNat
  have hbK : b < (P.sec k).N + (P.sec k).M := by
    have := Nat.le_of_ble_eq_true hbK
    rw [← hK] at this
    exact this
  let β : Fin ((P.sec k).N + (P.sec k).M) := ⟨b, hbK⟩
  have h7 : (fun i : Fin ((P.sec k).N + (P.sec k).M) => cntL i [b]) = Pi.single β 1 := by
    funext i
    by_cases h8 : i = β
    · simp [cntL, h8, β]
    · rw [Pi.single_eq_of_ne h8, cntL, beq_eq_false fun h9 => h8 (Fin.ext h9.symm)]
      rfl
  have h8 := insPow_gauss_one (d := d) (s := -1) ((P.sec k).form_symm P.L t)
    ((P.sec k).form_eq_symProd P.L t β) hy
  have h9 := two_mul_insFac ((P.sec k).form P.L t) d a w w' y
  have h10 : ((P.sec k).form P.L t).m β = a := Var.natOk_sound h3 t
  rw [h7, h8, h10]
  refine congrArg _ (congrArg (· * _) ?_)
  simp only [oneG, mul_zero, add_zero, Nat.cast_ofNat]
  exact (eq_div_iff two_ne_zero).2 ((mul_comm _ _).trans h9)

/-- **The bound for one certificate with one numerator.** -/
theorem Prob.Shell.serLe_packVal_one (hP : P.Shell k c D) (hc : (c : ℝ) / D < 1) {K q Dd : ℕ}
    (hK : (P.sec k).K = K) (hDd : 0 < Dd) (hq : q ≤ 2 * Dd) {e : NumLab NumOne}
    (he : oneOk P K k q Dd e = true) {t : ℝ} (ht : 1 ≤ t) :
    ∃ F : ℝ → ℝ, SerLe (2 * q / Dd) F (e.B * t ^ (-(e.pw : ℝ))) ∧
      ∀ d : ℝ, |d - 4| ≤ 2 * q / Dd → Irr d → 0 < d → P.packVal K d t e.key = F (d - 4) := by
  simp only [oneOk, Bool.and_eq_true] at he
  obtain ⟨h1, h2, h3, h4, h5⟩ := he
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 (Nat.eq_of_beq_eq_true h1)
  have hb0 : e.bs.getD 0 0 = b := by rw [hb]; rfl
  rw [hb0] at h2 h3 h4 h5
  have hpos {x} (hx : ∀ i, 0 < x i) :
      0 < (loopBlock (lineQ P.L e.on.length (e.V P k) x)).det := by
    simp only [NumLab.ok, Bool.and_eq_true] at h5
    exact det_pos_of_geoAll h5.2.2.2.2.1 hx
  refine hP.serLe_packVal_num hc hK hDd hq two_pos h5 (G := oneG P.L ((P.sec k).var b))
    (fun j hj => measurable_oneG _ _ hj) (fun j hj r hr x hx =>
      abs_oneG_le (fun i => (hx i).1) (hpos fun i => (hx i).1) (List.all_eq_true.1 h4 r hr) hj)
        ht fun d y hy => ?_
  rw [hb]
  exact insPow_oneG hK h2 h3 t d y hy

/-- The coefficients of the powers of `d - 4` in four times the factor of two numerators. -/
noncomputable def twoG (L : ℕ) (b c : Var) (j : ℕ) (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :
    ℝ :=
  let w := toVec L b.u
  let w' := toVec L b.v
  let z := toVec L c.u
  let z' := toVec L c.v
  match j with
  | 0 => oneMain Q b.a.toNat w w' * oneMain Q c.a.toNat z z' +
      (4 * crossP Q w w' z z' + -(2 * crossC Q w w' z z'))
  | 1 => oneMain Q b.a.toNat w w' * loopPair Q z z' +
      (loopPair Q w w' * oneMain Q c.a.toNat z z' + crossP Q w w' z z')
  | _ => loopPair Q w w' * loopPair Q z z'

theorem measurable_twoG {L m : ℕ} (V : List (List ℤ)) (b c : Var) {j : ℕ} (hj : j < 3) :
    Measurable fun x => twoG L b c j (lineSum L m V x) := by
  have m1 := fun w z => measurable_loopPair_lineSum (L := L) (m := m) (V := V) w z
  have m2 := fun w => measurable_centerVal_lineSum (L := L) (m := m) (V := V) w
  interval_cases j <;> simp only [twoG, oneMain, crossP, crossC] <;> fun_prop

theorem abs_twoG_le {L m : ℕ} {V : List (List ℤ)} {b c : Var} {o : NumTwo} {x : Fin m → ℝ}
    (hx0 : ∀ i, 0 < x i) (hU : 0 < (loopBlock (lineQ L m V x)).det)
    (h : o.ok L m V b.u b.v c.u c.v = true) {j : ℕ} (hj : j < 3) :
    |twoG L b c j (lineQ L m V x)| ≤
      lval (extY m x) (loopBlock (lineQ L m V x)).det (twoT L m V b c j o) := by
  have h6 := NumTwo.abs_le hx0 (extY_val x) (extY_pos hx0) hU (a := b.a.toNat) (a' := c.a.toNat) h
  interval_cases j
  · exact h6.1
  · exact h6.2.1
  · exact h6.2.2

/-- The factor of two numerators. -/
theorem insPow_twoG {K b b' : ℕ} (hK : (P.sec k).K = K) (h2 : Nat.blt b K = true)
    (h2' : Nat.blt b' K = true) (h3 : ((P.sec k).var b).natOk = true)
    (h3' : ((P.sec k).var b').natOk = true) (t d : ℝ)
    (y : Fin ((P.sec k).N + (P.sec k).M) → ℝ) (hy : y ∈ ((P.sec k).form P.L t).dom) :
    insPow (fun i => cntL i [b, b']) (fun y => (((P.sec k).form P.L t).gauss d (-1) y : ℂ)) y =
      (((twoG P.L ((P.sec k).var b) ((P.sec k).var b') 0 (((P.sec k).form P.L t).Q y) +
        (d - 4) * (twoG P.L ((P.sec k).var b) ((P.sec k).var b') 1 (((P.sec k).form P.L t).Q y) +
          (d - 4) * twoG P.L ((P.sec k).var b) ((P.sec k).var b') 2
            (((P.sec k).form P.L t).Q y))) / (4 : ℕ) *
              ((P.sec k).form P.L t).gauss d (-1) y : ℝ) : ℂ) := by
  let w := toVec P.L ((P.sec k).var b).u
  let w' := toVec P.L ((P.sec k).var b).v
  let a := ((P.sec k).var b).a.toNat
  let z := toVec P.L ((P.sec k).var b').u
  let z' := toVec P.L ((P.sec k).var b').v
  let a' := ((P.sec k).var b').a.toNat
  have hbK {b : ℕ} (h2 : Nat.blt b K = true) : b < (P.sec k).N + (P.sec k).M := by
    have := Nat.le_of_ble_eq_true h2
    rw [← hK] at this
    exact this
  let β : Fin ((P.sec k).N + (P.sec k).M) := ⟨b, hbK h2⟩
  let γ : Fin ((P.sec k).N + (P.sec k).M) := ⟨b', hbK h2'⟩
  have h6 (b : ℕ) (β : Fin ((P.sec k).N + (P.sec k).M)) (hβ : (β : ℕ) = b)
      (i : Fin ((P.sec k).N + (P.sec k).M)) :
      (bif Nat.beq b i then 1 else 0) = (Pi.single β 1 : _ → ℕ) i := by
    by_cases h8 : i = β
    · simp [h8, hβ]
    · rw [Pi.single_eq_of_ne h8, beq_eq_false fun h9 => h8 (Fin.ext (h9.symm.trans hβ.symm))]
      rfl
  have h7 : (fun i : Fin ((P.sec k).N + (P.sec k).M) => cntL i [b, b']) =
      Pi.single β 1 + Pi.single γ 1 := by
    funext i
    rw [cntL, cntL, cntL, h6 b β rfl, h6 b' γ rfl]
    rfl
  have h8 := insPow_gauss_two (d := d) (s := -1) ((P.sec k).form_symm P.L t)
    ((P.sec k).form_eq_symProd P.L t β) ((P.sec k).form_eq_symProd P.L t γ) hy
  have h9 := four_mul_ins ((P.sec k).form P.L t) ((P.sec k).form_symm P.L t) d a a' w w' z z' y
  have h10 : ((P.sec k).form P.L t).m β = a := Var.natOk_sound h3 t
  have h11 : ((P.sec k).form P.L t).m γ = a' := Var.natOk_sound h3' t
  rw [h7, h8, h10, h11]
  refine congrArg _ (congrArg (· * _) ?_)
  simp only [twoG, Nat.cast_ofNat]
  exact (eq_div_iff four_ne_zero).2 ((mul_comm _ _).trans h9)

/-- **The bound for one certificate with two numerators.** -/
theorem Prob.Shell.serLe_packVal_two (hP : P.Shell k c D) (hc : (c : ℝ) / D < 1) {K q Dd : ℕ}
    (hK : (P.sec k).K = K) (hDd : 0 < Dd) (hq : q ≤ 2 * Dd) {e : NumLab NumTwo}
    (he : twoOk P K k q Dd e = true) {t : ℝ} (ht : 1 ≤ t) :
    ∃ F : ℝ → ℝ, SerLe (2 * q / Dd) F (e.B * t ^ (-(e.pw : ℝ))) ∧
      ∀ d : ℝ, |d - 4| ≤ 2 * q / Dd → Irr d → 0 < d → P.packVal K d t e.key = F (d - 4) := by
  simp only [twoOk, Bool.and_eq_true] at he
  obtain ⟨h1, h2, h2', h3, h3', h4, h5⟩ := he
  obtain ⟨b, b', hb⟩ := List.length_eq_two.1 (Nat.eq_of_beq_eq_true h1)
  have hb0 : e.bs.getD 0 0 = b := by rw [hb]; rfl
  have hb1 : e.bs.getD 1 0 = b' := by rw [hb]; rfl
  rw [hb0] at h2 h3 h4 h5
  rw [hb1] at h2' h3' h4 h5
  have hpos {x} (hx : ∀ i, 0 < x i) :
      0 < (loopBlock (lineQ P.L e.on.length (e.V P k) x)).det := by
    simp only [NumLab.ok, Bool.and_eq_true] at h5
    exact det_pos_of_geoAll h5.2.2.2.2.1 hx
  refine hP.serLe_packVal_num hc hK hDd hq four_pos h5
    (G := twoG P.L ((P.sec k).var b) ((P.sec k).var b')) (fun j hj => measurable_twoG _ _ _ hj)
      (fun j hj r hr x hx => abs_twoG_le (fun i => (hx i).1) (hpos fun i => (hx i).1)
        (List.all_eq_true.1 h4 r hr) hj) ht fun d y hy => ?_
  rw [hb]
  exact insPow_twoG hK h2 h2' h3 h3' t d y hy

end QED.DimReg.GaussCert
