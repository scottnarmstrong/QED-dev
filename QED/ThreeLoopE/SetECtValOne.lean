/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilAvg
public import QED.DimReg.DilValOne
public import QED.ThreeLoopE.SetECtBridge
public import QED.ThreeLoopE.SetEF1Facet
public import QED.ThreeLoopE.SetEOneWard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The regularized values of the one-photon functions

For irrational `d > 4` the one-loop functions of the photon parameter have regularized values, and
these are rational multiples of the one-loop tadpole `tadM d = f1aVal [0, 1] d`.

* `pw d q k`: the integral of `s ^ q / V ^ k` against the weight `oneW`. All functions are
  combinations of these.
* `hasVal_pw_scale`: the uniform dilation gives the value at `(q + 2, k + 1)` from `(q, k)`.
* `hasVal_pw_parts`: with the integration by parts in `s` it gives `(q + 1, 1)` and `(q, 0)` from
  each other.
* `hasVal_eikFix`, `hasVal_eik2Fix`, `hasVal_m1Fix`, `hasVal_zFix`, `hasVal_fFix`, `hasVal_fmFix`,
  `hasVal_fmmFix`: the values.
-/

public section

open MeasureTheory Set Real
open QED.Algebra.IBPCert QED.DimReg QED.DimReg.DilVal QED.DimReg.LineCont
open QED.ThreeLoopE.SetECert QED.ThreeLoopE.OneFix QED.ThreeLoopE.J2aFix QED.ThreeLoopE.OneBlock
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE.CtValOne

/-- The one-loop tadpole, the master of `f1a`. -/
@[expose] noncomputable def tadM (d : ℂ) : ℂ := f1aVal (toVec f1a.nProp [0, 1]) d

/-- The integral of `s ^ q / V ^ k` against the weight of the electron line. -/
@[expose] noncomputable def pw (d : ℝ) (q k : ℕ) (b : ℝ) : ℝ :=
  ∫ s in Ioi 0, s ^ q * (b + s)⁻¹ ^ k * oneW d b s

variable {d : ℝ}

theorem tame_pw (q k : ℕ) {b : ℝ} (hb : 0 < b) : Tame fun s => s ^ q * (b + s)⁻¹ ^ k :=
  (Tame.id.pow q).mul ((Tame.inv hb).pow k)

theorem f1Fn_eq (d : ℝ) (q k : ℕ) {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    f1Fn 1 (q + 1) (d + 2 * k) b s = s ^ q * (b + s)⁻¹ ^ k * oneW d b s := by
  have h : 0 < b + s := add_pos hb hs
  rw [f1Fn, oneW, show -((d + 2 * k) / 2) = -(d / 2) - k by ring, rpow_sub h, rpow_natCast]
  simp only [sub_self, zpow_zero, add_sub_cancel_right, zpow_natCast, one_mul, inv_pow]
  field_simp

theorem irr_shift (hd : Irr d) (k : ℕ) : Irr ((d + 2 * k : ℝ) : ℂ) := by
  simpa using ThreeLoop.irr_add_two_mul hd k

theorem one_le_lab (q : ℕ) : ∀ i, 1 ≤ (![1, (q : ℤ) + 1] : Fin 2 → ℤ) i := by
  simp [Fin.forall_fin_two]

/-- Integration over the electron parameter keeps the value. -/
theorem hasVal_pw_of_schw (h0 : 0 < d) {q k : ℕ} {v : ℂ}
    (h : HasVal (f1Split.schw ![1, q + 1] (d + 2 * k)) v) :
    HasVal (fun b : Fin 1 → ℝ => (pw d q k (b 0) : ℂ)) v := by
  obtain ⟨c, hc, hΦ⟩ := f1_hΦ
  refine ((h.comp_equiv f1E).proj fun a ha => f1Split.integrableOn_fixed f1E (one_le_lab q)
    (by positivity) ha (f1_hU a ha) ⟨c, hc, hΦ a ha⟩).congr fun a ha => ?_
  refine (f1_rho 1 (q + 1) (d + 2 * k) a).trans ?_
  rw [pw, setIntegral_congr_fun measurableSet_Ioi fun s hs => f1Fn_eq d q k (mem_orth.1 ha 0) hs]

theorem exists_schw (hd : Irr d) (q k : ℕ) :
    ∃ v, HasVal (f1Split.schw ![1, q + 1] (d + 2 * k)) v :=
  f1Split.exists_hasVal (one_le_lab q) (irr_shift hd k)

/-- The density in both parameters. -/
theorem schw_apply (q k : ℕ) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) :
    f1Split.schw ![1, q + 1] (d + 2 * k) x =
      ((x 1 ^ q * (x 0 + x 1)⁻¹ ^ k * oneW d (x 0) (x 1) : ℝ) : ℂ) := by
  have h := f1_schw 1 (q + 1) (d + 2 * k) (fun _ => x 0) fun _ => x 1
  rw [f1_elim, ← List.ofFn_inj.1 (by simp : List.ofFn x = List.ofFn ![x 0, x 1])] at h
  rw [h, f1Fn_eq d q k (mem_orth.1 hx 0) (mem_orth.1 hx 1)]

theorem oneW_smul {u b s : ℝ} (hu : 0 < u) (h : 0 < b + s) :
    oneW d (u * b) (u * s) = u ^ (-(d / 2)) * ((b + s) ^ (-(d / 2)) *
      exp (-(u * (s ^ 2 / (b + s))))) := by
  rw [oneW, ← mul_add, mul_rpow hu.le h.le, mul_assoc]
  congr 4
  field_simp

/-- **The uniform dilation**: the value at `(q + 2, k + 1)` from the value at `(q, k)`. -/
theorem schw_scale (hd : Irr d) {q k : ℕ} {v : ℂ}
    (h : HasVal (f1Split.schw ![1, q + 1] (d + 2 * k)) v) :
    HasVal (f1Split.schw ![1, (q + 2 : ℕ) + 1] (d + 2 * (k + 1 : ℕ)))
      ((q + 2 - k - d / 2) * v) := by
  obtain ⟨w, hw⟩ := exists_schw hd (q + 2) (k + 1)
  have hσ : (q + 2 - k - d / 2 : ℝ) ≠ 0 := fun h => hd (2 * (q + 2 - k)) (by
    have : d = 2 * (q + 2 - k) := by linarith
    rw [this]; push_cast; ring)
  have h1 := hasVal_of_hasDerivAt (g := f1Split.schw ![1, q + 1] (d + 2 * k)) (fun _ => 1) hσ
    (continuousOn_const.mul ((f1Split.schw_eq _ _ ▸ continuousOn_monFn _
      (f1Split.continuousOn_psi _) : ContinuousOn (f1Split.schw ![1, (q + 2 : ℕ) + 1]
        (d + 2 * (k + 1 : ℕ))) (orth (Fin 2))))) (fun x hx u hu => ?_) (hw.const_mul (-1))
  · have h3 : ((q : ℂ) + 2 - k - d / 2) ≠ 0 := by exact_mod_cast hσ
    have h4 := h.unique h1
    push_cast at h4
    rw [eq_div_iff h3] at h4
    convert hw using 1
    linear_combination h4
  · have hu0 : 0 < u := one_pos.trans_le hu.1
    have hx0 := mem_orth.1 hx 0
    have hx1 := mem_orth.1 hx 1
    have hs : 0 < x 0 + x 1 := add_pos hx0 hx1
    have key (q k : ℕ) (r : ℝ) {u : ℝ} (hu : 0 < u) : ((u ^ r : ℝ) : ℂ) *
        dil (fun _ => 1) u (f1Split.schw ![1, q + 1] (d + 2 * k)) x =
          ((u ^ (r + 2 + q - k - d / 2) * (x 1 ^ q * (x 0 + x 1)⁻¹ ^ k * (x 0 + x 1) ^ (-(d / 2)) *
            exp (-(u * (x 1 ^ 2 / (x 0 + x 1))))) : ℝ) : ℂ) := by
      rw [dil, schw_apply q k ((scale_mem_orth _ hu).2 hx)]
      simp only [zpow_one, oneW_smul hu hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← mul_add, mul_inv, mul_pow, mul_pow, show r + 2 + q - k - d / 2 =
        r + (2 : ℕ) + (q : ℕ) - (k : ℕ) + -(d / 2) by push_cast; ring, rpow_add hu, rpow_sub hu,
        rpow_add hu, rpow_add hu, rpow_natCast, rpow_natCast, rpow_natCast]
      push_cast
      norm_num
      field_simp
    have h2 : HasDerivAt (fun u : ℝ => x 1 ^ q * (x 0 + x 1)⁻¹ ^ k * (x 0 + x 1) ^ (-(d / 2)) *
        exp (-(u * (x 1 ^ 2 / (x 0 + x 1)))))
        (-(x 1 ^ (q + 2) * (x 0 + x 1)⁻¹ ^ (k + 1) * (x 0 + x 1) ^ (-(d / 2)) *
          exp (-(u * (x 1 ^ 2 / (x 0 + x 1)))))) u := by
      refine ((((hasDerivAt_id' u).mul_const (x 1 ^ 2 / (x 0 + x 1))).fun_neg.exp).const_mul
        _).congr_deriv ?_
      rw [div_eq_mul_inv]
      ring
    refine (h2.ofReal_comp.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hu0] with t ht
      rw [key q k _ ht, show -((q : ℝ) + 2 - k - d / 2) + 2 + q - k - d / 2 = 0 by ring, rpow_zero,
        one_mul]
    · have h4 := key (q + 2) (k + 1) (-((q : ℝ) + 2 - k - d / 2) - 1) hu0
      rw [show -((q : ℝ) + 2 - k - d / 2) - 1 + 2 + (q + 2 : ℕ) - (k + 1 : ℕ) - d / 2 = 0 by
        push_cast; ring, rpow_zero, one_mul] at h4
      rw [Complex.ofReal_neg, ← h4]
      simp only [dil, Pi.mul_apply]
      ring

/-- The value of `pw d q k`. -/
theorem hasVal_pw_scale (h0 : 0 < d) (hd : Irr d) {q k : ℕ} {v : ℂ}
    (h : HasVal (fun b : Fin 1 → ℝ => (pw d q k (b 0) : ℂ)) v) :
    HasVal (fun b : Fin 1 → ℝ => (pw d (q + 2) (k + 1) (b 0) : ℂ)) ((q + 2 - k - d / 2) * v) := by
  obtain ⟨w, hw⟩ := exists_schw hd q k
  rw [h.unique (hasVal_pw_of_schw h0 hw)]
  exact hasVal_pw_of_schw h0 (schw_scale hd hw)

theorem exists_pw (h0 : 0 < d) (hd : Irr d) (q k : ℕ) :
    ∃ v, HasVal (fun b : Fin 1 → ℝ => (pw d q k (b 0) : ℂ)) v :=
  let ⟨v, h⟩ := exists_schw hd q k
  ⟨v, hasVal_pw_of_schw h0 h⟩

/-- Integration by parts in the electron parameter. -/
theorem pw_parts (h0 : 0 < d) (q : ℕ) {b : ℝ} (hb : 0 < b) :
    d / 2 * pw d (q + 1) 1 b + 2 * pw d (q + 2) 1 b - pw d (q + 3) 2 b =
      (q + 1) * pw d q 0 b := by
  have i (q k : ℕ) := (tame_pw q k hb).integrableOn h0 hb
  have tN := (((Tame.const (d / 2)).mul (tame_pw (q + 1) 1 hb)).add
    ((Tame.const 2).mul (tame_pw (q + 2) 1 hb))).sub (tame_pw (q + 3) 2 hb)
  have h := integral_primitive h0 hb (Tame.id.pow (q + 1))
    (((Tame.const (q + 1 : ℝ)).mul (tame_pw q 0 hb)).sub tN) fun s hs =>
      ⟨_, hasDerivAt_pow (q + 1) s, by
        have := add_pos hb hs
        push_cast
        field_simp
        ring_nf⟩
  rw [zero_pow (Nat.succ_ne_zero q), neg_zero, zero_mul] at h
  have h1 : ∀ s : ℝ, ((q + 1 : ℝ) * (s ^ q * (b + s)⁻¹ ^ 0) - (d / 2 * (s ^ (q + 1) *
      (b + s)⁻¹ ^ 1) + 2 * (s ^ (q + 2) * (b + s)⁻¹ ^ 1) - s ^ (q + 3) * (b + s)⁻¹ ^ 2)) *
        oneW d b s = (q + 1 : ℝ) * (s ^ q * (b + s)⁻¹ ^ 0 * oneW d b s) -
      (d / 2 * (s ^ (q + 1) * (b + s)⁻¹ ^ 1 * oneW d b s) +
        2 * (s ^ (q + 2) * (b + s)⁻¹ ^ 1 * oneW d b s) -
          s ^ (q + 3) * (b + s)⁻¹ ^ 2 * oneW d b s) := fun s => by ring
  simp only [h1] at h
  have i1 := (i (q + 1) 1).const_mul (d / 2)
  have i2 := (i (q + 2) 1).const_mul 2
  have e1 := integral_sub ((i q 0).const_mul (q + 1 : ℝ)) ((i1.add i2).sub (i (q + 3) 2))
  have e2 := integral_sub (i1.add i2) (i (q + 3) 2)
  have e3 := integral_add i1 i2
  simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul] at e1 e2 e3
  rw [e1, e2, e3] at h
  simp only [pw]
  linarith

/-- **The relation between the values** at `(q + 1, 1)` and `(q, 0)`. -/
theorem pw_rel (h0 : 0 < d) (hd : Irr d) {q : ℕ} {v w : ℂ}
    (h : HasVal (fun b : Fin 1 → ℝ => (pw d q 0 (b 0) : ℂ)) v)
    (h' : HasVal (fun b : Fin 1 → ℝ => (pw d (q + 1) 1 (b 0) : ℂ)) w) :
    (d - q - 2) * w = (d - q - 3) * v := by
  have h1 := hasVal_pw_scale h0 hd h
  have h2 := hasVal_pw_scale h0 hd h'
  have h3 := (((h'.const_mul (d / 2 : ℂ)).add (h1.const_mul 2)).add (h2.const_mul (-1))).congr
    (g' := fun b : Fin 1 → ℝ => ((q + 1 : ℂ) * (pw d q 0 (b 0) : ℂ))) fun b hb => by
      have := pw_parts h0 q (mem_orth.1 hb 0)
      have h4 : ((d / 2 * pw d (q + 1) 1 (b 0) + 2 * pw d (q + 2) 1 (b 0) -
        pw d (q + 3) 2 (b 0) : ℝ) : ℂ) = (((q + 1) * pw d q 0 (b 0) : ℝ) : ℂ) := by rw [this]
      push_cast at h4
      rw [← h4]
      ring
  have h5 := h3.unique (h.const_mul _)
  push_cast at h5
  linear_combination h5

/-! ### The tadpole -/

/-- The label `(1, 1)` reduces to the tadpole. -/
theorem f1aVal_one {d : ℂ} (hd : Irr d) :
    2 * (d - 3) * f1aVal (toVec f1a.nProp [1, 1]) d = (d - 2) * tadM d := by
  have h := f1aVal_ibpHolds hd
  have t0 : f1a.template 0 0 = [⟨[], 0, 2, 0, 0⟩, ⟨[0, 0], 0, 0, 0, -4⟩, ⟨[-1, 1], 0, 0, 1, -4⟩,
    ⟨[-1, 1], 0, 0, 1, 2⟩, ⟨[0, 0], 0, 0, 1, -2⟩] := rfl
  have t1 : f1a.template 0 1 = [⟨[0, 0], 0, 0, 0, -2⟩, ⟨[1, -1], 0, 0, 0, 2⟩,
    ⟨[-1, 1], 0, 0, 1, -2⟩, ⟨[0, 0], 0, 0, 1, 2⟩, ⟨[0, 1], 0, 0, 1, 4⟩] := rfl
  have r1 := h 0 (by decide) 0 (by decide) (toVec f1a.nProp [1, 1])
  have r2 := h 0 (by decide) 0 (by decide) (toVec f1a.nProp [0, 1])
  have r3 := h 0 (by decide) 1 (by decide) (toVec f1a.nProp [0, 1])
  have g (a b : ℤ) : vecGet (toVec f1a.nProp [a, b]) 0 = a ∧
    vecGet (toVec f1a.nProp [a, b]) 1 = b := ⟨rfl, rfl⟩
  rw [t0] at r1 r2
  rw [t1] at r3
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.coeff, g,
    ← toVec_polyAdd, Poly.add, Poly.int_add_eq] at r1 r2 r3
  norm_num at r1 r2 r3
  rw [tadM]
  linear_combination r1 - r2 / 2 + r3 / 2

/-- The value at `(0, 0)`. -/
theorem hasVal_pw_zero (h4 : 4 < d) (hd : Irr d) :
    HasVal (fun b : Fin 1 → ℝ => (pw d 0 0 (b 0) : ℂ)) ((d - 2) / (2 * (d - 3)) * tadM d) := by
  have h1 : f1aVal (toVec f1a.nProp [1, 1]) d = f1Facet.one d :=
    (f1aJet.jet.certVal_eq_one f1Facet rfl (G := f1FacetG) rfl ⟨![0, 1], by decide⟩ _
      [1, 1] (by decide +kernel) hd).trans (by ring)
  have h2 := f1Split.hasVal_one hd (by linarith) (by
    simp [FacetFamily.Split.s, f1Facet]; linarith)
  have h3 : (d : ℂ) - 3 ≠ 0 := sub_ne_zero.2 (by simpa using hd 3)
  rw [← h1] at h2
  convert hasVal_pw_of_schw (q := 0) (k := 0) (by linarith) (h2.congr fun x _ => ?_) using 1
  · have := f1aVal_one hd
    field_simp
    linear_combination -this
  · congr 1
    · funext i
      fin_cases i <;> rfl
    · simp

/-! ### The values of the integrals `pw` -/

open Classical in
/-- The value of `pw d q k`. -/
noncomputable def pwVal (d : ℝ) (q k : ℕ) : ℂ :=
  if h : ∃ v, HasVal (fun b : Fin 1 → ℝ => (pw d q k (b 0) : ℂ)) v then h.choose else 0

theorem hasVal_pw (h0 : 0 < d) (hd : Irr d) (q k : ℕ) :
    HasVal (fun b : Fin 1 → ℝ => (pw d q k (b 0) : ℂ)) (pwVal d q k) := by
  rw [pwVal, dite_eq_left (exists_pw h0 hd q k)]
  exact (exists_pw h0 hd q k).choose_spec

/-- **A combination of the integrals `pw`** has the combination of the values. -/
theorem hasVal_comb (h0 : 0 < d) (hd : Irr d) {N : ℝ → ℝ → ℝ} (L : List (ℝ × ℕ × ℕ))
    (hN : ∀ b > 0, ∀ s > 0, N b s = (L.map fun t => t.1 * (s ^ t.2.1 * (b + s)⁻¹ ^ t.2.2)).sum) :
    HasVal (fun b : Fin 1 → ℝ => ((∫ s in Ioi 0, N (b 0) s * oneW d (b 0) s : ℝ) : ℂ))
      (L.map fun t => (t.1 : ℂ) * pwVal d t.2.1 t.2.2).sum := by
  refine (HasVal.list_sum L (ρ := fun t b => (t.1 : ℂ) * (pw d t.2.1 t.2.2 (b 0) : ℂ))
    fun t _ => (hasVal_pw h0 hd _ _).const_mul _).congr fun b hb => ?_
  have hb := mem_orth.1 hb 0
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs => by rw [hN _ hb s hs]]
  have key : IntegrableOn (fun s => (L.map fun t => t.1 * (s ^ t.2.1 * (b 0 + s)⁻¹ ^ t.2.2)).sum *
      oneW d (b 0) s) (Ioi 0) ∧ ∫ s in Ioi 0, (L.map fun t => t.1 * (s ^ t.2.1 *
        (b 0 + s)⁻¹ ^ t.2.2)).sum * oneW d (b 0) s =
          (L.map fun t => t.1 * pw d t.2.1 t.2.2 (b 0)).sum := by
    clear hN
    induction L with
    | nil => simp
    | cons t L ih =>
      have i := ((tame_pw t.2.1 t.2.2 hb).integrableOn h0 hb).const_mul t.1
      simp only [List.map_cons, List.sum_cons, add_mul, mul_assoc] at ih i ⊢
      refine ⟨i.add ih.1, ?_⟩
      rw [integral_add i ih.1, ih.2, integral_const_mul]
      simp only [pw, mul_assoc]
  rw [key.2]
  clear hN key
  induction L with
  | nil => simp
  | cons t L ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; rfl

theorem pwVal_scale (h0 : 0 < d) (hd : Irr d) (q k : ℕ) :
    pwVal d (q + 2) (k + 1) = (q + 2 - k - d / 2) * pwVal d q k :=
  (hasVal_pw h0 hd _ _).unique (hasVal_pw_scale h0 hd (hasVal_pw h0 hd q k))

theorem pwVal_rel (h0 : 0 < d) (hd : Irr d) (q : ℕ) :
    (d - q - 2) * pwVal d (q + 1) 1 = (d - q - 3) * pwVal d q 0 :=
  pw_rel h0 hd (hasVal_pw h0 hd q 0) (hasVal_pw h0 hd (q + 1) 1)

/-- An irrational number is not an integer. -/
theorem irr_ne {d : ℂ} (hd : Irr d) (n : ℕ) : d - n ≠ 0 := sub_ne_zero.2 (by simpa using hd n)

/-- **The nine values** in terms of the tadpole. -/
theorem pwVal_eq (h4 : 4 < d) (hd : Irr d) :
    pwVal d 0 0 = (d - 2) / (2 * (d - 3)) * tadM d ∧ pwVal d 1 0 = -(d - 2) / 4 * tadM d ∧
    pwVal d 2 0 = (d - 2) * (d - 4) * (d - 6) / (8 * (d - 5)) * tadM d ∧
    pwVal d 1 1 = tadM d / 2 ∧
    pwVal d 2 1 = -(d - 2) * (d - 4) / (4 * (d - 3)) * tadM d ∧
    pwVal d 3 1 = (d - 2) * (d - 6) / 8 * tadM d ∧ pwVal d 3 2 = -(d - 4) / 4 * tadM d ∧
    pwVal d 4 2 = (d - 2) * (d - 4) * (d - 6) / (8 * (d - 3)) * tadM d ∧
    pwVal d 5 2 = -(d - 2) * (d - 6) * (d - 8) / 16 * tadM d := by
  have h0 : 0 < d := by linarith
  have n2 := irr_ne hd 2
  have n3 := irr_ne hd 3
  have n4 := irr_ne hd 4
  have n5 := irr_ne hd 5
  push_cast at n2 n3 n4 n5
  have a00 := (hasVal_pw h0 hd 0 0).unique (hasVal_pw_zero h4 hd)
  have r0 := pwVal_rel h0 hd 0
  have r1 := pwVal_rel h0 hd 1
  have r2 := pwVal_rel h0 hd 2
  have s00 := pwVal_scale h0 hd 0 0
  have s10 := pwVal_scale h0 hd 1 0
  have s11 := pwVal_scale h0 hd 1 1
  have s21 := pwVal_scale h0 hd 2 1
  have s31 := pwVal_scale h0 hd 3 1
  norm_num at r0 r1 r2 s00 s10 s11 s21 s31
  have a11 : pwVal d 1 1 = tadM d / 2 := by
    refine mul_left_cancel₀ n2 (r0.trans ?_)
    rw [a00]; field_simp
  have a21 : pwVal d 2 1 = -(d - 2) * (d - 4) / (4 * (d - 3)) * tadM d := by
    rw [s00, a00]; field_simp; ring
  have a10 : pwVal d 1 0 = -(d - 2) / 4 * tadM d := by
    refine mul_left_cancel₀ n4 (Eq.trans ?_ ((r1.symm.trans (by rw [a21])).trans ?_))
    · ring
    · field_simp; ring
  have a31 : pwVal d 3 1 = (d - 2) * (d - 6) / 8 * tadM d := by
    rw [s10, a10]; ring
  have a20 : pwVal d 2 0 = (d - 2) * (d - 4) * (d - 6) / (8 * (d - 5)) * tadM d := by
    refine mul_left_cancel₀ n5 (Eq.trans ?_ ((r2.symm.trans (by rw [a31])).trans ?_))
    · ring
    · field_simp; ring
  refine ⟨a00, a10, a20, a11, a21, a31, ?_, ?_, ?_⟩
  · rw [s11, a11]; ring
  · rw [s21, a21]; field_simp; ring
  · rw [s31, a31]; ring

/-! ### The one-photon functions -/

section

variable (h4 : 4 < d) (hd : Irr d)
include h4 hd

/-- The soft photon. -/
theorem hasVal_eikFix : HasVal (fun b : Fin 1 → ℝ => (eikFix d (b 0) : ℂ))
    (-(d - 2) / 4 * tadM d) := by
  have h := hasVal_comb (by linarith) hd (N := fun _ s => s) [(1, 1, 0)] (by simp)
  simpa [(pwVal_eq h4 hd).2.1, eikFix] using h

/-- The soft photon with a mass insertion. -/
theorem hasVal_eik2Fix : HasVal (fun b : Fin 1 → ℝ => (eik2Fix d (b 0) : ℂ))
    ((d - 2) * (d - 4) * (d - 6) / (8 * (d - 5)) * tadM d) := by
  have h := hasVal_comb (by linarith) hd (N := fun _ s => s ^ 2) [(1, 2, 0)] (by simp)
  simpa [(pwVal_eq h4 hd).2.2.1, eik2Fix] using h

/-- The self-energy on the mass shell. -/
theorem hasVal_m1Fix : HasVal (fun b : Fin 1 → ℝ => (m1Fix d (b 0) : ℂ))
    ((d - 1) * (d - 2) / (d - 3) * tadM d) := by
  have h := (hasVal_comb (by linarith) hd (N := fun b s => 2 + (d - 2) * (s / (b + s)))
    [(2, 0, 0), (d - 2, 1, 1)] (fun b hb s hs => by simp [div_eq_mul_inv])).const_mul 2
  obtain ⟨a00, -, -, a11, -⟩ := pwVal_eq h4 hd
  have n3 := irr_ne hd 3
  push_cast at n3
  convert h.congr fun b hb => ?_ using 1
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a00, a11]
    push_cast
    field_simp
    ring
  · rw [m1Fix_eq (by linarith) (mem_orth.1 hb 0)]
    push_cast
    rfl

/-- The kinetic part of the self-energy: half of its mass part, with the opposite sign. -/
theorem hasVal_zFix : HasVal (fun b : Fin 1 → ℝ => (zFix d (b 0) : ℂ))
    (-(d - 1) * (d - 2) / (2 * (d - 3)) * tadM d) := by
  have h := hasVal_comb (by linarith) hd (N := fun b s => (1 - s / (b + s)) *
      (2 * s * (2 + (d - 2) * (s / (b + s))) - (d - 2)))
    [(4, 1, 0), (2 * d - 8, 2, 1), (-(d - 2), 0, 0), (-2 * (d - 2), 3, 2), (d - 2, 1, 1)]
    (fun b hb s hs => by simp [div_eq_mul_inv, -inv_pow]; ring)
  obtain ⟨a00, a10, -, a11, a21, -, a32, -⟩ := pwVal_eq h4 hd
  have n3 := irr_ne hd 3
  push_cast at n3
  refine cast (congrArg (HasVal _) ?_) h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a00, a10, a11, a21, a32]
  push_cast
  field_simp
  ring

/-- The form factor at zero momentum transfer. -/
theorem hasVal_v0Fix : HasVal (fun b : Fin 1 → ℝ => (v0Fix d (b 0) : ℂ))
    (4 * (d - 1) * (d - 2) / (d - 3) * tadM d) := by
  convert ((hasVal_zFix h4 hd).const_mul (-8)).congr fun b hb => ?_ using 1
  · have n3 := irr_ne hd 3
    push_cast at n3
    field_simp
    ring
  · rw [v0Fix_eq (by linarith) (mem_orth.1 hb 0)]
    push_cast
    rfl

/-- The anomalous moment. -/
theorem hasVal_fFix : HasVal (fun b : Fin 1 → ℝ => (fFix d (b 0) : ℂ))
    ((d - 2) * (d - 4) * (d - 5) / (2 * (d - 3)) * tadM d) := by
  have h := hasVal_comb (by linarith) hd (N := fun b s =>
      s * (4 * (s / (b + s)) - 2 * (d - 2) * (s / (b + s)) ^ 2))
    [(4, 2, 1), (-2 * (d - 2), 3, 2)] (fun b hb s hs => by simp [div_eq_mul_inv, -inv_pow]; ring)
  obtain ⟨-, -, -, -, a21, -, a32, -⟩ := pwVal_eq h4 hd
  have n3 := irr_ne hd 3
  push_cast at n3
  refine cast (congrArg (HasVal _) ?_) h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a21, a32]
  push_cast
  field_simp
  ring

/-- The anomalous moment with a mass insertion. -/
theorem hasVal_fmFix : HasVal (fun b : Fin 1 → ℝ => (fmFix d (b 0) : ℂ))
    ((d - 2) * (d - 4) * (d - 6) / (8 * (d - 3)) * tadM d) := by
  have h := hasVal_comb (by linarith) hd (N := fun b s => s ^ 2 * (s / (b + s)) ^ 2) [(1, 4, 2)]
    (fun b hb s hs => by simp [div_eq_mul_inv, -inv_pow]; ring)
  obtain ⟨-, -, -, -, -, -, -, a42, -⟩ := pwVal_eq h4 hd
  simpa [a42, fmFix] using h

/-- The anomalous moment with two mass insertions. -/
theorem hasVal_fmmFix : HasVal (fun b : Fin 1 → ℝ => (fmmFix d (b 0) : ℂ))
    (-(d - 2) * (d - 6) * (d - 8) / 16 * tadM d) := by
  have h := hasVal_comb (by linarith) hd (N := fun b s => s ^ 3 * (s / (b + s)) ^ 2) [(1, 5, 2)]
    (fun b hb s hs => by simp [div_eq_mul_inv, -inv_pow]; ring)
  obtain ⟨-, -, -, -, -, -, -, -, a52⟩ := pwVal_eq h4 hd
  simpa [a52, fmmFix] using h

/-- The mass derivative of the self-energy. -/
theorem hasVal_s1Fix : HasVal (fun b : Fin 1 → ℝ => (s1Fix d (b 0) : ℂ))
    ((d - 1) * (d - 2) ^ 2 / (d - 3) * tadM d) := by
  have h := hasVal_comb (by linarith) hd (N := fun b s => s * s1Num d (b + s)⁻¹ (s / (b + s)))
    [(d ^ 2, 1, 1), (-2 * d, 3, 2), (8, 2, 1), (-8, 1, 0)]
    (fun b hb s hs => by simp [s1Num, div_eq_mul_inv, -inv_pow]; ring)
  obtain ⟨-, a10, -, a11, a21, -, a32, -⟩ := pwVal_eq h4 hd
  have n3 := irr_ne hd 3
  push_cast at n3
  refine cast (congrArg (HasVal _) ?_) h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a10, a11, a21, a32]
  push_cast
  field_simp
  ring

omit hd in
/-- The ultraviolet function is a pure power. -/
theorem hasVal_shFix : HasVal (fun b : Fin 1 → ℝ => ((b 0 ^ (1 - d / 2) : ℝ) : ℂ)) 0 :=
  hasVal_rpow (by linarith)

end

end QED.ThreeLoopE.CtValOne
