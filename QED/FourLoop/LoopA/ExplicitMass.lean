/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.ExplicitBound
public import QED.FourLoop.LoopA.Convergence
public import QED.FourLoop.LoopA.ZeroLimit
import QED.DimReg.GaussExist
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Explicit bounds for the labels with a squared mass

The lines have the constant `0`, `1` or `T`. At `T = 0` the integrand of a label is the function
`dens` of the explicit bounds, where the lines with the constant `1` have the kind `0` and the
parameter `t = 1`.

* `lineDens_eq_dens`: the two integrands;
* `integral_lineDens_le`: **the bound from region certificates**, for one integral;
* `abs_fn_le_of_integral`: the bound of a function from an integral at `T = 0`, in which the power
  of the line with the constant `T` is smaller by `θ`.
-/

public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.GaussCert QED.DimReg.DilVal QED.DimReg.ThreeLoop QED.DimReg.LineCone
open QED.DimReg.GaussForm QED.DimReg.LineBound
open QED.Algebra.CompactCert (dgt)
open scoped ENNReal

namespace QED.FourLoop.LoopA

/-! ### The integrand -/

section Dens

variable {P : Prob} {k m : ℕ} {D : ℤ}

/-- The kind of a line at `T = 0`: `3` for an electron, `0` for another line with the constant `1`,
and `1` for a line with the constant `0`. -/
@[expose] def kindZero (L : ℕ) (v : Var) : ℕ :=
  if v.u.getD L 0 = 0 then if v.a = 0 then 1 else 0 else 3

/-- The lines for the explicit bounds: an electron has the external component `1`, and the constant
is `0` or `1`. -/
@[expose] def normalZero (L : ℕ) (v : Var) : Bool :=
  if v.u.getD L 0 = 0 then decide (v.a = 0 ∨ v.a = 1) else decide (v.u.getD L 0 = 1 ∧ v.a = 1)

/-- The matrix of the lines. -/
theorem Q_eq_lineVec (hP : P.Shell k 0 D) {f : Fin m ↪ Fin (P.sec k).N} {V : List (List ℤ)}
    (hV : ∀ i : Fin m, V.getD i [] = ((P.sec k).var (f i)).u) (x : Fin m → ℝ) :
    ((P.sec k).form P.L 0).Q (mellinZeroExtend (f.trans (P.sec k).lines) x) =
      ∑ i, x i • vecMulVec (lineVec P.L m V i) (lineVec P.L m V i) := by
  rw [Q_extend]
  refine sum_congr rfl fun i _ => ?_
  have hu : lineVec P.L m V i = P.vecs k (f i) := by
    funext j
    rw [lineVec, hV]
    rfl
  rw [hu]
  exact congrArg _ (hP.shell.form_eq (t := 0) (f i))

/-- **The two integrands agree.** -/
theorem lineDens_eq_dens (hP : P.Shell k 0 D) {f : Fin m ↪ Fin (P.sec k).N}
    (hn : ∀ i, normalZero P.L ((P.sec k).var (f i)) = true) {V : List (List ℤ)} {bk : List ℕ}
    (hV : ∀ i : Fin m, V.getD i [] = ((P.sec k).var (f i)).u)
    (hbk : ∀ i : Fin m, bk.getD i 0 = kindZero P.L ((P.sec k).var (f i))) (h : ℕ → ℕ) (d : ℝ)
    (x : Fin m → ℝ) : lineDens P k f (fun i => (h i : ℝ) / 2) d x =
      dens P.L m V bk h (1 / (1 : ℕ)) (d / 2) 1 x := by
  let E := (P.sec k).form P.L 0
  let g := f.trans (P.sec k).lines
  have hu (i : Fin m) : lineVec P.L m V i = P.vecs k (f i) := by
    funext j
    rw [lineVec, hV]
    rfl
  have hQ : E.Q (mellinZeroExtend g x) =
      ∑ i, x i • vecMulVec (lineVec P.L m V i) (lineVec P.L m V i) := Q_eq_lineVec hP hV x
  have h0 (i : Fin m) : (((P.sec k).var (f i)).u.getD P.L 0 = 0 ∧
      (((P.sec k).var (f i)).a = 0 ∧ bk.getD i 0 = 1 ∨
        ((P.sec k).var (f i)).a = 1 ∧ bk.getD i 0 = 0)) ∨
      (((P.sec k).var (f i)).u.getD P.L 0 = 1 ∧ ((P.sec k).var (f i)).a = 1 ∧
        bk.getD i 0 = 3) := by
    have h1 := hn i
    rw [hbk i, kindZero]
    rw [normalZero] at h1
    by_cases hi : ((P.sec k).var (f i)).u.getD P.L 0 = 0
    · rw [ite_eq_left hi, decide_eq_true_eq] at h1
      rw [ite_eq_left hi]
      refine .inl ⟨hi, h1.imp (fun h => ⟨h, ite_eq_left h⟩) fun h => ⟨h, ite_eq_right ?_⟩⟩
      rw [h]
      exact one_ne_zero
    · rw [ite_eq_right hi, decide_eq_true_eq] at h1
      rw [ite_eq_right hi]
      exact .inr ⟨h1.1, h1.2, rfl⟩
  have hm (i : Fin m) : E.m (g i) = ((P.sec k).var (f i)).a := by
    change (((P.sec k).var (f i)).a : ℝ) + ((P.sec k).var (f i)).b * 0 = _
    rw [mul_zero, add_zero]
  -- the exponent
  have h1 : (∑ i, x i • vecMulVec (lineVec P.L m V i) (lineVec P.L m V i) :
      Matrix (Fin (P.L + 1)) (Fin (P.L + 1)) ℝ) (Fin.last P.L) (Fin.last P.L) =
        ∑ i, x i * if bk.getD i 0 = 3 then 1 else 0 := by
    rw [Matrix.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, hu]
    congr 1
    change (((P.sec k).var (f i)).u.getD P.L 0 : ℝ) * ((P.sec k).var (f i)).u.getD P.L 0 = _
    rcases h0 i with ⟨h2, h3 | h3⟩ | ⟨h2, -, h3⟩
    · rw [h2, h3.2]
      simp
    · rw [h2, h3.2]
      simp
    · rw [h2, h3]
      simp
  have h2 : ∑ i ∈ (elec m bk)ᶜ, (if bk.getD i 0 = 0 then (1 : ℝ) else 0) * x i =
      ∑ i : Fin m, (if bk.getD i 0 = 0 then (1 : ℝ) else 0) * x i :=
    sum_subset (subset_univ _) fun i _ hi => by
      rw [mem_compl, not_not, elec, mem_filter] at hi
      rw [hi.2]
      simp
  have h3 : ∑ i, x i * E.m (g i) = ∑ i : Fin m, (if bk.getD i 0 = 0 then (1 : ℝ) else 0) * x i +
      ∑ i, x i * if bk.getD i 0 = 3 then 1 else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hm]
    rcases h0 i with ⟨-, h3 | h3⟩ | ⟨-, h3, h4⟩
    · rw [h3.1, h3.2]
      simp
    · rw [h3.1, h3.2]
      simp
    · rw [h3, h4]
      simp
  change _ * E.gauss d (-1) (mellinZeroExtend g x) = _
  rw [GaussCert.dens, gauss, sum_extend_mul, h3, hQ, h2, mul_assoc, neg_div]
  congr 3
  rw [shellExp, h1, Nat.cast_one, one_div_one]
  ring

/-- **The bound from region certificates.** -/
theorem integral_lineDens_le (hP : P.Shell k 0 D) {f : Fin m ↪ Fin (P.sec k).N}
    (hb : ∃ b, IsBase (loopPart (P.vecs k ∘ f)) b)
    (hn : ∀ i, normalZero P.L ((P.sec k).var (f i)) = true) {V : List (List ℤ)} {bk : List ℕ}
    (hV : ∀ i : Fin m, V.getD i [] = ((P.sec k).var (f i)).u)
    (hbk : ∀ i : Fin m, bk.getD i 0 = kindZero P.L ((P.sec k).var (f i))) {h : ℕ → ℕ}
    {cs : List RegCert} (hg : geoAll P.L m V bk cs = true) {Dn Dd v : ℕ} (hDd : 0 < Dd)
    (hv : valAll P.L m V cs h 1 Dn Dd 0 = some v) :
    IntegrableOn (lineDens P k f (fun i => (h i : ℝ) / 2) (2 * (Dn / Dd))) (orth (Fin m)) ∧
      ∫ x in orth (Fin m), lineDens P k f (fun i => (h i : ℝ) / 2) (2 * (Dn / Dd)) x ≤
        ofUnit v := by
  have h1 := lintegral_orth_le hg one_pos hDd hv le_rfl
  have h2 : ∫⁻ x in orth (Fin m), ENNReal.ofReal
      (lineDens P k f (fun i => (h i : ℝ) / 2) (2 * (Dn / Dd)) x) ≤ ENNReal.ofReal (ofUnit v) := by
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (h1.trans (le_of_eq ?_))
    · rw [lineDens_eq_dens hP hn hV hbk, mul_div_cancel_left₀ _ two_ne_zero]
    · rw [Real.one_rpow, mul_one]
  have h3 : 0 ≤ᵐ[volume.restrict (orth (Fin m))]
      lineDens P k f (fun i => (h i : ℝ) / 2) (2 * (Dn / Dd)) :=
    (ae_restrict_mem measurableSet_orth).mono fun x hx => lineDens_nonneg hP hb _ _ hx
  have h4 : AEStronglyMeasurable (lineDens P k f (fun i => (h i : ℝ) / 2) (2 * (Dn / Dd)))
      (volume.restrict (orth (Fin m))) := (measurable_lineDens _ _).aestronglyMeasurable
  constructor
  · exact (lintegral_ofReal_ne_top_iff_integrable h4 h3).1 (h2.trans_lt ENNReal.ofReal_lt_top).ne
  · rw [integral_eq_lintegral_of_nonneg_ae h3 h4]
    exact ENNReal.toReal_le_of_le_ofReal (ofUnit_nonneg v) h2

end Dens

/-! ### From an integral at `T = 0` to a function -/

/-- The factor of the exponential function, for `T ≤ 1` and for `T ≥ 1`. -/
theorem pow_mul_exp_le {T X θ : ℝ} {p : ℕ} (hT : 0 < T) (hX : 0 ≤ X) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hp : θ ≤ p) : T ^ p * (Real.exp (-(T * X)) * X ^ θ) ≤ if T ≤ 1 then 1 else T ^ p := by
  have key (y : ℝ) (hy : 0 ≤ y) : Real.exp (-y) * y ^ θ ≤ 1 := by
    have h1 : y ^ θ ≤ 1 + y := by
      rcases le_total y 1 with h | h
      · exact (Real.rpow_le_one hy h hθ).trans (by linarith)
      · refine (Real.rpow_le_rpow_of_exponent_le h hθ1).trans ?_
        rw [Real.rpow_one]
        linarith
    have h2 := Real.add_one_le_exp y
    rw [Real.exp_neg, ← div_eq_inv_mul, div_le_one (Real.exp_pos y)]
    linarith
  split
  · next h =>
    have h1 : T ^ p ≤ T ^ θ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hT h hp
    refine le_trans ?_ (key (T * X) (mul_nonneg hT.le hX))
    rw [Real.mul_rpow hT.le hX]
    have h2 : 0 ≤ Real.exp (-(T * X)) * X ^ θ :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hX _)
    refine (mul_le_mul_of_nonneg_right h1 h2).trans_eq ?_
    ring
  · next h =>
    have h1 : Real.exp (-(T * X)) ≤ Real.exp (-X) :=
      Real.exp_le_exp.2 (neg_le_neg (le_mul_of_one_le_left hX (not_le.1 h).le))
    refine mul_le_of_le_one_right (pow_nonneg hT.le p) ?_
    exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hX _)).trans (key X hX)

variable {κ : ℕ} {e : ConvCert × ℕ}

/-- The sum with the constant `T`, if the first line has this constant. -/
theorem massSum_eq_first {k : Fin 2} (hl : linesOk (prob.sec k).N e.1.on = true)
    (h : labelOk prob 14 k κ e.1 e.2 = true) (hm : 0 < e.1.on.length)
    (hb : ((prob.sec k).var (e.1.on.getD 0 0)).b = 1) (x : Fin e.1.on.length → ℝ) :
    massSum prob k (lineEmb hl) x = x ⟨0, hm⟩ := by
  obtain ⟨hm', h2 | h2⟩ := massSum_of_labelOk hl h
  · exact h2.2 x
  · have h3 := h2.2 (Pi.single ⟨0, hm⟩ 1)
    have h4 : e.1.on.getD 0 0 = lineEmb hl ⟨0, hm⟩ := getD_line ⟨0, hm⟩
    rw [h4] at hb
    simp [massSum, Pi.single_apply, hb] at h3

/-- **The bound of a function from an integral at `T = 0`.** The function `w` is the integrand with
the power of the first line smaller by `θ`; if `θ ≠ 0`, the first line has the constant `T`. -/
theorem abs_labVal_le {k : Fin 2} (hl : linesOk (prob.sec k).N e.1.on = true)
    (hc : convOk prob k e.1 = true) (h : labelOk prob 14 k κ e.1 e.2 = true) {θ : ℝ} {p : ℕ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hp : θ ≤ p) (hm : 0 < e.1.on.length)
    (hb : θ = 0 ∨ ((prob.sec k).var (e.1.on.getD 0 0)).b = 1) {w : (Fin e.1.on.length → ℝ) → ℝ}
    (hw : IntegrableOn w (orth (Fin e.1.on.length)))
    (hle : ∀ x ∈ orth (Fin e.1.on.length), lineDens prob k (lineEmb hl)
      (powers κ (lineEmb hl)) 4 x ≤ x ⟨0, hm⟩ ^ θ * w x) {T : ℝ} (hT : 0 < T) :
    |T ^ p * labInt prob k κ (lineEmb hl) T| ≤
      labFac κ (lineEmb hl) * (∫ x in orth (Fin e.1.on.length), w x) *
        if T ≤ 1 then 1 else T ^ p := by
  have hP := Families.shell k
  have hc0 := conv0_of_convOk hP hl hc
  set f := lineEmb hl with hf
  have hR : (0 : ℝ) ≤ if T ≤ 1 then 1 else T ^ p := by split <;> positivity
  have h0 (x : Fin e.1.on.length → ℝ) (hx : x ∈ orth (Fin e.1.on.length)) :
      0 ≤ T ^ p * (Real.exp (-(T * massSum prob k f x)) * lineDens prob k f (powers κ f) 4 x) :=
    mul_nonneg (pow_nonneg hT.le p) (mul_nonneg (Real.exp_pos _).le
      (lineDens_nonneg hP hc0.base _ _ hx))
  have h1 (x : Fin e.1.on.length → ℝ) (hx : x ∈ orth (Fin e.1.on.length)) :
      T ^ p * (Real.exp (-(T * massSum prob k f x)) * lineDens prob k f (powers κ f) 4 x) ≤
        (if T ≤ 1 then 1 else T ^ p) * w x := by
    have hx0 := mem_orth.1 hx ⟨0, hm⟩
    have hX : massSum prob k f x = x ⟨0, hm⟩ ∨ θ = 0 :=
      hb.symm.imp_left fun hb => massSum_eq_first hl h hm hb x
    have h2 : T ^ p * (Real.exp (-(T * massSum prob k f x)) * x ⟨0, hm⟩ ^ θ) ≤
        if T ≤ 1 then 1 else T ^ p := by
      rcases hX with hX | hX
      · rw [hX]
        exact pow_mul_exp_le hT hx0.le hθ hθ1 hp
      · have h3 := pow_mul_exp_le (p := p) hT (massSum_nonneg (f := f) hP hx) hθ hθ1 hp
        rw [hX, Real.rpow_zero] at h3 ⊢
        exact h3
    have h3 : 0 ≤ w x := by
      have h4 := (lineDens_nonneg hP hc0.base (powers κ f) 4 hx).trans (hle x hx)
      exact nonneg_of_mul_nonneg_right h4 (Real.rpow_pos_of_pos hx0 θ)
    calc T ^ p * (Real.exp (-(T * massSum prob k f x)) * lineDens prob k f (powers κ f) 4 x)
        ≤ T ^ p * (Real.exp (-(T * massSum prob k f x)) * (x ⟨0, hm⟩ ^ θ * w x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle x hx) (Real.exp_pos _).le)
            (pow_nonneg hT.le p)
      _ = T ^ p * (Real.exp (-(T * massSum prob k f x)) * x ⟨0, hm⟩ ^ θ) * w x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 h3
  have h2 : 0 ≤ ∫ x in orth (Fin e.1.on.length), T ^ p *
      (Real.exp (-(T * massSum prob k f x)) * lineDens prob k f (powers κ f) 4 x) :=
    setIntegral_nonneg measurableSet_orth h0
  have h3 : ∫ x in orth (Fin e.1.on.length), T ^ p *
      (Real.exp (-(T * massSum prob k f x)) * lineDens prob k f (powers κ f) 4 x) ≤
        (if T ≤ 1 then 1 else T ^ p) * ∫ x in orth (Fin e.1.on.length), w x := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ((ae_restrict_mem measurableSet_orth).mono h0)
      (hw.const_mul _) ((ae_restrict_mem measurableSet_orth).mono h1)
  have hF := labFac_nonneg κ f
  rw [labInt, mul_left_comm, ← integral_const_mul, abs_of_nonneg (mul_nonneg hF h2), mul_assoc,
    mul_comm (∫ x in orth (Fin e.1.on.length), w x)]
  exact mul_le_mul_of_nonneg_left h3 hF

/-! ### Certificates for the integrals -/

/-- The product of the factorials of the powers minus `1`. -/
@[expose] def facOf (κ : ℕ) (on : List ℕ) : ℕ := (on.map fun i => (dgt κ i - 7).factorial).prod

theorem labFac_eq {k : Fin 2} {on : List ℕ} (hl : linesOk (prob.sec k).N on = true) :
    labFac κ (lineEmb hl) = (facOf κ on : ℝ)⁻¹ := by
  rw [facOf, ← Fin.prod_univ_fun_getElem, Nat.cast_prod, ← prod_inv_distrib]
  rfl

/-- **A certificate for one integral**: twice the reduction of the power of the first line, half the
dimension as the fraction `Dn / Dd`, and the regions. -/
structure IntCert where
  /-- Twice the reduction of the power of the first line. -/
  red : ℕ
  /-- The numerator of half the dimension. -/
  Dn : ℕ
  /-- The denominator of half the dimension. -/
  Dd : ℕ
  /-- The regions. -/
  cs : List RegCert

namespace IntCert

/-- Twice the powers of the lines. -/
@[expose] def powNum (κ : ℕ) (on : List ℕ) (r i : ℕ) : ℕ :=
  2 * (dgt κ (on.getD i 0) - 6) - bif Nat.beq i 0 then r else 0

/-- The vectors of the lines. -/
@[expose] def vecs (k : ℕ) (on : List ℕ) : List (List ℤ) := on.map fun i => ((prob.sec k).var i).u

/-- The kinds of the lines. -/
@[expose] def kinds (k : ℕ) (on : List ℕ) : List ℕ :=
  on.map fun i => kindZero prob.L ((prob.sec k).var i)

/-- **The number of the bound**, if the check of the certificate succeeds. -/
@[expose] def num (k κ : ℕ) (on : List ℕ) (c : IntCert) : Option ℕ :=
  bif (Nat.blt 0 c.Dd && Nat.ble c.red (2 * (dgt κ (on.getD 0 0) - 6))) &&
    (on.all (fun i => normalZero prob.L ((prob.sec k).var i)) &&
      geoAll prob.L on.length (vecs k on) (kinds k on) c.cs) then
    valAll prob.L on.length (vecs k on) c.cs (powNum κ on c.red) 1 c.Dn c.Dd 0 else none

/-- The integrand of the certificate. -/
@[expose] noncomputable def den {k : Fin 2} (κ : ℕ) {on : List ℕ}
    (hl : linesOk (prob.sec k).N on = true) (c : IntCert) : (Fin on.length → ℝ) → ℝ :=
  lineDens prob k (lineEmb hl) (fun i => (powNum κ on c.red i : ℝ) / 2) (2 * (c.Dn / c.Dd))

private theorem getD_map {A : Type} {k : Fin 2} {on : List ℕ}
    (hl : linesOk (prob.sec k).N on = true) (F : ℕ → A) (z : A) (i : Fin on.length) :
    (on.map F).getD i z = F (lineEmb hl i) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_map]; exact i.2)]
  simp [lineEmb_val]

theorem getD_vecs {k : Fin 2} {on : List ℕ} (hl : linesOk (prob.sec k).N on = true)
    (i : Fin on.length) : (vecs k on).getD i [] = ((prob.sec k).var (lineEmb hl i)).u :=
  getD_map hl _ _ i

theorem getD_kinds {k : Fin 2} {on : List ℕ} (hl : linesOk (prob.sec k).N on = true)
    (i : Fin on.length) :
    (kinds k on).getD i 0 = kindZero prob.L ((prob.sec k).var (lineEmb hl i)) :=
  getD_map hl _ _ i

/-- **The bound of the integral.** -/
theorem integral_le {k : Fin 2} {on : List ℕ} (hl : linesOk (prob.sec k).N on = true)
    (hb : ∃ b, IsBase (loopPart (prob.vecs k ∘ lineEmb hl)) b) {c : IntCert} {v : ℕ}
    (h : c.num k κ on = some v) : IntegrableOn (c.den κ hl) (orth (Fin on.length)) ∧
      ∫ x in orth (Fin on.length), c.den κ hl x ≤ ofUnit v := by
  rw [num, Bool.cond_eq_ite] at h
  split at h
  swap
  · simp at h
  next h1 =>
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨⟨h2, -⟩, h3, h4⟩ := h1
  exact integral_lineDens_le (Families.shell k) hb (fun i => h3 _ (List.getElem_mem i.2))
    (getD_vecs hl) (getD_kinds hl) h4 (Nat.le_of_ble_eq_true h2) h

theorem red_le {k : ℕ} {on : List ℕ} {c : IntCert} {v : ℕ} (h : c.num k κ on = some v) :
    c.red ≤ 2 * (dgt κ (on.getD 0 0) - 6) := by
  rw [num, Bool.cond_eq_ite] at h
  split at h
  swap
  · simp at h
  next h1 =>
  simp only [Bool.and_eq_true] at h1
  exact Nat.le_of_ble_eq_true h1.1.2

/-- The powers of the certificate and those of the label. -/
theorem powNum_add {k : Fin 2} {on : List ℕ} (hl : linesOk (prob.sec k).N on = true) {r : ℕ}
    (h2 : r ≤ 2 * (dgt κ (on.getD 0 0) - 6)) (hd : ∀ i, 7 ≤ dgt κ (lineEmb hl i))
    (i : Fin on.length) : powers κ (lineEmb hl) i =
      (powNum κ on r i : ℝ) / 2 + if (i : ℕ) = 0 then (r : ℝ) / 2 else 0 := by
  have h3 : on.getD i 0 = lineEmb hl i := getD_line i
  have h4 := hd i
  have h5 : ((dgt κ (lineEmb hl i) - 6 : ℕ) : ℝ) = (dgt κ (lineEmb hl i) : ℝ) - 6 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [powers, ← h5, powNum, h3]
  by_cases hi : (i : ℕ) = 0
  · rw [hi] at h3
    rw [h3] at h2
    have h6 : Nat.beq (i : ℕ) 0 = true := by rw [hi]; rfl
    rw [h6, Bool.cond_true, ite_eq_left hi, Nat.cast_sub h2]
    push_cast
    ring
  · have h6 : Nat.beq (i : ℕ) 0 = false := by
      rw [Bool.eq_false_iff]
      exact fun h => hi (Nat.eq_of_beq_eq_true h)
    rw [h6, Bool.cond_false, ite_eq_right hi, Nat.sub_zero]
    push_cast
    ring

end IntCert

/-- What the two checks give for a label. -/
theorem label_facts (h : certOk κ e = true) : ∃ (k : Fin 2)
    (hl : linesOk (prob.sec k).N e.1.on = true) (_ : 0 < e.1.on.length), κ / 16 ^ 14 = k ∧
      convOk prob k e.1 = true ∧ labelOk prob 14 k κ e.1 e.2 = true ∧
        (∀ i, 7 ≤ dgt κ (lineEmb hl i)) ∧ ∀ T : ℝ, 0 < T →
          labVal T κ = labInt prob k κ (lineEmb hl) T := by
  obtain ⟨k, hl, hk, hc, h1, h2⟩ := labVal_eq_of_certOk h
  obtain ⟨hm, -⟩ := massSum_of_labelOk hl h1
  exact ⟨k, hl, hm, hk, hc, h1, (isLabel_of_labelOk hl h1).pos, fun T hT => (h2 T hT).2⟩

/-- **The check of a bound with one integral** in the dimension `4`. -/
@[expose] def bndOk (κ p : ℕ) (e : ConvCert × ℕ) (B r : ℕ) (cs : List RegCert) : Bool :=
  let k := κ / 16 ^ 14
  (Nat.ble r 2 && Nat.ble r (2 * p)) &&
    ((Nat.beq r 0 || decide (((prob.sec k).var (e.1.on.getD 0 0)).b = 1)) &&
      match IntCert.num k κ e.1.on ⟨r, 2, 1, cs⟩ with
      | some v => Nat.ble v (B * (unit * facOf κ e.1.on))
      | none => false)

theorem facOf_pos (κ : ℕ) (on : List ℕ) : 0 < facOf κ on := by
  refine List.prod_pos fun a ha => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  exact Nat.factorial_pos _

/-- **The bound of a function.** -/
theorem abs_le_of_bndOk {p B r : ℕ} {cs : List RegCert} (h : certOk κ e = true)
    (hb : bndOk κ p e B r cs = true) {T : ℝ} (hT : 0 < T) :
    |T ^ p * labVal T κ| ≤ B * if T ≤ 1 then 1 else T ^ p := by
  obtain ⟨k, hl, hm, hk, hc, h1, h2, h3⟩ := label_facts h
  simp only [bndOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hk] at hb
  obtain ⟨⟨h4, h5⟩, h6, h7⟩ := hb
  replace h4 := Nat.le_of_ble_eq_true h4
  replace h5 := Nat.le_of_ble_eq_true h5
  split at h7
  swap
  · simp at h7
  next v hv =>
  replace h7 := Nat.le_of_ble_eq_true h7
  have hP := Families.shell k
  obtain ⟨h8, h9⟩ := IntCert.integral_le hl (conv0_of_convOk hP hl hc).base hv
  have hr : (r : ℝ) ≤ 2 := by exact_mod_cast h4
  have hrp : (r : ℝ) ≤ 2 * p := by exact_mod_cast h5
  have h10 := abs_labVal_le (θ := (r : ℝ) / 2) (p := p) hl hc h1 (by positivity) (by linarith)
    (by linarith) hm (h6.imp_left fun h => by rw [Nat.eq_of_beq_eq_true h]; simp) h8
    (fun x hx => le_of_eq (by
      have h11 : (2 * (((2 : ℕ) : ℝ) / (1 : ℕ))) = 4 := by norm_num
      rw [IntCert.den, h11]
      refine lineDens_add (i₀ := ⟨0, hm⟩) (fun i => ?_) hx
      rw [IntCert.powNum_add hl (IntCert.red_le hv) h2 i]
      simp only [Fin.ext_iff])) hT
  rw [← h3 T hT] at h10
  refine h10.trans (mul_le_mul_of_nonneg_right ?_ (by split <;> positivity))
  have hF : (0 : ℝ) < facOf κ e.1.on := by exact_mod_cast facOf_pos κ _
  have hu : (0 : ℝ) < unit := by exact_mod_cast unit_pos
  rw [labFac_eq, inv_mul_le_iff₀ hF]
  refine h9.trans ?_
  rw [ofUnit, div_le_iff₀ hu]
  have h12 : (v : ℝ) ≤ B * (unit * facOf κ e.1.on) := by exact_mod_cast h7
  linarith

/-! ### Two dimensions -/

/-- **The mean of two integrands**: the powers and the dimension are the means. -/
theorem lineDens_le_mean {P : Prob} {k m : ℕ} {D : ℤ} (hP : P.Shell k 0 D)
    {f : Fin m ↪ Fin (P.sec k).N} (hb : ∃ b, IsBase (loopPart (P.vecs k ∘ f)) b)
    {ν ν₁ ν₂ : Fin m → ℝ} {d d₁ d₂ : ℝ} (hν : ∀ i, ν₁ i + ν₂ i = 2 * ν i) (hd : d₁ + d₂ = 2 * d)
    {x : Fin m → ℝ} (hx : x ∈ orth (Fin m)) :
    lineDens P k f ν d x ≤ 1 / 2 * (lineDens P k f ν₁ d₁ x + lineDens P k f ν₂ d₂ x) := by
  have hU := det_pos_zero hP hb hx
  have h1 : lineDens P k f ν₁ d₁ x * lineDens P k f ν₂ d₂ x = lineDens P k f ν d x ^ 2 := by
    have h2 : (∏ i, x i ^ (ν₁ i - 1)) * ∏ i, x i ^ (ν₂ i - 1) = (∏ i, x i ^ (ν i - 1)) ^ 2 := by
      rw [← prod_mul_distrib, ← prod_pow]
      refine prod_congr rfl fun i _ => ?_
      have hi := mem_orth.1 hx i
      rw [← Real.rpow_add hi, ← Real.rpow_natCast, ← Real.rpow_mul hi.le]
      congr 1
      push_cast
      linarith [hν i]
    have h3 (z : ℝ) : (loopBlock (((P.sec k).form P.L 0).Q
        (mellinZeroExtend (f.trans (P.sec k).lines) x))).det ^ (-d₁ / 2) * Real.exp z *
        ((loopBlock (((P.sec k).form P.L 0).Q
          (mellinZeroExtend (f.trans (P.sec k).lines) x))).det ^ (-d₂ / 2) * Real.exp z) =
        ((loopBlock (((P.sec k).form P.L 0).Q
          (mellinZeroExtend (f.trans (P.sec k).lines) x))).det ^ (-d / 2) * Real.exp z) ^ 2 := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hU, mul_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul hU.le, sq (Real.exp z)]
      congr 2
      push_cast
      linarith
    rw [lineDens, lineDens, lineDens, mul_mul_mul_comm, h2, gauss, gauss, gauss, h3]
    ring
  have h2 := lineDens_nonneg hP hb ν d hx
  have h3 := lineDens_nonneg hP hb ν₁ d₁ hx
  have h4 := lineDens_nonneg hP hb ν₂ d₂ hx
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← h1]
  nlinarith [sq_nonneg (lineDens P k f ν₁ d₁ x - lineDens P k f ν₂ d₂ x)]

/-- **The check of a bound with two integrals**, whose dimensions have the mean `4`. -/
@[expose] def pairOk (κ p : ℕ) (e : ConvCert × ℕ) (B : ℕ) (c c' : IntCert) : Bool :=
  let k := κ / 16 ^ 14
  (Nat.ble (c.red + c'.red) 4 && Nat.ble (c.red + c'.red) (4 * p)) &&
    ((Nat.beq c.Dd c'.Dd && Nat.beq (c.Dn + c'.Dn) (4 * c.Dd)) &&
      (decide (((prob.sec k).var (e.1.on.getD 0 0)).b = 1) &&
        match c.num k κ e.1.on, c'.num k κ e.1.on with
        | some v, some v' => Nat.ble (v + v') (2 * B * (unit * facOf κ e.1.on))
        | _, _ => false))

/-- **The bound of a function with two integrals.** -/
theorem abs_le_of_pairOk {p B : ℕ} {c c' : IntCert} (h : certOk κ e = true)
    (hb : pairOk κ p e B c c' = true) {T : ℝ} (hT : 0 < T) :
    |T ^ p * labVal T κ| ≤ B * if T ≤ 1 then 1 else T ^ p := by
  obtain ⟨k, hl, hm, hk, hc, h1, h2, h3⟩ := label_facts h
  simp only [pairOk, Bool.and_eq_true, decide_eq_true_eq, hk] at hb
  obtain ⟨⟨h4, h5⟩, ⟨h6, h6'⟩, hb1, h7⟩ := hb
  replace h4 := Nat.le_of_ble_eq_true h4
  replace h5 := Nat.le_of_ble_eq_true h5
  replace h6 := Nat.eq_of_beq_eq_true h6
  replace h6' := Nat.eq_of_beq_eq_true h6'
  split at h7
  swap
  · simp at h7
  next v v' hv hv' =>
  replace h7 := Nat.le_of_ble_eq_true h7
  have hP := Families.shell k
  have hbase := (conv0_of_convOk hP hl hc).base
  obtain ⟨h8, h9⟩ := IntCert.integral_le hl hbase hv
  obtain ⟨h8', h9'⟩ := IntCert.integral_le hl hbase hv'
  have hDd : (0 : ℝ) < c.Dd := by
    rw [IntCert.num, Bool.cond_eq_ite] at hv
    split at hv
    swap
    · simp at hv
    next h1 =>
    simp only [Bool.and_eq_true] at h1
    exact_mod_cast Nat.le_of_ble_eq_true h1.1.1
  have hr : (c.red : ℝ) + c'.red ≤ 4 := by exact_mod_cast h4
  have hrp : (c.red : ℝ) + c'.red ≤ 4 * p := by exact_mod_cast h5
  have h10 := abs_labVal_le (θ := ((c.red : ℝ) + c'.red) / 4) (p := p) hl hc h1 (by positivity)
    (by linarith) (by linarith) hm (.inr hb1) ((h8.add h8').const_mul (1 / 2))
    (fun x hx => by
      have h11 : 2 * ((c.Dn : ℝ) / c.Dd) + 2 * ((c'.Dn : ℝ) / c'.Dd) = 2 * 4 := by
        have h12 : (c.Dn : ℝ) + c'.Dn = 4 * c.Dd := by exact_mod_cast h6'
        rw [← h6]
        field_simp
        linarith
      let ν : Fin e.1.on.length → ℝ := fun i => powers κ (lineEmb hl) i -
        if i = ⟨0, hm⟩ then ((c.red : ℝ) + c'.red) / 4 else 0
      rw [lineDens_add (ν := ν) (i₀ := ⟨0, hm⟩) (a := ((c.red : ℝ) + c'.red) / 4)
        (fun i => by simp only [ν, sub_add_cancel]) hx]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (mem_orth.1 hx _).le _)
      refine lineDens_le_mean hP hbase (fun i => ?_) h11 hx
      have h13 := IntCert.powNum_add hl (IntCert.red_le hv) h2 i
      have h14 := IntCert.powNum_add hl (IntCert.red_le hv') h2 i
      have h15 : (i = ⟨0, hm⟩) = ((i : ℕ) = 0) := by rw [Fin.ext_iff]
      simp only [ν, h15]
      by_cases hi : (i : ℕ) = 0
      · simp only [ite_eq_left hi] at h13 h14 ⊢
        linarith
      · simp only [ite_eq_right hi] at h13 h14 ⊢
        linarith) hT
  rw [← h3 T hT] at h10
  refine h10.trans (mul_le_mul_of_nonneg_right ?_ (by split <;> positivity))
  have hF : (0 : ℝ) < facOf κ e.1.on := by exact_mod_cast facOf_pos κ _
  have hu : (0 : ℝ) < unit := by exact_mod_cast unit_pos
  have h12 : (v : ℝ) + v' ≤ 2 * B * (unit * facOf κ e.1.on) := by exact_mod_cast h7
  have h13 : ∫ x in orth (Fin e.1.on.length), 1 / 2 * (c.den κ hl x + c'.den κ hl x) ≤
      1 / 2 * (ofUnit v + ofUnit v') := by
    rw [integral_const_mul, integral_add h8 h8']
    linarith
  rw [labFac_eq, inv_mul_le_iff₀ hF]
  refine h13.trans ?_
  rw [ofUnit, ofUnit, ← add_div, mul_div_assoc', div_le_iff₀ hu]
  linarith

end QED.FourLoop.LoopA

end
