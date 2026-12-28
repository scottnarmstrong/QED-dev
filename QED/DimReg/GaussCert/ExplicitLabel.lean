/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DimSeries
public import QED.DimReg.GaussCert.ExplicitBound
public import QED.DimReg.GaussCert.Relation
public import QED.DimReg.GaussPower
import QED.DimReg.GaussExist
import QED.DimReg.GaussSub
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Explicit bounds for packed labels without numerators

* `labOk`: **the check** of a certificate `LabCert` for a packed label;
* `Prob.Shell.packVal_anti`: **the values are nonnegative and decrease** in the constant `t`;
* `Prob.Shell.serLe_packVal`: **the value of the label is a power series in `d - 4`** for
  `|d - 4| ≤ 2 e / Dd`, and the sum of the absolute values of its terms is at most `B t ^ (-pw)`
  for `t ≥ 1`.
-/

@[expose] public section

open Matrix Finset MeasureTheory QED.DimReg.DilVal QED.DimReg.ThreeLoop QED.DimReg.LineCone
open QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt idx)
open scoped ENNReal

namespace QED.DimReg.GaussCert

/-! ### The integral as a power series -/

section Series

variable {L m : ℕ} {V : List (List ℤ)} {bk : List ℕ}

/-- The matrix of the lines. -/
def lineSum (L m : ℕ) (V : List (List ℤ)) (x : Fin m → ℝ) :
    Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  ∑ i, x i • vecMulVec (lineVec L m V i) (lineVec L m V i)

theorem continuous_lineSum : Continuous (lineSum L m V) := by
  unfold lineSum
  fun_prop

theorem measurable_det_lineSum : Measurable fun x => (loopBlock (lineSum L m V x)).det := by
  refine Continuous.measurable (Continuous.matrix_det ?_)
  exact continuous_lineSum.matrix_submatrix _ _

theorem measurable_shellExp_lineSum : Measurable fun x => shellExp (lineSum L m V x) := by
  have h (i j : Fin (L + 1)) : Measurable fun x => lineSum L m V x i j :=
    (continuous_lineSum.matrix_elem i j).measurable
  have h1 (i j : Fin L) : Measurable fun x => (loopBlock (lineSum L m V x))⁻¹ i j := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    refine measurable_det_lineSum.inv.mul (Continuous.measurable ?_)
    exact (Continuous.matrix_adjugate (continuous_lineSum.matrix_submatrix _ _)).matrix_elem i j
  simp only [shellExp, schur, dotProduct, mulVec]
  refine (h _ _).sub ((h _ _).sub ?_)
  exact Finset.measurable_sum _ fun i _ => (h _ _).mul
    (Finset.measurable_sum _ fun j _ => (h1 i j).mul (h _ _))

/-- **The integral of the lines as a power series** in the change `y` of the dimension; the power of
the determinant is `-(Dn / Dd + y / 2)`. -/
theorem serLe_dens (hb : ∃ b : Fin L → Fin m,
      1 ≤ (of fun k => loopVec (lineVec L m V (b k))).det ^ 2) {h : ℕ → ℕ}
    {ci Dn q Dd pw v w : ℕ} (hDd : 0 < Dd) (hq : q ≤ Dn) {t : ℝ} (ht : 1 ≤ t)
    (hv : ∫⁻ x in orth (Fin m), ENNReal.ofReal (dens L m V bk h (1 / ci)
      (((Dn - q : ℕ) : ℝ) / Dd) t x) ≤ ENNReal.ofReal (ofUnit v * t ^ (-(pw : ℝ))))
    (hw : ∫⁻ x in orth (Fin m), ENNReal.ofReal (dens L m V bk h (1 / ci)
      (((Dn + q : ℕ) : ℝ) / Dd) t x) ≤ ENNReal.ofReal (ofUnit w * t ^ (-(pw : ℝ)))) :
    SerLe (2 * q / Dd) (fun y => ∫ x in orth (Fin m),
      dens L m V bk h (1 / ci) ((Dn : ℝ) / Dd + y / 2) t x) (ofUnit (v + w) * t ^ (-(pw : ℝ))) ∧
    ∀ y : ℝ, |y| ≤ 2 * q / Dd → IntegrableOn
      (dens L m V bk h (1 / ci) ((Dn : ℝ) / Dd + y / 2) t) (orth (Fin m)) := by
  classical
  have hO : MeasurableSet (orth (Fin m)) := measurableSet_posOrthant m
  have hD0 : (0 : ℝ) < Dd := by exact_mod_cast hDd
  let U : (Fin m → ℝ) → ℝ :=
    (orth (Fin m)).piecewise (fun x => (loopBlock (lineSum L m V x)).det) 1
  have hU : Measurable U := measurable_det_lineSum.piecewise hO measurable_const
  have hU0 (x : Fin m → ℝ) : 0 < U x := by
    by_cases hx : x ∈ orth (Fin m)
    · simp only [U, Set.piecewise_eq_of_mem _ _ _ hx]
      exact det_pos_of_base hb (mem_orth.1 hx)
    · simp only [U, Set.piecewise_eq_of_notMem _ _ _ hx, Pi.one_apply, one_pos]
  have hUx (x : Fin m → ℝ) (hx : x ∈ orth (Fin m)) :
      U x = (loopBlock (∑ i, x i • vecMulVec (lineVec L m V i) (lineVec L m V i))).det := by
    simp only [U, Set.piecewise_eq_of_mem _ _ _ hx, lineSum]
  let W : (Fin m → ℝ) → ℝ := (orth (Fin m)).indicator fun x =>
    (∏ i : Fin m, x i ^ ((h i : ℝ) / 2 - 1)) * U x ^ (-((Dn : ℝ) / Dd)) *
      Real.exp (-(∑ i ∈ (elec m bk)ᶜ, (if bk.getD i 0 = 0 then t else 0) * x i +
        1 / ci * shellExp (lineSum L m V x)))
  have hW : Measurable W := by
    refine Measurable.indicator ?_ hO
    have := measurable_shellExp_lineSum (L := L) (m := m) (V := V)
    fun_prop
  have hdens (y : ℝ) (x : Fin m → ℝ) (hx : x ∈ orth (Fin m)) :
      W x * U x ^ (-(y / 2)) = dens L m V bk h (1 / ci) ((Dn : ℝ) / Dd + y / 2) t x := by
    simp only [W, Set.indicator_of_mem hx, dens]
    rw [← hUx x hx, show -((Dn : ℝ) / Dd + y / 2) = -((Dn : ℝ) / Dd) + -(y / 2) by ring,
      Real.rpow_add (hU0 x)]
    simp only [lineSum]
    ring
  have hWn (x : Fin m → ℝ) : 0 ≤ W x := by
    refine Set.indicator_nonneg (fun x hx => ?_) x
    have h1 : 0 ≤ ∏ i : Fin m, x i ^ ((h i : ℝ) / 2 - 1) :=
      prod_nonneg fun i _ => Real.rpow_nonneg (mem_orth.1 hx i).le _
    exact mul_nonneg (mul_nonneg h1 (Real.rpow_nonneg (hU0 x).le _)) (Real.exp_pos _).le
  have hone (z : ℝ) (Dn' v' : ℕ) (hz : (Dn' : ℝ) / Dd = Dn / Dd + z / 2)
      (hv' : ∫⁻ x in orth (Fin m), ENNReal.ofReal (dens L m V bk h (1 / ci)
        ((Dn' : ℝ) / Dd) t x) ≤ ENNReal.ofReal (ofUnit v' * t ^ (-(pw : ℝ)))) :
      ∫⁻ x in orth (Fin m), ENNReal.ofReal (|W x| * U x ^ (-(z / 2))) ≤
        ENNReal.ofReal (ofUnit v' * t ^ (-(pw : ℝ))) := by
    refine le_trans (le_of_eq (setLIntegral_congr_fun hO fun x hx => ?_)) hv'
    simp only [abs_of_nonneg (hWn x)]
    rw [hdens z x hx, hz]
  have hM : (∫⁻ x in orth (Fin m), ENNReal.ofReal (|W x| * U x ^ ((2 * q / Dd : ℝ) / 2))) +
      ∫⁻ x in orth (Fin m), ENNReal.ofReal (|W x| * U x ^ (-((2 * q / Dd : ℝ) / 2))) ≤
        ENNReal.ofReal (ofUnit (v + w) * t ^ (-(pw : ℝ))) := by
    have ht0 : (0 : ℝ) ≤ t ^ (-(pw : ℝ)) := Real.rpow_nonneg (by linarith) _
    rw [ofUnit_add, add_mul, ENNReal.ofReal_add (mul_nonneg (ofUnit_nonneg _) ht0)
      (mul_nonneg (ofUnit_nonneg _) ht0)]
    refine add_le_add ?_ (hone (2 * q / Dd) _ w ?_ hw)
    · have h1 := hone (-(2 * q / Dd : ℝ)) _ v ?_ hv
      · simpa only [neg_div, neg_neg] using h1
      · rw [Nat.cast_sub hq]
        ring
    · push_cast
      ring
  have hr : (0 : ℝ) ≤ 2 * q / Dd := by positivity
  have hs := serLe_integral hW hU hU0 hr (mul_nonneg (ofUnit_nonneg (v + w))
    (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ t) (-(pw : ℝ)))) hM
  refine ⟨hs.congr fun y _ => ?_, fun y hy => ?_⟩
  · exact setIntegral_congr_fun hO fun x hx => hdens y x hx
  · exact IntegrableOn.congr_fun (integrable_mul_rpow hW hU hU0 hy hM)
      (fun x hx => hdens y x hx) hO

theorem dens_nonneg_of_base (hb : ∃ b : Fin L → Fin m,
      1 ≤ (of fun k => loopVec (lineVec L m V (b k))).det ^ 2) (h : ℕ → ℕ)
    (c₀ D t : ℝ) {x : Fin m → ℝ} (hx : x ∈ orth (Fin m)) : 0 ≤ dens L m V bk h c₀ D t x :=
  mul_nonneg (mul_nonneg (prod_nonneg fun i _ => Real.rpow_nonneg (mem_orth.1 hx i).le _)
    (Real.rpow_nonneg (det_pos_of_base hb (mem_orth.1 hx)).le _)) (Real.exp_pos _).le

/-- The integrand decreases in the constant of the heavy lines. -/
theorem dens_anti (hb : ∃ b : Fin L → Fin m,
      1 ≤ (of fun k => loopVec (lineVec L m V (b k))).det ^ 2) (h : ℕ → ℕ)
    (c₀ D : ℝ) {t t' : ℝ} (ht : t ≤ t') {x : Fin m → ℝ} (hx : x ∈ orth (Fin m)) :
    dens L m V bk h c₀ D t' x ≤ dens L m V bk h c₀ D t x := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (add_le_add_left
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (mem_orth.1 hx i).le) _)))
    (mul_nonneg (prod_nonneg fun i _ => Real.rpow_nonneg (mem_orth.1 hx i).le _)
      (Real.rpow_nonneg (det_pos_of_base hb (mem_orth.1 hx)).le _))
  split_ifs
  exacts [ht, le_rfl]

end Series

/-! ### Packed labels -/

/-- **A certificate for the bound** of a packed label. -/
structure LabCert where
  /-- The packed label. -/
  key : ℕ
  /-- The lines with positive powers. -/
  on : List ℕ
  /-- The power of `1 / t`. -/
  pw : ℕ
  /-- The bound. -/
  B : ℕ
  /-- The regions. -/
  cs : List RegCert

/-- The kind of a line: `0` for the constant `t`, `1` for a photon, `3` for an electron. -/
def Var.bk (L : ℕ) (w : Var) : ℕ :=
  bif isZ (w.u.getD L 0) then bif isZ w.b then 1 else 0 else 3

/-- The constant and the external component of a line. -/
def Var.normal (L : ℕ) (w : Var) : Bool :=
  bif isZ (w.u.getD L 0) then isZ w.a && (isZ w.b || decide (w.b = 1)) else
    decide (w.u.getD L 0 = 1)

/-- The numbers of the list increase. -/
def incr : List ℕ → Bool
  | [] => true
  | a :: l => l.all (Nat.blt a) && incr l

/-- The product of the factorials of the powers minus `1`. -/
def facProd (e : LabCert) : ℕ := (e.on.map fun i => (dgt e.key i - 7).factorial).prod

/-- **The check of the certificate.** The dimensions are between `4 - 2 q / Dd` and
`4 + 2 q / Dd`. -/
def labOk (P : Prob) (K k q Dd : ℕ) (e : LabCert) : Bool :=
  let S := P.sec k
  let V := e.on.map fun i => (S.var i).u
  let h : ℕ → ℕ := fun i => 2 * (dgt e.key (e.on.getD i 0) - 6)
  Nat.beq (e.key / 16 ^ K) k && (incr e.on && (e.on.all (fun i => Nat.blt i S.N &&
    (Nat.ble 7 (dgt e.key i) && (S.var i).normal P.L)) &&
  ((List.range K).all (fun i => Nat.beq (dgt e.key i) 6 || e.on.any (Nat.beq i)) &&
  (geoAll P.L e.on.length V (e.on.map fun i => (S.var i).bk P.L) e.cs &&
  (match valAll P.L e.on.length V e.cs h 1 (2 * Dd - q) Dd e.pw,
      valAll P.L e.on.length V e.cs h 1 (2 * Dd + q) Dd e.pw with
    | some v, some w => Nat.ble (v + w) (e.B * unit * facProd e)
    | _, _ => false)))))

/-- The part of the check that does not use the regions. -/
def LabCert.lineOk (P : Prob) (K k : ℕ) (e : LabCert) : Bool :=
  let S := P.sec k
  Nat.beq (e.key / 16 ^ K) k && (incr e.on && (e.on.all (fun i => Nat.blt i S.N &&
    (Nat.ble 7 (dgt e.key i) && (S.var i).normal P.L)) &&
      (List.range K).all (fun i => Nat.beq (dgt e.key i) 6 || e.on.any (Nat.beq i))))

/-- The integrand of the label. -/
noncomputable def LabCert.den (P : Prob) (k : ℕ) (e : LabCert) : ℝ → ℝ →
    (Fin e.on.length → ℝ) → ℝ :=
  dens P.L e.on.length (e.on.map fun i => ((P.sec k).var i).u)
    (e.on.map fun i => ((P.sec k).var i).bk P.L)
    (fun i => 2 * (dgt e.key (e.on.getD i 0) - 6)) (1 / (1 : ℕ))

/-- **The facts about a label** that give its bound: there is a base of the loop momenta, and the
integral is bounded for two dimensions. -/
structure LabCert.Good (P : Prob) (K k q Dd : ℕ) (e : LabCert) : Prop where
  line : e.lineOk P K k = true
  base : ∃ b : Fin P.L → Fin e.on.length, 1 ≤ (of fun j => loopVec (lineVec P.L e.on.length
    (e.on.map fun i => ((P.sec k).var i).u) (b j))).det ^ 2
  bound : ∃ v w : ℕ, v + w ≤ e.B * unit * facProd e ∧ ∀ t : ℝ, 1 ≤ t →
    (∫⁻ x in orth (Fin e.on.length), ENNReal.ofReal (e.den P k (((2 * Dd - q : ℕ) : ℝ) / Dd) t x) ≤
      ENNReal.ofReal (ofUnit v * t ^ (-(e.pw : ℝ)))) ∧
    ∫⁻ x in orth (Fin e.on.length), ENNReal.ofReal (e.den P k (((2 * Dd + q : ℕ) : ℝ) / Dd) t x) ≤
      ENNReal.ofReal (ofUnit w * t ^ (-(e.pw : ℝ)))

theorem LabCert.good_of_labOk {P : Prob} {K k q Dd : ℕ} {e : LabCert} (hDd : 0 < Dd)
    (he : labOk P K k q Dd e = true) : e.Good P K k q Dd := by
  simp only [labOk, Bool.and_eq_true] at he
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := he
  refine ⟨by simp only [LabCert.lineOk, h1, h2, h3, h4, Bool.and_self],
    exists_base_of_geoAll h5, ?_⟩
  split at h6
  · next v w hv hw =>
    exact ⟨v, w, Nat.le_of_ble_eq_true h6, fun t ht =>
      ⟨lintegral_orth_le h5 one_pos hDd hv ht, lintegral_orth_le h5 one_pos hDd hw ht⟩⟩
  · simp at h6

theorem incr_sound : ∀ {l : List ℕ}, incr l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [incr, Bool.and_eq_true, List.all_eq_true] at h
    exact List.nodup_cons.2 ⟨fun ha => Nat.lt_irrefl a (Nat.le_of_ble_eq_true (h.1 a ha)),
      incr_sound h.2⟩

variable {P : Prob} {k : ℕ} {c D : ℤ}

/-- The value of the label of a certificate as an integral; `y` is the change of the dimension. -/
noncomputable def LabCert.fn (P : Prob) (k Dd : ℕ) (e : LabCert) (t y : ℝ) : ℝ :=
  (facProd e : ℝ)⁻¹ * ∫ x in orth (Fin e.on.length),
    dens P.L e.on.length (e.on.map fun i => ((P.sec k).var i).u)
      (e.on.map fun i => ((P.sec k).var i).bk P.L)
      (fun i => 2 * (dgt e.key (e.on.getD i 0) - 6)) (1 / (1 : ℕ))
      (((2 * Dd : ℕ) : ℝ) / Dd + y / 2) t x

/-- **The bound for one certificate**, with the integral. -/
theorem Prob.Shell.serLe_fn (hP : P.Shell k c D) (hc : (c : ℝ) / D < 1) {K q Dd : ℕ}
    (hK : (P.sec k).K = K) (hDd : 0 < Dd) (hq : q ≤ 2 * Dd) {e : LabCert}
    (he : e.Good P K k q Dd) {t : ℝ} (ht : 1 ≤ t) :
    SerLe (2 * q / Dd) (e.fn P k Dd t) (e.B * t ^ (-(e.pw : ℝ))) ∧
      (∀ y : ℝ, |y| ≤ 2 * q / Dd → IntegrableOn
        (dens P.L e.on.length (e.on.map fun i => ((P.sec k).var i).u)
          (e.on.map fun i => ((P.sec k).var i).bk P.L)
          (fun i => 2 * (dgt e.key (e.on.getD i 0) - 6)) (1 / (1 : ℕ))
          (((2 * Dd : ℕ) : ℝ) / Dd + y / 2) t) (orth (Fin e.on.length))) ∧
      ∀ d : ℝ, |d - 4| ≤ 2 * q / Dd → Irr d → 0 < d →
        P.packVal K d t e.key = e.fn P k Dd t (d - 4) := by
  classical
  have ht0 : 0 < t := by linarith
  have hD0 : (0 : ℝ) < Dd := by exact_mod_cast hDd
  obtain ⟨hline, h5, v, w, hvw, hbd⟩ := he
  simp only [LabCert.lineOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    List.mem_range] at hline
  obtain ⟨h1, h2, h3, h4⟩ := hline
  replace h1 := Nat.eq_of_beq_eq_true h1
  let S := P.sec k
  let m := e.on.length
  set V := e.on.map fun i => (S.var i).u with hV
  set bk := e.on.map fun i => (S.var i).bk P.L with hbk
  set h : ℕ → ℕ := fun i => 2 * (dgt e.key (e.on.getD i 0) - 6) with hh
  -- the lines of the label
  have hon (i : Fin m) := h3 _ (List.getElem_mem i.2)
  let f : Fin m ↪ Fin S.N := ⟨fun i => ⟨e.on[i], Nat.le_of_ble_eq_true (hon i).1⟩, fun i j hij =>
    Fin.ext ((incr_sound h2).getElem_inj_iff.1 (congrArg Fin.val hij))⟩
  let g : Fin m ↪ Fin (S.N + S.M) := f.trans S.lines
  have hf (i : Fin m) : ((f i : Fin S.N) : ℕ) = e.on[i] := rfl
  let u := lineVec P.L m V
  have hu (i : Fin m) : u i = (S.var (f i)).vec P.L := by
    funext j
    simp only [u, lineVec, hV, Var.vec, hf]
    rw [List.getD_eq_getElem?_getD (l := List.map _ _),
      List.getElem?_eq_getElem (by rw [List.length_map]; exact i.2)]
    simp
  have hbki (i : Fin m) : bk.getD i 0 = (S.var (f i)).bk P.L := by
    rw [hbk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_map]; exact i.2)]
    simp [hf]
  have hpow (i : Fin m) : 7 ≤ dgt e.key (f i) := Nat.le_of_ble_eq_true (hon i).2.1
  have hhi (i : Fin m) : h i = 2 * (dgt e.key (f i) - 6) := by
    simp only [hh, hf]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
    rfl
  let n : Fin (S.N + S.M) → ℤ := idx _ e.key
  have hn (i : Fin m) : n (g i) = (dgt e.key (f i) : ℤ) - 6 := rfl
  have hn1 (i : Fin m) : 1 ≤ n (g i) := by have := hpow i; rw [hn]; omega
  have hK' : S.N + S.M = K := hK
  have hoff : ∀ b ∉ Set.range g, n b = 0 := fun b hb => by
    rcases h4 b (hK' ▸ b.2) with h7 | h7
    · change (dgt e.key b : ℤ) - 6 = 0
      rw [Nat.eq_of_beq_eq_true h7]
      rfl
    · obtain ⟨i, hi, h8⟩ := List.getElem_of_mem (RegCert.any_beq h7)
      exact absurd ⟨⟨i, hi⟩, Fin.ext h8⟩ hb
  -- the kinds of the lines
  have hnor (i : Fin m) : (S.var (f i)).normal P.L = true := (hon i).2.2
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
        1 / (1 : ℕ) * shellExp (lineSum P.L m V x) := by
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
    rw [shellExp, h7, h8, Nat.cast_one, one_div_one, one_mul, ← add_sub_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have h9 : E.m (g i) = (S.var (f i)).a + (S.var (f i)).b * t := rfl
    rw [h9]
    by_cases hi : (S.var (f i)).u.getD P.L 0 = 0
    · obtain ⟨ha, h | h⟩ := hext0 i hi
      · rw [ha, h.1, h.2]
        simp
      · rw [ha, h.1, h.2]
        simp only [Int.cast_zero, Int.cast_one, one_mul, zero_add, ite_true,
          show ¬ (0 : ℕ) = 3 by decide, ite_false, mul_zero, add_zero]
        ring
    · obtain ⟨-, ha, hb, h⟩ := hext1 i hi
      rw [ha, hb, h]
      simp
  have hgauss (d : ℝ) (x : Fin m → ℝ) (hx : x ∈ orth (Fin m)) :
      (∏ i, x i ^ (n (g i) - 1)) * E.gauss d (-1) (mellinZeroExtend g x) =
        dens P.L m V bk h (1 / (1 : ℕ)) (((2 * Dd : ℕ) : ℝ) / Dd + (d - 4) / 2) t x := by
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
  -- the bound for the integral
  obtain ⟨hs, hi⟩ := serLe_dens h5 hDd hq ht (hbd t ht).1 (hbd t ht).2
  let A : ℝ := ∏ i, (Real.Gamma (n (g i)))⁻¹
  have hA : A = (facProd e : ℝ)⁻¹ := by
    rw [facProd, ← Fin.prod_univ_fun_getElem, Nat.cast_prod, ← prod_inv_distrib]
    refine prod_congr rfl fun i _ => ?_
    have h7 := hpow i
    have h8 : ((n (g i) : ℤ) : ℝ) = ((dgt e.key (f i) - 7 : ℕ) : ℝ) + 1 := by
      rw [hn, Nat.cast_sub h7]
      push_cast
      ring
    rw [h8, Real.Gamma_nat_eq_factorial]
    rfl
  have hfac : (0 : ℝ) < facProd e := by
    have h7 : 0 < facProd e := by
      rw [facProd, ← Fin.prod_univ_fun_getElem]
      exact prod_pos fun i _ => Nat.factorial_pos _
    exact_mod_cast h7
  have hfn (y : ℝ) : e.fn P k Dd t y = A * ∫ x in orth (Fin m),
      dens P.L m V bk h (1 / (1 : ℕ)) (((2 * Dd : ℕ) : ℝ) / Dd + y / 2) t x := by
    rw [hA]
    rfl
  refine ⟨((hs.const_mul A).mono ?_).congr fun y _ => (hfn y).symm, hi, fun d hd hdI hd0 => ?_⟩
  · have h7 : ((v + w : ℕ) : ℝ) ≤ e.B * unit * facProd e := by exact_mod_cast hvw
    rw [← mul_assoc, hA, abs_of_pos (inv_pos.2 hfac)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)
    rw [ofUnit, inv_mul_le_iff₀ hfac, div_le_iff₀ unit_pos]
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
    have hog : Off g n := fun b hb => (hoff b hb).le
    have hoS : Off S.lines n := fun b hb => (hoff b fun h => hb (hr h)).le
    have hO : MeasurableSet (orth (Fin m)) := measurableSet_posOrthant m
    have h7 := hV'.val_eq_integral hn1 hoff ((hi (d - 4) hd).congr_fun
      (fun x hx => (hgauss d x hx).symm) hO)
    rw [setIntegral_congr_fun hO fun x hx => hgauss d x hx] at h7
    rw [P.packVal_eq hK h1, Prob.val, hP.sq t, hfn]
    exact ((hsub hog (hV.isVal hoS)).val_eq hog).symm.trans h7

/-- **The bound for one label.** -/
theorem Prob.Shell.serLe_packVal_of_good (hP : P.Shell k c D) (hc : (c : ℝ) / D < 1) {K q Dd : ℕ}
    (hK : (P.sec k).K = K) (hDd : 0 < Dd) (hq : q ≤ 2 * Dd) {e : LabCert}
    (he : e.Good P K k q Dd) {t : ℝ} (ht : 1 ≤ t) :
    ∃ F : ℝ → ℝ, SerLe (2 * q / Dd) F (e.B * t ^ (-(e.pw : ℝ))) ∧
      ∀ d : ℝ, |d - 4| ≤ 2 * q / Dd → Irr d → 0 < d → P.packVal K d t e.key = F (d - 4) :=
  have h := hP.serLe_fn hc hK hDd hq he ht
  ⟨_, h.1, h.2.2⟩

/-- **The values of a label without numerators are nonnegative and decrease** in the constant of the
heavy lines. -/
theorem Prob.Shell.packVal_anti_of_good (hP : P.Shell k c D) (hc : (c : ℝ) / D < 1) {K q Dd : ℕ}
    (hK : (P.sec k).K = K) (hDd : 0 < Dd) (hq : q ≤ 2 * Dd) {e : LabCert}
    (he : e.Good P K k q Dd) {t t' : ℝ} (ht : 1 ≤ t) (htt : t ≤ t') {d : ℝ}
    (hd : |d - 4| ≤ 2 * q / Dd) (hdI : Irr d) (hd0 : 0 < d) :
    0 ≤ (P.packVal K d t' e.key).re ∧
      (P.packVal K d t' e.key).re ≤ (P.packVal K d t e.key).re := by
  obtain ⟨-, h1, h2⟩ := hP.serLe_fn hc hK hDd hq he ht
  obtain ⟨-, h1', h2'⟩ := hP.serLe_fn hc hK hDd hq he (ht.trans htt)
  have hO : MeasurableSet (orth (Fin e.on.length)) := measurableSet_posOrthant _
  have hf : (0 : ℝ) ≤ (facProd e : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  rw [h2 d hd hdI hd0, h2' d hd hdI hd0, Complex.ofReal_re, Complex.ofReal_re]
  exact ⟨mul_nonneg hf (setIntegral_nonneg hO fun x hx => dens_nonneg_of_base he.base _ _ _ _ hx),
    mul_le_mul_of_nonneg_left (setIntegral_mono_on (h1' _ hd) (h1 _ hd) hO
      fun x hx => dens_anti he.base _ _ _ htt hx) hf⟩

/-- **The bound for one certificate.** -/
theorem Prob.Shell.serLe_packVal (hP : P.Shell k c D) (hc : (c : ℝ) / D < 1) {K q Dd : ℕ}
    (hK : (P.sec k).K = K) (hDd : 0 < Dd) (hq : q ≤ 2 * Dd) {e : LabCert}
    (he : labOk P K k q Dd e = true) {t : ℝ} (ht : 1 ≤ t) :
    ∃ F : ℝ → ℝ, SerLe (2 * q / Dd) F (e.B * t ^ (-(e.pw : ℝ))) ∧
      ∀ d : ℝ, |d - 4| ≤ 2 * q / Dd → Irr d → 0 < d → P.packVal K d t e.key = F (d - 4) :=
  hP.serLe_packVal_of_good hc hK hDd hq (LabCert.good_of_labOk hDd he) ht

/-- The values for a certificate are nonnegative and decrease in the constant of the heavy
lines. -/
theorem Prob.Shell.packVal_anti (hP : P.Shell k c D) (hc : (c : ℝ) / D < 1) {K q Dd : ℕ}
    (hK : (P.sec k).K = K) (hDd : 0 < Dd) (hq : q ≤ 2 * Dd) {e : LabCert}
    (he : labOk P K k q Dd e = true) {t t' : ℝ} (ht : 1 ≤ t) (htt : t ≤ t') {d : ℝ}
    (hd : |d - 4| ≤ 2 * q / Dd) (hdI : Irr d) (hd0 : 0 < d) :
    0 ≤ (P.packVal K d t' e.key).re ∧
      (P.packVal K d t' e.key).re ≤ (P.packVal K d t e.key).re :=
  hP.packVal_anti_of_good hc hK hDd hq (LabCert.good_of_labOk hDd he) ht htt hd hdI hd0

end QED.DimReg.GaussCert

end
