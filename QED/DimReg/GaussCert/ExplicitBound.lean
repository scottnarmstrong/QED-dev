/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.BoundSum
public import QED.DimReg.LineBoundGauss
import QED.DimReg.LineEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A check for an explicit bound of the integral of a set of lines

The lines are given by a list `V` of integer vectors and a list `bk` of kinds: `0` for a line in the
closed loop (its constant is `t`), `1` for a photon, `3` for an electron. The powers are half of the
natural numbers `h i`, the determinant has the power `-Dn / Dd`, and the exponent of the lines on
the mass shell has the factor `1 / ci`.

* `RegCert`: **the certificate for one region** of the parameters: which photons have a parameter
  below `1` (kind `1`) and above `1` (kind `2`), a photon `j0` with a parameter that is at most
  those of the photons `up`, weighted bases, and routes for the electrons;
* `RegCert.region_le`: the bound for the integral over the region;
* `coverOk`: the check that the regions cover everything;
* `lintegral_orth_le`: **the bound for the integral over all parameters**.
-/

@[expose] public section

open Matrix Finset MeasureTheory QED.DimReg.LineBound QED.DimReg.LineCone QED.DimReg.DilVal
open QED.Algebra.CompactCert (dgt)
open scoped ENNReal

namespace QED.DimReg.GaussCert

theorem sum_map_range_fin {A : Type*} [AddCommMonoid A] (f : ℕ → A) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, Fin.sum_univ_castSucc, ih]

/-! ### The certificate -/

/-- **The certificate for one region.** -/
structure RegCert where
  /-- The kinds of the lines in the region. -/
  kd : List ℕ
  /-- The smallest parameter among those of `up`. -/
  j0 : ℕ
  /-- Photons whose parameters are at least that of `j0`. -/
  up : List ℕ
  /-- The powers that go from `j0` to the lines of `up`. -/
  kap : List ℕ
  /-- The bases with weights, packed. -/
  uv : List (ℕ × ℕ)
  /-- The routes. -/
  rt : List (List ℤ)
  /-- The number of the route of an electron. -/
  ri : List ℕ
  /-- The photon that takes the coefficients of the smaller ones, for each electron. -/
  rc : List ℕ

/-- The value of a line on a route: the sum of the products of the first `L` entries. -/
def dotZ : ℕ → List ℤ → List ℤ → ℤ
  | L + 1, a :: u, b :: y => a * b + dotZ L u y
  | _, _, _ => 0

theorem dotZ_eq : ∀ (L : ℕ) (u y : List ℤ),
    dotZ L u y = ((List.range L).map fun j => u.getD j 0 * y.getD j 0).sum
  | 0, _, _ => by simp [dotZ]
  | _ + 1, [], _ => by simp [dotZ]
  | _ + 1, _ :: _, [] => by simp [dotZ]
  | L + 1, a :: u, b :: y => by
    rw [dotZ, dotZ_eq L u y, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    rfl

/-! ### The factor of the weighted means -/

/-- The product of the powers `w ^ w` of the weights. -/
def selfPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | e :: l => e.1 ^ e.1 * selfPow l

/-- The digits of a packed base increase, and there are at most `L` of them. -/
def baseIncr (L b : ℕ) : Bool :=
  Nat.blt b (16 ^ L) && (List.range L).all fun j => Nat.beq j 0 || Nat.blt (dgt b (j - 1)) (dgt b j)

/-- The numbers of the packed bases increase. -/
def keysIncr : List (ℕ × ℕ) → Bool
  | e :: e' :: l => Nat.blt e.2 e'.2 && keysIncr (e' :: l)
  | _ => true

/-- A search for the largest number `u` with `u ^ W * w ≤ n`. -/
def rootFind (W w n : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | k + 1, u => bif Nat.ble ((u + 2 ^ k) ^ W * w) n then rootFind W w n k (u + 2 ^ k) else
      rootFind W w n k u

/-- The condition for the number `u`. -/
def rootOk (uv : List (ℕ × ℕ)) (u : ℕ) : Bool :=
  Nat.ble (selfPow uv * unit ^ wSum uv) (u ^ wSum uv * wSum uv ^ wSum uv) && Nat.blt 0 u

/-- **The factor of the weighted means**: a bound of the product of `(w / W) ^ (w / W)` for the
weights `w` with the sum `W`. It is `1` if the bases are not in the right order. -/
def meanFac (L : ℕ) (uv : List (ℕ × ℕ)) : ℕ :=
  let u := rootFind (wSum uv) (wSum uv ^ wSum uv) (selfPow uv * unit ^ wSum uv) 20 0 + 1
  bif (uv.all fun e => baseIncr L e.2) && (keysIncr uv && (rootOk uv u && Nat.blt u unit)) then u
    else unit

/-- The number `v` times the factor `u` to the power `Dn / Dd`. -/
def facUp (Dn Dd u v : ℕ) : ℕ := bif Nat.beq u unit then v else
  mulUp (u ^ (Dn / Dd) * (Dd * unit - Dn % Dd * (unit - u)) / (unit ^ (Dn / Dd) * Dd) + 1) v

namespace RegCert

variable (c : RegCert) (L m : ℕ) (V : List (List ℤ))

/-- The kind of a line. -/
def kind (i : ℕ) : ℕ := c.kd.getD i 0

/-- The value of the line `j` on the route of the electron `e`. -/
def rval (e j : ℕ) : ℤ := dotZ L (V.getD j []) (c.rt.getD (c.ri.getD e 0) [])

/-- The parameter of `j` is at most that of `r` in the region. -/
def dom (j r : ℕ) : Bool :=
  Nat.blt r m && ((Nat.beq (c.kind j) 1 && Nat.beq (c.kind r) 2) ||
    (Nat.beq j c.j0 && c.up.any (Nat.beq r)))

/-- The line that takes the coefficient of `j`. -/
def tgt (e j : ℕ) : ℕ := bif c.dom m j (c.rc.getD e 0) then c.rc.getD e 0 else j

/-- The coefficient of the parameter `k` on the route of the electron `e`; only one line gets the
coefficients of others. -/
def coef (e k : ℕ) : ℕ := bif Nat.beq k (c.rc.getD e 0) then
    ((List.range m).map fun j => bif Nat.beq (c.kind j) 3 then 0 else
      bif Nat.beq (c.tgt m e j) k then (c.rval L V e j).natAbs ^ 2 else 0).sum
  else bif Nat.beq (c.kind k) 3 || c.dom m k (c.rc.getD e 0) then 0 else
    (c.rval L V e k).natAbs ^ 2

/-- The lines on the route of the electron `e`. -/
def lst (e : ℕ) : List ℕ := (List.range m).filter fun k =>
  !(Nat.beq (c.kind k) 3) && !(Nat.beq (c.coef L m V e k) 0)

/-- The check of a packed base. -/
def basOk (b : ℕ) : Bool := (List.range L).all (fun j => Nat.blt (dgt b j) m) &&
  !isZ (detL L ((List.range L).map fun j =>
    (List.range L).map fun a => (V.getD (dgt b j) []).getD a 0))

/-- **The check of the region**, which does not depend on the powers. -/
def geoOk (bk : List ℕ) : Bool :=
  Nat.blt c.j0 m && (Nat.blt 0 (wSum c.uv) && (Nat.blt 0 c.rt.length &&
  (((List.range m).all fun i => Nat.ble (c.kind i) 3 && Nat.beq (bif Nat.beq (c.kind i) 0 then 0
      else bif Nat.beq (c.kind i) 3 then 3 else 1) (bk.getD i 0)) &&
  ((c.up.all fun i => Nat.blt i m && (Nat.beq (c.kind i) 2 && !(Nat.beq i c.j0))) &&
  (((List.range m).all fun i => Nat.beq (c.kap.getD i 0) 0 || c.up.any (Nat.beq i)) &&
  ((c.uv.all fun | (_, b) => basOk L m V b) &&
  ((List.range m).all fun e => !(Nat.beq (c.kind e) 3) ||
    (Nat.blt (c.ri.getD e 0) c.rt.length && (decide (c.rval L V e e = 1) &&
      (List.range m).all fun i => !(Nat.beq (c.kind i) 3) ||
        (isZ (c.rval L V e i) || decide (c.rval L V e i = 1)))))))))))

variable (h : ℕ → ℕ) (ci Dn Dd : ℕ)

/-- The common denominator of the exponents. -/
def dn : ℕ := 4 * Dd * wSum c.uv

/-- The sum of the powers that go away from `j0`. -/
def kapSum : ℕ := ((List.range m).map fun i => c.kap.getD i 0).sum

/-- The positive part of half the exponent. -/
def nP (i : ℕ) : ℕ := Dd * wSum c.uv * h i + c.kap.getD i 0

/-- The negative part of half the exponent. -/
def nQ (i : ℕ) : ℕ :=
  2 * Dn * digCover L i c.uv + bif Nat.beq i c.j0 then c.kapSum m else 0

/-- The numbers of a line. -/
def row (i : ℕ) : Row := (c.kind i, 2 * c.nP h Dd i, 2 * c.nQ L m Dn i)

/-- The sum of the coefficients of a route, at least `1`. -/
def coefSum (e : ℕ) : ℕ := ((c.lst L m V e).map (c.coef L m V e)).sum + 1

/-- The numbers of an electron. -/
def elt (e : ℕ) : El :=
  let a := c.nP h Dd e - c.nQ L m Dn e
  let q := 2 * c.rt.length * ci
  (mulUp (powUp (c.dn Dd) q (2 * a)) ((gamUp (c.dn Dd) 9 (2 * a)).getD 0),
    mulUp (powUp (c.dn Dd) (q * c.coefSum L m V e) a) (((gamUp (c.dn Dd) 9 a).getD 0) / 2 + 1),
    a, c.lst L m V e)

/-- The check of the exponents of the electrons. -/
def eltOk (e : ℕ) : Bool :=
  let a := c.nP h Dd e - c.nQ L m Dn e
  (gamUp (c.dn Dd) 9 (2 * a)).isSome && (gamUp (c.dn Dd) 9 a).isSome

/-- The list of the electrons. -/
def els : List ℕ := (List.range m).filter fun e => Nat.beq (c.kind e) 3

/-- The check of the power of the mass. -/
def powOk (pw : ℕ) : Bool :=
  Nat.ble (pw * c.dn Dd + ((List.range m).map fun i =>
    bif Nat.beq (c.kind i) 0 then 2 * c.nQ L m Dn i else 0).sum)
      ((List.range m).map fun i => bif Nat.beq (c.kind i) 0 then 2 * c.nP h Dd i else 0).sum

/-- **The number of the region.** -/
def val (pw : ℕ) : Option ℕ :=
  bif (c.els m).all (c.eltOk L m h Dn Dd) && c.powOk L m h Dn Dd pw then
    (totUp (c.dn Dd) ((c.els m).map (c.elt L m V h ci Dn Dd))
      ((List.range m).map (c.row L m h Dn Dd))).map (facUp Dn Dd (meanFac L c.uv)) else none

/-- **The region.** -/
def region : Set (Fin m → ℝ) := {x | ∀ i, 0 < x i ∧ (c.kind i = 1 → x i ≤ 1) ∧
  (c.kind i = 2 → 1 < x i) ∧ ((i : ℕ) ∈ c.up → ∀ j : Fin m, (j : ℕ) = c.j0 → x j ≤ x i)}

end RegCert

/-! ### The meaning of the lists -/

/-- The vectors of the lines. -/
def lineVec (L m : ℕ) (V : List (List ℤ)) (i : Fin m) (j : Fin (L + 1)) : ℝ :=
  ((V.getD i []).getD j 0 : ℝ)

/-- The electrons. -/
def elec (m : ℕ) (bk : List ℕ) : Finset (Fin m) := univ.filter fun i => bk.getD i 0 = 3

/-- The conditions on the external components: they are `1` for the electrons and `0` for the other
lines. -/
def extOk (L m : ℕ) (V : List (List ℤ)) (bk : List ℕ) : Bool :=
  (List.range m).all fun i => decide ((V.getD i []).getD L 0 =
    bif Nat.beq (bk.getD i 0) 3 then 1 else 0)

/-- **The integrand.** -/
noncomputable def dens (L m : ℕ) (V : List (List ℤ)) (bk : List ℕ) (h : ℕ → ℕ) (c₀ D t : ℝ)
    (x : Fin m → ℝ) : ℝ :=
  (∏ i : Fin m, x i ^ ((h i : ℝ) / 2 - 1)) *
    (loopBlock (∑ i, x i • vecMulVec (lineVec L m V i) (lineVec L m V i))).det ^ (-D) *
      Real.exp (-(∑ i ∈ (elec m bk)ᶜ, (if bk.getD i 0 = 0 then t else 0) * x i +
        c₀ * shellExp (∑ i, x i • vecMulVec (lineVec L m V i) (lineVec L m V i))))

/-! ### Comparison of the sums -/

theorem total_le_mul {ι : Type*} [DecidableEq ι] {J J' : ι → ℝ → ℝ≥0∞} {O : Finset ι}
    {A B : ι → ℝ≥0∞} {α a : ι → ℝ} {K : ι → List ι} {C : ℝ≥0∞}
    (h : ∀ b : ι → ℝ, (∀ i, a i ≤ b i) → ∏ i ∈ O, J i (b i) ≤ C * ∏ i ∈ O, J' i (b i)) :
    ∀ (l : List ι) (b : ι → ℝ), (∀ e ∈ l, 0 ≤ α e) → (∀ i, a i ≤ b i) →
      total J O A B α K l b ≤ C * total J' O A B α K l b
  | [], b, _, hb => h b hb
  | e :: l, b, hα, hb => by
    have hα' : ∀ e ∈ l, 0 ≤ α e := fun e he => hα e (List.mem_cons_of_mem _ he)
    have h1 := total_le_mul (A := A) (B := B) (K := K) h l b hα' hb
    have h2 (j : ι) : total J O A B α K l (Function.update b j (b j + α e)) ≤
        C * total J' O A B α K l (Function.update b j (b j + α e)) := by
      refine total_le_mul h l _ hα' fun i => ?_
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self]
        linarith [hb i, hα e List.mem_cons_self]
      · rw [Function.update_of_ne hij]
        exact hb i
    have h3 : ((K e).map fun j => total J O A B α K l (Function.update b j (b j + α e))).sum ≤
        C * ((K e).map fun j => total J' O A B α K l (Function.update b j (b j + α e))).sum := by
      induction K e with
      | nil => simp
      | cons j K' ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        exact add_le_add (h2 j) ih
    rw [total, total, mul_add, mul_left_comm, mul_left_comm C]
    exact add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h3 _)

/-- The weights of the variables that are integrated last. -/
noncomputable def wgt (t : ℝ) (k : ℕ) (r : ℝ) : ℝ≥0∞ :=
  if k = 0 then ENNReal.ofReal (Real.exp (-(t * r)))
  else if k = 1 then (Set.Iic 1).indicator 1 r
  else if k = 2 then (Set.Ioi 1).indicator 1 r else 1

theorem measurable_wgt (t : ℝ) (k : ℕ) : Measurable (wgt t k) := by
  unfold wgt
  split_ifs
  · fun_prop
  · exact measurable_one.indicator measurableSet_Iic
  · exact measurable_one.indicator measurableSet_Ioi
  · exact measurable_const

theorem one_wgt_le {N : ℕ} {t : ℝ} (ht : 1 ≤ t) (k : Fin N → ℕ) (i : Fin N) (hk : k i ≠ 3)
    (hk3 : k i ≤ 3) {a b : ℝ} (hab : a ≤ b) :
    one (fun i => wgt t (k i)) i b ≤
      ENNReal.ofReal (if k i = 0 then t ^ (-a) else 1) * kindVal (k i) b := by
  have ht0 : 0 < t := by linarith
  have hw : one (fun i => wgt t (k i)) i b =
      ∫⁻ r, (Set.Ioi 0).indicator
        (fun r => ENNReal.ofReal (r ^ (b - 1)) * wgt t (k i) r) r := rfl
  rw [hw]
  unfold kindVal wgt
  by_cases h0 : k i = 0
  · simp only [h0, ite_true]
    split_ifs with hb
    · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
      have h1 := lintegral_gamma hb ht0
      simp only [← ENNReal.ofReal_mul' (Real.exp_pos _).le]
      refine h1.trans_le (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_right ?_ (Real.Gamma_pos_of_pos hb).le
      rw [one_div, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
      exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht0 _)).ne']
      exact le_top
  · simp only [h0, ite_false, ENNReal.ofReal_one, one_mul]
    by_cases h1 : k i = 1
    · simp only [h1, ite_true]
      split_ifs with hb
      · refine le_of_eq_of_le ?_ (lintegral_small hb).le
        refine lintegral_congr fun r => ?_
        simp only [Set.indicator_apply, Set.mem_Ioi, Set.mem_Ioc, Set.mem_Iic]
        by_cases h2 : 0 < r <;> by_cases h3 : r ≤ 1 <;> simp [h2, h3]
      · exact le_top
    · have h2 : k i = 2 := by omega
      simp only [h2, ite_true, show ¬ (2 = 1) by norm_num, ite_false]
      split_ifs with hb
      · refine le_of_eq_of_le ?_ (lintegral_large hb).le
        refine lintegral_congr fun r => ?_
        simp only [Set.indicator_apply, Set.mem_Ioi]
        by_cases h3 : 1 < r
        · simp [h3, zero_lt_one.trans h3]
        · simp [h3]
      · exact le_top

theorem RegCert.measurableSet_region (c : RegCert) (m : ℕ) : MeasurableSet (c.region m) := by
  have h (i j : Fin m) : MeasurableSet {x : Fin m → ℝ | x j ≤ x i} :=
    measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)
  have h1 (i : Fin m) (r : ℝ) : MeasurableSet {x : Fin m → ℝ | r < x i} :=
    measurableSet_lt measurable_const (measurable_pi_apply i)
  have h2 (i : Fin m) : MeasurableSet {x : Fin m → ℝ | x i ≤ 1} :=
    measurableSet_le (measurable_pi_apply i) measurable_const
  simp only [RegCert.region, Set.ofPred_forall, Set.ofPred_and]
  exact MeasurableSet.iInter fun i => (h1 i 0).inter ((MeasurableSet.iInter fun _ => h2 i).inter
    ((MeasurableSet.iInter fun _ => h1 i 1).inter (MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => h i j)))

/-! ### What the check says -/

namespace RegCert

variable {c : RegCert} {L m : ℕ} {V : List (List ℤ)} {bk : List ℕ} {h : ℕ → ℕ} {ci Dn Dd pw : ℕ}

/-- The conditions of the check of a region. -/
structure Geo (c : RegCert) (L m : ℕ) (V : List (List ℤ)) (bk : List ℕ) : Prop where
  j0 : c.j0 < m
  wt : 0 < wSum c.uv
  rt : 0 < c.rt.length
  kd : ∀ i < m, c.kind i ≤ 3
  kd3 : ∀ i < m, c.kind i = 3 ↔ bk.getD i 0 = 3
  kd0 : ∀ i < m, c.kind i = 0 ↔ bk.getD i 0 = 0
  up : ∀ i ∈ c.up, i < m ∧ c.kind i = 2 ∧ i ≠ c.j0
  kap : ∀ i < m, c.kap.getD i 0 ≠ 0 → i ∈ c.up
  uv : ∀ b ∈ c.uv, basOk L m V b.2 = true
  ri : ∀ e < m, c.kind e = 3 → c.ri.getD e 0 < c.rt.length ∧ c.rval L V e e = 1 ∧
    ∀ i < m, c.kind i = 3 → c.rval L V e i = 0 ∨ c.rval L V e i = 1

theorem any_beq {l : List ℕ} {i : ℕ} (h : l.any (Nat.beq i) = true) : i ∈ l := by
  obtain ⟨j, hj, h1⟩ := List.any_eq_true.1 h
  rwa [Nat.eq_of_beq_eq_true h1]

theorem Geo.of_check (hc : c.geoOk L m V bk = true) : c.Geo L m V bk := by
  simp only [geoOk, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', decide_eq_true_eq] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
  have hk (i : ℕ) (hi : i < m) : (if c.kind i = 0 then 0 else if c.kind i = 3 then 3 else 1) =
      bk.getD i 0 := by
    have h9 := Nat.eq_of_beq_eq_true (h4 i hi).2
    rw [← h9]
    by_cases h10 : c.kind i = 0
    · simp [h10]
    · by_cases h11 : c.kind i = 3
      · simp [h11, beq_eq_false (show 3 ≠ 0 by norm_num)]
      · simp [h10, h11, beq_eq_false h10, beq_eq_false h11]
  refine ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3,
    fun i hi => Nat.le_of_ble_eq_true (h4 i hi).1, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi h9 => ?_, h7, fun e he h9 => ?_⟩
  · rw [← hk i hi]
    by_cases h9 : c.kind i = 0 <;> by_cases h10 : c.kind i = 3 <;> simp [h9, h10]
  · rw [← hk i hi]
    by_cases h9 : c.kind i = 0 <;> by_cases h10 : c.kind i = 3 <;> simp [h9, h10]
  · obtain ⟨h9, h10, h11⟩ := h5 i hi
    exact ⟨Nat.le_of_ble_eq_true h9, Nat.eq_of_beq_eq_true h10, Nat.ne_of_beq_eq_false h11⟩
  · exact any_beq ((h6 i hi).resolve_left fun h => h9 (Nat.eq_of_beq_eq_true h))
  · have h10 := (h8 e he).resolve_left (by rw [h9]; decide)
    refine ⟨Nat.le_of_ble_eq_true h10.1, h10.2.1, fun i hi h11 => ?_⟩
    have h12 := (h10.2.2 i hi).resolve_left (by rw [h11]; decide)
    exact h12.imp_left fun h => by simpa [isZ_eq] using h

theorem isBase_of_basOk (hm : 0 < m) {b : ℕ} (hb : basOk L m V b = true) :
    1 ≤ (of fun k => loopVec (lineVec L m V (unpack m L b hm k))).det ^ 2 ∧
      ∀ j < L, dgt b j < m := by
  simp only [basOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true', isZ_eq,
    decide_eq_false_iff_not] at hb
  have h1 (j : ℕ) (hj : j < L) : dgt b j < m := Nat.le_of_ble_eq_true (hb.1 j hj)
  refine ⟨?_, h1⟩
  let T : Fin m → LineCone.Row := fun i =>
    ⟨0, 0, (List.range L).map fun a => (V.getD i []).getD a 0, false⟩
  have h2 := minor_rowU (L := L) T (fun i => by simp [T]) (unpack m L b hm)
  have h3 : minor (rowU L T) (unpack m L b hm) =
      (of fun k => loopVec (lineVec L m V (unpack m L b hm k))).det := by
    rw [minor]
    congr 1
    ext i j
    simp [loopPart, rowU, T, loopVec, lineVec]
  have h4 : minorZ L T (unpack m L b hm) = detL L ((List.range L).map fun j =>
      (List.range L).map fun a => (V.getD (dgt b j) []).getD a 0) := by
    rw [minorZ]
    congr 1
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    rw [List.length_ofFn] at hj
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, T, unpack,
      Nat.mod_eq_of_lt (h1 j hj)]
  rw [← h3, h2]
  have h5 : minorZ L T (unpack m L b hm) ≠ 0 := by rw [h4]; exact hb.2
  have h6 : 1 ≤ minorZ L T (unpack m L b hm) ^ 2 := by
    have := sq_nonneg (minorZ L T (unpack m L b hm))
    have := pow_ne_zero 2 h5
    omega
  exact_mod_cast h6

/-! ### The exponents and the routes -/

/-- The exponent of a line. -/
noncomputable def ex (c : RegCert) (L m : ℕ) (h : ℕ → ℕ) (Dn Dd i : ℕ) : ℝ :=
  (((2 * c.nP h Dd i : ℕ) : ℝ) - (2 * c.nQ L m Dn i : ℕ)) / c.dn Dd

/-- The power that a line gets from `j0`. -/
noncomputable def kpow (c : RegCert) (m Dd : ℕ) (i : Fin m) : ℝ :=
  ((c.kap.getD i 0 : ℝ) - if (i : ℕ) = c.j0 then (c.kapSum m : ℝ) else 0) / (2 * Dd * wSum c.uv)

theorem Geo.expo_eq (g : c.Geo L m V bk) (hDd : 0 < Dd) (i : Fin m) :
    expo (fun i : Fin m => (h i : ℝ) / 2) ((Dn : ℝ) / Dd)
      (c.uv.map fun e => (e.1, unpack m L e.2 (Nat.zero_lt_of_lt g.j0))) (c.kpow m Dd) i =
        c.ex L m h Dn Dd i := by
  have hm := Nat.zero_lt_of_lt g.j0
  have h1 := digCover_eq hm i fun e he j hj => (isBase_of_basOk hm (g.uv e he)).2 j hj
  have h2 := wSum_eq (L := L) hm c.uv
  have h3 : (0 : ℝ) < wSum c.uv := by exact_mod_cast g.wt
  have h4 : (0 : ℝ) < Dd := by exact_mod_cast hDd
  rw [expo, ← h1, ← h2, ex, kpow, nP, nQ, dn]
  by_cases h5 : (i : ℕ) = c.j0
  · rw [ite_eq_left h5, h5, Nat.beq_refl, Bool.cond_true]
    push_cast
    field_simp
    ring
  · rw [ite_eq_right h5, beq_eq_false h5, Bool.cond_false]
    push_cast
    field_simp
    ring

theorem Geo.one_le_prod (g : c.Geo L m V bk) {x : Fin m → ℝ} (hx : x ∈ c.region m) :
    1 ≤ ∏ i, x i ^ c.kpow m Dd i := by
  let j : Fin m := ⟨c.j0, g.j0⟩
  let κ : Fin m → ℝ := fun i => (c.kap.getD i 0 : ℝ) / (2 * Dd * wSum c.uv)
  have h1 : ∑ i, κ i = (c.kapSum m : ℝ) / (2 * Dd * wSum c.uv) := by
    rw [kapSum, sum_map_range_fin]
    push_cast
    rw [sum_div]
  have h2 (i : Fin m) : c.kpow m Dd i = κ i + if i = j then -∑ i, κ i else 0 := by
    rw [h1, kpow, sub_div]
    by_cases h3 : i = j
    · rw [ite_eq_left (show (i : ℕ) = c.j0 from congrArg _ h3), ite_eq_left h3]
      rfl
    · rw [ite_eq_right fun h => h3 (Fin.ext h), ite_eq_right h3, zero_div]
      ring
  have h3 : ∏ i, x i ^ c.kpow m Dd i = ∏ i, x i ^ κ i * x j ^ (-κ i) := by
    have h4 (i : Fin m) : x i ^ c.kpow m Dd i =
        x i ^ κ i * if i = j then x j ^ (-∑ i, κ i) else 1 := by
      rw [h2 i, Real.rpow_add (hx i).1]
      split_ifs with h5
      · rw [h5]
      · rw [Real.rpow_zero]
    rw [prod_congr rfl fun i _ => h4 i, prod_mul_distrib, prod_mul_distrib, prod_ite_eq' univ j,
      ite_eq_left (mem_univ _), ← Real.rpow_sum_of_pos (hx j).1, sum_neg_distrib]
  rw [h3]
  refine one_le_prod₀ fun i _ => ?_
  by_cases h4 : c.kap.getD i 0 = 0
  · simp only [κ, h4, Nat.cast_zero, zero_div, neg_zero, Real.rpow_zero, mul_one, le_refl]
  · have h5 := (hx i).2.2.2 (g.kap i i.2 h4) j rfl
    rw [Real.rpow_neg (hx j).1.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos (hx j).1 _)]
    exact Real.rpow_le_rpow (hx j).1.le h5 (by positivity)

/-- The route of an electron. -/
def route (c : RegCert) (L : ℕ) (e : ℕ) (a : Fin L) : ℝ :=
  ((c.rt.getD (c.ri.getD e 0) []).getD a 0 : ℝ)

theorem route_dot (e : ℕ) (j : Fin m) :
    lineVec L m V j ∘ Fin.castSucc ⬝ᵥ c.route L e = c.rval L V e j := by
  rw [rval, dotZ_eq, sum_map_range_fin, dotProduct]
  push_cast
  rfl

theorem sum_filter_finRange (p : ℕ → Bool) (f : Fin m → ℝ) :
    (((List.finRange m).filter fun k : Fin m => p k).map f).sum =
      ∑ i : Fin m, if p i then f i else 0 := by
  rw [Fin.sum_univ_def]
  induction List.finRange m with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a <;> simp [h, ih]

/-- The lines on the route of an electron. -/
def lstF (c : RegCert) (L m : ℕ) (V : List (List ℤ)) (e : ℕ) : List (Fin m) :=
  (List.finRange m).filter fun k : Fin m =>
    !(Nat.beq (c.kind k) 3) && !(Nat.beq (c.coef L m V e k) 0)

theorem map_filter_finRange (p : ℕ → Bool) :
    ((List.finRange m).filter fun k : Fin m => p k).map Fin.val = (List.range m).filter p := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map]
  rfl

/-- The coefficient as a sum over all lines. -/
theorem coef_eq {e k : ℕ} (hk : k < m) : c.coef L m V e k =
    ((List.range m).map fun j => bif Nat.beq (c.kind j) 3 then 0 else
      bif Nat.beq (c.tgt m e j) k then (c.rval L V e j).natAbs ^ 2 else 0).sum := by
  rw [coef]
  by_cases h1 : k = c.rc.getD e 0
  · rw [← h1, Nat.beq_refl, Bool.cond_true]
  · rw [beq_eq_false h1, Bool.cond_false, sum_map_range_fin,
      sum_eq_single (⟨k, hk⟩ : Fin m) (fun j _ hj => ?_) fun h => absurd (mem_univ _) h]
    · change _ = bif Nat.beq (c.kind k) 3 then 0 else _
      rw [tgt]
      cases Nat.beq (c.kind k) 3 <;> cases c.dom m k (c.rc.getD e 0)
      · rw [Bool.cond_false, Bool.cond_false, Nat.beq_refl]
        rfl
      · rw [Bool.cond_true, beq_eq_false (Ne.symm h1)]
        rfl
      · rfl
      · rfl
    · have h2 : c.tgt m e j ≠ k := by
        rw [tgt]
        cases c.dom m j (c.rc.getD e 0)
        · exact fun h => hj (Fin.ext h)
        · exact Ne.symm h1
      rw [beq_eq_false h2, Bool.cond_false, Bool.cond_self]

theorem dom_spec {j r : ℕ} (h : c.dom m j r = true) (g : c.Geo L m V bk) : r < m ∧ c.kind r = 2 ∧
    ∀ (hj : j < m) (hr : r < m), ∀ x ∈ c.region m, x ⟨j, hj⟩ ≤ x ⟨r, hr⟩ := by
  simp only [dom, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨Nat.le_of_ble_eq_true h1, ?_, fun hj hr x hx => ?_⟩
  · rcases h2 with h2 | h2
    · exact Nat.eq_of_beq_eq_true h2.2
    · exact (g.up r (any_beq h2.2)).2.1
  · rcases h2 with h2 | h2
    · exact ((hx ⟨j, hj⟩).2.1 (Nat.eq_of_beq_eq_true h2.1)).trans
        ((hx ⟨r, hr⟩).2.2.1 (Nat.eq_of_beq_eq_true h2.2)).le
    · exact (hx ⟨r, hr⟩).2.2.2 (any_beq h2.2) ⟨j, hj⟩ (Nat.eq_of_beq_eq_true h2.1)

theorem Geo.route_le (g : c.Geo L m V bk) {x : Fin m → ℝ} (hx : x ∈ c.region m) (e : ℕ) :
    ∑ j ∈ (elec m bk)ᶜ, (lineVec L m V j ∘ Fin.castSucc ⬝ᵥ c.route L e) ^ 2 * x j ≤
      ((c.lstF L m V e).map fun j : Fin m => (c.coef L m V e j : ℝ) * x j).sum := by
  have hE (j : Fin m) : j ∈ (elec m bk)ᶜ ↔ c.kind j ≠ 3 := by
    rw [mem_compl, elec, mem_filter, Ne, g.kd3 j j.2]
    simp
  have h1 (j : Fin m) (hj : c.kind j ≠ 3) : ∃ k : Fin m, (k : ℕ) = c.tgt m e j ∧ c.kind k ≠ 3 ∧
      x j ≤ x k := by
    by_cases h2 : c.dom m j (c.rc.getD e 0) = true
    · obtain ⟨h3, h4, h5⟩ := dom_spec h2 g
      refine ⟨⟨_, h3⟩, by rw [tgt, h2, Bool.cond_true], ?_, h5 j.2 h3 x hx⟩
      change c.kind (c.rc.getD e 0) ≠ 3
      omega
    · exact ⟨j, by rw [tgt, Bool.eq_false_iff.2 h2, Bool.cond_false], hj, le_rfl⟩
  have h1' (j : Fin m) : ∃ k : Fin m, c.kind j ≠ 3 → (k : ℕ) = c.tgt m e j ∧ c.kind k ≠ 3 ∧
      x j ≤ x k := by
    by_cases hj : c.kind j ≠ 3
    · obtain ⟨k, hk⟩ := h1 j hj
      exact ⟨k, fun _ => hk⟩
    · exact ⟨j, fun h => absurd h hj⟩
  choose T hT using h1'
  have h2 (j : Fin m) : (lineVec L m V j ∘ Fin.castSucc ⬝ᵥ c.route L e) ^ 2 =
      (((c.rval L V e j).natAbs ^ 2 : ℕ) : ℝ) := by
    rw [route_dot]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have h3 (k : Fin m) : (c.coef L m V e k : ℝ) =
      ∑ j ∈ (elec m bk)ᶜ with T j = k, (((c.rval L V e j).natAbs ^ 2 : ℕ) : ℝ) := by
    rw [coef_eq k.2, sum_map_range_fin, sum_filter]
    push_cast
    rw [← sum_subset (subset_univ (elec m bk)ᶜ) fun j _ hj => ?_]
    · refine sum_congr rfl fun j hj => ?_
      have h4 := (hE j).1 hj
      rw [beq_eq_false h4, Bool.cond_false, ← (hT j h4).1]
      by_cases h5 : T j = k
      · rw [h5, Nat.beq_refl, Bool.cond_true, ite_eq_left rfl]
        push_cast
        rfl
      · rw [beq_eq_false fun h => h5 (Fin.ext h), Bool.cond_false, ite_eq_right h5, Nat.cast_zero]
    · have h4 : c.kind j = 3 := by
        by_contra h
        exact hj ((hE j).2 h)
      rw [h4, Nat.beq_refl, Bool.cond_true, Nat.cast_zero]
  have h5 (k : Fin m) (hk : c.kind k = 3) : (c.coef L m V e k : ℝ) = 0 := by
    rw [h3, filter_eq_empty_iff.2 fun j hj h => ?_, sum_empty]
    exact (hT j ((hE j).1 hj)).2.1 (h ▸ hk)
  calc _ ≤ ∑ j ∈ (elec m bk)ᶜ, (((c.rval L V e j).natAbs ^ 2 : ℕ) : ℝ) * x (T j) := by
        refine sum_le_sum fun j hj => ?_
        rw [h2]
        exact mul_le_mul_of_nonneg_left (hT j ((hE j).1 hj)).2.2 (Nat.cast_nonneg _)
    _ = ∑ k : Fin m, (c.coef L m V e k : ℝ) * x k := by
        rw [← sum_fiberwise (elec m bk)ᶜ T]
        refine sum_congr rfl fun k _ => ?_
        rw [h3, sum_mul]
        exact sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]
    _ ≤ _ := by
        rw [lstF, sum_filter_finRange fun k =>
          !(Nat.beq (c.kind k) 3) && !(Nat.beq (c.coef L m V e k) 0)]
        refine sum_le_sum fun k _ => ?_
        by_cases h6 : c.kind k = 3
        · rw [h5 k h6, zero_mul]
          split_ifs <;> simp
        · by_cases h7 : c.coef L m V e k = 0
          · rw [h7, Nat.cast_zero, zero_mul]
            split_ifs <;> simp
          · rw [beq_eq_false h6, beq_eq_false h7]
            simp

/-! ### The bound for one region -/

theorem mem_els {i : ℕ} : i ∈ c.els m ↔ i < m ∧ c.kind i = 3 := by
  rw [els, List.mem_filter, List.mem_range]
  exact and_congr_right fun _ => ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; rfl⟩

/-- The electrons as a list. -/
def elsF (c : RegCert) (m : ℕ) : List (Fin m) :=
  (List.finRange m).filter fun e : Fin m => Nat.beq (c.kind e) 3

/-- What the check says about the exponent of an electron. -/
theorem elt_spec (hd : 0 < c.dn Dd) (hq : 0 < 2 * c.rt.length * ci) {e : ℕ}
    (he : c.eltOk L m h Dn Dd e = true) {a : ℝ} (ha : a = c.ex L m h Dn Dd e) :
    0 < a ∧ a / 2 = ((c.elt L m V h ci Dn Dd e).2.2.1 : ℝ) / c.dn Dd ∧
      ((2 * c.rt.length * ci : ℕ) : ℝ) ^ a * Real.Gamma a ≤
        ofUnit (c.elt L m V h ci Dn Dd e).1 ∧
      ((2 * c.rt.length * ci * c.coefSum L m V e : ℕ) : ℝ) ^ (a / 2) *
        (Real.Gamma (a / 2) / 2) ≤ ofUnit (c.elt L m V h ci Dn Dd e).2.1 := by
  simp only [eltOk, Bool.and_eq_true, Option.isSome_iff_exists] at he
  obtain ⟨⟨v, hv⟩, w, hw⟩ := he
  obtain ⟨-, h1⟩ := Gamma_le_gamUp hd hv
  obtain ⟨h2, h3⟩ := Gamma_le_gamUp hd hw
  have hd' : (0 : ℝ) < c.dn Dd := by exact_mod_cast hd
  set n := c.nP h Dd e - c.nQ L m Dn e with hn
  have h4 : a = ((2 * n : ℕ) : ℝ) / c.dn Dd := by
    have h5 : c.nP h Dd e = c.nQ L m Dn e + n := by omega
    rw [ha, ex, h5]
    push_cast
    ring
  have h5 : a / 2 = (n : ℝ) / c.dn Dd := by
    rw [h4]
    push_cast
    ring
  have h6 : (0 : ℝ) < n := by exact_mod_cast h2
  have h7 : 0 < a / 2 := by rw [h5]; positivity
  refine ⟨by linarith, h5, ?_, ?_⟩
  · refine (mul_le_mulUp (Real.Gamma_pos_of_pos (by linarith)).le (v := powUp (c.dn Dd)
      (2 * c.rt.length * ci) (2 * n)) (w := v) ?_ ?_).trans_eq ?_
    · rw [h4]
      exact rpow_le_powUp hd hq _
    · rw [h4]
      exact h1
    · simp only [elt, ← hn, hv, Option.getD_some]
  · refine (mul_le_mulUp (div_pos (Real.Gamma_pos_of_pos h7) two_pos).le (v := powUp (c.dn Dd)
      (2 * c.rt.length * ci * c.coefSum L m V e) n) (w := w / 2 + 1) ?_ ?_).trans_eq ?_
    · rw [h5]
      exact rpow_le_powUp hd (Nat.mul_pos hq (Nat.succ_pos _)) _
    · rw [h5]
      refine (div_le_div_of_nonneg_right h3 two_pos.le).trans ?_
      rw [ofUnit, ofUnit, div_right_comm]
      refine div_le_div_of_nonneg_right ?_ unit_pos.le
      exact_mod_cast lt_div_add_one w (b := 2) two_pos
    · simp only [elt, ← hn, hw, Option.getD_some]

/-- The power `θ` of `1 / t` is allowed: `θ` is at most the sum of the exponents of the lines with
the constant `t`. -/
def PowLe (c : RegCert) (L m : ℕ) (h : ℕ → ℕ) (Dn Dd : ℕ) (θ : ℝ) : Prop :=
  θ * c.dn Dd + ((((List.range m).map fun i =>
    bif Nat.beq (c.kind i) 0 then 2 * c.nQ L m Dn i else 0).sum : ℕ) : ℝ) ≤
      (((List.range m).map fun i => bif Nat.beq (c.kind i) 0 then 2 * c.nP h Dd i else 0).sum : ℕ)

theorem powLe_of_powOk (hp : c.powOk L m h Dn Dd pw = true) : c.PowLe L m h Dn Dd pw := by
  have h1 := Nat.le_of_ble_eq_true hp
  rw [PowLe]
  exact_mod_cast h1

theorem Geo.prod_one_le (g : c.Geo L m V bk) (hd : 0 < c.dn Dd) {θ : ℝ}
    (hp : c.PowLe L m h Dn Dd θ) {t : ℝ} (ht : 1 ≤ t) {b : Fin m → ℝ}
    (hb : ∀ i : Fin m, c.ex L m h Dn Dd i ≤ b i) :
    ∏ i ∈ (elec m bk)ᶜ, one (fun i : Fin m => wgt t (c.kind i)) i (b i) ≤
      ENNReal.ofReal (t ^ (-θ)) * ∏ i ∈ (elec m bk)ᶜ, kindVal (c.kind i) (b i) := by
  have ht0 : 0 < t := by linarith
  have hd' : (0 : ℝ) < c.dn Dd := by exact_mod_cast hd
  have hE (j : Fin m) : j ∈ (elec m bk)ᶜ ↔ c.kind j ≠ 3 := by
    rw [mem_compl, elec, mem_filter, Ne, g.kd3 j j.2]
    simp
  let s : Fin m → ℝ := fun i => if c.kind i = 0 then t ^ (-c.ex L m h Dn Dd i) else 1
  have hs (i : Fin m) : 0 < s i := by
    simp only [s]
    split_ifs
    · positivity
    · exact one_pos
  have h1 : ∏ i ∈ (elec m bk)ᶜ, s i ≤ t ^ (-θ) := by
    have h2 (i : Fin m) : s i = t ^ (if c.kind i = 0 then -c.ex L m h Dn Dd i else 0) := by
      simp only [s]
      split_ifs <;> simp
    have h3 : ∏ i ∈ (elec m bk)ᶜ, s i = ∏ i, s i := prod_subset (subset_univ _) fun i _ hi => by
      have h4 : c.kind i = 3 := by
        by_contra h
        exact hi ((hE i).2 h)
      simp [s, h4]
    rw [h3, prod_congr rfl fun i _ => h2 i, ← Real.rpow_sum_of_pos ht0]
    refine Real.rpow_le_rpow_of_exponent_le ht ?_
    rw [PowLe, sum_map_range_fin, sum_map_range_fin] at hp
    have h5 (f : ℕ → ℕ) (i : Fin m) : ((bif Nat.beq (c.kind i) 0 then f i else 0 : ℕ) : ℝ) =
        if c.kind i = 0 then (f i : ℝ) else 0 := by
      by_cases h6 : c.kind i = 0
      · simp [h6]
      · simp [h6, beq_eq_false h6]
    have h7 : θ * c.dn Dd + ∑ i : Fin m, (if c.kind i = 0 then
        ((2 * c.nQ L m Dn i : ℕ) : ℝ) else 0) ≤
          ∑ i : Fin m, if c.kind i = 0 then ((2 * c.nP h Dd i : ℕ) : ℝ) else 0 := by
      rw [Nat.cast_sum, Nat.cast_sum, sum_congr rfl fun i _ => h5 (fun i => 2 * c.nQ L m Dn i) i,
        sum_congr rfl fun i _ => h5 (fun i => 2 * c.nP h Dd i) i] at hp
      exact hp
    have h9 : ∑ i : Fin m, (if c.kind i = 0 then -c.ex L m h Dn Dd i else 0) =
        ((∑ i : Fin m, (if c.kind i = 0 then ((2 * c.nQ L m Dn i : ℕ) : ℝ) else 0)) -
          ∑ i : Fin m, if c.kind i = 0 then ((2 * c.nP h Dd i : ℕ) : ℝ) else 0) / c.dn Dd := by
      rw [← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [ex]
        ring
      · simp
    rw [h9, div_le_iff₀ hd']
    linarith
  calc _ ≤ ∏ i ∈ (elec m bk)ᶜ, ENNReal.ofReal (s i) * kindVal (c.kind i) (b i) :=
        prod_le_prod fun i hi => one_wgt_le ht (fun i : Fin m => c.kind i) i ((hE i).1 hi)
          (g.kd i i.2) (hb i)
    _ ≤ _ := by
        rw [prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg fun i _ => (hs i).le]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h1) _

theorem rpow_mul_le_facUp {Dn Dd u v : ℕ} (hDd : 0 < Dd) (h0 : 0 < u) (hu : u ≤ unit) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ ofUnit v) :
    ofUnit u ^ ((Dn : ℝ) / Dd) * x ≤ ofUnit (facUp Dn Dd u v) := by
  have hd : (0 : ℝ) < Dd := by exact_mod_cast hDd
  by_cases h : u = unit
  · rw [facUp, h, Nat.beq_refl, Bool.cond_true, ofUnit_unit, Real.one_rpow, one_mul]
    exact hx
  rw [facUp, beq_eq_false h, Bool.cond_false]
  refine mul_le_mulUp hx0 ?_ hx
  have hU := unit_pos
  have hu0 : 0 < ofUnit u := div_pos (by exact_mod_cast h0) hU
  have hu1 : ofUnit u ≤ 1 := (div_le_one hU).2 (by exact_mod_cast hu)
  have h1 : (Dn : ℝ) / Dd = (Dn / Dd : ℕ) + ((Dn % Dd : ℕ) : ℝ) / Dd := by
    have h2 : (Dn : ℝ) = Dd * (Dn / Dd : ℕ) + (Dn % Dd : ℕ) := by
      exact_mod_cast (Nat.div_add_mod Dn Dd).symm
    rw [h2, add_div, mul_div_cancel_left₀ _ hd.ne']
  have h2 : ofUnit u ^ (((Dn % Dd : ℕ) : ℝ) / Dd) ≤
      1 + ((Dn % Dd : ℕ) : ℝ) / Dd * (ofUnit u - 1) := by
    have h4 := rpow_one_add_le_one_add_mul_self (s := ofUnit u - 1) (by linarith)
      (p := ((Dn % Dd : ℕ) : ℝ) / Dd) (by positivity) (by
        rw [div_le_one hd]
        exact_mod_cast (Nat.mod_lt Dn hDd).le)
    rwa [add_sub_cancel] at h4
  rw [h1, Real.rpow_add hu0, Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg hu0.le _)).trans ?_
  have h3 := lt_div_add_one (u ^ (Dn / Dd) * (Dd * unit - Dn % Dd * (unit - u)))
    (b := unit ^ (Dn / Dd) * Dd) (Nat.mul_pos (Nat.pow_pos (by norm_num [unit])) hDd)
  rw [ofUnit, ofUnit, le_div_iff₀ hU]
  refine le_trans (le_of_eq ?_) h3
  have h5 : Dn % Dd * (unit - u) ≤ Dd * unit :=
    Nat.mul_le_mul (Nat.mod_lt Dn hDd).le (Nat.sub_le _ _)
  push_cast [Nat.cast_sub h5, Nat.cast_sub hu]
  rw [div_pow]
  field_simp
  ring

theorem meanFac_pos_le (L : ℕ) (uv : List (ℕ × ℕ)) :
    0 < meanFac L uv ∧ meanFac L uv ≤ unit := by
  rw [meanFac]
  cases h : (uv.all fun e => baseIncr L e.2) && (keysIncr uv && (rootOk uv
    (rootFind (wSum uv) (wSum uv ^ wSum uv) (selfPow uv * unit ^ wSum uv) 20 0 + 1) &&
      Nat.blt (rootFind (wSum uv) (wSum uv ^ wSum uv) (selfPow uv * unit ^ wSum uv) 20 0 + 1) unit))
  · exact ⟨by norm_num [unit], le_rfl⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨Nat.succ_pos _, (Nat.le_of_ble_eq_true h.2.2.2).trans' (Nat.le_succ _)⟩

theorem keysIncr_pairwise : ∀ {l : List (ℕ × ℕ)}, keysIncr l = true →
    l.Pairwise fun e e' => e.2 < e'.2
  | [], _ => .nil
  | [e], _ => List.pairwise_singleton _ _
  | e :: e' :: l, h => by
    rw [keysIncr, Bool.and_eq_true] at h
    have h1 := keysIncr_pairwise h.2
    have h2 : e.2 < e'.2 := Nat.le_of_ble_eq_true h.1
    refine List.pairwise_cons.2 ⟨fun a ha => ?_, h1⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h2
    · exact h2.trans ((List.pairwise_cons.1 h1).1 a ha)

theorem eq_of_dgt : ∀ L a b : ℕ, a < 16 ^ L → b < 16 ^ L → (∀ j < L, dgt a j = dgt b j) → a = b
  | 0, a, b, ha, hb, _ => by omega
  | L + 1, a, b, ha, hb, h => by
    rw [pow_succ] at ha hb
    have h1 := h 0 (Nat.succ_pos _)
    have h2 := eq_of_dgt L (a / 16) (b / 16) (Nat.div_lt_of_lt_mul (by omega))
      (Nat.div_lt_of_lt_mul (by omega)) fun j hj => by
        have h3 := h (j + 1) (by omega)
        rwa [QED.Algebra.CompactCert.dgt_succ, QED.Algebra.CompactCert.dgt_succ] at h3
    rw [QED.Algebra.CompactCert.dgt_zero, QED.Algebra.CompactCert.dgt_zero] at h1
    omega

theorem strictMono_unpack {N L b : ℕ} (hN : 0 < N) (h : ∀ j < L, dgt b j < N)
    (hb : baseIncr L b = true) : StrictMono (unpack N L b hN) := by
  simp only [baseIncr, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hb
  replace hb := hb.2
  have h1 (j : ℕ) : ∀ i < j, j < L → dgt b i < dgt b j := by
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi hj
      have h2 : dgt b j < dgt b (j + 1) := by
        refine Nat.le_of_ble_eq_true ((hb (j + 1) hj).resolve_left fun h => ?_)
        exact Nat.succ_ne_zero _ (Nat.eq_of_beq_eq_true h)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h3 | rfl
      · exact (ih i h3 (by omega)).trans h2
      · exact h2
  intro i j hij
  change dgt b i % N < dgt b j % N
  rw [Nat.mod_eq_of_lt (h i i.2), Nat.mod_eq_of_lt (h j j.2)]
  exact h1 j i hij j.2

theorem selfPow_eq (hN : 0 < m) : ∀ uv : List (ℕ × ℕ), selfPow uv =
    ((uv.map fun e => (e.1, unpack m L e.2 hN)).map fun e => e.1 ^ e.1).prod
  | [] => rfl
  | e :: l => by
    rw [selfPow, selfPow_eq hN l]
    rfl

/-- **The determinant and the weights**, with any number `u` for the factor. -/
theorem Geo.prod_rpow_le_of (g : c.Geo L m V bk) (hm : 0 < m)
    (h1 : ∀ e ∈ c.uv, baseIncr L e.2 = true) (h2 : c.uv.Pairwise fun e e' => e.2 < e'.2) {u : ℕ}
    (h3 : selfPow c.uv * unit ^ wSum c.uv ≤ u ^ wSum c.uv * wSum c.uv ^ wSum c.uv)
    {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) :
    let l := c.uv.map fun e => (e.1, unpack m L e.2 hm)
    ∏ i, x i ^ ((LineCone.cover l i : ℝ) / (l.map Prod.fst).sum) ≤ ofUnit u *
      (∑ i, x i • vecMulVec (loopVec (lineVec L m V i)) (loopVec (lineVec L m V i))).det := by
  intro l
  have hl : ∀ e ∈ l, 1 ≤ (of fun k => loopVec (lineVec L m V (e.2 k))).det ^ 2 := fun e he => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact (isBase_of_basOk hm (g.uv e' he')).1
  have h0 : wSum c.uv = (l.map Prod.fst).sum := wSum_eq (L := L) hm c.uv
  have hl0 : 0 < (l.map Prod.fst).sum := h0 ▸ g.wt
  refine prod_rpow_le_mul_det (fun i => loopVec (lineVec L m V i)) hx hl (fun e he => ?_) ?_
    hl0 (ofUnit_nonneg _) ?_
  · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact strictMono_unpack hm (isBase_of_basOk hm (g.uv e' he')).2 (h1 e' he')
  · rw [List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine h2.imp_of_mem fun {e e'} he he' h5 h6 => ?_
    have h7 := (isBase_of_basOk hm (g.uv e he)).2
    have h8 := (isBase_of_basOk hm (g.uv e' he')).2
    have h9 := h1 e he
    have h10 := h1 e' he'
    simp only [baseIncr, Bool.and_eq_true] at h9 h10
    refine h5.ne (eq_of_dgt L _ _ (Nat.le_of_ble_eq_true h9.1) (Nat.le_of_ble_eq_true h10.1)
      fun j hj => ?_)
    have h11 := congrArg Fin.val (congrFun h6 ⟨j, hj⟩)
    change dgt e.2 j % m = dgt e'.2 j % m at h11
    rwa [Nat.mod_eq_of_lt (h7 j hj), Nat.mod_eq_of_lt (h8 j hj)] at h11
  · have h4 : (selfPow c.uv : ℝ) * (unit : ℝ) ^ wSum c.uv ≤
        (u : ℝ) ^ wSum c.uv * (wSum c.uv : ℝ) ^ wSum c.uv := by
      exact_mod_cast h3
    rw [← selfPow_eq hm, ← h0, ofUnit, div_pow, div_mul_eq_mul_div,
      le_div_iff₀ (pow_pos unit_pos _)]
    exact h4

/-- **The determinant and the weights** of the certificate. -/
theorem Geo.prod_rpow_le (g : c.Geo L m V bk) (hm : 0 < m) {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) :
    let l := c.uv.map fun e => (e.1, unpack m L e.2 hm)
    ∏ i, x i ^ ((LineCone.cover l i : ℝ) / (l.map Prod.fst).sum) ≤ ofUnit (meanFac L c.uv) *
      (∑ i, x i • vecMulVec (loopVec (lineVec L m V i)) (loopVec (lineVec L m V i))).det := by
  intro l
  have hl : ∀ e ∈ l, 1 ≤ (of fun k => loopVec (lineVec L m V (e.2 k))).det ^ 2 := fun e he => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact (isBase_of_basOk hm (g.uv e' he')).1
  have h0 : wSum c.uv = (l.map Prod.fst).sum := wSum_eq (L := L) hm c.uv
  have hl0 : 0 < (l.map Prod.fst).sum := h0 ▸ g.wt
  rw [meanFac]
  set u := rootFind (wSum c.uv) (wSum c.uv ^ wSum c.uv) (selfPow c.uv * unit ^ wSum c.uv) 20 0 + 1
  cases h : (c.uv.all fun e => baseIncr L e.2) && (keysIncr c.uv && (rootOk c.uv u &&
    Nat.blt u unit))
  · rw [Bool.cond_false, ofUnit_unit, one_mul]
    exact prod_rpow_le_det (fun i => loopVec (lineVec L m V i)) hx hl hl0
  · rw [Bool.cond_true]
    simp only [Bool.and_eq_true, List.all_eq_true, rootOk] at h
    exact g.prod_rpow_le_of hm h.1 (keysIncr_pairwise h.2.1) (Nat.le_of_ble_eq_true h.2.2.1.1) hx

/-- **The integral over one region is at most the finite sum**, with a number `C` for the bound of
the determinant by the bases. -/
theorem region_le_total (g : c.Geo L m V bk) (hext : extOk L m V bk = true) (hDd : 0 < Dd)
    (hci : 0 < ci) {θ : ℝ} (hp : c.PowLe L m h Dn Dd θ) (hm : 0 < m) {C : ℝ} (hC : 0 < C)
    (hCl : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) →
      ∏ i, x i ^ ((LineCone.cover (c.uv.map fun e => (e.1, unpack m L e.2 hm)) i : ℝ) /
        ((c.uv.map fun e => (e.1, unpack m L e.2 hm)).map Prod.fst).sum) ≤
          C * (∑ i, x i • vecMulVec (loopVec (lineVec L m V i)) (loopVec (lineVec L m V i))).det)
    (hel : ∀ e : Fin m, c.kind e = 3 → 0 < c.ex L m h Dn Dd e) {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ x, (c.region m).indicator (fun x => ENNReal.ofReal
      (dens L m V bk h (1 / ci) ((Dn : ℝ) / Dd) t x)) x ≤
        ENNReal.ofReal (C ^ ((Dn : ℝ) / Dd)) * (ENNReal.ofReal (t ^ (-θ)) *
          total (fun i : Fin m => kindVal (c.kind i)) (elec m bk)ᶜ
            (elA (1 / ci / (c.rt.length : ℕ)) fun i : Fin m => c.ex L m h Dn Dd i)
            (elB (1 / ci / (c.rt.length : ℕ)) (fun i : Fin m => c.ex L m h Dn Dd i) fun e : Fin m =>
              ((c.lstF L m V e).map fun j : Fin m => (c.coef L m V e j : ℝ)).sum)
            (fun e : Fin m => c.ex L m h Dn Dd e / 2) (fun e : Fin m => c.lstF L m V e) (c.elsF m)
            fun i : Fin m => c.ex L m h Dn Dd i) := by
  have hd : 0 < c.dn Dd := by
    have := g.wt
    rw [dn]
    positivity
  have hrt : (0 : ℝ) < c.rt.length := by exact_mod_cast g.rt
  have hci' : (0 : ℝ) < ci := by exact_mod_cast hci
  have hE (j : Fin m) : j ∈ elec m bk ↔ c.kind j = 3 := by
    rw [elec, mem_filter, g.kd3 j j.2]
    simp
  simp only [extOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hext
  let a : Fin m → ℝ := fun i => c.ex L m h Dn Dd i
  let l := c.uv.map fun e => (e.1, unpack m L e.2 hm)
  have hexpo : expo (fun i : Fin m => (h i : ℝ) / 2) ((Dn : ℝ) / Dd) l (c.kpow m Dd) = a :=
    funext fun i => g.expo_eq hDd i
  have hlE : c.elsF m = (List.finRange m).filter fun e : Fin m => Nat.beq (c.kind e) 3 := rfl
  have hmem (e : Fin m) : e ∈ c.elsF m ↔ e ∈ elec m bk := by
    rw [hlE, List.mem_filter, hE]
    exact ⟨fun h => Nat.eq_of_beq_eq_true h.2, fun h => ⟨List.mem_finRange e, by rw [h]; rfl⟩⟩
  have hcard : ((elec m bk).image fun e : Fin m => c.route L e).card ≤ c.rt.length := by
    let f : ℕ → Fin L → ℝ := fun i a => ((c.rt.getD i []).getD a 0 : ℝ)
    refine (card_le_card (t := (range c.rt.length).image f) fun y hy => ?_).trans
      (card_image_le.trans (card_range _).le)
    obtain ⟨e, he, rfl⟩ := mem_image.1 hy
    exact mem_image.2 ⟨_, mem_range.2 (g.ri e e.2 ((hE e).1 he)).1, rfl⟩
  have hmain := lintegral_region_le (u := lineVec L m V) (E := elec m bk)
    (fun i hi => by
      have h1 := hext i i.2
      rw [beq_eq_false fun h => hi (mem_filter.2 ⟨mem_univ _, h⟩), Bool.cond_false] at h1
      rw [lineVec, Fin.val_last, h1, Int.cast_zero])
    (fun i hi => by
      have h1 := hext i i.2
      rw [(mem_filter.1 hi).2, Nat.beq_refl, Bool.cond_true] at h1
      rw [lineVec, Fin.val_last, h1, Int.cast_one])
    (y := fun e : Fin m => c.route L e)
    (fun e he i hi => by
      rw [route_dot]
      exact ((g.ri e e.2 ((hE e).1 he)).2.2 i i.2 ((hE i).1 hi)).imp (fun h => by rw [h]; simp)
        fun h => by rw [h]; simp)
    (fun e he => by rw [route_dot, (g.ri e e.2 ((hE e).1 he)).2.1, Int.cast_one])
    hcard g.rt (l := l)
    (fun e he => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact (isBase_of_basOk hm (g.uv e' he')).1)
    (by rw [← wSum_eq (L := L) hm c.uv]; exact g.wt)
    (C := C) hC (fun x hx => hCl x hx)
    (ν := fun i : Fin m => (h i : ℝ) / 2) (κ := c.kpow m Dd)
    (τ := fun i : Fin m => if bk.getD i 0 = 0 then t else 0) (D := (Dn : ℝ) / Dd) (c₀ := 1 / ci)
    (by positivity) (by positivity) (R := c.region m) (fun x hx i => (hx i).1)
    (fun x hx => g.one_le_prod hx) (w := fun i : Fin m => wgt t (c.kind i))
    (fun i => measurable_wgt t _)
    (fun x hx i hi => by
      have h3 : c.kind i ≠ 3 := fun h => hi ((hE i).2 h)
      have h4 := g.kd i i.2
      by_cases h0 : c.kind i = 0
      · rw [ite_eq_left ((g.kd0 i i.2).1 h0), wgt, ite_eq_left h0]
      · rw [ite_eq_right (mt (g.kd0 i i.2).2 h0), zero_mul, neg_zero, Real.exp_zero,
          ENNReal.ofReal_one, wgt, ite_eq_right h0]
        by_cases h1 : c.kind i = 1
        · rw [ite_eq_left h1, Set.indicator_of_mem (Set.mem_Iic.2 ((hx i).2.1 h1))]
          rfl
        · have h2 : c.kind i = 2 := by omega
          rw [ite_eq_right h1, ite_eq_left h2,
            Set.indicator_of_mem (Set.mem_Ioi.2 ((hx i).2.2.1 h2))]
          rfl)
    (K := fun e : Fin m => c.lstF L m V e)
    (fun e j hj => by
      rw [lstF, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hj
      rw [hE]
      exact Nat.ne_of_beq_eq_false hj.2.1)
    (c := fun e j => (c.coef L m V e j : ℝ)) (fun e j => Nat.cast_nonneg _)
    (fun x hx e _ => g.route_le hx e)
    (fun e he => by rw [hexpo]; exact hel e ((hE e).1 he)) (lE := c.elsF m)
    ((List.nodup_finRange m).filter _) hmem
  rw [hexpo] at hmain
  refine le_trans (le_of_eq ?_) (hmain.trans (mul_le_mul_right (total_le_mul (a := a)
    (fun b hb => g.prod_one_le hd hp ht hb) (c.elsF m) a (fun e he => ?_) fun i => le_rfl) _))
  · rfl
  · exact (half_pos (hel e ((hE e).1 ((hmem e).1 he)))).le

/-- **The bound for the integral over one region.** -/
theorem region_le (hc : c.geoOk L m V bk = true) (hext : extOk L m V bk = true) (hDd : 0 < Dd)
    (hci : 0 < ci) {v : ℕ} (hv : c.val L m V h ci Dn Dd pw = some v) {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ x, (c.region m).indicator (fun x => ENNReal.ofReal
      (dens L m V bk h (1 / ci) ((Dn : ℝ) / Dd) t x)) x ≤
        ENNReal.ofReal (t ^ (-(pw : ℝ))) * ENNReal.ofReal (ofUnit v) := by
  have g := Geo.of_check hc
  have hm := Nat.zero_lt_of_lt g.j0
  have hd : 0 < c.dn Dd := by
    have := g.wt
    rw [dn]
    positivity
  have hq : 0 < 2 * c.rt.length * ci := by
    have := g.rt
    positivity
  have hrt : (0 : ℝ) < c.rt.length := by exact_mod_cast g.rt
  have hci' : (0 : ℝ) < ci := by exact_mod_cast hci
  have hE (j : Fin m) : j ∈ elec m bk ↔ c.kind j = 3 := by
    rw [elec, mem_filter, g.kd3 j j.2]
    simp
  rw [val] at hv
  by_cases hck : ((c.els m).all (c.eltOk L m h Dn Dd) && c.powOk L m h Dn Dd pw) = true
  swap
  · rw [Bool.eq_false_iff.2 hck] at hv
    simp at hv
  rw [hck, Bool.cond_true] at hv
  rw [Bool.and_eq_true, List.all_eq_true] at hck
  obtain ⟨hel, hp⟩ := hck
  let a : Fin m → ℝ := fun i => c.ex L m h Dn Dd i
  have hsp (e : Fin m) (he : c.kind e = 3) := elt_spec (V := V) hd hq
    (hel e (mem_els.2 ⟨e.2, he⟩)) (a := a e) rfl
  have hlE : c.elsF m = (List.finRange m).filter fun e : Fin m => Nat.beq (c.kind e) 3 := rfl
  have hmem (e : Fin m) : e ∈ c.elsF m ↔ e ∈ elec m bk := by
    rw [hlE, List.mem_filter, hE]
    exact ⟨fun h => Nat.eq_of_beq_eq_true h.2, fun h => ⟨List.mem_finRange e, by rw [h]; rfl⟩⟩
  have hc₀ : (2 : ℝ) / (1 / ci / (c.rt.length : ℕ)) = ((2 * c.rt.length * ci : ℕ) : ℝ) := by
    push_cast
    field_simp
  have hC0 : 0 < ofUnit (meanFac L c.uv) :=
    div_pos (by exact_mod_cast (meanFac_pos_le L c.uv).1) unit_pos
  obtain ⟨v₀, hv₀, rfl⟩ := Option.map_eq_some_iff.1 hv
  have hfin : ENNReal.ofReal (ofUnit (meanFac L c.uv) ^ ((Dn : ℝ) / Dd)) *
      (ENNReal.ofReal (t ^ (-(pw : ℝ))) * ENNReal.ofReal (ofUnit v₀)) ≤
        ENNReal.ofReal (t ^ (-(pw : ℝ))) *
          ENNReal.ofReal (ofUnit (facUp Dn Dd (meanFac L c.uv) v₀)) := by
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hC0.le _)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (rpow_mul_le_facUp hDd
      (meanFac_pos_le L c.uv).1 (meanFac_pos_le L c.uv).2 (ofUnit_nonneg _) le_rfl)) _
  have hmain := region_le_total g hext hDd hci (powLe_of_powOk hp) hm hC0
    (fun x hx => g.prod_rpow_le hm hx) (fun e he => (hsp e he).1) ht
  refine hmain.trans ((mul_le_mul_right ?_ _).trans hfin)
  refine mul_le_mul_right (total_le_totUp hd (k := fun i : Fin m => c.kind i)
    (fun i hi => (hE i).1 (by simpa using hi)) (d := fun e : Fin m => c.elt L m V h ci Dn Dd e)
    (fun e he => ?_) (fun e he => ?_) (fun e he => (hsp e he).2.1)
    (fun e => map_filter_finRange _) (c.elsF m) a ((List.range m).map (c.row L m h Dn Dd)) v₀
    (fun e he => (hE e).1 ((hmem e).1 he)) (by simp) (fun i => ?_) ?_) _
  · rw [elA, hc₀]
    exact ENNReal.ofReal_le_ofReal (hsp e he).2.2.1
  · have h1 := (hsp e he).1
    have h2 : (0 : ℝ) ≤ ((c.lstF L m V e).map fun j : Fin m => (c.coef L m V e j : ℝ)).sum :=
      List.sum_nonneg fun z hz => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
        exact Nat.cast_nonneg _
    have h3 : ((c.lstF L m V e).map fun j : Fin m => (c.coef L m V e j : ℝ)).sum ≤
        c.coefSum L m V e := by
      rw [coefSum, lst, ← map_filter_finRange, List.map_map]
      rw [Nat.cast_add, Nat.cast_list_sum, List.map_map, Nat.cast_one]
      exact le_add_of_nonneg_right zero_le_one
    rw [elB, hc₀, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (div_pos (Real.Gamma_pos_of_pos (half_pos h1)) two_pos).le)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hsp e he).2.2.2)
    rw [mul_right_comm, ← Real.mul_rpow (Nat.cast_nonneg _) h2]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (mul_nonneg (Nat.cast_nonneg _) h2) ?_ (half_pos h1).le)
      (div_pos (Real.Gamma_pos_of_pos (half_pos h1)) two_pos).le
    rw [Nat.cast_mul (2 * c.rt.length * ci)]
    exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  · have h1 : ((List.range m).map (c.row L m h Dn Dd)).getD i (0, 0, 0) = c.row L m h Dn Dd i := by
      rw [List.getD_eq_getElem?_getD]
      simp
    rw [h1]
    exact ⟨rfl, rfl⟩
  · rw [← hv₀, els, ← map_filter_finRange, List.map_map]
    rfl

end RegCert

/-! ### All regions -/

/-- Equality of lists of natural numbers. -/
def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: l' => Nat.beq a b && eqL l l'
  | _, _ => false

theorem eq_of_eqL : ∀ {l l' : List ℕ}, eqL l l' = true → l = l'
  | [], [], _ => rfl
  | a :: l, b :: l', h => by
    rw [eqL, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eq_of_eqL h.2]
  | [], _ :: _, h => by simp [eqL] at h
  | _ :: _, [], h => by simp [eqL] at h

/-- The lists of kinds: a photon can have the kind `1` or `2`. -/
def kinds : List ℕ → List (List ℕ)
  | [] => [[]]
  | k :: l => bif Nat.beq k 1 then (kinds l).map (1 :: ·) ++ (kinds l).map (2 :: ·) else
      (kinds l).map (k :: ·)

/-- **The check that the regions cover everything.** -/
def coverOk (bk : List ℕ) (cs : List RegCert) : Bool :=
  (kinds bk).all fun kv => cs.any fun c => eqL c.kd kv && c.up.all fun i =>
    cs.any fun c' => eqL c'.kd kv && (Nat.beq c'.j0 i &&
      c'.up.all fun j => Nat.beq j c.j0 || c.up.any (Nat.beq j))

theorem exists_kinds : ∀ (bk : List ℕ) (x : ℕ → ℝ), ∃ kv ∈ kinds bk, ∀ i < bk.length,
    (kv.getD i 0 = 1 → x i ≤ 1) ∧ (kv.getD i 0 = 2 → bk.getD i 0 = 2 ∨ 1 < x i)
  | [], x => ⟨[], by simp [kinds], by simp⟩
  | k :: l, x => by
    obtain ⟨kv, h1, h2⟩ := exists_kinds l fun i => x (i + 1)
    by_cases hk : k = 1
    · subst hk
      rcases le_or_gt (x 0) 1 with hx | hx
      · refine ⟨1 :: kv, by simp [kinds, h1], fun i hi => ?_⟩
        rcases i with _ | i
        · simpa using hx
        · simpa using h2 i (by simpa using hi)
      · refine ⟨2 :: kv, by simp [kinds, h1], fun i hi => ?_⟩
        rcases i with _ | i
        · simpa using hx
        · simpa using h2 i (by simpa using hi)
    · refine ⟨k :: kv, by simp [kinds, h1, beq_eq_false hk], fun i hi => ?_⟩
      rcases i with _ | i
      · simp only [List.getD_cons_zero]
        exact ⟨fun h => absurd h hk, fun h => .inl h⟩
      · simpa using h2 i (by simpa using hi)

theorem exists_region {m : ℕ} {bk : List ℕ} {cs : List RegCert}
    (hl : bk.length = m) (hbk : ∀ i < m, bk.getD i 0 ≠ 2) (h : coverOk bk cs = true)
    {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) :
    ∃ c ∈ cs, x ∈ c.region m := by
  let y : ℕ → ℝ := fun i => if hi : i < m then x ⟨i, hi⟩ else 0
  have hy (i : Fin m) : y i = x i := by simp [y]
  obtain ⟨kv, h1, h2⟩ := exists_kinds bk y
  have h3 : ∀ i : Fin m, (kv.getD i 0 = 1 → x i ≤ 1) ∧ (kv.getD i 0 = 2 → 1 < x i) := fun i => by
    have h4 := h2 i (by rw [hl]; exact i.2)
    rw [hy] at h4
    exact ⟨h4.1, fun h => (h4.2 h).resolve_left (hbk i i.2)⟩
  simp only [coverOk, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨c, hc, h5, h6⟩ := h kv h1
  have h5' := eq_of_eqL h5
  have key {c' : RegCert} (hk : c'.kd = kv) (h7 : ∀ i ∈ c'.up, y c'.j0 ≤ y i) :
      x ∈ c'.region m := fun i => by
    refine ⟨hx i, ?_, ?_, fun hi j hj => ?_⟩
    · rw [RegCert.kind, hk]
      exact (h3 i).1
    · rw [RegCert.kind, hk]
      exact (h3 i).2
    · have h8 := h7 i hi
      rwa [← hj, hy, hy] at h8
  obtain ⟨j, hj, h7⟩ := (insert c.j0 c.up.toFinset).exists_min_image y (insert_nonempty _ _)
  have h7' (i : ℕ) (hi : i = c.j0 ∨ i ∈ c.up) : y j ≤ y i := h7 i (by simpa using hi)
  rcases mem_insert.1 hj with rfl | hj
  · exact ⟨c, hc, key h5' fun i hi => h7' i (.inr hi)⟩
  · obtain ⟨c', hc', h8, h9, h10⟩ := h6 j (by simpa using hj)
    refine ⟨c', hc', key (eq_of_eqL h8) fun i hi => ?_⟩
    rw [Nat.eq_of_beq_eq_true h9]
    exact h7' i ((h10 i hi).imp Nat.eq_of_beq_eq_true fun h => RegCert.any_beq
      (List.any_eq_true.2 h))

/-- **The check of the regions**, which does not depend on the powers. -/
def geoAll (L m : ℕ) (V : List (List ℤ)) (bk : List ℕ) (cs : List RegCert) : Bool :=
  Nat.beq bk.length m && ((List.range m).all (fun i => !(Nat.beq (bk.getD i 0) 2)) &&
    (extOk L m V bk && (coverOk bk cs && cs.all (·.geoOk L m V bk))))

/-- **The number of the bound.** -/
def valAll (L m : ℕ) (V : List (List ℤ)) (cs : List RegCert) (h : ℕ → ℕ) (ci Dn Dd pw : ℕ) :
    Option ℕ := sumUp (cs.map fun c => c.val L m V h ci Dn Dd pw)

/-- **The bound for the integral over all parameters.** -/
theorem lintegral_orth_le {L m : ℕ} {V : List (List ℤ)} {bk : List ℕ} {cs : List RegCert}
    (hg : geoAll L m V bk cs = true) {h : ℕ → ℕ} {ci Dn Dd pw v : ℕ} (hci : 0 < ci) (hDd : 0 < Dd)
    (hv : valAll L m V cs h ci Dn Dd pw = some v) {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ x in orth (Fin m), ENNReal.ofReal (dens L m V bk h (1 / ci) ((Dn : ℝ) / Dd) t x) ≤
      ENNReal.ofReal (ofUnit v * t ^ (-(pw : ℝ))) := by
  simp only [geoAll, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  have h6 : ∀ x ∈ orth (Fin m), ∃ c ∈ cs, x ∈ c.region m := fun x hx =>
    exists_region (Nat.eq_of_beq_eq_true h1) (fun i hi => Nat.ne_of_beq_eq_false (h2 i hi)) h4
      (mem_orth.1 hx)
  set F : (Fin m → ℝ) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (dens L m V bk h (1 / ci) ((Dn : ℝ) / Dd) t x) with hF
  have h7 (cs' : List RegCert) (h8 : ∀ c ∈ cs', c ∈ cs) :
      ∫⁻ x in {x | ∃ c ∈ cs', x ∈ c.region m}, F x ≤
        (cs'.map fun c => ∫⁻ x, (c.region m).indicator F x).sum := by
    induction cs' with
    | nil => simp
    | cons c cs' ih =>
      have h9 : {x | ∃ c' ∈ c :: cs', x ∈ c'.region m} =
          c.region m ∪ {x | ∃ c' ∈ cs', x ∈ c'.region m} := by
        ext x
        simp
      rw [h9, List.map_cons, List.sum_cons]
      refine (lintegral_union_le _ _ _).trans (add_le_add ?_
        (ih fun c' hc' => h8 c' (List.mem_cons_of_mem _ hc')))
      rw [lintegral_indicator (c.measurableSet_region m)]
  refine (lintegral_mono_set h6).trans ((h7 cs fun _ => id).trans ?_)
  have ht0 : (0 : ℝ) ≤ t ^ (-(pw : ℝ)) := Real.rpow_nonneg (by linarith) _
  rw [mul_comm, ENNReal.ofReal_mul ht0]
  have h8 (cs' : List RegCert) (h9 : ∀ c ∈ cs', c ∈ cs) (v' : ℕ)
      (h10 : sumUp (cs'.map fun c => c.val L m V h ci Dn Dd pw) = some v') :
      (cs'.map fun c => ∫⁻ x, (c.region m).indicator F x).sum ≤
        ENNReal.ofReal (t ^ (-(pw : ℝ))) * ENNReal.ofReal (ofUnit v') := by
    induction cs' generalizing v' with
    | nil => simp
    | cons c cs' ih =>
      simp only [List.map_cons, sumUp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h10
      obtain ⟨w, h11, z, h12, rfl⟩ := h10
      rw [List.map_cons, List.sum_cons, ofUnit_add,
        ENNReal.ofReal_add (ofUnit_nonneg w) (ofUnit_nonneg z), mul_add]
      exact add_le_add (RegCert.region_le (h5 c (h9 c List.mem_cons_self)) h3 hDd hci h11 ht)
        (ih (fun c' hc' => h9 c' (List.mem_cons_of_mem _ hc')) z h12)
  exact h8 cs (fun _ => id) v hv

/-- The check of the regions gives a base of the loop momenta. -/
theorem exists_base_of_geoAll {L m : ℕ} {V : List (List ℤ)} {bk : List ℕ} {cs : List RegCert}
    (hg : geoAll L m V bk cs = true) :
    ∃ b : Fin L → Fin m, 1 ≤ (of fun k => loopVec (lineVec L m V (b k))).det ^ 2 := by
  simp only [geoAll, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  obtain ⟨c, hc, -⟩ := exists_region (Nat.eq_of_beq_eq_true h1)
    (fun i hi => Nat.ne_of_beq_eq_false (h2 i hi)) h4 (x := fun _ : Fin m => 1) fun _ => one_pos
  have g := RegCert.Geo.of_check (h5 c hc)
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil c.uv fun h => by
    have := g.wt
    rw [h] at this
    exact Nat.lt_irrefl 0 this
  exact ⟨_, (RegCert.isBase_of_basOk (Nat.zero_lt_of_lt g.j0) (g.uv b hb)).1⟩

/-- The determinant is positive if there is a base. -/
theorem det_pos_of_base {L m : ℕ} {V : List (List ℤ)}
    (h : ∃ b : Fin L → Fin m, 1 ≤ (of fun k => loopVec (lineVec L m V (b k))).det ^ 2)
    {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) :
    0 < (loopBlock (∑ i, x i • vecMulVec (lineVec L m V i) (lineVec L m V i))).det := by
  obtain ⟨b, hb⟩ := h
  exact (posDef_of_bases hx (l := [(1, b)]) (by simpa using hb) (by simp)).det_pos

/-- The determinant is positive. -/
theorem det_pos_of_geoAll {L m : ℕ} {V : List (List ℤ)} {bk : List ℕ} {cs : List RegCert}
    (hg : geoAll L m V bk cs = true) {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) :
    0 < (loopBlock (∑ i, x i • vecMulVec (lineVec L m V i) (lineVec L m V i))).det :=
  det_pos_of_base (exists_base_of_geoAll hg) hx

end QED.DimReg.GaussCert

end
