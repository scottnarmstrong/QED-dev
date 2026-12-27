"""Writes Num/StartLimitData.lean and Num/StartLimit.lean; run in the root of the repository."""
import store,textwrap
o=store.load(open('@W@/id/dec/startval/limtab.json','r'))
H='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''
D='QED/FourLoop/SetOneD/Num/'
s=H+'''public import Mathlib.Data.Fin.VecNotation

/-!
# The Taylor coefficients of the four sums at `s = 0`: tables

The coefficients of `s ^ k`, `k ≤ 8`, of the four sums `bareLoop` as rational functions of `ε`,
where `d = 4 - 2 ε`. A rational function is a pair: the coefficients of the numerator and of the
denominator, beginning with the constant term. Generated data; no theorem here says that they are
the Taylor coefficients.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num

/-- Two photons: the coefficients in the three vacuum integrals `cube`, `vacTwo`, `vacFour`. -/
def twoTable : Fin 9 → Fin 3 → List ℤ × List ℤ :=
'''+o['two']+'''
/-- One photon and one mass insertion. -/
def oneTable : Fin 9 → List ℤ × List ℤ :=
'''+o['one']+'''
/-- Two mass insertions. -/
def insertTwoTable : Fin 9 → List ℤ × List ℤ :=
'''+o['i2']+'''
/-- One mass insertion. -/
def insertOneTable : Fin 9 → List ℤ × List ℤ :=
'''+o['i1']+'''
end QED.FourLoop.QuenchedLoop.Num

end
'''
open(D+'StartLimitData.lean','w').write(s)
s=H+'''public import QED.FourLoop.SetOneD.Num.StartLimitData
public import QED.FourLoop.SetOneD.Num.StartShiftMatch
public import QED.FourLoop.SetOneD.Num.StartTable
public import QED.FourLoop.SetOneD.Num.StartVacuum
import QED.ThreeLoopD.SetDMastersI13R4
import QED.Polylog.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# The limit `d → 4` of the Taylor coefficients at `s = 0`

`restRow k d` are the coefficients of `s ^ k` of the four sums according to the tables, in terms of
the three vacuum integrals. `restRow_limit`: with the factors of the renormalized function the poles
at `d = 4` cancel, and the limit is the value of `startTable`.

The proof is a calculation with power series in `ε` through `ε ^ 4`, with rational coefficients
(`Near`), which the kernel evaluates (`limitOk`).
-/

@[expose] public section

open Filter Topology Asymptotics QED.ThreeLoopD

namespace QED.FourLoop.QuenchedLoop.Num

/-! ### Lists as polynomials -/

/-- The polynomial with the coefficients `l`, beginning with the constant term. -/
def listVal (l : List ℚ) (x : ℝ) : ℝ := l.foldr (fun (a : ℚ) r => (a : ℝ) + x * r) 0

/-- The coefficients as rational numbers. -/
def toRat (l : List ℤ) : List ℚ := l.map Int.cast

/-- The sum of two polynomials. -/
def listAdd : List ℚ → List ℚ → List ℚ
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: listAdd a b

/-- The product of two polynomials. -/
def listMul (a b : List ℚ) : List ℚ := a.foldr (fun x r => listAdd (b.map (x * ·)) (0 :: r)) []

/-- The first `m` coefficients of the power series of a quotient. -/
def listDiv : ℕ → List ℚ → List ℚ → List ℚ
  | 0, _, _ => []
  | m + 1, n, d =>
    let c := n.headD 0 / d.headD 0
    c :: listDiv m (listAdd n (d.map (-c * ·))).tail d

/-- The first five coefficients vanish. -/
def lowZero (l : List ℚ) : Bool := (l.take 5).all (· == 0)

theorem listVal_cons (a : ℚ) (l : List ℚ) (x : ℝ) : listVal (a :: l) x = a + x * listVal l x := rfl

theorem listVal_add (a b : List ℚ) (x : ℝ) :
    listVal (listAdd a b) x = listVal a x + listVal b x := by
  induction a, b using listAdd.induct with
  | case1 b => simp [listAdd, listVal]
  | case2 a h => cases a <;> simp [listAdd, listVal]
  | case3 u a v b ih =>
    rw [listAdd, listVal_cons, listVal_cons, listVal_cons, ih]
    push_cast
    ring

theorem listVal_smul (c : ℚ) (b : List ℚ) (x : ℝ) :
    listVal (b.map (c * ·)) x = c * listVal b x := by
  induction b with
  | nil => simp [listVal]
  | cons a b ih =>
    rw [List.map_cons, listVal_cons, listVal_cons, ih]
    push_cast
    ring

theorem listVal_mul (a b : List ℚ) (x : ℝ) :
    listVal (listMul a b) x = listVal a x * listVal b x := by
  induction a with
  | nil => simp [listMul, listVal]
  | cons u a ih =>
    have h : listMul (u :: a) b = listAdd (b.map (u * ·)) (0 :: listMul a b) := rfl
    rw [h, listVal_add, listVal_smul, listVal_cons, listVal_cons, ih]
    push_cast
    ring

theorem continuous_listVal (l : List ℚ) : Continuous (listVal l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact continuous_const.add (continuous_id.mul ih)

theorem listVal_low {l : List ℚ} (h : lowZero l = true) (x : ℝ) :
    listVal l x = x ^ 5 * listVal (l.drop 5) x := by
  have h' : ∀ a ∈ l.take 5, a = 0 := fun a ha => by simpa using List.all_eq_true.1 h a ha
  have key (n : ℕ) (l : List ℚ) (h : ∀ a ∈ l.take n, a = 0) :
      listVal l x = x ^ n * listVal (l.drop n) x := by
    induction n generalizing l with
    | zero => simp
    | succ n ih =>
      cases l with
      | nil => simp [listVal]
      | cons a l =>
        rw [listVal_cons, h a (by simp), ih l fun b hb => h b (by simp [hb]), List.drop_succ_cons]
        push_cast
        ring
  exact key 5 l h'

/-! ### Expansions at `d = 4` -/

/-- The variable `ε` of `d = 4 - 2 ε`. -/
noncomputable def epsAt (d : ℝ) : ℝ := (4 - d) / 2

theorem epsAt_tendsto : Tendsto epsAt toFour (𝓝 0) := by
  have h : Continuous epsAt := by unfold epsAt; fun_prop
  have h4 := h.tendsto 4
  rw [show epsAt 4 = 0 by simp [epsAt]] at h4
  exact h4.mono_left nhdsWithin_le_nhds

theorem epsAt_pos : ∀ᶠ d in toFour, 0 < epsAt d := toFour_dims.mono fun d hd => by
  have := hd.2.1
  rw [epsAt]
  linarith

/-- **The expansion of `f` at `d = 4`** in powers of `ε` has the coefficients `l`, up to
`o(ε ^ 4)`. -/
def Near4 (f : ℝ → ℝ) (l : List ℚ) : Prop :=
  (fun d => f d - listVal l (epsAt d)) =o[toFour] fun d => epsAt d ^ 4

variable {f g : ℝ → ℝ} {a b : List ℚ}

private theorem tendsto_list (l : List ℚ) :
    Tendsto (fun d => listVal l (epsAt d)) toFour (𝓝 (listVal l 0)) :=
  ((continuous_listVal l).tendsto 0).comp epsAt_tendsto

private theorem of_factor {h r : ℝ → ℝ} {c : ℝ} (hr : Tendsto r toFour (𝓝 c))
    (e : ∀ᶠ d in toFour, h d = epsAt d ^ 5 * r d) : h =o[toFour] fun d => epsAt d ^ 4 := by
  have h1 : Tendsto (fun d => epsAt d * r d) toFour (𝓝 0) := by
    simpa using epsAt_tendsto.mul hr
  refine (((isLittleO_one_iff ℝ).2 h1).mul_isBigO
    (isBigO_refl (fun d => epsAt d ^ 4) toFour)).congr' (e.mono fun d hd => ?_)
      (.of_forall fun d => one_mul _)
  rw [hd]
  ring

theorem Near4.congr (h : Near4 f a) (e : ∀ᶠ d in toFour, f d = g d) : Near4 g a :=
  h.congr' (e.mono fun d hd => by simp only [hd]) .rfl

theorem Near4.add (h : Near4 f a) (h' : Near4 g b) : Near4 (fun d => f d + g d) (listAdd a b) := by
  refine (IsLittleO.add h h').congr_left fun d => ?_
  rw [listVal_add]
  ring

theorem Near4.mul (h : Near4 f a) (h' : Near4 g b) : Near4 (fun d => f d * g d) (listMul a b) := by
  have hb : (fun d => g d) =O[toFour] fun _ => (1 : ℝ) := by
    have h1 : (fun d => epsAt d ^ 4) =O[toFour] fun _ => (1 : ℝ) :=
      (epsAt_tendsto.pow 4).isBigO_one ℝ
    refine ((h'.isBigO.trans h1).add ((tendsto_list b).isBigO_one ℝ)).congr_left fun d => ?_
    ring
  refine (((h.mul_isBigO hb).congr_right fun d => mul_one _).add
    ((((tendsto_list a).isBigO_one ℝ).mul_isLittleO h').congr_right fun d => one_mul _)).congr_left
      fun d => ?_
  rw [listVal_mul]
  ring

theorem near4_list (l : List ℚ) : Near4 (fun d => listVal l (epsAt d)) l :=
  (isLittleO_zero _ _).congr_left fun _ => (sub_self _).symm

/-- A rational function of `ε`, given by the lists of its numerator and denominator. -/
noncomputable def quot (q : List ℤ × List ℤ) (x : ℝ) : ℝ :=
  listVal (toRat q.1) x / listVal (toRat q.2) x

/-- The first five coefficients of a rational function without a pole at `0`. -/
def quotList (q : List ℤ × List ℤ) : List ℚ :=
  listDiv 5 (toRat q.1) (toRat q.2)

/-- The denominator does not vanish at `0`, and `quotList` are the first coefficients. -/
def quotOk (q : List ℤ × List ℤ) : Bool :=
  (q.2.headD 0 != 0) && lowZero (listAdd (toRat q.1)
    ((listMul (toRat q.2) (quotList q)).map (-1 * ·)))

theorem near4_quot {q : List ℤ × List ℤ} (h : quotOk q = true) :
    Near4 (fun d => quot q (epsAt d)) (quotList q) := by
  rw [quotOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h0 : listVal (toRat q.2) 0 ≠ 0 := by
    rcases hq : q.2 with _ | ⟨i, l⟩
    · simp [hq] at h1
    · simpa [hq, toRat, listVal_cons] using h1
  have ht := tendsto_list (toRat q.2)
  refine of_factor ((tendsto_list ((listAdd (toRat q.1)
    ((listMul (toRat q.2) (quotList q)).map (-1 * ·))).drop 5)).div ht h0)
    ((ht.eventually_ne h0).mono fun d hd => ?_)
  have e := listVal_low h2 (epsAt d)
  rw [listVal_add, listVal_smul, listVal_mul] at e
  change listVal (toRat q.1) (epsAt d) / listVal (toRat q.2) (epsAt d) - _ = _ * (_ / _)
  rw [← mul_div_assoc, ← e]
  field_simp
  push_cast
  ring

/-- The denominator without its factor `ε`. -/
def cutPole (q : List ℤ × List ℤ) : List ℤ × List ℤ := (q.1, q.2.tail)

theorem near4_pole {q : List ℤ × List ℤ} (h : quotOk (cutPole q) = true) (h' : q.2.head? = some 0) :
    Near4 (fun d => epsAt d * quot q (epsAt d)) (quotList (cutPole q)) := by
  refine (near4_quot h).congr (epsAt_pos.mono fun d hd => ?_)
  obtain ⟨l, hl⟩ : ∃ l, q.2 = 0 :: l := by
    rcases hq : q.2 with _ | ⟨i, l⟩
    · simp [hq] at h'
    · rw [hq, List.head?_cons, Option.some.injEq] at h'
      exact ⟨l, by rw [h']⟩
  simp only [quot, cutPole, hl, toRat, List.tail_cons, List.map_cons, listVal_cons, Int.cast_zero,
    Rat.cast_zero, zero_add]
  rw [← mul_div_assoc, mul_div_mul_left _ _ hd.ne']

/-! ### The vacuum integrals -/

private theorem near4_complex {v : ℝ → ℝ} {I : ℂ → ℂ} {m : ℕ} {l l' : List ℚ} {z : ℝ}
    (hv : ∀ᶠ d in toFour, (v d : ℂ) = I ((4 - d) / 2 : ℝ)) {S : ℂ → ℂ} (hS : ContinuousAt S 0)
    (e : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ x : ℝ, ε = x →
      ε ^ m * I ε - ((listVal l x + z * listVal l' x : ℝ) : ℂ) = ε ^ 5 * S ε) :
    (fun d => epsAt d ^ m * v d - (listVal l (epsAt d) + z * listVal l' (epsAt d))) =o[toFour]
      fun d => epsAt d ^ 4 := by
  have h1 : Tendsto (fun d => (S (epsAt d : ℝ)).re) toFour (𝓝 (S 0).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      ((hS.tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_eps)
  refine of_factor h1 ?_
  filter_upwards [hv, tendsto_eps.eventually e] with d h2 h3
  have h4 := h3 _ rfl
  rw [← h2] at h4
  change ((epsAt d : ℝ) : ℂ) ^ m * _ - ((listVal l (epsAt d) + z * listVal l' (epsAt d) : ℝ) : ℂ) =
    ((epsAt d : ℝ) : ℂ) ^ 5 * S (epsAt d : ℝ) at h4
  have h5 := congrArg Complex.re h4
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.ofReal_re, Complex.re_ofReal_mul] at h5
  exact h5

/-- An expansion with coefficients in `ℚ + ζ(3) ℚ`. -/
def NearZ (f : ℝ → ℝ) (a b : List ℚ) : Prop :=
  (fun d => f d - (listVal a (epsAt d) + QED.Polylog.zeta3 * listVal b (epsAt d))) =o[toFour]
    fun d => epsAt d ^ 4

theorem nearZ_cube : NearZ (fun d => epsAt d ^ 3 * (Point.mk cube true).val d 0)
    [-1, -3, -6, -10, -15] [] := by
  obtain ⟨R, hR, e⟩ := hasTruncLaurent_setDMasterI18
  refine near4_complex (S := fun ε => -21 + ε * R ε) (cube_val.mono fun d h => h 0)
    (by have := hR.continuousAt; fun_prop) ?_
  filter_upwards [e, self_mem_nhdsWithin] with ε h h0 x hx
  have h0 : ε ≠ 0 := h0
  rw [h, setDLaurentI18]
  simp only [listVal, List.foldr]
  push_cast
  rw [← hx]
  field_simp
  ring

theorem nearZ_vacTwo : NearZ (fun d => epsAt d ^ 4 * (Point.mk vacTwo true).val d 0)
    [0, 1 / 3, 7 / 6, 25 / 12, -5 / 24] [0, 0, 0, 0, 8 / 3] := by
  obtain ⟨R, hR, e⟩ := hasTruncLaurent_setDMasterI14
  refine near4_complex (S := fun ε => (-2 / 15 * (Real.pi : ℂ) ^ (4 : ℕ) +
      28 / 3 * (QED.Polylog.zeta3 : ℂ) - 959 / 48) + (-7 / 15 * (Real.pi : ℂ) ^ (4 : ℕ) +
      48 * (QED.Polylog.zeta5 : ℂ) + 50 / 3 * (QED.Polylog.zeta3 : ℂ) - 10493 / 96) * ε +
      ε ^ 2 * R ε) (vacTwo_val.mono fun d h => h 0)
    (by have := hR.continuousAt; fun_prop) ?_
  filter_upwards [e, self_mem_nhdsWithin] with ε h h0 x hx
  have h0 : ε ≠ 0 := h0
  rw [h, setDLaurentI14]
  simp only [listVal, List.foldr]
  push_cast
  rw [← hx]
  field_simp
  ring

theorem nearZ_vacFour : NearZ (fun d => epsAt d ^ 3 * (Point.mk vacFour true).val d 0)
    [2, 23 / 3, 35 / 2, 275 / 12, -189 / 8] [0, 0, 0, 0, 112 / 3] := by
  obtain ⟨R, hR, e⟩ := hasTruncLaurent_setDMasterI13
  refine near4_complex (S := fun ε => (32 / 3 * (Real.log 2 : ℂ) ^ (4 : ℕ) -
      32 / 3 * (Real.pi : ℂ) ^ (2 : ℕ) * (Real.log 2 : ℂ) ^ (2 : ℕ) -
      136 / 45 * (Real.pi : ℂ) ^ (4 : ℕ) + 256 * (QED.Polylog.Li 4 (1 / 2) : ℂ) +
      280 * (QED.Polylog.zeta3 : ℂ) - 14917 / 48) + ε * R ε) (vacFour_val.mono fun d h => h 0)
    (by have := hR.continuousAt; fun_prop) ?_
  filter_upwards [e, self_mem_nhdsWithin] with ε h h0 x hx
  have h0 : ε ≠ 0 := h0
  rw [h, setDLaurentI13]
  simp only [listVal, List.foldr]
  push_cast
  rw [← hx]
  field_simp
  ring

theorem NearZ.add {a' b' : List ℚ} (h : NearZ f a b) (h' : NearZ g a' b') :
    NearZ (fun d => f d + g d) (listAdd a a') (listAdd b b') := by
  refine (IsLittleO.add h h').congr_left fun d => ?_
  rw [listVal_add, listVal_add]
  ring

theorem NearZ.mul {c : List ℚ} (h' : Near4 g c) (h : NearZ f a b) :
    NearZ (fun d => g d * f d) (listMul c a) (listMul c b) := by
  have hf : (fun d => f d) =O[toFour] fun _ => (1 : ℝ) := by
    have h1 : (fun d => epsAt d ^ 4) =O[toFour] fun _ => (1 : ℝ) :=
      (epsAt_tendsto.pow 4).isBigO_one ℝ
    refine ((h.isBigO.trans h1).add (((tendsto_list a).add
      ((tendsto_list b).const_mul QED.Polylog.zeta3)).isBigO_one ℝ)).congr_left fun d => ?_
    ring
  refine (((h'.mul_isBigO hf).congr_right fun d => mul_one _).add
    ((((tendsto_list c).isBigO_one ℝ).mul_isLittleO h).congr_right fun d => one_mul _)).congr_left
      fun d => ?_
  rw [listVal_mul, listVal_mul]
  ring

theorem Near4.nearZ (h : Near4 f a) : NearZ f a [] := by
  refine h.congr_left fun d => ?_
  simp [listVal]

/-- **The limit from an expansion**: if `ε ^ 4 f` has the coefficients `0, 0, 0, 0, u + v ζ(3)`,
the limit of `f` is `u + v ζ(3)`. -/
theorem NearZ.tendsto (h : NearZ (fun d => epsAt d ^ 4 * f d) a b) {u v : ℚ}
    (ha : lowZero (listAdd a [0, 0, 0, 0, -u]) = true)
    (hb : lowZero (listAdd b [0, 0, 0, 0, -v]) = true) :
    Tendsto f toFour (𝓝 (u + v * QED.Polylog.zeta3)) := by
  have h1 : (fun d => epsAt d ^ 4 * (f d - (u + v * QED.Polylog.zeta3))) =o[toFour]
      fun d => epsAt d ^ 4 := by
    refine (IsLittleO.add h ((of_factor (tendsto_list _) (.of_forall fun d =>
      listVal_low ha (epsAt d))).add
      ((of_factor (tendsto_list _) (.of_forall fun d =>
        listVal_low hb (epsAt d))).const_mul_left QED.Polylog.zeta3))).congr_left fun d => ?_
    rw [listVal_add, listVal_add]
    simp only [listVal, List.foldr]
    push_cast
    ring
  have h2 := h1.tendsto_div_nhds_zero
  rw [← tendsto_sub_nhds_zero_iff]
  refine h2.congr' (epsAt_pos.mono fun d hd => ?_)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 4 hd.ne')]

/-! ### The factors -/

/-- The second factor as a rational function of `ε`. -/
def shiftQuot : List ℤ × List ℤ := ([-3, 2], [0, 4, -8])

theorem shift_eq : ∀ᶠ d in toFour, shiftAt d - shiftRat d = quot shiftQuot (epsAt d) := by
  filter_upwards [toFour_dims] with d hd
  have h3 : 3 < d := by linarith [hd.1]
  have h1 : 4 - d ≠ 0 := by linarith [hd.2.1]
  have h2 : d - 3 ≠ 0 := by linarith
  rw [shiftAt_sub h3 hd.2.1]
  have e : listVal (toRat [0, 4, -8]) (epsAt d) = 2 * (4 - d) * (d - 3) := by
    simp [listVal, toRat, epsAt]
    ring
  have e' : listVal (toRat [-3, 2]) (epsAt d) = -(d - 1) := by
    simp [listVal, toRat, epsAt]
    ring
  rw [quot, shiftQuot, e, e']

theorem near4_last : Near4 (fun d => epsAt d ^ 4 * factor Inner.rhoInt shiftFinite d 3)
    [0, 0, 9 / 32, 45 / 64] := by
  have h := factorLimit_rhoInt
  rw [FactorLimit, ← isLittleO_one_iff ℝ] at h
  refine (((isBigO_refl (fun d => epsAt d ^ 4) toFour).mul_isLittleO h).congr' ?_
    (.of_forall fun d => mul_one _))
  filter_upwards [toFour_dims] with d hd
  have h1 : 4 - d ≠ 0 := by linarith [hd.2.1]
  simp only [listVal, List.foldr, epsAt]
  push_cast
  field_simp
  ring

/-! ### The coefficients -/

/-- **The coefficients of `s ^ k` of the four sums** according to the tables. -/
noncomputable def restRow (k : Fin 9) (d : ℝ) : Fin 4 → ℝ :=
  ![quot (twoTable k 0) (epsAt d) * (Point.mk cube true).val d 0 +
      quot (twoTable k 1) (epsAt d) * (Point.mk vacTwo true).val d 0 +
      quot (twoTable k 2) (epsAt d) * (Point.mk vacFour true).val d 0,
    quot (oneTable k) (epsAt d), quot (insertTwoTable k) (epsAt d),
    quot (insertOneTable k) (epsAt d)]

/-- The rational part of `ε ^ 4` times the coefficient. -/
def limitRat (k : Fin 9) : List ℚ :=
  let z := quotList (cutPole shiftQuot)
  listAdd (listAdd (listAdd (listMul (quotList (cutPole (twoTable k 0))) [-1, -3, -6, -10, -15])
    (listMul (quotList (twoTable k 1)) [0, 1 / 3, 7 / 6, 25 / 12, -5 / 24]))
    (listMul (quotList (cutPole (twoTable k 2))) [2, 23 / 3, 35 / 2, 275 / 12, -189 / 8]))
    (listAdd (listMul [0, 0, 1] (listAdd (listMul z (quotList (cutPole (oneTable k))))
      (listMul (listMul z z) (quotList (insertTwoTable k)))))
      (listMul [0, 0, 9 / 32, 45 / 64] (quotList (insertOneTable k))))

/-- The part with `ζ(3)` of `ε ^ 4` times the coefficient. -/
def limitZeta (k : Fin 9) : List ℚ :=
  listAdd (listAdd (listAdd (listMul (quotList (cutPole (twoTable k 0))) [])
    (listMul (quotList (twoTable k 1)) [0, 0, 0, 0, 8 / 3]))
    (listMul (quotList (cutPole (twoTable k 2))) [0, 0, 0, 0, 112 / 3])) []

/-- **The check**: the poles of the tables, the poles of the sum cancel, and the limit is the one
of `startTable`. -/
def limitOk (k : Fin 9) : Bool :=
  quotOk (cutPole (twoTable k 0)) && (twoTable k 0).2.head? == some 0 &&
  quotOk (twoTable k 1) &&
  quotOk (cutPole (twoTable k 2)) && (twoTable k 2).2.head? == some 0 &&
  quotOk (cutPole (oneTable k)) && (oneTable k).2.head? == some 0 &&
  quotOk (insertTwoTable k) && quotOk (insertOneTable k) &&
  lowZero (listAdd (limitRat k) [0, 0, 0, 0, -startTable k 0]) &&
  lowZero (listAdd (limitZeta k) [0, 0, 0, 0, -startTable k 1]) &&
  startTable k 2 == 0 && startTable k 3 == 0

theorem limitOk_all : ∀ k, limitOk k = true := by decide +kernel

private theorem shift_ok : quotOk (cutPole shiftQuot) = true := by decide +kernel

/-- **The limit `d → 4` of the first nine coefficients.** With the factors of the renormalized
function the poles of the four sums cancel, and the limit is the value of `startTable`. -/
theorem restRow_limit (k : Fin 9) :
    Tendsto (fun d => ∑ w, factor Inner.rhoInt shiftFinite d w * restRow k d w) toFour
      (𝓝 (startValue (startTable k))) := by
  have h := limitOk_all k
  simp only [limitOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, b1⟩, c1⟩, c2⟩, o1⟩, o2⟩, i2⟩, i1⟩, r⟩, z⟩, p⟩, l⟩ := h
  have hz := near4_pole shift_ok rfl
  have h1 := ((NearZ.mul (near4_pole a1 a2) nearZ_cube).add
    (NearZ.mul (near4_quot b1) nearZ_vacTwo)).add (NearZ.mul (near4_pole c1 c2) nearZ_vacFour)
  have h2 := (((near4_list [0, 0, 1]).mul ((hz.mul (near4_pole o1 o2)).add
    ((hz.mul hz).mul (near4_quot i2)))).add (near4_last.mul (near4_quot i1))).nearZ
  have e : startValue (startTable k) =
      (startTable k 0 : ℝ) + startTable k 1 * QED.Polylog.zeta3 := by
    rw [startValue, p, l, QED.Polylog.riemannZeta_three_re]
    push_cast
    ring
  rw [e]
  refine NearZ.tendsto (a := limitRat k) (b := limitZeta k)
    ((h1.add h2).congr' (shift_eq.mono fun d hd => ?_) .rfl) r z
  have e2 : listVal [0, 0, 1] (epsAt d) = epsAt d ^ 2 := by
    simp only [listVal, List.foldr]
    push_cast
    ring
  simp only [Fin.sum_univ_four, restRow, Matrix.cons_val, e2]
  rw [show factor Inner.rhoInt shiftFinite d 0 = 1 from rfl,
    show factor Inner.rhoInt shiftFinite d 1 = quot shiftQuot (epsAt d) from hd,
    show factor Inner.rhoInt shiftFinite d 2 = quot shiftQuot (epsAt d) ^ 2 from
      congrArg (· ^ 2) hd]
  simp only [limitRat, limitZeta]
  ring

end QED.FourLoop.QuenchedLoop.Num

end
'''
open(D+'StartLimit.lean','w').write(s)
