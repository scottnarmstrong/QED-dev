/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronMassLink
public import QED.FourLoop.SetOneD.InnerForm
import QED.FourLoop.SetOneD.TraceMassBare
import QED.FourLoop.SetOneD.TraceMassRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The check of the subtraction terms with one photon

Term 1 of a table with one photon and one mass insertion is a sum of weights, functions of the
photon parameter `a` and of the lines of the inner loop, times one word `u` without photons whose
lines are sums of the remaining lines. The check is an identity of polynomials in six quantities:
`a`, the inverse of `a` plus the sum of the inner lines, and, with `S` the sum of the remaining
lines and `E` the sum of those that carry the external momentum, `1 / S`, `- E / S`, `E - E² / S`,
and `y`.

`term_of_check`: if the three checks succeed, then term 1 is 8 times the second derivative of
`expCurve` for the rate of `u` and the weighted sum of the coefficients `pairsCoeff u T`.
-/

@[expose] public section

open QED.ThreeLoopE QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Electron

open Sparse

/-! ### The checks -/

/-- The products in `T` with the line `i` replaced by the line `f i`. -/
def mapTable (f : Fin 9 → Fin 9) (T : Pairs) : Pairs :=
  T.map fun r => (r.1, r.2.map fun p => (f p.1, f p.2))

/-- The data of term 1 of a table: the word `u`, the inner lines, the lines of `u` as sums of lines,
the weights (without the factor `(a + ∑ inner)⁻²`) with their tables, and the atoms in the six
quantities. -/
structure InnerData where
  word : List (Letter 0)
  block : List (Fin 5)
  outer : Fin 3 → List (Fin 5)
  parts : List (Sparse × Pairs)
  atoms : List (Option Sparse)

namespace InnerData

/-- The variable of the electron line `i`. -/
def lineOf (i : Fin 5) : ℤ × List ℕ := (1, [(i : ℕ) + 2])

variable (S : Data) (D : InnerData)

/-- `a` plus the sum of the inner lines. -/
def topS : Sparse := (1, [0]) :: D.block.map lineOf

/-- The sum of the remaining lines. -/
def sumS : Sparse := Sparse.total (List.finRange 3) fun j => (D.outer j).map lineOf

/-- The sum of the remaining lines that carry the external momentum. -/
def extS : Sparse := Sparse.total (List.finRange 3) fun j =>
  if massExt D.word (Fin.castLE (by norm_num) j) = 1 then (D.outer j).map lineOf else []

/-- A power of a polynomial. -/
def powS (p : Sparse) : ℕ → Sparse
  | 0 => [(1, [])]
  | n + 1 => mul p (powS p n)

/-- A monomial in the six quantities, times `topS ^ j * sumS ^ k`. -/
def homV : List ℕ → ℕ → ℕ → Option Sparse
  | [], j, k => some (mul (powS D.topS j) (powS D.sumS k))
  | 0 :: v, j, k => (homV v j k).map fun p => scale 1 [0] p
  | 1 :: v, j + 1, k => homV v j k
  | 2 :: v, j, k + 1 => homV v j k
  | 3 :: v, j, k + 1 => (homV v j k).map fun p => scale (-1) [] (mul D.extS p)
  | 4 :: v, j, k + 1 =>
    (homV v j k).map fun p => mul (mul D.extS D.sumS ++ scale (-1) [] (mul D.extS D.extS)) p
  | 5 :: v, j, k => (homV v j k).map fun p => scale 1 [8] p
  | _, _, _ => none

/-- A polynomial in the six quantities, times `topS ^ 2 * sumS ^ 2`. -/
def homS : Sparse → Option Sparse
  | [] => some []
  | m :: p => match D.homV m.2 2 2, homS p with
    | some a, some b => some (scale m.1 [] a ++ b)
    | _, _ => none

/-- The polynomial `g` in the six quantities is the atom `i`. -/
def atomIs (i : ℕ) (g : Sparse) : Bool :=
  let P := seated 1 5 (S.p (S.at i).2)
  ((List.range 3).any fun j => (List.range 3).any fun k =>
      Sparse.same P (mul (powS D.topS j) (powS D.sumS k))) &&
    match D.homS g with
    | some h => Sparse.same
        (mul (seated 1 5 (S.at i).1) (mul (powS D.topS 2) (powS D.sumS 2))) (mul P h)
    | none => false

/-- The atom `i` in the six quantities. -/
def atomOf (i : ℕ) : Sparse := (D.atoms.getD i none).getD []

/-- All atoms that occur in term 1 are known. -/
def atomsOK : Bool :=
  ((List.range D.atoms.length).all fun i => match D.atoms.getD i none with
    | some g => D.atomIs S i g
    | none => true) &&
  (S.tm 1).num.all fun m => m.2.all fun p => (D.atoms.getD p.1 none).isSome

/-- The determinant and the exponent. -/
def frameOK : Bool :=
  decide (S.nu = List.replicate 7 1) &&
    Sparse.same (seated 1 5 (S.p (S.tm 1).u)) (mul D.topS D.sumS) &&
    match (S.tm 1).ex with
    | [(a, b), (c, d)] =>
      Sparse.same (seated 1 5 (S.p a)) ((1, [0]) :: D.sumS) &&
        Sparse.same (seated 1 5 (S.p b)) [(1, [])] &&
        Sparse.same (seated 1 5 (S.p c)) (scale 1 [8, 8]
          (mul D.extS D.sumS ++ scale (-1) [] (mul D.extS D.extS))) &&
        Sparse.same (seated 1 5 (S.p d)) D.sumS
    | _ => false

/-- The product of the polynomials `f i` over the variables of a monomial. -/
def prodS (f : ℕ → Sparse) : List ℕ → Sparse
  | [] => [(1, [])]
  | i :: v => mul (f i) (prodS f v)

/-- The polynomial `p` at the polynomials `f i`. -/
def compS (f : ℕ → Sparse) (p : Sparse) : Sparse := p.flatMap fun m => scale m.1 [] (prodS f m.2)

/-- The mean of a line of `u` in the six quantities. -/
def meanU (i : Fin 9) : Sparse :=
  if massExt D.word i = 1 then [(1, []), (1, [3])] else [(1, [3])]

/-- The sum over the parts in the six quantities. -/
def target : Sparse := D.parts.flatMap fun g => mul g.1 (Sparse.total g.2 fun r =>
  scale r.1 [] (secondS 4 5 (coeffS (fun _ _ => [(1, [2])]) D.meanU r.2)))

/-- The tables contain products of at most two scalar products of the three lines of `u`. -/
def tablesOK : Bool := D.parts.all fun g => g.2.all fun r => decide (r.2.length ≤ 2) &&
  r.2.all fun p => decide ((p.1 : ℕ) < 3 ∧ (p.2 : ℕ) < 3)

/-- The numerator. -/
def numIs : Bool := Sparse.same (compS D.atomOf (ofNum (S.tm 1).num)) D.target

end InnerData

noncomputable section

namespace InnerData

variable (D : InnerData)

/-- `a` plus the sum of the inner lines. -/
def top (a : ℝ) (α : Fin 5 → ℝ) : ℝ := a + (D.block.map α).sum

/-- The parameters of the lines of the word `u`. -/
def rest (α : Fin 5 → ℝ) (j : Fin 3) : ℝ := ((D.outer j).map α).sum

/-- The six quantities. -/
def six (a : ℝ) (α : Fin 5 → ℝ) (y : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => (D.top a α)⁻¹
  | 2 => (Electron.total (D.rest α))⁻¹
  | 3 => -(carried D.word (D.rest α) (by norm_num) / Electron.total (D.rest α))
  | 4 => massRate D.word ![] (D.rest α)
  | 5 => y
  | _ => 0

/-! ### Values -/

section Values

variable (a : ℝ) (α : Fin 5 → ℝ) (y : ℝ)

/-- The nine variables. -/
local notation "pt" => slot ![a] α y

theorem val_lines (L : List (Fin 5)) : val pt (L.map lineOf) = (L.map α).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have h : (i : ℕ) + 2 < 8 := by omega
    rw [List.map_cons, val_cons, ih, List.map_cons, List.sum_cons]
    simp [lineOf, slot, h]

theorem val_top : val pt D.topS = D.top a α := by
  rw [topS, val_cons, val_lines, top]
  simp [slot]

theorem val_sum : val pt D.sumS = Electron.total (D.rest α) := by
  simp only [sumS, val_fin, val_lines, Electron.total, rest]

theorem val_ext : val pt D.extS = carried D.word (D.rest α) (by norm_num) := by
  rw [extS, val_fin, carried]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases carry_cases D.word (Fin.castLE (by norm_num) j) with h | h
  · have h1 : massExt D.word (Fin.castLE (by norm_num) j) ≠ 1 := fun h2 => by
      rw [carry, h2] at h
      norm_num at h
    rw [ite_eq_right h1, h, mul_zero, val_nil]
  · have h1 : massExt D.word (Fin.castLE (by norm_num) j) = 1 := by
      rw [carry] at h
      exact_mod_cast h
    rw [ite_eq_left h1, h, mul_one, val_lines, rest]

theorem val_pow (x : ℕ → ℝ) (p : Sparse) : ∀ n, val x (powS p n) = val x p ^ n
  | 0 => by simp [powS, val_cons]
  | n + 1 => by rw [powS, val_mul, val_pow x p n, pow_succ, mul_comm]

theorem val_comp (x : ℕ → ℝ) (f : ℕ → Sparse) (p : Sparse) :
    val x (compS f p) = val (fun i => val x (f i)) p := by
  have h (v : List ℕ) : val x (prodS f v) = (v.map fun i => val x (f i)).prod := by
    induction v with
    | nil => simp [prodS, val_cons]
    | cons i v ih => rw [prodS, val_mul, ih, List.map_cons, List.prod_cons]
  induction p with
  | nil => rfl
  | cons m p ih =>
    have e : compS f (m :: p) = scale m.1 [] (prodS f m.2) ++ compS f p := rfl
    rw [e, val_append, val_scale, h, ih, val_cons, List.map_nil, List.prod_nil, mul_one]

variable (hT : D.top a α ≠ 0) (hS : Electron.total (D.rest α) ≠ 0)

include hT hS

theorem val_homV : ∀ (v : List ℕ) (j k : ℕ) (p : Sparse), D.homV v j k = some p →
    val pt p = (v.map (D.six a α y)).prod * (D.top a α ^ j * Electron.total (D.rest α) ^ k) := by
  intro v j k
  fun_induction homV D v j k with
  | case1 j k =>
    intro p h
    obtain rfl := Option.some.inj h
    rw [val_mul, val_pow, val_pow, val_top, val_sum]
    simp
  | case2 j k v ih =>
    intro p h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [val_scale, ih q hq]
    simp [six, slot]
    ring
  | case3 k v j ih =>
    intro p h
    rw [ih p h, List.map_cons, List.prod_cons]
    simp only [six, Nat.succ_eq_add_one, pow_succ]
    field_simp
  | case4 j v k ih =>
    intro p h
    rw [ih p h, List.map_cons, List.prod_cons]
    simp only [six, Nat.succ_eq_add_one, pow_succ]
    field_simp
  | case5 j v k ih =>
    intro p h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [val_scale, val_mul, val_ext, ih q hq, List.map_cons, List.prod_cons]
    simp only [six, List.map_nil, List.prod_nil]
    simp only [Nat.succ_eq_add_one, pow_succ]
    push_cast
    field_simp
  | case6 j v k ih =>
    intro p h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [val_mul, val_append, val_scale, val_mul, val_mul, val_ext, val_sum, ih q hq, List.map_cons,
      List.prod_cons]
    simp only [six, rate_bare D.word _ (by norm_num : 3 ≤ 6), List.map_nil, List.prod_nil]
    simp only [Nat.succ_eq_add_one, pow_succ]
    push_cast
    field_simp
    ring
  | case7 j k v ih =>
    intro p h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [val_scale, ih q hq]
    simp [six, slot]
    ring
  | case8 => simp

theorem val_homS : ∀ (g p : Sparse), D.homS g = some p →
    val pt p = val (D.six a α y) g * (D.top a α ^ 2 * Electron.total (D.rest α) ^ 2)
  | [], p, h => by
    obtain rfl := Option.some.inj h
    simp
  | m :: g, p, h => by
    rw [homS] at h
    split at h
    · next b c hb hc =>
      obtain rfl := Option.some.inj h
      rw [val_append, val_scale, val_homV D a α y hT hS _ _ _ _ hb, val_homS g c hc, val_cons]
      simp only [List.map_nil, List.prod_nil]
      ring
    · exact absurd h (by simp)

theorem val_atomIs {S : Data} {i : ℕ} {g : Sparse} (h : D.atomIs S i g = true) :
    atomLowVal ![a] α y S i = val (D.six a α y) g := by
  simp only [atomIs, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨j, -, k, -, hP⟩, h2⟩ := h
  have h0 : val pt (seated 1 5 (S.p (S.at i).2)) ≠ 0 := by
    rw [val_eq hP, val_mul, val_pow, val_pow, val_top, val_sum]
    exact mul_ne_zero (pow_ne_zero _ hT) (pow_ne_zero _ hS)
  split at h2
  · next p hp =>
    have h3 := val_eq h2 pt
    rw [val_mul, val_mul, val_mul, val_pow, val_pow, val_top, val_sum,
      val_homS D a α y hT hS g p hp] at h3
    have h4 : D.top a α ^ 2 * Electron.total (D.rest α) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hT) (pow_ne_zero _ hS)
    rw [atomLowVal, div_eq_iff h0]
    refine mul_right_cancel₀ h4 (h3.trans ?_)
    ring
  · exact absurd h2 (by simp)

end Values

/-! ### Soundness -/

/-- The coefficients of term 1: the weighted sum of the coefficients of the word `u`. -/
def coeff (a : ℝ) (α : Fin 5 → ℝ) (k : Fin 4) : ℝ :=
  Real.exp (-a) * (Real.exp (-∑ j, D.rest α j) * (D.parts.map fun g =>
    (D.top a α)⁻¹ ^ 2 * val (D.six a α 0) g.1 * pairsCoeff D.word g.2 ![] (D.rest α) k).sum)

/-- The weights contain only the first two quantities. -/
def weightsOK : Bool := D.parts.all fun g => g.1.all fun m => m.2.all fun i => decide (i < 2)

theorem weight_const {g : Sparse} (h : (g.all fun m => m.2.all fun i => decide (i < 2)) = true)
    (a : ℝ) (α : Fin 5 → ℝ) (y : ℝ) : val (D.six a α y) g = val (D.six a α 0) g := by
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  unfold val
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  refine congrArg _ (congrArg List.prod (List.map_congr_left fun i hi => ?_))
  have := h m hm i hi
  interval_cases i <;> rfl

theorem second_smul (r A z : ℝ) (q : Fin 4 → ℝ) :
    second r (fun k => A * q k) z = A * second r q z := by
  simp only [second]
  ring

theorem second_sum {A : Type} (r z : ℝ) (L : List A) (F : A → Fin 4 → ℝ) :
    second r (fun k => (L.map fun g => F g k).sum) z = (L.map fun g => second r (F g) z).sum := by
  induction L with
  | nil => simp [second]
  | cons g L ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [second, List.map_cons, List.sum_cons]
    ring

/-- The numerator of term 1. -/
theorem val_target (htab : D.tablesOK = true) (a : ℝ) (α : Fin 5 → ℝ) (y : ℝ)
    (hS : Electron.total (D.rest α) ≠ 0) : val (D.six a α y) D.target =
      8 * Electron.total (D.rest α) ^ 2 * (D.parts.map fun g => val (D.six a α y) g.1 *
        second (massRate D.word ![] (D.rest α)) (pairsCoeff D.word g.2 ![] (D.rest α))
          (y ^ 2)).sum := by
  set β := D.rest α with hβ
  set c : Fin 9 → Fin 9 → ℝ := fun _ _ => (Electron.total β)⁻¹ * (1 / 2) with hc
  set μ : Fin 9 → ℝ := fun i => carry D.word i - carried D.word β (by norm_num) / Electron.total β
    with hμ
  have vc (i j : Fin 9) : val (D.six a α y) [(1, [2])] = 2 * c i j := by
    simp [val_cons, six, hc, ← hβ]
    ring
  have vm (i : Fin 9) : val (D.six a α y) (D.meanU i) = μ i := by
    rcases carry_cases D.word i with h | h
    · have h1 : massExt D.word i ≠ 1 := fun h2 => by
        rw [carry, h2] at h
        norm_num at h
      rw [meanU, ite_eq_right h1]
      simp [val_cons, six, hμ, h, ← hβ]
    · have h1 : massExt D.word i = 1 := by
        rw [carry] at h
        exact_mod_cast h
      rw [meanU, ite_eq_left h1]
      simp [val_cons, six, hμ, h, ← hβ]
      ring
  have hrow (P : List (Fin 9 × Fin 9)) (h2 : P.length ≤ 2)
      (h3 : ∀ p ∈ P, (p.1 : ℕ) < 3 ∧ (p.2 : ℕ) < 3) :
      pairCoeff (cov (massRow D.word) (massParam ![] β))
        (mean (massRow D.word) (massExt D.word) (massParam ![] β)) P = pairCoeff c μ P :=
    pairCoeff_congr h2 (fun p hp => ⟨(h3 p hp).1.trans (by norm_num), (h3 p hp).2.trans
      (by norm_num)⟩) (fun _ _ hi hj => cov_bare D.word β (by norm_num) hi hj)
      fun _ hi => mean_bare D.word β (by norm_num) hi
  have hpart (T : Pairs) (hT : ∀ r ∈ T, r.2.length ≤ 2 ∧ ∀ p ∈ r.2, (p.1 : ℕ) < 3 ∧ (p.2 : ℕ) < 3) :
      val (D.six a α y) (Sparse.total T fun r => scale r.1 []
        (secondS 4 5 (coeffS (fun _ _ => [(1, [2])]) D.meanU r.2))) =
      8 * Electron.total β ^ 2 *
        second (massRate D.word ![] β) (pairsCoeff D.word T ![] β) (y ^ 2) := by
    have e : pairsCoeff D.word T ![] β = fun k => (Electron.total β)⁻¹ ^ 2 *
        (T.map fun r => (r.1 : ℝ) * pairCoeff c μ r.2 k).sum := by
      funext k
      simp only [pairsCoeff, gU_bare D.word β (by norm_num : 3 ≤ 6)]
      refine congrArg _ (congrArg List.sum (List.map_congr_left fun r hr => ?_))
      rw [hrow r.2 (hT r hr).1 (hT r hr).2]
    rw [e, second_total, val_total, mul_assoc, ← mul_assoc (_ ^ 2), ← mul_pow, mul_inv_cancel₀ hS,
      one_pow, one_mul, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    rw [val_scale, val_second _ _ _ _ _ (val_coeff _ vc vm r.2)]
    simp only [six, ← hβ, List.map_nil, List.prod_nil]
    ring
  simp only [tablesOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htab
  rw [target]
  change val _ (Sparse.total D.parts _) = _
  rw [val_total, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
  rw [val_mul, hpart g.2 (htab g hg)]
  ring

/-- **Term 1 of the table is a sum of weights times one word without photons**, if the checks
succeed. -/
theorem term_of_check {S : Data} (hf : D.frameOK S = true) (ha : D.atomsOK S = true)
    (hn : D.numIs S = true) (ht : D.tablesOK = true) (hw : D.weightsOK = true)
    {a : ℝ} {α : Fin 5 → ℝ} (hT : D.top a α ≠ 0) (hS : Electron.total (D.rest α) ≠ 0) (y : ℝ) :
    ((only S 1).dens 4 ![a, α 0, α 1, α 2, α 3, α 4, y]).re =
      8 * iteratedDeriv 2 (expCurve (massRate D.word ![] (D.rest α)) (D.coeff a α)) (y ^ 2) := by
  have hpoint : ![a, α 0, α 1, α 2, α 3, α 4, y] = Fan.point (Fin.append ![a] α) y := by
    funext i
    fin_cases i <;> rfl
  have evs (p : Poly) := ev_seated (n := 1) (m := 5) ![a] α y (by norm_num) (by norm_num) p
  set q := Fan.point (Fin.append ![a] α) y with hq
  set x := slot ![a] α y with hx
  set R := massRate D.word ![] (D.rest α) with hR
  set Z := Electron.total (D.rest α) with hZ
  set U := D.top a α with hU
  simp only [frameOK, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨hnu, hu⟩, hex⟩ := hf
  have vu : val x (seated 1 5 (S.p (S.tm 1).u)) = U * Z := by
    rw [val_eq hu, val_mul, hx, val_top, val_sum]
  have hrate : val x (mul D.extS D.sumS ++ scale (-1) [] (mul D.extS D.extS)) = R * Z := by
    rw [val_append, val_scale, val_mul, val_mul, hx, val_ext, val_sum, hR,
      rate_bare D.word _ (by norm_num : 3 ≤ 6), ← hZ]
    simp only [List.map_nil, List.prod_nil]
    push_cast
    field_simp
    ring
  have hexp : ((S.tm 1).ex.map fun e => ev (S.p e.1) (ThmR.ext q) /
      ev (S.p e.2) (ThmR.ext q)).sum = ((a + Z + y ^ 2 * R : ℝ) : ℂ) := by
    split at hex
    · next i j c d hE =>
      simp only [Bool.and_eq_true] at hex
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hex
      rw [hE]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evs]
      rw [val_eq h1, val_eq h2, val_eq h3, val_eq h4, val_scale, hrate, val_cons, hx, val_sum, ← hx,
        ← hZ]
      have e8 : ((([8, 8] : List ℕ).map x).prod) = y ^ 2 := by simp [hx, slot, sq]
      have e0 : val x [(1, [])] = 1 := by simp [val_cons]
      have e1 : (([0] : List ℕ).map x).prod = a := by simp [hx, slot]
      rw [e8, e0, e1, ← Complex.ofReal_div, ← Complex.ofReal_div, add_zero, ← Complex.ofReal_add,
        Int.cast_one]
      refine congrArg _ ?_
      field_simp
    · exact absurd hex (by simp)
  have hpow : ev (S.p (S.tm 1).u) (ThmR.ext q) ^ (-(4 : ℂ) / 2) = (((U * Z)⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [evs, vu, show (-(4 : ℂ) / 2) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    push_cast
    rw [zpow_neg, inv_pow]
    rfl
  -- the numerator
  have hnum : val (atomLowVal ![a] α y S) (ofNum (S.tm 1).num) = val (D.six a α y) D.target := by
    rw [← val_eq hn, val_comp]
    simp only [atomsOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ha
    unfold val ofNum
    rw [List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    refine congrArg _ (congrArg List.prod (List.map_congr_left fun i hi => ?_))
    obtain ⟨p, hp, hi⟩ := List.mem_flatMap.mp hi
    obtain rfl := List.eq_of_mem_replicate hi
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (ha.2 m hm p hp)
    have hl : p.1 < D.atoms.length := by
      by_contra hl
      simp [List.getD, List.getElem?_eq_none (not_lt.mp hl)] at hg
    have h1 := ha.1 p.1 hl
    rw [hg] at h1
    rw [val_atomIs D a α y hT hS h1, atomOf, hg]
    rfl
  have hdens : (only S 1).dens 4 q = ((val (D.six a α y) D.target * (U * Z)⁻¹ ^ 2 *
      Real.exp (-(a + Z + y ^ 2 * R)) : ℝ) : ℂ) := by
    have e : (only S 1).dens 4 q = (∏ i : Fin 7, (q i : ℂ) ^ (S.nu.getD i 0 - 1)) *
        ([S.tm 1].map fun T => S.tval T 4 (ThmR.ext q)).sum := rfl
    have e1 : ∏ i : Fin 7, (q i : ℂ) ^ (S.nu.getD i 0 - 1) = 1 := by
      rw [hnu]
      refine Finset.prod_eq_one fun i _ => ?_
      fin_cases i <;> simp
    rw [e, e1, one_mul, List.map_singleton, List.sum_singleton, Data.tval, hq,
      num_low ![a] α y (by norm_num) (by norm_num), ← hq, hpow, hexp, hnum]
    push_cast
    rfl
  have hco : D.coeff a α = fun k => Real.exp (-a) * Real.exp (-Z) * (D.parts.map fun g =>
      (U⁻¹ ^ 2 * val (D.six a α 0) g.1 * pairsCoeff D.word g.2 ![] (D.rest α) k)).sum := by
    funext k
    rw [coeff, mul_assoc]
    rfl
  rw [hpoint, hdens, Complex.ofReal_re, val_target D ht a α y hS, expCurve_second, hco,
    second_smul, second_sum]
  simp only [second_smul]
  have hwv : ∀ g ∈ D.parts, val (D.six a α y) g.1 = val (D.six a α 0) g.1 := fun g hg =>
    weight_const D (by simpa only [weightsOK, List.all_eq_true] using
      (List.all_eq_true.mp hw g hg)) a α y
  have e2 : (D.parts.map fun g => U⁻¹ ^ 2 * val (D.six a α 0) g.1 *
      second R (pairsCoeff D.word g.2 ![] (D.rest α)) (y ^ 2)).sum =
      U⁻¹ ^ 2 * (D.parts.map fun g => val (D.six a α y) g.1 *
        second R (pairsCoeff D.word g.2 ![] (D.rest α)) (y ^ 2)).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
    rw [hwv g hg]
    ring
  rw [e2, ← hZ, mul_inv, mul_pow, neg_add, neg_add, Real.exp_add, Real.exp_add]
  have hZ2 : Z ^ 2 * Z⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hS, one_pow]
  linear_combination (8 * (D.parts.map fun g => val (D.six a α y) g.1 *
    second R (pairsCoeff D.word g.2 ![] (D.rest α)) (y ^ 2)).sum * U⁻¹ ^ 2 * Real.exp (-a) *
      Real.exp (-Z) * Real.exp (-(y ^ 2 * R))) * hZ2

end InnerData

end

end QED.FourLoop.QuenchedLoop.Electron
end
