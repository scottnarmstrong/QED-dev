/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.CopyOne
public import QED.FourLoop.SetOneD.ElectronLinkProof
public import QED.FourLoop.SetOneD.TraceMassForm
import QED.FourLoop.SetOneD.TraceMassBare
import QED.FourLoop.SetOneD.TraceMassPhoton
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The check that a word with mass insertions is term 0 of a table

The words with `n` photons and `m` electron lines have tables in `n + m + 1` variables: the photon
parameters, the electron parameters and `y`. `LinkMass S l m` says that term 0 of the table `S` is
the word `l`, with `massRate` and `massCoeff`; it is `LinkA` for these words.

The check is that of `QED.FourLoop.SetOneD.ElectronLink`. The word is written there with nine
variables, two photon parameters, six electron parameters and `y`. Here the variables of the table
are renamed to these (`seat`), and in the polynomials of the word the electron parameters that do
not occur are replaced by zero and the photon parameters that do not occur by one (`clear`).

* `linkMass_of_check`: the check suffices for the words with one photon and one mass insertion;
* `linkMass_of_check_bare`: the same for the words without photons;
* `linkOne_of_linkMass`: for one photon and one mass insertion `LinkMass` gives `Copies.LinkOne`.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Electron

open Sparse

/-! ### The statement -/

/-- **Term 0 of the table `S` is the word `l`** with `m` electron lines: 8 times the second
derivative of its density in the squared external momentum `y ^ 2`, at electron mass one. -/
def LinkMass {n : ℕ} (S : Data) (l : List (Letter n)) (m : ℕ) : Prop :=
  ∀ (t : Fin n → ℝ) (α : Fin m → ℝ), (∀ i, 0 < t i) → (∀ i, 0 < α i) → ∀ y : ℝ, 0 < y →
    8 * iteratedDeriv 2 (expCurve (massRate l t α) (massCoeff l t α)) (y ^ 2) =
      ((only S 0).dens 4 (Fan.point (Fin.append t α) y)).re

/-! ### The checks -/

section Check

/-- The number among the nine variables of the variable `k` of a table for `n` photons and `m`
electron lines. -/
def seat (n m k : ℕ) : ℕ :=
  if k < n then k else if k < n + m then k - n + 2 else if k = n + m then 8 else 9

/-- A polynomial of the table in the nine variables. -/
def seated (n m : ℕ) (p : Poly) : Sparse := p.map fun q => (q.2, (expand 0 q.1).map (seat n m))

/-- The electron parameters after the first `m` are replaced by zero, the photon parameters after
the first `n` by one. -/
def clear (n m : ℕ) (p : Sparse) : Sparse :=
  (p.filter fun q => q.2.all fun i => decide (i < m + 2 ∨ 8 ≤ i)).map fun q =>
    (q.1, q.2.filter fun i => decide (i < n ∨ 2 ≤ i))

/-- Twice the covariance of two different lines among the first `m`, in the atoms. -/
def LinkData.covLow (D : LinkData) (m : ℕ) (i j : Fin 9) : Sparse :=
  if (i : ℕ) < m ∧ (j : ℕ) < m ∧ i ≠ j then [((D.covAt i j).1, [(D.covAt i j).2])] else []

/-- The mean of a line among the first `m`, in the atoms. -/
def LinkData.meanLow (D : LinkData) (m : ℕ) (i : Fin 9) : Sparse :=
  if (i : ℕ) < m then [((D.meanAt i).1, [(D.meanAt i).2])] else []

variable {n : ℕ} (S : Data) (l : List (Letter n)) (m : ℕ) (D : LinkData)

/-- `c.1` times the atom `c.2` is the polynomial `p` over the denominator of term 0. -/
def atomLow (c : ℤ × ℕ) (p : Sparse) : Bool :=
  (decide (c.1 = 0) || decide ((S.at c.2).2 = (S.tm 0).u)) &&
    Sparse.same (Sparse.scale c.1 [] (seated n m (S.at c.2).1)) (clear n m p)

/-- The covariances are atoms. -/
def covLowOK : Bool := (List.finRange 9).all fun i => (List.finRange 9).all fun j =>
  if (i : ℕ) < m ∧ (j : ℕ) < m ∧ i ≠ j then
    atomLow (n := n) S m (D.covAt i j) (covS (l.map wide) i j) else true

/-- The means are atoms. -/
def meanLowOK : Bool := (List.finRange 9).all fun i =>
  if (i : ℕ) < m then atomLow (n := n) S m (D.meanAt i) (meanS (l.map wide) i) else true

/-- The determinant, the exponent and the atoms for `y` and for the rate. -/
def expLowOK : Bool :=
  decide (S.nu = List.replicate (n + m + 1) 1) &&
    Sparse.same (seated n m (S.p (S.tm 0).u)) (clear n m (detS (l.map wide))) &&
    atomLow (n := n) S m (1, D.rate) (radS (l.map wide)) &&
    Sparse.same (seated n m (S.at D.y).1) [(1, [8])] &&
    Sparse.same (seated n m (S.p (S.at D.y).2)) [(1, [])] &&
    match (S.tm 0).ex with
    | [(a, b), (c, d)] =>
      Sparse.same (seated n m (S.p a))
          ((List.finRange m).map fun i : Fin m => (1, [(i : ℕ) + 2])) &&
        Sparse.same (seated n m (S.p b)) [(1, [])] &&
        Sparse.same (seated n m (S.p c)) (Sparse.scale 1 [8, 8] (clear n m (radS (l.map wide)))) &&
        decide (d = (S.tm 0).u)
    | _ => false

/-- The numerator. -/
def numLowOK : Bool :=
  Sparse.sameTotal (massTable l) (fun r =>
    Sparse.scale r.1 [] (secondS D.rate D.y (coeffS (D.covLow m) (D.meanLow m) r.2)))
      (ofNum (S.tm 0).num)

end Check

noncomputable section

/-! ### The values of the tables -/

section Values

variable {n m : ℕ} (t : Fin n → ℝ) (α : Fin m → ℝ) (y : ℝ)

/-- The nine variables: photon parameters that do not occur are one, electron parameters that do not
occur are zero. -/
def slot (i : ℕ) : ℝ :=
  if i < 2 then (if h : i < n then t ⟨i, h⟩ else 1)
  else if i < 8 then (if h : i - 2 < m then α ⟨i - 2, h⟩ else 0) else if i = 8 then y else 1

theorem slot_lineVar (i : Fin 9) : val (slot t α y) (lineVar i) = massParam t α i := by
  fin_cases i <;> simp [lineVar, val_cons, slot, massParam, lineParam]

theorem ext_slot (hn : n ≤ 2) (hm : m ≤ 6) (k : ℕ) :
    ThmR.ext (Fan.point (Fin.append t α) y) k = (slot t α y (seat n m k) : ℂ) := by
  unfold ThmR.ext seat
  rcases lt_trichotomy k (n + m) with h | h | h
  · have h1 : k < n + m + 1 := by omega
    have e : (⟨k, h1⟩ : Fin (n + m + 1)) = Fin.castSucc ⟨k, h⟩ := rfl
    rw [dite_eq_left h1, e, Fan.point, Fin.snoc_castSucc]
    by_cases h2 : k < n
    · have e2 : (⟨k, h⟩ : Fin (n + m)) = Fin.castAdd m ⟨k, h2⟩ := rfl
      rw [e2, Fin.append_left, ite_eq_left h2, slot, ite_eq_left (by omega), dite_eq_left h2]
    · have e2 : (⟨k, h⟩ : Fin (n + m)) = Fin.natAdd n ⟨k - n, by omega⟩ := by
        ext
        simp only [Fin.val_natAdd]
        omega
      have h3 : k - n + 2 - 2 < m := by omega
      rw [e2, Fin.append_right, ite_eq_right h2, ite_eq_left h, slot, ite_eq_right (by omega),
        ite_eq_left (by omega), dite_eq_left h3]
      rfl
  · subst h
    have e : (⟨n + m, by omega⟩ : Fin (n + m + 1)) = Fin.last (n + m) := rfl
    rw [dite_eq_left (by omega), e, Fan.point, Fin.snoc_last, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl]
    simp [slot]
  · rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp [slot]

theorem prod_clear (v : List ℕ) :
    ((v.filter fun i => decide (i < n ∨ 2 ≤ i)).map (slot t α y)).prod =
      (v.map (slot t α y)).prod := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    by_cases h : i < n ∨ 2 ≤ i
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.prod_cons, ih,
        List.map_cons, List.prod_cons]
    · have h1 : slot t α y i = 1 := by
        rw [slot, ite_eq_left (by omega), dite_eq_right (by omega)]
      rw [List.filter_cons_of_neg (by simpa using h), ih, List.map_cons, List.prod_cons, h1,
        one_mul]

theorem val_clear (p : Sparse) :
    val (slot t α y) (clear n m p) = val (slot t α y) p := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    unfold clear at ih ⊢
    by_cases h : (q.2.all fun i => decide (i < m + 2 ∨ 8 ≤ i)) = true
    · rw [List.filter_cons, ite_eq_left h, List.map_cons, val_cons, val_cons, ih, prod_clear]
    · rw [List.filter_cons, ite_eq_right h, ih, val_cons]
      simp only [List.all_eq_true, decide_eq_true_eq, not_forall] at h
      obtain ⟨i, hi, h2⟩ := h
      have h1 : slot t α y i = 0 := by
        rw [slot, ite_eq_right (by omega), ite_eq_left (by omega), dite_eq_right (by omega)]
      rw [List.prod_eq_zero (List.mem_map.mpr ⟨i, hi, h1⟩), mul_zero, zero_add]

/-- The point of the table, at which its polynomials are evaluated. -/
local notation "pt" => ThmR.ext (Fan.point (Fin.append t α) y)

variable (hn : n ≤ 2) (hm : m ≤ 6)

include hn hm

theorem ev_seated (p : Poly) : ev p pt = (val (slot t α y) (seated n m p) : ℂ) := by
  have h : pt = fun i => ((fun k => slot t α y (seat n m k)) (i + 0) : ℂ) :=
    funext fun i => ext_slot t α y hn hm i
  rw [h]
  induction p with
  | nil => simp [ev, seated]
  | cons q p ih =>
    have e1 (x : ℕ → ℂ) : ev (q :: p) x = (q.2 : ℂ) * evM q.1 x + ev p x := by simp [ev]
    have e2 : seated n m (q :: p) = (q.2, (expand 0 q.1).map (seat n m)) :: seated n m p := rfl
    rw [e1, e2, ih, val_cons, evM_expand (fun k => slot t α y (seat n m k)), List.map_map]
    push_cast
    rfl

omit hn hm in
/-- The values of the atoms. -/
def atomLowVal (S : Data) (i : ℕ) : ℝ :=
  val (slot t α y) (seated n m (S.at i).1) / val (slot t α y) (seated n m (S.p (S.at i).2))

theorem evA_low (S : Data) (v : List (ℕ × ℕ)) : S.evA v pt =
    (((v.flatMap fun p => List.replicate p.2 p.1).map (atomLowVal t α y S)).prod : ℝ) := by
  induction v with
  | nil => simp [Data.evA]
  | cons p v ih =>
    have e : S.evA (p :: v) pt = (ev (S.at p.1).1 pt / ev (S.p (S.at p.1).2) pt) ^ p.2 *
        S.evA v pt := by simp [Data.evA]
    rw [e, ih, ev_seated t α y hn hm, ev_seated t α y hn hm, List.flatMap_cons, List.map_append,
      List.prod_append, List.map_replicate, List.prod_replicate, atomLowVal]
    push_cast
    rfl

theorem num_low (S : Data) (v : List (List ℤ × List (ℕ × ℕ))) :
    (v.map fun q => evC q.1 4 * S.evA q.2 pt).sum = (val (atomLowVal t α y S) (ofNum v) : ℂ) := by
  induction v with
  | nil => simp [ofNum]
  | cons q v ih =>
    have e : ofNum (q :: v) = (atFour q.1, q.2.flatMap fun p => List.replicate p.2 p.1) ::
      ofNum v := rfl
    rw [List.map_cons, List.sum_cons, ih, e, val_cons, evC_atFour, evA_low t α y hn hm]
    push_cast
    rfl

omit hn hm in
theorem atomLow_val {S : Data} {c : ℤ × ℕ} {P : Sparse} (h : atomLow (n := n) S m c P = true)
    {U : ℝ} (hU : U ≠ 0) (hu : val (slot t α y) (seated n m (S.p (S.tm 0).u)) = U) {v : ℝ}
    (hv : val (slot t α y) P = v * U) : (c.1 : ℝ) * atomLowVal t α y S c.2 = v := by
  simp only [atomLow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have h2 := val_eq h.2 (slot t α y)
  rw [val_clear t α y, val_scale, hv, List.map_nil, List.prod_nil, mul_one] at h2
  rcases h.1 with h1 | h1
  · rw [h1] at h2 ⊢
    have h4 : v * U = 0 := by rw [← h2]; simp
    simp [(mul_eq_zero.mp h4).resolve_right hU]
  · rw [atomLowVal, h1, hu, ← mul_div_assoc, h2, mul_div_cancel_right₀ _ hU]

end Values

/-! ### The numerator -/

/-- The coefficients depend only on the lines that occur. -/
theorem pairCoeff_low {c c' : Fin 9 → Fin 9 → ℝ} {μ μ' : Fin 9 → ℝ} {m : ℕ}
    (hc : ∀ i j : Fin 9, (i : ℕ) < m → (j : ℕ) < m → i ≠ j → c i j = c' i j)
    (hμ : ∀ i : Fin 9, (i : ℕ) < m → μ i = μ' i)
    {P : List (Fin 9 × Fin 9)} (hP : P.length ≤ 2) (hn : (P.flatMap fun p => [p.1, p.2]).Nodup)
    (h6 : ∀ p ∈ P, (p.1 : ℕ) < m ∧ (p.2 : ℕ) < m) : pairCoeff c μ P = pairCoeff c' μ' P := by
  match P with
  | [] => rfl
  | [p] =>
    obtain ⟨a1, a2⟩ := h6 p (by simp)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_cons,
      List.mem_singleton] at hn
    simp only [pairCoeff, hc _ _ a1 a2 hn.1, hμ _ a1, hμ _ a2]
  | [p, q] =>
    obtain ⟨a1, a2⟩ := h6 p (by simp)
    obtain ⟨b1, b2⟩ := h6 q (by simp)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, -⟩ := hn
    simp only [pairCoeff, linkFree, linkMean, hc _ _ a1 a2 h12, hc _ _ a1 b1 h13, hc _ _ a1 b2 h14,
      hc _ _ a2 b1 h23, hc _ _ a2 b2 h24, hc _ _ b1 b2 h34, hμ _ a1, hμ _ a2, hμ _ b1, hμ _ b2]
  | _ :: _ :: _ :: _ => simp at hP

theorem second_total (r z A : ℝ) (L : List (ℤ × List (Fin 9 × Fin 9)))
    (F : List (Fin 9 × Fin 9) → Fin 4 → ℝ) :
    second r (fun k => A * (L.map fun q => (q.1 : ℝ) * F q.2 k).sum) z =
      A * (L.map fun q => (q.1 : ℝ) * second r (F q.2) z).sum := by
  induction L with
  | nil => simp [second]
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add, ← ih]
    simp only [second]
    ring

/-! ### Soundness -/

/-- The four checks suffice if the determinant of the word does not vanish. -/
theorem link_core {S : Data} {n m c : ℕ} {l : List (Letter n)} {D : LinkData} (hn : n ≤ 2)
    (hm : m ≤ 6) (hdet : ∀ (t : Fin n → ℝ) (α : Fin m → ℝ), (∀ i, 0 < t i) → (∀ i, 0 < α i) →
      gU (massRow l) (massParam t α) ≠ 0)
    (hs : TableSpec m c l) (he : expLowOK S l m D = true) (hmo : meanLowOK S l m D = true)
    (hco : covLowOK S l m D = true) (hno : numLowOK S l m D = true) : LinkMass S l m := by
  intro t α ht hα y hy
  have hU := hdet t α ht hα
  set β := massParam t α with hβ
  set U := gU (massRow l) β with hUd
  set Y := atomLowVal t α y S with hY
  set x := slot t α y with hx
  have hv : ∀ i, val x (lineVar i) = β i := slot_lineVar t α y
  have hw : rad (massRow l) (massExt l) β = massRate l t α := rfl
  -- the exponent
  simp only [expLowOK, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨hnu, hu⟩, hr⟩, hy1⟩, hy2⟩, hex⟩ := he
  have vu : val x (seated n m (S.p (S.tm 0).u)) = U := by
    rw [val_eq hu, val_clear t α y]
    exact val_det (l.map wide) hv
  have vrad : val x (radS (l.map wide)) = massRate l t α * U := val_rad (l.map wide) hv hU
  have vr : Y D.rate = massRate l t α := by
    have := atomLow_val t α y hr hU vu vrad
    rw [← this]
    simp [hY]
  have vy : Y D.y = y := by
    rw [hY, atomLowVal, val_eq hy1, val_eq hy2]
    simp [val_cons, slot]
  -- the means and the covariances
  let c' : Fin 9 → Fin 9 → ℝ := fun i j =>
    if (i : ℕ) < m ∧ (j : ℕ) < m ∧ i ≠ j then cov (massRow l) β i j else 0
  let m' : Fin 9 → ℝ := fun i => if (i : ℕ) < m then mean (massRow l) (massExt l) β i else 0
  have hc (i j : Fin 9) : val Y (D.covLow m i j) = 2 * c' i j := by
    simp only [covLowOK, List.all_eq_true] at hco
    have h := hco i (List.mem_finRange i) j (List.mem_finRange j)
    simp only [c', LinkData.covLow]
    split
    · next h1 =>
      rw [ite_eq_left h1] at h
      have h2 : ((D.covAt i j).1 : ℝ) * Y (D.covAt i j).2 = 2 * cov (massRow l) β i j :=
        atomLow_val t α y h hU vu (val_cov (l.map wide) hv hU i j)
      simpa [val_cons] using h2
    · simp
  have hμ (i : Fin 9) : val Y (D.meanLow m i) = m' i := by
    simp only [meanLowOK, List.all_eq_true] at hmo
    have h := hmo i (List.mem_finRange i)
    simp only [m', LinkData.meanLow]
    split
    · next h1 =>
      rw [ite_eq_left h1] at h
      have h2 : ((D.meanAt i).1 : ℝ) * Y (D.meanAt i).2 = mean (massRow l) (massExt l) β i :=
        atomLow_val t α y h hU vu (val_mean (l.map wide) hv hU i)
      simpa [val_cons] using h2
    · simp
  -- the numerator
  have hnum : val Y (ofNum (S.tm 0).num) = 8 * ((massTable l).map fun q => (q.1 : ℝ) *
      second (massRate l t α)
        (pairCoeff (cov (massRow l) β) (mean (massRow l) (massExt l) β) q.2) (y ^ 2)).sum := by
    rw [← total_eq hno, val_total, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun r hrow => ?_)
    obtain ⟨h1, h2, h3⟩ := hs.2.2 r hrow
    have e : pairCoeff (cov (massRow l) β) (mean (massRow l) (massExt l) β) r.2 =
        pairCoeff c' m' r.2 :=
      pairCoeff_low (fun i j a b c => (ite_eq_left ⟨a, b, c⟩).symm)
        (fun i a => (ite_eq_left a).symm) h1 h2 h3
    rw [val_scale, val_second Y _ _ _ _ (val_coeff Y hc hμ r.2), vr, vy, e, List.map_nil,
      List.prod_nil]
    ring
  -- the determinant and the exponent
  have hpow : ev (S.p (S.tm 0).u) (ThmR.ext (Fan.point (Fin.append t α) y)) ^ (-(4 : ℂ) / 2) =
      ((U⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [ev_seated t α y hn hm, ← hx, vu, show (-(4 : ℂ) / 2) = ((-2 : ℤ) : ℂ) by norm_num,
      Complex.cpow_intCast]
    push_cast
    rw [zpow_neg, inv_pow]
    rfl
  have hexp : ((S.tm 0).ex.map fun e => ev (S.p e.1) (ThmR.ext (Fan.point (Fin.append t α) y)) /
      ev (S.p e.2) (ThmR.ext (Fan.point (Fin.append t α) y))).sum =
        ((∑ i, α i + y ^ 2 * massRate l t α : ℝ) : ℂ) := by
    split at hex
    · next a b c d hT =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hex
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hex
      rw [hT]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ev_seated t α y hn hm]
      rw [← hx, val_eq h1, val_eq h2, val_eq h3, h4, vu, val_scale, hx, val_clear t α y, ← hx,
        vrad]
      have e8 : ((([8, 8] : List ℕ).map x).prod) = y ^ 2 := by simp [hx, slot, sq]
      have e1 : val x ((List.finRange m).map fun i : Fin m => (1, [(i : ℕ) + 2])) = ∑ i, α i := by
        rw [val, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h5 : ¬((i : ℕ) + 2 < 2) := by omega
        have h6 : (i : ℕ) + 2 < 8 := by omega
        simp [hx, slot, h6]
      have e0 : val x [(1, [])] = 1 := by simp [val_cons]
      rw [e8, e1, e0, ← Complex.ofReal_div, ← Complex.ofReal_div]
      rw [add_zero, ← Complex.ofReal_add, Int.cast_one]
      refine congrArg _ ?_
      field_simp
    · exact absurd hex (by simp)
  have hdens : (only S 0).dens 4 (Fan.point (Fin.append t α) y) =
      ((val Y (ofNum (S.tm 0).num) * U⁻¹ ^ 2 *
        Real.exp (-(∑ i, α i + y ^ 2 * massRate l t α)) : ℝ) : ℂ) := by
    set q := Fan.point (Fin.append t α) y with hq
    have e : (only S 0).dens 4 q =
        (∏ i : Fin (n + m + 1), (q i : ℂ) ^ (S.nu.getD i 0 - 1)) *
          ([S.tm 0].map fun T => S.tval T 4 (ThmR.ext q)).sum := rfl
    have e1 : ∏ i : Fin (n + m + 1), (q i : ℂ) ^ (S.nu.getD i 0 - 1) = 1 := by
      rw [hnu]
      refine Finset.prod_eq_one fun i _ => ?_
      simp [List.getD, i.isLt]
    rw [e, e1, one_mul, List.map_singleton, List.sum_singleton, Data.tval, hq,
      num_low t α y hn hm, hpow, hexp]
    push_cast
    rfl
  have hq : massCoeff l t α = fun k => U⁻¹ ^ 2 * Real.exp (-∑ i, α i) *
      ((massTable l).map fun q => (q.1 : ℝ) *
        pairCoeff (cov (massRow l) β) (mean (massRow l) (massExt l) β) q.2 k).sum := rfl
  rw [hdens, Complex.ofReal_re, hnum, expCurve_second, hq,
    second_total _ _ _ _ (pairCoeff (cov (massRow l) β) (mean (massRow l) (massExt l) β)), neg_add,
    Real.exp_add]
  ring

/-- **Term 0 of the table is the word, if the four checks succeed**, for the words with one photon
and one mass insertion. -/
theorem linkMass_of_check {S : Data} {l : List (Letter 1)} {D : LinkData}
    (hl : l ∈ loopWords 1 1) (he : expLowOK S l 5 D = true) (hmo : meanLowOK S l 5 D = true)
    (hco : covLowOK S l 5 D = true) (hno : numLowOK S l 5 D = true) : LinkMass S l 5 :=
  link_core (by norm_num) (by norm_num)
    (fun _ _ ht hα => (posDef_photon l ht hα).det_pos.ne') (massTable_one l hl) he hmo hco hno

/-- **Term 0 of the table is the word, if the four checks succeed**, for the words without
photons. -/
theorem linkMass_of_check_bare {S : Data} {m c : ℕ} [NeZero m] {l : List (Letter 0)}
    {D : LinkData} (hm : m ≤ 6) (hs : TableSpec m c l) (he : expLowOK S l m D = true)
    (hmo : meanLowOK S l m D = true) (hco : covLowOK S l m D = true)
    (hno : numLowOK S l m D = true) : LinkMass S l m := by
  refine link_core (by norm_num) hm (fun t α _ hα => ?_) hs he hmo hco hno
  rw [Subsingleton.elim t ![]]
  exact (posDef_bare l α hm (Finset.sum_pos (fun i _ => hα i)
    ⟨0, Finset.mem_univ _⟩)).det_pos.ne'

/-- For one photon and five electron lines this is `LinkOne`. -/
theorem linkOne_of_linkMass {S : Data} {l : List (Letter 1)} (h : LinkMass S l 5) :
    Copies.LinkOne S l := by
  intro a ha α hα y hy
  have e : Fan.point (Fin.append ![a] α) y = ![a, α 0, α 1, α 2, α 3, α 4, y] := by
    funext i
    fin_cases i <;> rfl
  have ht : ∀ i, 0 < (![a] : Fin 1 → ℝ) i := fun i => by
    fin_cases i
    exact ha
  rw [← e]
  exact h ![a] α ht hα y hy

end

end QED.FourLoop.QuenchedLoop.Electron
end
