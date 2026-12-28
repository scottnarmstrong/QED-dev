/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowTestSound
import Mathlib.Data.List.GetD
import Mathlib.Tactic.LinearCombination

/-!
# A test for the row at a singular point

The system, the singular terms of the rows on both sides of the point `a / b`, and multipliers are
given by integers. The test computes with integers. If it is true, then the coefficients of all
singular functions vanish on every solution, and the finite parts of the two rows are related by
one more row. The multipliers express each of these coefficients by the equations of the system,
differentiated at the point, and by further rows that vanish on the solution at the point.

All rows are stored by columns: `Q[j][n]` is the list of the entries of the function `j` in the
order `n`, for all rows. The rows are, in this sequence, the difference of the finite parts, the
terms on the left (`Data.P`), the terms on the right (`Data.P'`), and the further rows. So there is
one independent test for each function, and the functions can be tested in blocks.

* `Head`: the singular function of a term;
* `dataOk`, `blockOk`: the tests, for the data and for a block of functions;
* `SingTest`, `SingTest.of_blocks`: all tests together;
* `SingTest.sound`: the meaning;
* `endOk_of_test`, `jointOk_of_test`: the conditions of `RowData`.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Packed

open Filter Topology Set Matrix QED.Quadrature.ComplexPanel

/-- **The singular function of a term**: `√(|x - p| / ρ) ^ s * log (|x - p| / ρ) ^ t / (x - p) ^ k`.
The scale `ρ` does not occur in the test. -/
structure Head where
  /-- the power of the square root -/
  s : ℕ
  /-- the power of the logarithm -/
  t : ℕ
  /-- the order of the pole -/
  k : ℕ

/-- An identity: the coefficient of a singular function vanishes, on the left (`side = 0`) or on the
right (`side = 1`), or the finite parts are related (`side = 2`). -/
structure Key where
  /-- the side -/
  side : ℕ
  /-- the power of the square root -/
  s : ℕ
  /-- the power of the logarithm -/
  t : ℕ
  /-- the order of the pole -/
  r : ℕ

/-- **The data of the test**, without the system and the rows. -/
structure Data where
  /-- the point is `a / b` -/
  a : ℤ
  /-- the denominator of the point -/
  b : ℕ
  /-- the common denominator of the rows -/
  n : ℕ
  /-- a bound of the degrees in the system -/
  D : ℕ
  /-- a bound of the orders of the derivatives -/
  L : ℕ
  /-- the base -/
  B : ℕ
  /-- the number of equations in a chunk of the multipliers -/
  K : ℕ
  /-- the powers of the square root and of the logarithm that occur -/
  keys : List (ℕ × ℕ)
  /-- the largest order of a pole -/
  R : ℕ
  /-- the terms on the left -/
  P : List Head
  /-- the terms on the right -/
  P' : List Head
  /-- for each further row the numbers of the identities and the factors -/
  xs : List (List (ℕ × ℤ))
  /-- the multipliers, by orders, chunks and equations -/
  ms : List (List (List (List Use)))
  /-- the largest order of each function -/
  os : List ℕ

noncomputable section

/-! ### The identities -/

/-- The coefficients that have to vanish, nothing for an empty list. -/
def condsOf (side : ℕ) (keys : List (ℕ × ℕ)) (R : ℕ) (P : List Head) : List Key :=
  cond P.isEmpty [] (keys.flatMap fun k => (List.range (R + 1)).flatMap fun r =>
    cond (or (Nat.blt 0 r) (and (Nat.beq k.1 0) (Nat.blt 0 k.2))) [⟨side, k.1, k.2, r⟩] [])

/-- The factor of a term in an identity. -/
def headV (b : ℕ) (σ : ℤ) (side : ℕ) (h : Head) (K : Key) : ℤ :=
  cond (and (and (Nat.beq h.s K.s) (Nat.beq h.t K.t)) (and (Nat.ble K.r h.k)
    (or (Nat.beq K.side side) (Nat.beq K.side 2)))) (Int.mul σ (Int.ofNat (Nat.pow b h.k))) 0

/-- The uses of a term in the identities `l`, which have the numbers from `c` on. -/
def headU (b : ℕ) (σ : ℤ) (side : ℕ) (h : Head) (l : List Key) : ℕ → List Use :=
  List.rec (fun _ => []) (fun K _ ih c =>
    ⟨c, Nat.sub h.k K.r, headV b σ side h K⟩ :: ih (Nat.succ c)) l

namespace Data

/-- All identities. -/
def ids (d : Data) : List Key :=
  condsOf 0 d.keys d.R d.P ++ (condsOf 1 d.keys d.R d.P' ++ [⟨2, 0, 0, 0⟩])

/-- The uses of all rows. -/
def us (d : Data) : List (List Use) :=
  [⟨Nat.pred d.ids.length, 0, 1⟩] :: ((d.P.map fun h => headU d.b 1 0 h d.ids 0) ++
    ((d.P'.map fun h => headU d.b (-1) 1 h d.ids 0) ++ d.xs.map (List.map fun e => ⟨e.1, 0, e.2⟩)))

end Data

/-! ### The tests -/

/-- The value of `p` is true for all numbers below `n`. -/
def allN (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun i ih => and (p i) ih) n

/-- The value of `p` is true for all elements. -/
def allL {γ : Type} (p : γ → Bool) (l : List γ) : Bool :=
  List.rec true (fun x _ ih => and (p x) ih) l

/-- All terms are in the range of the test. -/
def cover (d : Data) (P : List Head) : Bool :=
  P.all fun q => decide ((q.s, q.t) ∈ d.keys ∧ q.k ≤ d.R ∧ q.k ≤ d.L)

/-- **The test of the data**, for `N` functions. -/
def dataOk (d : Data) (N : ℕ) : Bool :=
  and (and (and (Nat.blt 0 d.b) (Nat.blt 0 d.n)) (and (cover d d.P) (cover d d.P')))
    (bindN d.ids.length fun C => and (allL (allL fun e => Nat.blt e.1 C) d.xs)
      (and (allL (allL (allL (allL fun u => and (Nat.blt u.c C) (Nat.blt u.k d.L)))) d.ms)
        (allN d.ms.length fun n => allN N fun i =>
          or (usesOf d.K d.ms n i).isEmpty (Nat.ble n (at' 0 d.os i)))))

/-- The degrees are at most `D`. -/
def degOk (D : ℕ) : List (List ℤ) → Bool := allL fun l => Nat.ble l.length (Nat.add D 1)

/-- The cells of a function for all orders from `n` on. -/
def ordsOk (d : Data) (V : Env ℤ) (W : Env ℕ) (T : ℕ) (j : ℕ) (s : Col)
    (q : List (List (List ℤ))) : ℕ → Bool := List.rec (fun _ => true) (fun q _ ih n =>
  and (and (Nat.beq (Nat.mod (Int.natAbs (cell (zOps d.B) d.b d.D d.K V s.e s.ent n q j)) T) 0)
    (Nat.blt (cell nOps d.b d.D d.K W s.e s.ent n q j) d.B)) (ih (Nat.succ n))) q

/-- The test of the function `j`, if the factors are known. -/
def colOk (d : Data) (N : ℕ) (V : Env ℤ) (W : Env ℕ) (T : ℕ) (j : ℕ) (s : Col)
    (q : List (List (List ℤ))) : Bool :=
  and (and (Nat.blt (at' 0 d.os j) q.length) (and (degOk d.D s.e)
    (allL (fun x => and (Nat.blt x.1 N) (degOk d.D x.2)) s.ent))) (ordsOk d V W T j s q 0)

/-- The tests of the functions from `j` on. -/
def colsOk (d : Data) (N : ℕ) (V : Env ℤ) (W : Env ℕ) (T : ℕ) (S : List Col) :
    ℕ → List (List (List (List ℤ))) → Bool :=
  List.rec (fun _ _ => true) (fun s _ ih j Q => List.rec false (fun q Q _ =>
    and (colOk d N V W T j s q) (ih (Nat.succ j) Q)) Q) S

/-- **The test of a block** of `m` functions from `j` on, with their columns `S` and their entries
`Q` in the rows. -/
def blockOk (d : Data) (N j m : ℕ) (S : List Col) (Q : List (List (List (List ℤ)))) : Bool :=
  and (and (Nat.beq S.length m) (Nat.beq Q.length m)) (bindN d.ids.length fun C =>
    bindN (Nat.pow d.B (Nat.mul C (Nat.add d.L 1))) fun T =>
      withEnv (zOps d.B) d.a C d.L d.ms d.us fun V => withEnv nOps d.a C d.L d.ms d.us fun W =>
        colsOk d N V W T S j Q)

/-- The test of one function. -/
def colTest (d : Data) (N j : ℕ) (s : Col) (q : List (List (List ℤ))) : Bool :=
  colOk d N (envOf (zOps d.B) d.a d.ids.length d.L d.ms d.us)
    (envOf nOps d.a d.ids.length d.L d.ms d.us) (d.B ^ (d.ids.length * (d.L + 1))) j s q

/-- **All tests are true**, for `N` functions with the columns `S` and the entries `Q`. -/
structure SingTest (d : Data) (N : ℕ) (S : List Col) (Q : List (List (List (List ℤ)))) : Prop where
  /-- the test of the data -/
  data : dataOk d N = true
  /-- the tests of the functions -/
  col : ∀ j < N, colTest d N j (S.getD j default) (Q.getD j []) = true

/-- The tests of a list of blocks, from the function `j` on. -/
def BlocksOk (d : Data) (N : ℕ) : ℕ → List (ℕ × List Col × List (List (List (List ℤ)))) → Prop
  | _, [] => True
  | j, X :: l => blockOk d N j X.1 X.2.1 X.2.2 = true ∧ BlocksOk d N (j + X.1) l

theorem colsOk_get {d : Data} {N : ℕ} {V : Env ℤ} {W : Env ℕ} {T : ℕ} {S : List Col} :
    ∀ {j : ℕ} {Q : List (List (List (List ℤ)))}, colsOk d N V W T S j Q = true →
      ∀ t < S.length, colOk d N V W T (j + t) (S.getD t default) (Q.getD t []) = true := by
  induction S with
  | nil => exact fun _ t ht => absurd ht (Nat.not_lt_zero _)
  | cons s S ih =>
    intro j Q h t ht
    cases Q with
    | nil => exact absurd h Bool.false_ne_true
    | cons q Q =>
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
      cases t with
      | zero => exact h1
      | succ t =>
        have h3 := ih h2 t (Nat.lt_of_succ_lt_succ ht)
        rwa [show j.succ + t = j + (t + 1) by omega] at h3

theorem blockOk_get {d : Data} {N j m : ℕ} {S : List Col} {Q : List (List (List (List ℤ)))}
    (h : blockOk d N j m S Q = true) : S.length = m ∧ Q.length = m ∧
      ∀ t < m, colTest d N (j + t) (S.getD t default) (Q.getD t []) = true := by
  simp only [blockOk, bindN_eq, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [withEnv_eq (o := zOps d.B) bindZ_eq, withEnv_eq (o := nOps) bindN_eq] at h3
  exact ⟨h1, h2, fun t ht => colsOk_get h3 t (h1 ▸ ht)⟩

theorem BlocksOk.get {d : Data} {N : ℕ} : ∀ {l : List (ℕ × List Col × List (List (List (List ℤ))))}
    {j : ℕ}, BlocksOk d N j l → ∀ t < (l.map (·.1)).sum, colTest d N (j + t)
      ((l.flatMap (·.2.1)).getD t default) ((l.flatMap (·.2.2)).getD t []) = true
  | [], _, _, t, ht => absurd ht (Nat.not_lt_zero _)
  | X :: l, j, h, t, ht => by
    obtain ⟨h1, h2, h3⟩ := blockOk_get h.1
    rw [List.map_cons, List.sum_cons] at ht
    rw [List.flatMap_cons, List.flatMap_cons]
    by_cases h4 : t < X.1
    · rw [List.getD_append _ _ _ _ (h1 ▸ h4), List.getD_append _ _ _ _ (h2 ▸ h4)]
      exact h3 t h4
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
        h1, h2]
      have h5 := BlocksOk.get h.2 (t - X.1) (by omega)
      rwa [show j + X.1 + (t - X.1) = j + t by omega] at h5

/-- **The tests of the blocks** give all tests. -/
theorem SingTest.of_blocks {d : Data} {N : ℕ} (h : dataOk d N = true)
    (l : List (ℕ × List Col × List (List (List (List ℤ))))) (hl : BlocksOk d N 0 l)
    (hN : (l.map (·.1)).sum = N) : SingTest d N (l.flatMap (·.2.1)) (l.flatMap (·.2.2)) :=
  ⟨h, fun j hj => by simpa using hl.get j (hN ▸ hj)⟩

theorem allN_iff {n : ℕ} {p : ℕ → Bool} : allN n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => exact ⟨fun _ i hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ n ih =>
    refine (Bool.and_eq_true _ _).to_iff.trans ⟨fun h i hi => ?_, fun h => ⟨h n (by omega),
      ih.2 fun i hi => h i (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
    exacts [ih.1 h.2 i h1, h.1]

theorem allL_iff {γ : Type} {p : γ → Bool} {l : List γ} :
    allL p l = true ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp [allL]
  | cons x l ih =>
    rw [List.forall_mem_cons, ← ih]
    exact (Bool.and_eq_true _ _).to_iff

theorem ordsOk_get {d : Data} {j : ℕ} {s : Col} {M : ℕ} {ms : List (List (List (List Use)))}
    {us : List (List Use)} {N : ℕ} {q : List (List (List ℤ))} : ∀ {n : ℕ},
    ordsOk d (envOf (zOps d.B) d.a M d.L ms us) (envOf nOps d.a M d.L ms us) (d.B ^ N) j s q n =
      true → ∀ t < q.length, ∀ k < N, (cell pOps d.b d.D d.K (envOf pOps d.a M d.L ms us) s.e s.ent
        (n + t) (q.getD t []) j).coeff k = 0 := by
  induction q with
  | nil => exact fun _ t ht => absurd ht (Nat.not_lt_zero _)
  | cons q l ih =>
    intro n h t ht
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).to_iff.1 h1
    cases t with
    | zero => exact coeff_cell (Nat.eq_of_beq_eq_true h3) (Nat.blt_eq.mp h4)
    | succ t =>
      have h5 := ih h2 t (Nat.lt_of_succ_lt_succ ht)
      rwa [show n.succ + t = n + (t + 1) by omega] at h5

/-! ### The meaning of the identities -/

variable {N : ℕ} {o : Fin N → ℕ} {Q : List (List (List (List ℤ)))} {G : ℝ → Ord o → ℝ} {p : ℝ}
  {a : ℤ} {b n : ℕ}

/-- The terms with the singular functions `P`. Their rows are those of `Q` from the number `r` on,
with the common denominator `n`, as polynomials in `b x - a`. -/
def terms (Q : List (List (List (List ℤ)))) (a : ℤ) (b n r : ℕ) (P : List Head) (t : Fin P.length) :
    Term (Ord o) where
  s := P[t].s
  b := P[t].t
  a := P[t].k
  q x i := rowQ Q (r + t) ((b : ℝ) * x - a) i / n

/-- The row `r` at the point, with the denominator `n`. -/
def vec (Q : List (List (List (List ℤ)))) (n r : ℕ) (i : Ord o) : ℝ := rowQ Q r 0 i / n

theorem analyticAt_rowQ (r : ℕ) (i : Ord o) :
    AnalyticAt ℝ (fun x => rowQ Q r ((b : ℝ) * x - a) i) p := analyticAt_evp _

theorem analyticAt_terms (r : ℕ) (P : List Head) (t : Fin P.length) :
    AnalyticAt ℝ (terms (o := o) Q a b n r P t).q p :=
  analyticAt_pi_iff.2 fun i => (analyticAt_rowQ (r + t) i).div_const

theorem useS_cons (c₀ : ℕ) (u : Use) (l : List Use) (f : ℝ → ℝ) : useS p b c₀ (u :: l) f =
    (if u.c = c₀ then (u.v : ℝ) * tb p b u.k f else 0) + useS p b c₀ l f := by
  simp [useS]

/-- The uses of a term in one identity. -/
theorem useS_headU (σ : ℤ) (side : ℕ) (h : Head) (f : ℝ → ℝ) (l : List Key) : ∀ c₀ c : ℕ,
    useS p b c (headU b σ side h l c₀) f = if h' : c₀ ≤ c ∧ c - c₀ < l.length then
      (headV b σ side h l[c - c₀] : ℝ) * tb p b (h.k - l[c - c₀].r) f else 0 := by
  induction l with
  | nil => intro c₀ c; simp [headU, useS]
  | cons K l ih =>
    intro c₀ c
    have h1 : headU b σ side h (K :: l) c₀ =
      ⟨c₀, h.k - K.r, headV b σ side h K⟩ :: headU b σ side h l (c₀ + 1) := rfl
    rw [h1, useS_cons, ih]
    by_cases h2 : c₀ = c
    · subst h2
      rw [dite_eq_right (by omega), dite_eq_left (by simp)]
      simp
    · by_cases h3 : c₀ + 1 ≤ c ∧ c - (c₀ + 1) < l.length
      · obtain ⟨t, rfl⟩ : ∃ t, c = c₀ + 1 + t := ⟨c - (c₀ + 1), by omega⟩
        have h4 : c₀ + 1 + t - c₀ = t + 1 := by omega
        rw [ite_eq_right h2, dite_eq_left h3, dite_eq_left (by simp; omega), zero_add]
        simp only [Nat.add_sub_cancel_left, h4, List.getElem_cons_succ]
      · rw [ite_eq_right h2, dite_eq_right h3, dite_eq_right (by simp; omega), zero_add]

theorem headV_eq (σ : ℤ) (side : ℕ) (h : Head) (K : Key) : headV b σ side h K =
    if (h.s = K.s ∧ h.t = K.t ∧ K.r ≤ h.k) ∧ (K.side = side ∨ K.side = 2) then σ * (b : ℤ) ^ h.k
      else 0 := by
  have h1 : (and (and (Nat.beq h.s K.s) (Nat.beq h.t K.t)) (and (Nat.ble K.r h.k)
      (or (Nat.beq K.side side) (Nat.beq K.side 2)))) =
        decide ((h.s = K.s ∧ h.t = K.t ∧ K.r ≤ h.k) ∧ (K.side = side ∨ K.side = 2)) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, decide_eq_true_eq]
    tauto
  rw [headV, h1]
  split_ifs with h2
  · rw [decide_eq_true h2]
    change σ * ((b ^ h.k : ℕ) : ℤ) = _
    push_cast; rfl
  · rw [decide_eq_false h2]; rfl

/-- **The sum of the terms** in one identity is a multiple of the coefficient. -/
theorem sum_heads (hb : 0 < b) (hn : 0 < n) (σ : ℤ) (side r : ℕ) (P : List Head) (l : List Key)
    {c : ℕ} (hc : c < l.length) :
    ∑ t ∈ Finset.range P.length, useS p b c ((P.map fun h => headU b σ side h l 0).getD t [])
      (fun x => ∑ i, rowQ Q (r + t) ((b : ℝ) * x - a) i * G x i) =
        if l[c].side = side ∨ l[c].side = 2 then σ * (b : ℝ) ^ l[c].r * n *
          coef p (terms Q a b n r P) G l[c].s l[c].t l[c].r else 0 := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [Finset.sum_range, coef, Finset.mul_sum]
  split_ifs with h1
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, useS_headU,
      dite_eq_left (by simpa using hc), headV_eq]
    simp only [Nat.sub_zero, h1, and_true]
    change _ = _ * _ * _ * (if P[t].s = _ ∧ P[t].t = _ ∧ _ ≤ P[t].k then _ else _)
    by_cases h2 : P[t].s = l[c].s ∧ P[t].t = l[c].t ∧ l[c].r ≤ P[t].k
    · have h3 : tcoef p (P[t].k - l[c].r)
          (fun x => (terms (o := o) Q a b n r P t).q x ⬝ᵥ G x) = tcoef p (P[t].k - l[c].r)
            (fun x => ∑ i, rowQ Q (r + t) ((b : ℝ) * x - a) i * G x i) / n := by
        rw [← tcoef_div]
        congr 1; funext x
        simp only [dotProduct, terms, div_mul_eq_mul_div, Finset.sum_div]
      have h4 : (b : ℝ) ^ P[t].k = (b : ℝ) ^ l[c].r * (b : ℝ) ^ (P[t].k - l[c].r) := by
        rw [← pow_add]; congr 1; omega
      have h2' : P[(t : ℕ)].s = l[c].s ∧ P[(t : ℕ)].t = l[c].t ∧ l[c].r ≤ P[(t : ℕ)].k := h2
      rw [ite_eq_left h2, ite_eq_left h2']
      refine Eq.trans ?_ (congrArg _ h3.symm)
      rw [tb]
      push_cast
      change _ * (b : ℝ) ^ P[t].k * _ = _
      rw [h4]
      have h5 := pow_ne_zero (P[t].k - l[c].r) hb'
      change σ * ((b : ℝ) ^ l[c].r * (b : ℝ) ^ (P[t].k - l[c].r)) *
        (_ / (b : ℝ) ^ (P[t].k - l[c].r)) = _
      field_simp
      rfl
    · have h2' : ¬(P[(t : ℕ)].s = l[c].s ∧ P[(t : ℕ)].t = l[c].t ∧ l[c].r ≤ P[(t : ℕ)].k) := h2
      rw [ite_eq_right h2, ite_eq_right h2']; simp
  · refine Finset.sum_eq_zero fun t _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, useS_headU,
      dite_eq_left (by simpa using hc), headV_eq]
    simp only [Nat.sub_zero, h1, and_false, ite_false]
    simp

theorem sum_append (φ : List Use → ℕ → ℝ) (l₁ l₂ : List (List Use)) (r : ℕ) :
    ∑ t ∈ Finset.range (l₁ ++ l₂).length, φ ((l₁ ++ l₂).getD t []) (r + t) =
      ∑ t ∈ Finset.range l₁.length, φ (l₁.getD t []) (r + t) +
        ∑ t ∈ Finset.range l₂.length, φ (l₂.getD t []) (r + l₁.length + t) := by
  rw [List.length_append, Finset.sum_range_add]
  refine congrArg₂ _ (Finset.sum_congr rfl fun t ht => ?_) (Finset.sum_congr rfl fun t _ => ?_)
  · rw [List.getD_append _ _ _ _ (Finset.mem_range.1 ht)]
  · rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, add_assoc]

/-- The coefficients of singular functions that are not in the lists are zero. -/
theorem coef_eq_zero {d : Data} {P : List Head} (h : cover d P = true) {s t r r' : ℕ}
    (h1 : (s, t) ∉ d.keys ∨ d.R < r) : coef p (terms Q a b n r' P) G s t r = 0 := by
  refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h2 => ?_
  have h3 := of_decide_eq_true (List.all_eq_true.1 h P[i] (List.getElem_mem _))
  obtain ⟨h4, h5, h6⟩ := h2
  rcases h1 with h1 | h1
  · refine h1 ?_
    rw [← h4, ← h5]
    exact h3.1
  · exact absurd (h6.trans h3.2.1) (by omega)

theorem mem_condsOf {side R s t r : ℕ} {keys : List (ℕ × ℕ)} {P : List Head} (h0 : P ≠ [])
    (hk : (s, t) ∈ keys) (hR : r ≤ R) (hr : 1 ≤ r ∨ s = 0 ∧ t ≠ 0) :
    ⟨side, s, t, r⟩ ∈ condsOf side keys R P := by
  rw [condsOf, List.isEmpty_eq_false_iff.2 h0]
  refine List.mem_flatMap.2 ⟨(s, t), hk, List.mem_flatMap.2 ⟨r, List.mem_range.2 (by omega), ?_⟩⟩
  have h3 : (or (Nat.blt 0 r) (and (Nat.beq s 0) (Nat.blt 0 t))) = true := by
    rcases hr with hr | ⟨hs, ht⟩
    · simp [Nat.blt_eq, Nat.pos_of_ne_zero (by omega : r ≠ 0)]
    · simp [Nat.blt_eq, hs, Nat.pos_of_ne_zero ht]
  change _ ∈ cond (or (Nat.blt 0 r) (and (Nat.beq s 0) (Nat.blt 0 t))) _ _
  rw [h3]
  exact List.mem_singleton.2 rfl

/-! ### The statement -/

/-- **The system in the form of columns**, near `p`. This is `Solution.lead_eq`. -/
def Eqns (S : List Col) (o : Fin N → ℕ) (G : ℝ → Ord o → ℝ) (p : ℝ) : Prop :=
  ∀ (i : Fin N) (n : Fin (o i + 1)), ∀ᶠ x in 𝓝 p,
    ∑ c ∈ Finset.range (n + 1), lead S c i x * ordFun o (deriv G x) (n - c) i =
      ∑ c ∈ Finset.range (n + 1), ∑ j : Fin N, coeff S c i j x * ordFun o (G x) (n - c) j

namespace Data

variable (d : Data) (Q)

/-- The terms on the left. -/
def left (t : Fin d.P.length) : Term (Ord o) := terms Q d.a d.b d.n 1 d.P t

/-- The terms on the right. -/
def right (t : Fin d.P'.length) : Term (Ord o) := terms Q d.a d.b d.n (1 + d.P.length) d.P' t

/-- The difference of the finite parts. -/
def fin (i : Ord o) : ℝ := vec Q d.n 0 i

/-- The further row with the number `r`. -/
def extra (r : ℕ) (i : Ord o) : ℝ := vec Q 1 (1 + d.P.length + d.P'.length + r) i

end Data

variable {S : List Col} {d : Data}

/-- **The meaning of the test.** On every solution, on which the further rows vanish at the point,
the coefficients of all singular functions vanish on both sides, and the finite parts differ by the
row `d.fin Q`. -/
theorem SingTest.sound (h : SingTest d N S Q) (ho : ∀ i : Fin N, d.os.getD i 0 = o i)
    (hG : AnalyticAt ℝ G p) (hS : Eqns S o G p) (hp : (d.b : ℝ) * p = d.a)
    (hex : ∀ r < d.xs.length, d.extra Q r ⬝ᵥ G p = 0) :
    (∀ s t r, (1 ≤ r ∨ s = 0 ∧ t ≠ 0) → coef p (d.left Q) G s t r = 0) ∧
    (∀ s t r, (1 ≤ r ∨ s = 0 ∧ t ≠ 0) → coef p (d.right Q) G s t r = 0) ∧
    d.fin Q ⬝ᵥ G p + coef p (d.left Q) G 0 0 0 - coef p (d.right Q) G 0 0 0 = 0 := by
  have h0 := h.data
  simp only [dataOk, bindN_eq, Bool.and_eq_true, Nat.blt_eq] at h0
  obtain ⟨⟨⟨hb, hn⟩, hP, hP'⟩, h1, h2, h3⟩ := h0
  have hb' : (d.b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have hn' : (d.n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hC : 0 < d.ids.length := by simp [Data.ids]
  have hcov {P : List Head} (hP : cover d P = true) : ∀ q ∈ P, q.k ≤ d.L := fun q hq =>
    (of_decide_eq_true (List.all_eq_true.1 hP q hq)).2.2
  -- the value of the further rows at the point
  have hR (r : ℕ) : AnalyticAt ℝ (fun x => ∑ i, rowQ Q r ((d.b : ℝ) * x - d.a) i * G x i) p :=
    Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_rowQ r i).mul (analyticAt_pi_iff.1 hG i)
  have h4 (r : ℕ) : tb p d.b 0 (fun x => ∑ i, rowQ Q r ((d.b : ℝ) * x - d.a) i * G x i) =
      ∑ i, rowQ Q r 0 i * G p i := by
    simp [tb, tcoef, hp]
  have key (c : ℕ) (hc : c < d.ids.length) := cells_sound (c₀ := c) (M := d.ids.length) (L := d.L)
    (us := d.us) (ms := d.ms) (D := d.D) (K := d.K) (Q := Q) hb hp hG hC hS
    (fun n i u hu => by
      rw [usesOf, look, at'_eq, at'_eq, at'_eq] at hu
      by_cases h5 : n < d.ms.length
      · rw [List.getD_eq_getElem _ _ h5] at hu
        by_cases h6 : Nat.div i d.K < d.ms[n].length
        · rw [List.getD_eq_getElem _ _ h6] at hu
          by_cases h7 : Nat.mod i d.K < d.ms[n][Nat.div i d.K].length
          · rw [List.getD_eq_getElem _ _ h7] at hu
            have h8 := allL_iff.1 (allL_iff.1 (allL_iff.1 (allL_iff.1 h2 _ (List.getElem_mem h5)) _
              (List.getElem_mem h6)) _ (List.getElem_mem h7)) u hu
            simpa [Nat.blt_eq] using h8
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h7)] at hu; simp at hu
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h6)] at hu; simp at hu
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h5)] at hu; simp at hu)
    (fun n i => by
      by_cases h5 : n < d.ms.length
      · have h6 := allN_iff.1 (allN_iff.1 h3 n h5) i i.2
        rw [at'_eq, ho i, Bool.or_eq_true, List.isEmpty_iff, Nat.ble_eq] at h6
        exact h6
      · left; rw [usesOf, at'_eq, List.getD_eq_default _ _ (by omega), look_nil])
    (fun l hl u hu => by
      have h5 {P : List Head} (hP : ∀ q ∈ P, q.k ≤ d.L) (σ : ℤ) (side : ℕ)
          (hl : l ∈ P.map fun h => headU d.b σ side h d.ids 0) :
          u.c < d.ids.length ∧ u.k ≤ d.L := by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
        have h6 : ∀ (l : List Key) (c : ℕ), u ∈ headU d.b σ side q l c →
            u.c < c + l.length ∧ u.k ≤ q.k := by
          intro l
          induction l with
          | nil => intro c hu; simp [headU] at hu
          | cons K l ih =>
            intro c hu
            rcases List.mem_cons.1 hu with rfl | hu
            · exact ⟨by simp, Nat.sub_le _ _⟩
            · have := ih _ hu
              rw [List.length_cons]
              exact ⟨by omega, this.2⟩
        have h7 := h6 _ _ hu
        exact ⟨by omega, h7.2.trans (hP q hq)⟩
      rcases List.mem_cons.1 hl with rfl | hl
      · rw [List.mem_singleton.1 hu]
        exact ⟨Nat.pred_lt hC.ne', Nat.zero_le _⟩
      rcases List.mem_append.1 hl with hl | hl
      · exact h5 (hcov hP) _ _ hl
      rcases List.mem_append.1 hl with hl | hl
      · exact h5 (hcov hP') _ _ hl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hu
      exact ⟨Nat.blt_eq.mp (allL_iff.1 (allL_iff.1 h1 x hx) e he), Nat.zero_le _⟩)
    (fun j => by
      have h5 := h.col j j.2
      simp only [colTest, colOk, Bool.and_eq_true, degOk] at h5
      refine ⟨fun l hl => Nat.le_of_ble_eq_true (allL_iff.1 h5.1.2.1 l hl), fun x hx => ?_⟩
      have h6 := (Bool.and_eq_true _ _).to_iff.1 (allL_iff.1 h5.1.2.2 x hx)
      exact ⟨Nat.blt_eq.mp h6.1, fun l hl => Nat.le_of_ble_eq_true (allL_iff.1 h6.2 l hl)⟩)
    (fun j n hn => by
      have h5 := h.col j j.2
      simp only [colTest, colOk, Bool.and_eq_true, Nat.blt_eq, at'_eq, ho j] at h5
      have h6 := ordsOk_get h5.2 n (by omega)
      rwa [Nat.zero_add] at h6)
  -- the four kinds of rows
  have key' (c : ℕ) (hc : c < d.ids.length) :
      (if d.ids.length - 1 = c then ∑ i, rowQ Q 0 0 i * G p i else 0) +
      ((if d.ids[c].side = 0 ∨ d.ids[c].side = 2 then (1 : ℤ) * (d.b : ℝ) ^ d.ids[c].r * d.n *
        coef p (d.left Q) G d.ids[c].s d.ids[c].t d.ids[c].r else 0) +
      (if d.ids[c].side = 1 ∨ d.ids[c].side = 2 then (-1 : ℤ) * (d.b : ℝ) ^ d.ids[c].r * d.n *
        coef p (d.right Q) G d.ids[c].s d.ids[c].t d.ids[c].r else 0)) = 0 := by
    have h5 := key c hc
    let φ (l : List Use) (r : ℕ) : ℝ := useS p d.b c l
      fun x => ∑ i, rowQ Q r ((d.b : ℝ) * x - d.a) i * G x i
    have h6 : ∑ r ∈ Finset.range d.us.length, φ (d.us.getD r []) (0 + r) = 0 := by
      simpa [φ] using h5
    rw [Data.us, ← List.singleton_append, sum_append, sum_append, sum_append] at h6
    have h7 : ∑ t ∈ Finset.range
        (d.xs.map (List.map fun e : ℕ × ℤ => (⟨e.1, 0, e.2⟩ : Use))).length,
          φ ((d.xs.map (List.map fun e : ℕ × ℤ => (⟨e.1, 0, e.2⟩ : Use))).getD t [])
          (1 + d.P.length + d.P'.length + t) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have h8 := hex t (by simpa using ht)
      simp only [Data.extra, dotProduct, vec, Nat.cast_one, div_one] at h8
      have h9 : ∀ u ∈ (d.xs.map (List.map fun e : ℕ × ℤ => (⟨e.1, 0, e.2⟩ : Use))).getD t [],
          u.k = 0 := by
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 ht), List.getElem_map]
        intro u hu
        obtain ⟨e, _, rfl⟩ := List.mem_map.1 hu
        rfl
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      rw [h9 u hu, h4, h8]
      simp
    have h8 := sum_heads (Q := Q) (G := G) (p := p) (a := d.a) hb hn 1 0 1 d.P d.ids hc
    have h9 := sum_heads (Q := Q) (G := G) (p := p) (a := d.a) hb hn (-1) 1 (1 + d.P.length) d.P'
      d.ids hc
    simp only [List.length_map, List.length_singleton, Nat.zero_add] at h6 h7
    rw [h7, add_zero] at h6
    refine Eq.trans ?_ h6
    refine congrArg₂ _ ?_ (congrArg₂ _ h8.symm h9.symm)
    rw [Finset.sum_range_one]
    simp only [φ, List.getD_cons_zero, useS_cons, useS_nil, h4]
    simp
  have hzero (side : ℕ) (P : List Head) (hP : cover d P = true) (r₀ : ℕ)
      (hside : ∀ c (hc : c < d.ids.length), d.ids[c].side = side →
        coef p (terms Q d.a d.b d.n r₀ P) G d.ids[c].s d.ids[c].t d.ids[c].r = 0)
      (hids : ∀ K ∈ condsOf side d.keys d.R P, K ∈ d.ids) (s t r : ℕ)
      (hr : 1 ≤ r ∨ s = 0 ∧ t ≠ 0) : coef p (terms Q d.a d.b d.n r₀ P) G s t r = 0 := by
    by_cases h5 : P = []
    · subst h5; rfl
    by_cases h6 : (s, t) ∈ d.keys ∧ r ≤ d.R
    · obtain ⟨c, hc, h7⟩ := List.mem_iff_getElem.1
        (hids _ (mem_condsOf (side := side) h5 h6.1 h6.2 hr))
      have h8 := hside c hc (by rw [h7])
      rwa [h7] at h8
    · exact coef_eq_zero hP (by by_contra h7; push Not at h7; exact h6 h7)
  have hlast (c : ℕ) (hc : c < d.ids.length) (h5 : d.ids[c].side ≠ 2) : d.ids.length - 1 ≠ c := by
    rintro rfl
    refine h5 ?_
    have h6 : d.ids[d.ids.length - 1] = ⟨2, 0, 0, 0⟩ := by
      rw [← List.getLast_eq_getElem (List.ne_nil_of_length_pos hC)]
      simp [Data.ids]
    rw [h6]
  refine ⟨hzero 0 d.P hP 1 (fun c hc h5 => ?_) fun K hK => by simp [Data.ids, hK],
    hzero 1 d.P' hP' _ (fun c hc h5 => ?_) fun K hK => by simp [Data.ids, hK], ?_⟩
  · have h6 := key' c hc
    rw [ite_eq_right (hlast c hc (by omega)), ite_eq_left (.inl h5), ite_eq_right (by omega),
      zero_add, add_zero] at h6
    exact (mul_eq_zero.1 h6).resolve_left (by simp [hb', hn'])
  · have h6 := key' c hc
    rw [ite_eq_right (hlast c hc (by omega)), ite_eq_right (by omega), ite_eq_left (.inl h5),
      zero_add, zero_add] at h6
    exact (mul_eq_zero.1 h6).resolve_left (by simp [hb', hn'])
  · have h6 : d.ids[d.ids.length - 1] = ⟨2, 0, 0, 0⟩ := by
      rw [← List.getLast_eq_getElem (List.ne_nil_of_length_pos hC)]
      simp [Data.ids]
    have h7 := key' (d.ids.length - 1) (by omega)
    simp only [h6, or_true, ite_true, pow_zero] at h7
    have h8 : d.fin Q ⬝ᵥ G p = (∑ i, rowQ Q 0 0 i * G p i) / d.n := by
      simp only [Data.fin, dotProduct, vec, div_mul_eq_mul_div, Finset.sum_div]
    rw [h8]
    refine mul_left_cancel₀ hn' ((Eq.trans ?_ h7).trans (mul_zero _).symm)
    push_cast
    field_simp
    ring

variable {W : RowData (Ord o)} {t₀ : Ord o → ℝ} {e : Ord o → ℝ → ℝ} {m : Ord o → Ord o → ℝ → ℝ}
  {bad : Finset ℝ}

theorem Eqns.of_solution (hG : Solution e m G) (hc : Coeffs e m bad)
    (hS : ∀ x, 0 < x → x ∉ bad → leadMat S o x * mat e m x = coeffMat S o x) (hp0 : 0 < p) :
    Eqns S o G p := fun i n => by
  filter_upwards [lt_mem_nhds hp0] with x hx
  exact hG.lead_eq hc hS hx i n

/-- **The first point.** The singular terms of the row are those of `d.P'`, and `d.P` is empty. The
error of the finite part is the number `v`, only for the values of the functions. -/
theorem endOk_of_test {rho : ℝ → Ord o → ℝ} {u v η : Ord o → ℝ} {Φ : (Ord o → ℝ) → Prop}
    (h : SingTest d N S Q) (ho : ∀ i : Fin N, d.os.getD i 0 = o i) (hc : Coeffs e m bad)
    (hS : ∀ x, 0 < x → x ∉ bad → leadMat S o x * mat e m x = coeffMat S o x)
    (hP : d.P = []) {ρ : ℝ} (hρ : 0 < ρ) (hp0 : 0 < W.p 0)
    (hp : (d.b : ℝ) * W.p 0 = d.a) (hm : 0 < W.K → W.p 0 < W.p 1)
    (hΦ : ∀ y, Φ y → ∀ r < d.xs.length, d.extra Q r ⬝ᵥ y = 0)
    (hlam : ∀ᶠ x in 𝓝[>] W.p 0, W.lam 0 x = rho x + ∑ t, (d.right Q t).val ρ (W.p 0) x)
    (hrho : Tendsto rho (𝓝[>] W.p 0) (𝓝 u))
    (hw : ∀ i, t₀ i - u i - v i = d.fin Q i) (hη : ∀ i, |v i| ≤ η i)
    (hδ : η ⬝ᵥ W.bound 0 (W.p 0) ≤ W.δ 0) : W.EndOk e m t₀ Φ := by
  have key (G : ℝ → Ord o → ℝ) (hG : Solution e m G) (hy : Φ (G (W.p 0))) :=
    h.sound ho (hG.smooth _ hp0) (.of_solution hG hc hS hp0) hp (hΦ _ hy)
  refine RowData.endOk_singular hp0 hρ hm hlam hrho (fun t => analyticAt_terms _ _ _)
    (fun G hG hy => (key G hG hy).2.1) (fun G hG hy => ?_) hη hδ
  have h1 := (key G hG hy).2.2
  have h2 : coef (W.p 0) (d.left Q) G 0 0 0 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have := i.2
    simp [hP] at this
  have h3 : d.fin Q = t₀ - u - v := funext fun i => (hw i).symm
  rw [h2, h3, sub_dotProduct, sub_dotProduct] at h1
  linarith

/-- **A joint.** The singular terms on the left are those of `d.P`, on the right those of `d.P'`. -/
theorem jointOk_of_test {k : ℕ} {rho rho' : ℝ → Ord o → ℝ} {u u' v η : Ord o → ℝ}
    (h : SingTest d N S Q) (ho : ∀ i : Fin N, d.os.getD i 0 = o i) (hc : Coeffs e m bad)
    (hS : ∀ x, 0 < x → x ∉ bad → leadMat S o x * mat e m x = coeffMat S o x)
    (hxs : d.xs = []) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (hp0 : 0 < W.p (k + 1))
    (hp : (d.b : ℝ) * W.p (k + 1) = d.a)
    (hk : k + 1 ≤ W.K)
    (hm : k + 1 < W.K → W.p (k + 1) < W.p (k + 2))
    (hlam : ∀ᶠ x in 𝓝[<] W.p (k + 1),
      W.lam k x = rho x + ∑ t, (d.left Q t).val ρ (W.p (k + 1)) x)
    (hrho : Tendsto rho (𝓝[<] W.p (k + 1)) (𝓝 u))
    (hlam' : ∀ᶠ x in 𝓝[>] W.p (k + 1),
      W.lam (k + 1) x = rho' x + ∑ t, (d.right Q t).val ρ' (W.p (k + 1)) x)
    (hrho' : Tendsto rho' (𝓝[>] W.p (k + 1)) (𝓝 u'))
    (hw : ∀ i, u i - u' i - v i = d.fin Q i) (hη : ∀ i, |v i| ≤ η i)
    (hδ : η ⬝ᵥ W.bound (k + 1) (W.p (k + 1)) ≤ W.δ (k + 1)) : W.JointOk e m k := by
  have key (G : ℝ → Ord o → ℝ) (hG : Solution e m G) :=
    h.sound ho (hG.smooth _ hp0) (.of_solution hG hc hS hp0) hp (by simp [hxs])
  refine RowData.jointOk_singular hp0 hρ hρ' hk hm hlam hrho (fun t => analyticAt_terms _ _ _)
    (fun G hG => (key G hG).1) hlam' hrho' (fun t => analyticAt_terms _ _ _)
    (fun G hG => (key G hG).2.1) (fun G hG => ?_) hη hδ
  have h1 := (key G hG).2.2
  have h3 : d.fin Q = u - u' - v := funext fun i => (hw i).symm
  rw [h3, sub_dotProduct, sub_dotProduct] at h1
  linarith

end

end QED.FourLoop.Passage.Packed
