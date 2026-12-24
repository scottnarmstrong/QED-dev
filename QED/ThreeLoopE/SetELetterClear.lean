/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEEngineSound
public import QED.ThreeLoopE.SetEThmRDefs

/-!
# Numerators with denominators: comparison after clearing

A numerator of a `ThmR.Data` is a sum of monomials in atoms `N / P`. Two such numerators, over two
atom tables, are equal where the denominators do not vanish if, after multiplication with a
power product of the denominators, an identity of polynomials holds. The check `clrCheck` is run by
the kernel; `clrCheck_sound` gives the identity of the values, and `ThmR.ev_ofReal`,
`ThmR.evC_ofReal` pass to the complex values of `ThmR.Data`.

A numerator is a list of monomials `(c, m)`: `c` the coefficients of a polynomial in a variable `d`
(at the place `dv`), `m` a list of pairs (atom, power). An atom table is a list of pairs (numerator,
number of the denominator in the list `Ps`). `cpToNum` writes a `CPoly` in atoms in this form.
-/

@[expose] public section

namespace QED.ThreeLoopE.Engine.Clear

open CPoly

/-- The power of a polynomial. -/
def clrPow (P : CPoly) : ℕ → CPoly
  | 0 => [([], 1)]
  | k + 1 => mul P (clrPow P k)

/-- The variable `i`. -/
def clrVar (i : ℕ) : CPoly := [(List.replicate i 0 ++ [1], 1)]

/-- An atom table: numerators and the numbers of their denominators. -/
abbrev Tab := List (CPoly × ℕ)

/-- A numerator: coefficients in `d`, and the atoms with their powers. -/
abbrev Num := List (List ℤ × List (ℕ × ℕ))

/-- The factor `∏_{k ∈ ks} P_k ^ E_k`. -/
def fac (Ps : List CPoly) (ks E : List ℕ) : CPoly :=
  ks.foldr (fun k r => mul (clrPow (Ps.getD k []) (E.getD k 0)) r) [([], 1)]

/-- A monomial in the atoms, times `∏_{k ∈ ks} P_k ^ E_k`, with the denominators cancelled. -/
def clrMono (Ps : List CPoly) (A : Tab) (ks : List ℕ) : List ℕ → List (ℕ × ℕ) → CPoly
  | E, [] => fac Ps ks E
  | E, q :: m =>
    mul (clrPow (A.getD q.1 ([], 0)).1 q.2)
      (clrMono Ps A ks (E.set (A.getD q.1 ([], 0)).2 (E.getD (A.getD q.1 ([], 0)).2 0 - q.2)) m)

/-- The exponents suffice: every denominator is in `ks`, and its power in `E` is large enough. -/
def okMono (A : Tab) (ks : List ℕ) : List ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | E, q :: m =>
    ks.contains (A.getD q.1 ([], 0)).2 && decide (q.2 ≤ E.getD (A.getD q.1 ([], 0)).2 0) &&
      okMono A ks (E.set (A.getD q.1 ([], 0)).2 (E.getD (A.getD q.1 ([], 0)).2 0 - q.2)) m

/-- A polynomial in the variable `dv` with the coefficients `c`, by Horner's rule. -/
def dPolyC (dv : ℕ) : List ℤ → CPoly
  | [] => []
  | a :: c => add [([], a)] (mul (clrVar dv) (dPolyC dv c))

/-- A numerator times `∏_{k ∈ ks} P_k ^ E_k`, cleared. -/
def clrSum (Ps : List CPoly) (A : Tab) (ks E : List ℕ) (dv : ℕ) (N : Num) : CPoly :=
  sum (N.map fun m => mul (dPolyC dv m.1) (clrMono Ps A ks E m.2))

/-- A polynomial in the atoms as a numerator. -/
def cpToNum (G : CPoly) : Num :=
  G.map fun t => ([t.2], t.1.zipIdx.map fun p => (p.2, p.1))

/-- **The check**: `pre · N₁ = N₂`, after multiplication with both factors. -/
def clrCheck (Ps₁ : List CPoly) (A₁ : Tab) (ks₁ E₁ : List ℕ) (N₁ : Num)
    (Ps₂ : List CPoly) (A₂ : Tab) (ks₂ E₂ : List ℕ) (N₂ : Num) (dv : ℕ) (pre : CPoly) : Bool :=
  ks₁.Nodup && ks₂.Nodup && N₁.all (fun m => okMono A₁ ks₁ E₁ m.2) &&
    N₂.all (fun m => okMono A₂ ks₂ E₂ m.2) &&
    allZero (sub (mul (fac Ps₂ ks₂ E₂) (mul pre (clrSum Ps₁ A₁ ks₁ E₁ dv N₁)))
      (mul (fac Ps₁ ks₁ E₁) (clrSum Ps₂ A₂ ks₂ E₂ dv N₂)))

/-! ### Values -/

/-- Horner's rule over `ℝ`. -/
noncomputable def horner : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: c, x => a + x * horner c x

/-- The value of a monomial in the atoms. -/
noncomputable def evA (Ps : List CPoly) (A : Tab) (m : List (ℕ × ℕ)) (v : ℕ → ℝ) : ℝ :=
  (m.map fun q => ((A.getD q.1 ([], 0)).1.eval v / (Ps.getD (A.getD q.1 ([], 0)).2 []).eval v) ^
    q.2).prod

/-- The value of a numerator. -/
noncomputable def evN (Ps : List CPoly) (A : Tab) (dv : ℕ) (N : Num) (v : ℕ → ℝ) : ℝ :=
  (N.map fun m => horner m.1 (v dv) * evA Ps A m.2 v).sum

theorem eval_clrPow (P : CPoly) (v : ℕ → ℝ) : ∀ k, (clrPow P k).eval v = P.eval v ^ k
  | 0 => by simp [clrPow, Mono.eval_nil]
  | k + 1 => by rw [clrPow, eval_mul, eval_clrPow P v k, pow_succ']

theorem eval_clrVar (i : ℕ) (v : ℕ → ℝ) : (clrVar i).eval v = v i := by
  simp [clrVar, Mono.eval_replicate, Mono.eval_cons, Mono.eval_nil]

theorem eval_fac (Ps : List CPoly) (ks E : List ℕ) (v : ℕ → ℝ) :
    (fac Ps ks E).eval v = (ks.map fun k => (Ps.getD k []).eval v ^ E.getD k 0).prod := by
  induction ks with
  | nil => simp [fac, Mono.eval_nil]
  | cons k ks ih =>
    simp only [fac, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [eval_mul, eval_clrPow, ih]

theorem getD_set_self (E : List ℕ) (k x : ℕ) (h : x ≤ E.getD k 0) :
    (E.set k x).getD k 0 = x := by
  by_cases hk : k < E.length
  · simp [List.getD_eq_getElem?_getD, hk]
  · have : E.getD k 0 = 0 := by simp [List.getD_eq_getElem?_getD, hk]
    have hx : x = 0 := by omega
    simp [List.getD_eq_getElem?_getD, hk, hx]

theorem getD_set_ne (E : List ℕ) {k j : ℕ} (x : ℕ) (h : j ≠ k) :
    (E.set k x).getD j 0 = E.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, Ne.symm h]

/-- Taking `e` powers of `p k` out of the product. -/
theorem prod_set (p : ℕ → ℝ) (E : List ℕ) {k e : ℕ} (he : e ≤ E.getD k 0) :
    ∀ ks : List ℕ, ks.Nodup → k ∈ ks →
      (ks.map fun j => p j ^ E.getD j 0).prod =
        p k ^ e * (ks.map fun j => p j ^ (E.set k (E.getD k 0 - e)).getD j 0).prod
  | [], _, h => absurd h List.not_mem_nil
  | j :: ks, hn, hk => by
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.prod_cons]
    by_cases hj : j = k
    · subst hj
      have hrest : (ks.map fun i => p i ^ (E.set j (E.getD j 0 - e)).getD i 0) =
          ks.map fun i => p i ^ E.getD i 0 :=
        List.map_congr_left fun i hi => by
          rw [getD_set_ne _ _ fun h => hn.1 (by rwa [h] at hi)]
      rw [hrest, getD_set_self _ _ _ (Nat.sub_le _ _), ← mul_assoc, ← pow_add,
        Nat.add_sub_cancel' he]
    · have hk' : k ∈ ks := by
        rcases List.mem_cons.1 hk with h | h
        · exact absurd h.symm hj
        · exact h
      rw [prod_set p E he ks hn.2 hk', getD_set_ne _ _ hj]
      ring

theorem eval_clrMono (Ps : List CPoly) (A : Tab) (ks : List ℕ) (hks : ks.Nodup) (v : ℕ → ℝ)
    (hP : ∀ k ∈ ks, (Ps.getD k []).eval v ≠ 0) :
    ∀ (E : List ℕ) (m : List (ℕ × ℕ)), okMono A ks E m = true →
      (clrMono Ps A ks E m).eval v = evA Ps A m v * (fac Ps ks E).eval v
  | E, [], _ => by simp [clrMono, evA]
  | E, q :: m, h => by
    simp only [okMono, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
    obtain ⟨⟨hk, he⟩, h⟩ := h
    rw [clrMono, eval_mul, eval_clrMono Ps A ks hks v hP _ m h, eval_clrPow, eval_fac, eval_fac,
      prod_set (fun j => (Ps.getD j []).eval v) E he ks hks hk]
    simp only [evA, List.map_cons, List.prod_cons]
    have := hP _ hk
    rw [div_pow]
    field_simp

theorem eval_dPolyC (dv : ℕ) (v : ℕ → ℝ) : ∀ c, (dPolyC dv c).eval v = horner c (v dv)
  | [] => rfl
  | a :: c => by
    rw [dPolyC, eval_add, eval_mul, eval_clrVar, eval_dPolyC dv v c]
    simp [horner, Mono.eval_nil]

theorem eval_clrSum (Ps : List CPoly) (A : Tab) (ks E : List ℕ) (dv : ℕ) (N : Num)
    (hks : ks.Nodup) (v : ℕ → ℝ) (hP : ∀ k ∈ ks, (Ps.getD k []).eval v ≠ 0)
    (hN : N.all (fun m => okMono A ks E m.2) = true) :
    (clrSum Ps A ks E dv N).eval v = evN Ps A dv N v * (fac Ps ks E).eval v := by
  rw [clrSum, eval_sum, evN, List.map_map, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  rw [Function.comp_apply, eval_mul, eval_dPolyC,
    eval_clrMono Ps A ks hks v hP _ _ (List.all_eq_true.1 hN m hm)]
  ring

theorem fac_ne_zero (Ps : List CPoly) (ks E : List ℕ) (v : ℕ → ℝ)
    (hP : ∀ k ∈ ks, (Ps.getD k []).eval v ≠ 0) : (fac Ps ks E).eval v ≠ 0 := by
  rw [eval_fac]
  refine List.prod_ne_zero fun h => ?_
  obtain ⟨k, hk, e⟩ := List.mem_map.1 h
  exact pow_ne_zero _ (hP k hk) e

/-- **Soundness of the check**: where the denominators do not vanish, `pre · N₁ = N₂`. -/
theorem clrCheck_sound {Ps₁ : List CPoly} {A₁ : Tab} {ks₁ E₁ : List ℕ} {N₁ : Num}
    {Ps₂ : List CPoly} {A₂ : Tab} {ks₂ E₂ : List ℕ} {N₂ : Num} {dv : ℕ} {pre : CPoly}
    (h : clrCheck Ps₁ A₁ ks₁ E₁ N₁ Ps₂ A₂ ks₂ E₂ N₂ dv pre = true) (v : ℕ → ℝ)
    (hP₁ : ∀ k ∈ ks₁, (Ps₁.getD k []).eval v ≠ 0) (hP₂ : ∀ k ∈ ks₂, (Ps₂.getD k []).eval v ≠ 0) :
    pre.eval v * evN Ps₁ A₁ dv N₁ v = evN Ps₂ A₂ dv N₂ v := by
  simp only [clrCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨n1, n2⟩, h3⟩, h4⟩, h5⟩ := h
  have e := eval_eq_zero_of_allZero h5 v
  rw [eval_sub, eval_mul, eval_mul, eval_mul, eval_clrSum _ _ _ _ _ _ n1 v hP₁ h3,
    eval_clrSum _ _ _ _ _ _ n2 v hP₂ h4] at e
  have f1 := fac_ne_zero Ps₁ ks₁ E₁ v hP₁
  have f2 := fac_ne_zero Ps₂ ks₂ E₂ v hP₂
  have : (fac Ps₂ ks₂ E₂).eval v * (fac Ps₁ ks₁ E₁).eval v *
      (pre.eval v * evN Ps₁ A₁ dv N₁ v - evN Ps₂ A₂ dv N₂ v) = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero f2 f1)
  · linarith

/-! ### `cpToNum` -/

theorem prod_zipIdx (w : ℕ → ℝ) : ∀ (m : Mono) (k : ℕ),
    ((m.zipIdx k).map fun p => w p.2 ^ p.1).prod = Mono.eval m fun i => w (i + k)
  | [], _ => by simp [Mono.eval_nil]
  | e :: m, k => by
    rw [List.zipIdx_cons, List.map_cons, List.prod_cons, prod_zipIdx w m (k + 1), Mono.eval_cons]
    simp only [zero_add]
    congr 2
    funext i
    congr 1
    omega

/-- The value of `cpToNum G` is that of `G` at the values of the atoms. -/
theorem evN_cpToNum (Ps : List CPoly) (A : Tab) (dv : ℕ) (G : CPoly) (v : ℕ → ℝ) :
    evN Ps A dv (cpToNum G) v =
      G.eval fun i => (A.getD i ([], 0)).1.eval v / (Ps.getD (A.getD i ([], 0)).2 []).eval v := by
  rw [evN, cpToNum, List.map_map, CPoly.eval]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, horner, mul_zero, add_zero, evA, List.map_map]
  have := prod_zipIdx (fun i => (A.getD i ([], 0)).1.eval v /
    (Ps.getD (A.getD i ([], 0)).2 []).eval v) t.1 0
  simp only [add_zero] at this
  rw [← this]
  rfl

end QED.ThreeLoopE.Engine.Clear

/-! ### Complex values of `ThmR.Data` -/

namespace QED.ThreeLoopE.ThmR

open QED.ThreeLoopE.Engine

theorem ofReal_lsum (l : List ℝ) : Complex.ofReal l.sum = (l.map Complex.ofReal).sum := by
  induction l <;> simp [*]

theorem ofReal_lprod (l : List ℝ) : Complex.ofReal l.prod = (l.map Complex.ofReal).prod := by
  induction l <;> simp [*]

theorem evM_ofReal (w : ℕ → ℝ) : ∀ m : List ℕ,
    evM m (fun i => (w i : ℂ)) = ((Mono.eval m w : ℝ) : ℂ)
  | [] => by simp [evM, Mono.eval_nil]
  | e :: m => by
    rw [evM, Mono.eval_cons, evM_ofReal (fun i => w (i + 1)) m]
    push_cast
    rfl

theorem ev_ofReal (p : Poly) (w : ℕ → ℝ) :
    ev p (fun i => (w i : ℂ)) = ((CPoly.eval p w : ℝ) : ℂ) := by
  rw [ev, CPoly.eval, ofReal_lsum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp [evM_ofReal]

theorem evC_ofReal (x : ℝ) : ∀ c : List ℤ, evC c (x : ℂ) = ((Clear.horner c x : ℝ) : ℂ)
  | [] => by simp [evC, Clear.horner]
  | a :: c => by
    rw [evC, Clear.horner, evC_ofReal x c]
    push_cast
    rfl

/-- The numerator of a term of a `ThmR.Data` at real parameters and real `d`. -/
theorem num_ofReal (S : Data) (X : Term) (dv : ℕ) (w : ℕ → ℝ) :
    (X.num.map fun m => evC m.1 ((w dv : ℝ) : ℂ) * S.evA m.2 (fun i => (w i : ℂ))).sum =
      ((Clear.evN S.P S.atoms dv X.num w : ℝ) : ℂ) := by
  rw [Clear.evN, ofReal_lsum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp_apply, Complex.ofReal_mul, evC_ofReal, Data.evA, Clear.evA,
    ofReal_lprod, List.map_map]
  congr 2
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply, Data.at, Data.p, ev_ofReal]
  push_cast
  rfl

end QED.ThreeLoopE.ThmR
