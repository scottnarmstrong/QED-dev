/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRVan
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# (V) at the orders `-1` and `0`

On a ray where terms of order `-1` occur, the sum of a class must vanish at both orders. The
certificate `Fst` gives the coefficient next to the leading one of every atom, of `U` (divided by
the leading part) and of the exponent, as polynomials in the leading atoms. Each is checked by
cross-multiplication. Then both sums are formed in the leading atoms (`Data.rayV1`), and
`class_der` shows that the first derivative of a class vanishes on the face.
-/

public section

open Finset

namespace QED.ThreeLoopE.ThmR

/-! ### The checker -/

/-- First-order coefficients on a ray, as polynomials in the leading atoms: per atom, and per term
for `U` and for the pieces of the exponent. -/
structure Fst where
  at1 : List Poly
  u1 : List Poly
  e1 : List (List Poly)

@[expose] section

/-- Sum of fractions. -/
def fadd (p q : Poly × Poly) : Poly × Poly := 
  (col (pmul p.1 q.2 ++ pmul q.1 p.2), col (pmul p.2 q.2))

/-- Product of fractions. -/
def fmul (p q : Poly × Poly) : Poly × Poly := (col (pmul p.1 q.1), col (pmul p.2 q.2))

/-- Power of a fraction. -/
def fpw (p : Poly × Poly) : ℕ → Poly × Poly
  | 0 => ([([], 1)], [([], 1)])
  | k + 1 => fmul p (fpw p k)

/-- Equality of fractions. -/
def feqf (p q : Poly × Poly) : Bool := peq (pmul p.1 q.2) (pmul q.1 p.2)

/-- The coefficient next to the leading one in `(A + t A') / (B + t B')`. -/
def fq1 (A A' B B' : Poly) : Poly × Poly := 
  (col (pmul A' B ++ pneg (pmul A B')), col (pmul B B))

/-- A monomial in the leading atoms, from the atom `a` on, as a fraction. -/
def Data.frM (S : Data) (r : Ray) : ℕ → List ℕ → Poly × Poly
  | _, [] => ([([], 1)], [([], 1)])
  | a, 0 :: m => S.frM r (a + 1) m
  | a, k :: m => fmul (fpw (S.lN r a, S.lP r (S.at a).2) k) (S.frM r (a + 1) m)

/-- A polynomial in the leading atoms as a fraction. -/
def Data.frP (S : Data) (r : Ray) (p : Poly) : Poly × Poly :=
  p.foldr (fun m q => fadd (fmul ([([], m.2)], [([], 1)]) (S.frM r 0 m.1)) q) ([], [([], 1)])

/-- The part next to the leading one of a polynomial. -/
def Data.nP (S : Data) (r : Ray) (k : ℕ) : Poly := lead r.v (r.oP.getD k 0 + 1) (S.p k)

/-- The part next to the leading one of the numerator of an atom. -/
def Data.nN (S : Data) (r : Ray) (a : ℕ) : Poly := lead r.v (r.oN.getD a 0 + 1) (S.at a).1

/-- The coefficients of order `1` of the exponent pieces are right. -/
def Data.ex1OK (S : Data) (r : Ray) : List (ℕ × ℕ) → List Poly → Bool
  | [], [] => true
  | e :: l, p :: ps => feqf (if r.pc e = 0 then fq1 (S.lP r e.1) (S.nP r e.1) (S.lP r e.2)
      (S.nP r e.2)
      else if r.pc e = 1 then (S.lP r e.1, S.lP r e.2) else ([], [([], 1)])) (S.frP r p) &&
        S.ex1OK r l ps
  | _, _ => false

/-- The first-order coefficient of a monomial in the atoms. -/
def dsym (r : Ray) (f : Fst) : List (ℕ × ℕ) → Poly
  | [] => []
  | (a, k) :: m => pmul [(symM r (if k = 1 then m else (a, k - 1) :: m), (k : ℤ))] (f.at1.getD a [])
      ++ pmul [(symM r [(a, k)], 1)] (dsym r f m)

/-- The product of a coefficient, a monomial, a number and a polynomial. -/
def mulC (c : List ℤ) (m : List ℕ) (z : ℤ) (p : Poly) : List (List ℕ × List ℤ) :=
  p.map fun q => (ladd m q.1, c.map fun x => z * q.2 * x)

/-- Twice the coefficient of order `0` of a term, in the leading atoms. -/
def Data.fst (S : Data) (r : Ray) (f : Fst) (k : ℕ) : List (List ℕ × List ℤ) :=
  (S.tm k).num.flatMap fun m =>
    if S.oM r (S.tm k) m.2 = 0 then mulC m.1 (symM r m.2) 2 [([], 1)]
    else if S.oM r (S.tm k) m.2 = -1 then mulC m.1 [] 2 (dsym r f m.2) ++
      mulC (0 :: m.1) (symM r m.2) (-1) (f.u1.getD k []) ++
      mulC m.1 (symM r m.2) (-2) (f.e1.getD k []).flatten else []

/-- (V) at the orders `-1` and `0` for a class of terms. -/
def Data.class1OK (S : Data) (r : Ray) (f : Fst) (c : List ℕ) : Bool :=
  S.classOK r 1 c && (c.all fun i => S.sameExp r (S.tm i) (S.tm (c.headD 0))) &&
    vanC (c.flatMap (S.fst r f))

/-- (V) for one ray with terms of order `-1`. -/
def Data.rayV1 (S : Data) (r : Ray) (f : Fst) : Bool :=
  (S.terms.all fun X => r.flat X || X.num.all fun m => decide (0 ≤ S.oM r X m.2 + 1)) &&
    (r.rep.length == S.atoms.length) && S.repOK r 0 r.rep &&
    ((List.range S.atoms.length).all fun a =>
      feqf (fq1 (S.lN r a) (S.nN r a) (S.lP r (S.at a).2) (S.nP r (S.at a).2))
        (S.frP r (f.at1.getD a []))) &&
    (r.cls.all fun c => S.class1OK r f c && c.all fun k =>
      feqf (S.nP r (S.tm k).u, S.lP r (S.tm k).u) (S.frP r (f.u1.getD k [])) &&
        S.ex1OK r (S.tm k).ex (f.e1.getD k []))

end

/-! ### Fractions -/

/-- The fraction `p` has the value `c` at `x`. -/
@[expose] def FV (x : ℕ → ℂ) (p : Poly × Poly) (c : ℂ) : Prop :=
  ev p.2 x ≠ 0 ∧ ev p.1 x = c * ev p.2 x

variable {x : ℕ → ℂ} {p q : Poly × Poly} {c c' : ℂ}

theorem ev_const (z : ℤ) (x : ℕ → ℂ) : ev [([], z)] x = z := by simp [ev, evM]

theorem FV.add (hp : FV x p c) (hq : FV x q c') : FV x (fadd p q) (c + c') := by
  refine ⟨by rw [fadd, ev_col, ev_pmul]; exact mul_ne_zero hp.1 hq.1, ?_⟩
  simp only [fadd, ev_col, ev_append, ev_pmul, hp.2, hq.2]; ring

theorem FV.mul (hp : FV x p c) (hq : FV x q c') : FV x (fmul p q) (c * c') := by
  refine ⟨by rw [fmul, ev_col, ev_pmul]; exact mul_ne_zero hp.1 hq.1, ?_⟩
  simp only [fmul, ev_col, ev_pmul, hp.2, hq.2]; ring

theorem FV.const (z : ℤ) : FV x ([([], z)], [([], 1)]) z := by simp [FV, ev_const]

theorem FV.eq (h : feqf p q = true) (hp : FV x p c) (hq : FV x q c') : c = c' := by
  have e := ev_peq h x
  rw [ev_pmul, ev_pmul, hp.2, hq.2] at e
  exact mul_right_cancel₀ (mul_ne_zero hp.1 hq.1) (by linear_combination e)

theorem FV.pw (hp : FV x p c) (k : ℕ) : FV x (fpw p k) (c ^ k) := by
  induction k with
  | zero => simpa [fpw] using FV.const (x := x) 1
  | succ k ih => rw [pow_succ']; exact hp.mul ih

theorem FV.div {A B : Poly} (h : ev B x ≠ 0) : FV x (A, B) (ev A x / ev B x) :=
  ⟨h, (div_mul_cancel₀ _ h).symm⟩

/-! ### Derivatives on the face -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Data} {R : ι → Ray}
  {σ : ι → ℕ} {ρ : ℝ} {z : ι → ℂ} {i : ι}

theorem prod_upd (e : ι → ℤ) (w : ℂ) : ∏ j, Function.update z i w j ^ e j =
    w ^ e i * ∏ j, Function.update z i 1 j ^ e j := by
  rw [prod_update, prod_update, one_zpow, one_mul]

theorem hasDeriv_zpow {e : ℤ} (he : 0 ≤ e) :
    HasDerivAt (fun w : ℂ => w ^ e) (if e = 1 then 1 else 0) 0 := by
  lift e to ℕ using he
  have h := hasDerivAt_pow e (0 : ℂ)
  simp only [zpow_natCast]
  convert h using 1
  rcases e with _ | _ | e
  · simp
  · simp
  · simp; lia

/-- The derivative of a reduced form is the part next to the leading one. -/
theorem red_der (hz : ∀ j, j ≠ i → z j ≠ 0) (v : ι → List ℤ) (o : ι → ℤ) (p : Poly)
    (lo : ∀ m ∈ p, o i ≤ idot m.1 (v i)) : HasDerivAt (fun w =>
      (∏ j, Function.update z i 1 j ^ o j) * red v o p (Function.update z i w))
      (ev (lead (v i) (o i + 1) p) (pt v (Function.update z i 1))) 0 := by
  induction p with
  | nil => simpa [red, lead, ev] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
  | cons m p ih =>
    have h1 := ih fun m hm => lo m (by simp [hm])
    have h2 := (hasDeriv_zpow (sub_nonneg.2 (lo m (by simp)))).const_mul
      ((m.2 : ℂ) * ∏ j, Function.update z i 1 j ^ idot m.1 (v j))
    have e : ∀ w, (∏ j, Function.update z i 1 j ^ o j) * red v o (m :: p) (Function.update z i w) =
        ((m.2 : ℂ) * ∏ j, Function.update z i 1 j ^ idot m.1 (v j)) * w ^ (idot m.1 (v i) - o i) +
          (∏ j, Function.update z i 1 j ^ o j) * red v o p (Function.update z i w) := fun w => by
      have e1 : ∏ j, Function.update z i 1 j ^ idot m.1 (v j) = (∏ j, Function.update z i 1 j ^ o j)
          * ∏ j, Function.update z i 1 j ^ (idot m.1 (v j) - o j) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun j _ => by rw [← zpow_add₀ (upd_ne hz j)]; congr 1; ring
      simp only [red, List.map_cons, List.sum_cons]
      rw [prod_upd fun j => idot m.1 (v j) - o j, e1]; ring
    simp only [e]
    convert h2.add h1 using 1
    by_cases h : idot m.1 (v i) = o i + 1
    · rw [lead, List.filter_cons_of_pos (by simp [h])]
      simp [ev, h, evM_pt (upd_ne hz), lead]
    · rw [lead, List.filter_cons_of_neg (by simp [h]), ite_eq_right (by lia)]
      simp [lead]

variable (g : Geo S R ρ) (hz : ∀ j, j ≠ i → z j ≠ 0) (hn : ∀ j, z j ∈ near ρ g.h1)

include g hz

theorem rP_der (k : ℕ) : HasDerivAt (fun w => (∏ j, Function.update z i 1 j ^ (R j).oP.getD k 0) *
    S.rP R k (Function.update z i w)) (ev (S.nP (R i) k) (xl R z i)) 0 :=
  red_der hz (fun j => (R j).v) (fun j => (R j).oP.getD k 0) _ fun m hm => g.lo k m hm i

theorem rN_der (a : ℕ) : HasDerivAt (fun w => (∏ j, Function.update z i 1 j ^ (R j).oN.getD a 0) *
    S.rN R a (Function.update z i w)) (ev (S.nN (R i) a) (xl R z i)) 0 :=
  red_der hz (fun j => (R j).v) (fun j => (R j).oN.getD a 0) _ fun m hm => g.loN a m hm i

include hn

/-- The derivative of a quotient, as the value of `fq1`. -/
theorem quot_der {A : ℂ → ℂ} {a a' : Poly} (hA : HasDerivAt A (ev a' (xl R z i)) 0)
    (h0 : A 0 = ev a (xl R z i)) {k : ℕ} (hk : k < S.P.length) : ∃ c : ℂ,
    HasDerivAt (fun w => A w / ((∏ j, Function.update z i 1 j ^ (R j).oP.getD k 0) *
      S.rP R k (Function.update z i w))) c 0 ∧
      FV (xl R z i) (fq1 a a' (S.lP (R i) k) (S.nP (R i) k)) c := by
  have n := ev_lP_ne g hz hn hk
  have e := ev_lP (z := z) (i := i) g hz k
  refine ⟨_, hA.div (rP_der g hz k) (e ▸ n), ?_⟩
  refine ⟨by rw [fq1, ev_col, ev_pmul]; exact mul_ne_zero n n, ?_⟩
  simp only [fq1, ev_col, ev_append, ev_pneg, ev_pmul, ← e, h0]
  field_simp
  ring

/-- The value of a polynomial in the leading atoms. -/
theorem frP_val (hA : ∀ a, (S.at a).2 < S.P.length) (p : Poly) :
    FV (xl R z i) (S.frP (R i) p) (ev p (S.al R z i)) := by
  have h : ∀ m a, FV (xl R z i) (S.frM (R i) a m) (evM m fun k => S.al R z i (a + k)) := by
    intro m
    induction m with
    | nil => intro a; simpa [Data.frM, evM] using FV.const (x := xl R z i) 1
    | cons k m ih =>
      intro a
      have h := ih (a + 1)
      simp only [add_assoc, add_comm 1] at h
      cases k with
      | zero => simpa [Data.frM, evM] using h
      | succ k => exact ((FV.div (ev_lP_ne g hz hn (hA a))).pw _).mul h
  induction p with
  | nil => simp [Data.frP, FV, ev, evM]
  | cons m p ih =>
    have h1 := ((FV.const m.2).mul (h m.1 0)).add ih
    simp only [zero_add] at h1
    simpa [Data.frP, ev] using h1

/-- The exponent near the face. -/
theorem ex_der (hA : ∀ a, (S.at a).2 < S.P.length) : ∀ (l : List (ℕ × ℕ)) (ps : List Poly),
    (∀ e ∈ l, e.1 < S.P.length ∧ e.2 < S.P.length) → (∀ e ∈ l, 0 ≤ (R i).pc e) →
    S.ex1OK (R i) l ps = true →
    HasDerivAt (fun w => (l.map fun e => S.rex R e (Function.update z i w)).sum)
      (ev ps.flatten (S.al R z i)) 0
  | [], [], _, _, _ => by simpa [ev] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
  | e :: l, p :: ps, hl, hp, h => by
    simp only [Data.ex1OK, Bool.and_eq_true] at h
    have ih := ex_der hA l ps (fun e he => hl e (by simp [he])) (fun e he => hp e (by simp [he]))
      h.2
    obtain ⟨c', h3, h4⟩ := quot_der g hz hn (rP_der g hz e.1) (ev_lP g hz e.1).symm
      (hl e (by simp)).2
    have h5 := (hasDeriv_zpow (hp e (by simp))).mul h3
    have e1 : ∀ w, S.rex R e (Function.update z i w) = w ^ (R i).pc e *
        ((∏ j, Function.update z i 1 j ^ (R j).oP.getD e.1 0) * S.rP R e.1 (Function.update z i w) /
          ((∏ j, Function.update z i 1 j ^ (R j).oP.getD e.2 0) *
            S.rP R e.2 (Function.update z i w))) := fun w => by
      rw [Data.rex, prod_upd, mul_div_mul_comm, ← prod_div_distrib, mul_assoc]
      congr 2
      exact prod_congr rfl fun j _ => zpow_sub₀ (upd_ne hz j) _ _
    simp only [List.map_cons, List.sum_cons, e1, List.flatten_cons, ev_append]
    convert h5.add ih using 2
    refine (FV.eq h.1 ?_ (frP_val g hz hn hA p)).symm
    rw [← ev_lP g hz, ← ev_lP g hz]
    by_cases h6 : (R i).pc e = 0
    · simpa [h6] using h4
    rw [ite_eq_right h6, zero_zpow _ h6]
    by_cases h7 : (R i).pc e = 1
    · simpa [h7] using FV.div (A := S.lP (R i) e.1) (ev_lP_ne g hz hn (hl e (by simp)).2)
    · simp [h7, FV, ev, evM]

/-- A product of atoms near the face, normalized: value and derivative. -/
theorem mon_der (hA : ∀ a, (S.at a).2 < S.P.length) (hr : S.repOK (R i) 0 (R i).rep = true)
    {f : Fst} (hf : ∀ a < (R i).rep.length, feqf (fq1 (S.lN (R i) a) (S.nN (R i) a)
      (S.lP (R i) (S.at a).2) (S.nP (R i) (S.at a).2)) (S.frP (R i) (f.at1.getD a [])) = true)
    (Q : ℕ → ℂ → ℂ) (hQ : ∀ a w, Q a w = (∏ j, Function.update z i 1 j ^ (R j).oN.getD a 0) *
      S.rN R a (Function.update z i w) /
        ((∏ j, Function.update z i 1 j ^ (R j).oP.getD (S.at a).2 0) *
          S.rP R (S.at a).2 (Function.update z i w)))
    (m : List (ℕ × ℕ)) (hm : ∀ p ∈ m, p.1 < (R i).rep.length) :
    (m.map fun p => Q p.1 0 ^ p.2).prod = evM (symM (R i) m) (S.al R z i) ∧
      HasDerivAt (fun w => (m.map fun p => Q p.1 w ^ p.2).prod)
        (ev (dsym (R i) f m) (S.al R z i)) 0 := by
  have q0 : ∀ a, Q a 0 = S.al R z i a := fun a => by rw [hQ, Data.al, ev_lN g hz, ev_lP g hz]
  have sv := sym_val g hz hn hA hr
  simp only [q0]
  refine ⟨sv m hm, ?_⟩
  induction m with
  | nil => simpa [dsym, ev] using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  | cons p m ih =>
    obtain ⟨a, k⟩ := p
    obtain ⟨c, h1, h2⟩ := quot_der g hz hn (rN_der g hz a) (ev_lN g hz a).symm (hA a)
    have h3 := FV.eq (hf a (hm (a, k) (by simp))) h2 (frP_val g hz hn hA _)
    have h4 : HasDerivAt (Q a) c 0 := by simpa only [← hQ] using h1
    have hm' : ∀ p ∈ m, p.1 < (R i).rep.length := fun p hp => hm p (by simp [hp])
    have h5 := (h4.pow k).mul (ih hm')
    have h6 : S.al R z i a ^ (k - 1) * evM (symM (R i) m) (S.al R z i) =
        evM (symM (R i) (if k = 1 then m else (a, k - 1) :: m)) (S.al R z i) := by
      split_ifs with h
      · simp [h]
      · rw [← sv ((a, k - 1) :: m) (List.forall_mem_cons.2 ⟨hm (a, k) (by simp), hm'⟩), ← sv m hm',
          List.map_cons, List.prod_cons]
    have h7 := sv [(a, k)] (by simpa using hm (a, k) (by simp))
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h7
    simp only [List.map_cons, List.prod_cons]
    convert h5 using 1
    have h8 : ∀ (m : List ℕ) (y : ℤ), ev [(m, y)] (S.al R z i) = y * evM m (S.al R z i) :=
      fun m y => by simp [ev]
    simp only [dsym, ev_append, ev_pmul, q0, h8, ← h6, ← h7, h3, Pi.pow_apply, sv m hm']
    push_cast; ring

omit [Fintype ι] [DecidableEq ι] g hz hn in
theorem mulC_val (c : List ℤ) (m : List ℕ) (y : ℤ) (p : Poly) (x : ℕ → ℂ) (d : ℂ) :
    ((mulC c m y p).map fun a => evC a.2 d * evM a.1 x).sum = y * evC c d * evM m x * ev p x := by
  have h : ∀ (b : ℤ) (c : List ℤ), evC (c.map fun u => b * u) d = b * evC c d := by
    intro b c
    induction c with
    | nil => simp [evC]
    | cons a c ih => simp only [List.map_cons, evC, ih]; push_cast; ring
  induction p with
  | nil => simp [mulC, ev]
  | cons q p ih =>
    simp only [mulC, ev, List.map_cons, List.sum_cons, List.map_map] at ih ⊢
    rw [ih, h, evM_ladd]; push_cast; ring

omit g hz hn in
theorem der_sum {β : Type} (L : List β) (f : β → ℂ → ℂ) (f' : β → ℂ)
    (h : ∀ a ∈ L, HasDerivAt (f a) (f' a) 0) :
    HasDerivAt (fun w => (L.map fun a => f a w).sum) (L.map f').sum 0 := by
  induction L with
  | nil => simpa using hasDerivAt_const (0 : ℂ) (0 : ℂ)
  | cons a L ih => exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

/-- **The derivative of a term on the face**, where its order is at least `-1`. -/
theorem term_der (hA : ∀ a, (S.at a).2 < S.P.length) (hr : S.repOK (R i) 0 (R i).rep = true)
    {f : Fst} (hf : ∀ a < (R i).rep.length, feqf (fq1 (S.lN (R i) a) (S.nN (R i) a)
      (S.lP (R i) (S.at a).2) (S.nP (R i) (S.at a).2)) (S.frP (R i) (f.at1.getD a [])) = true)
    (hσ : σ i = 1) (k : ℕ) (hw : S.Wf (S.tm k))
    (hm : ∀ m ∈ (S.tm k).num, ∀ p ∈ m.2, p.1 < (R i).rep.length)
    (ho : ∀ m ∈ (S.tm k).num, 0 ≤ S.oM (R i) (S.tm k) m.2 + 1)
    (hp : ∀ e ∈ (S.tm k).ex, 0 ≤ (R i).pc e)
    (hu : feqf (S.nP (R i) (S.tm k).u, S.lP (R i) (S.tm k).u) (S.frP (R i) (f.u1.getD k [])) = true)
    (he : S.ex1OK (R i) (S.tm k).ex (f.e1.getD k []) = true) (d : ℂ) :
    HasDerivAt (fun w => S.rtm R σ (S.tm k) d (Function.update z i w)) (1 / 2 *
      ((∏ j, Function.update z i 1 j ^ (idot S.nu (R j).v - 2 * (R j).oP.getD (S.tm k).u 0 + σ j)) *
        (S.rP R (S.tm k).u (Function.update z i 0) ^ (-d / 2) *
          Complex.exp (-((S.tm k).ex.map fun e => S.rex R e (Function.update z i 0)).sum)) *
        ((S.fst (R i) f k).map fun a => evC a.2 d * evM a.1 (S.al R z i)).sum)) 0 := by
  set X := S.tm k
  set W := ∏ j, Function.update z i 1 j ^ (idot S.nu (R j).v - 2 * (R j).oP.getD X.u 0 + σ j)
  set x := S.al R z i
  set u := ev (f.u1.getD k []) x
  set v := ev (f.e1.getD k []).flatten x
  let D (m : List (ℕ × ℕ)) : ℂ := if S.oM (R i) X m = 0 then evM (symM (R i) m) x else
    if S.oM (R i) X m = -1 then ev (dsym (R i) f m) x else 0
  let V (m : List (ℕ × ℕ)) : ℂ := if S.oM (R i) X m = -1 then evM (symM (R i) m) x else 0
  have hN : ∀ m ∈ X.num, HasDerivAt (fun w => evC m.1 d * S.rmon R σ X m.2 (Function.update z i w))
      (evC m.1 d * (W * D m.2)) 0 ∧ S.rmon R σ X m.2 (Function.update z i 0) = W * V m.2 := by
    intro m h
    obtain ⟨q1, q2⟩ := mon_der g hz hn hA hr hf _ (fun a w => rfl) m.2 (hm m h)
    have e : ∀ w, S.rmon R σ X m.2 (Function.update z i w) =
        w ^ (S.oM (R i) X m.2 + 1) * (W * (m.2.map fun p => ((∏ j, Function.update z i 1 j ^
          (R j).oN.getD p.1 0) * S.rN R p.1 (Function.update z i w) /
          ((∏ j, Function.update z i 1 j ^ (R j).oP.getD (S.at p.1).2 0) *
            S.rP R (S.at p.1).2 (Function.update z i w))) ^ p.2).prod) := by
      intro w
      rw [Data.rmon, prod_upd fun j => S.oM (R j) X m.2 + σ j, hσ, mul_assoc,
        prod_shift (upd_ne hz), mul_assoc, mon_split (upd_ne hz) X m.2
          (fun a => S.rN R a (Function.update z i w)) fun k => S.rP R k (Function.update z i w),
        ← mul_assoc (∏ j, _ ^ σ j), ← prod_shift (upd_ne hz)]
      rfl
    have h1 := ((hasDeriv_zpow (ho m h)).mul (q2.const_mul W)).const_mul (evC m.1 d)
    simp only [e]
    refine ⟨?_, ?_⟩
    · convert h1 using 2
      rw [q1]
      by_cases h0 : S.oM (R i) X m.2 = 0
      · simp [D, h0, x]
      by_cases h2 : S.oM (R i) X m.2 = -1
      · simp [D, h2, x]
      · rw [zero_zpow _ (by lia), ite_eq_right (by lia)]; simp [D, h0, h2]
    · rw [q1]
      by_cases h2 : S.oM (R i) X m.2 = -1
      · simp [V, h2, x, mul_comm]
      · rw [zero_zpow _ (by lia)]; simp [V, h2]
  have hC : ∏ j, Function.update z i 1 j ^ (R j).oP.getD X.u 0 ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (upd_ne hz j)
  have hn0 := near_update hn (i := i) (w := 0) (by simpa using g.h0)
  have hU : HasDerivAt (fun w => S.rP R X.u (Function.update z i w))
      (u * S.rP R X.u (Function.update z i 0)) 0 := by
    have h1 := (rP_der g hz X.u).const_mul (∏ j, Function.update z i 1 j ^ (R j).oP.getD X.u 0)⁻¹
    simp only [inv_mul_cancel_left₀ hC] at h1
    have h2 := FV.eq hu (FV.div (ev_lP_ne g hz hn hw.1)) (frP_val g hz hn hA _)
    convert h1 using 1
    rw [show u = _ from h2.symm, ev_lP g hz]
    have := g.ne hw.1 hn0
    field_simp
  have hE : HasDerivAt (fun w => (X.ex.map fun e => S.rex R e (Function.update z i w)).sum) v 0 :=
    ex_der g hz hn hA _ _ hw.2.1 hp he
  replace hE := hE.neg.cexp
  have hU' := hU.cpow_const (c := -d / 2) (Or.inl (by linarith [(g.unit hw.1 hn0).1]))
  have key : ∀ l : List (List ℤ × List (ℕ × ℕ)), ((l.flatMap fun m =>
      if S.oM (R i) X m.2 = 0 then mulC m.1 (symM (R i) m.2) 2 [([], 1)]
      else if S.oM (R i) X m.2 = -1 then mulC m.1 [] 2 (dsym (R i) f m.2) ++
        mulC (0 :: m.1) (symM (R i) m.2) (-1) (f.u1.getD k []) ++
        mulC m.1 (symM (R i) m.2) (-2) (f.e1.getD k []).flatten else []).map
          fun a => evC a.2 d * evM a.1 x).sum =
      2 * (l.map fun m => evC m.1 d * D m.2).sum -
        (d * u + 2 * v) * (l.map fun m => evC m.1 d * V m.2).sum := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.sum_cons]
      by_cases h0 : S.oM (R i) X m.2 = 0
      · simp only [D, V, h0, ite_true, mulC_val, ev_const]; norm_num; ring
      by_cases h2 : S.oM (R i) X m.2 = -1
      · simp only [D, V, ite_eq_right h0, ite_eq_left h2, List.map_append, List.sum_append,
          mulC_val, evC, evM]
        push_cast; ring
      · simp only [D, V, h0, h2, ite_false]; simp
  have hS := ((der_sum X.num _ _ fun m h => (hN m h).1).mul hU').mul hE
  refine (hS.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => rfl)
  have h3 : (X.num.map fun m => evC m.1 d * S.rmon R σ X m.2 (Function.update z i 0)).sum =
      W * (X.num.map fun m => evC m.1 d * V m.2).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun m h => by rw [(hN m h).2]; ring)
  have h4 : (X.num.map fun m => evC m.1 d * (W * D m.2)).sum =
      W * (X.num.map fun m => evC m.1 d * D m.2).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun m _ => by ring)
  have h5 : S.rP R X.u (Function.update z i 0) ^ (-d / 2 - 1) * S.rP R X.u (Function.update z i 0) =
      S.rP R X.u (Function.update z i 0) ^ (-d / 2) := by
    rw [Complex.cpow_sub _ _ (g.ne hw.1 hn0), Complex.cpow_one, div_mul_cancel₀ _ (g.ne hw.1 hn0)]
  rw [show ((S.fst (R i) f k).map fun a => evC a.2 d * evM a.1 x).sum = _ from key X.num]
  simp only [Pi.mul_apply, Pi.neg_apply, h3, h4, ← h5]
  ring

/-- **(V) at the orders `-1` and `0`**: the sum of a class has derivative zero on the face. -/
theorem class_der (hA : ∀ a, (S.at a).2 < S.P.length) (hr : S.repOK (R i) 0 (R i).rep = true)
    {f : Fst} (hf : ∀ a < (R i).rep.length, feqf (fq1 (S.lN (R i) a) (S.nN (R i) a)
      (S.lP (R i) (S.at a).2) (S.nP (R i) (S.at a).2)) (S.frP (R i) (f.at1.getD a [])) = true)
    (hσ : σ i = 1) (c : List ℕ) (hc : S.class1OK (R i) f c = true)
    (hw : ∀ k ∈ c, S.Wf (S.tm k) ∧ (∀ m ∈ (S.tm k).num, ∀ p ∈ m.2, p.1 < (R i).rep.length) ∧
      (∀ m ∈ (S.tm k).num, 0 ≤ S.oM (R i) (S.tm k) m.2 + 1) ∧ (∀ e ∈ (S.tm k).ex, 0 ≤ (R i).pc e) ∧
      feqf (S.nP (R i) (S.tm k).u, S.lP (R i) (S.tm k).u) (S.frP (R i) (f.u1.getD k [])) = true ∧
      S.ex1OK (R i) (S.tm k).ex (f.e1.getD k []) = true)
    (κ : ι → ℤ) (hκ : ∀ k ∈ c, ∀ j, (R j).oP.getD (S.tm k).u 0 = κ j) (d : ℂ) :
    HasDerivAt (fun w => (c.map fun k => S.rtm R σ (S.tm k) d (Function.update z i w)).sum) 0
      0 := by
  simp only [Data.class1OK, Bool.and_eq_true] at hc
  refine (der_sum c _ _ fun k hk => term_der g hz hn hA hr hf hσ k (hw k hk).1 (hw k hk).2.1
    (hw k hk).2.2.1 (hw k hk).2.2.2.1 (hw k hk).2.2.2.2.1 (hw k hk).2.2.2.2.2 d).congr_deriv ?_
  cases c with
  | nil => rfl
  | cons k₀ c =>
    have flat : ∀ l : List ℕ, (l.map fun k => ((S.fst (R i) f k).map fun a =>
        evC a.2 d * evM a.1 (S.al R z i)).sum).sum = ((l.flatMap (S.fst (R i) f)).map fun a =>
          evC a.2 d * evM a.1 (S.al R z i)).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons k l ih => simp [ih]
    refine (congrArg List.sum (List.map_congr_left (g := fun k => 1 / 2 * ((∏ j,
      Function.update z i 1 j ^ (idot S.nu (R j).v - 2 * κ j + σ j)) *
      (S.rP R (S.tm k₀).u (Function.update z i 0) ^ (-d / 2) * Complex.exp
        (-((S.tm k₀).ex.map fun e => S.rex R e (Function.update z i 0)).sum))) *
      ((S.fst (R i) f k).map fun a => evC a.2 d * evM a.1 (S.al R z i)).sum) fun k hk =>
        ?_)).trans ?_
    · obtain ⟨e1, e2⟩ := same_face g hz hn (List.all_eq_true.1 hc.1.2 k hk)
        (fun e he => ((hw k hk).1.2.1 e he).2) (fun e he => ((hw k₀ (by simp)).1.2.1 e he).2)
        fun j => (hκ k hk j).trans (hκ k₀ (by simp) j).symm
      rw [e1, e2, List.headD_cons]; simp only [hκ k hk]; ring
    · rw [List.sum_map_mul_left, flat, vanC_eq hc.2, mul_zero]

end QED.ThreeLoopE.ThmR
