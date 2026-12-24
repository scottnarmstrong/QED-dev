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
for `U` and for the exponent. -/
structure Fst where
  at1 : List Poly
  u1 : List Poly
  e1 : List Poly

@[expose] section

/-- Sum of fractions. -/
def fadd (p q : Poly × Poly) : Poly × Poly := (pmul p.1 q.2 ++ pmul q.1 p.2, pmul p.2 q.2)

/-- Product of fractions. -/
def fmul (p q : Poly × Poly) : Poly × Poly := (pmul p.1 q.1, pmul p.2 q.2)

/-- Power of a fraction. -/
def fpw (p : Poly × Poly) : ℕ → Poly × Poly
  | 0 => ([([], 1)], [([], 1)])
  | k + 1 => fmul p (fpw p k)

/-- Equality of fractions. -/
def feqf (p q : Poly × Poly) : Bool := peq (pmul p.1 q.2) (pmul q.1 p.2)

/-- The coefficient next to the leading one in `(A + t A') / (B + t B')`. -/
def fq1 (A A' B B' : Poly) : Poly × Poly := (pmul A' B ++ pneg (pmul A B'), pmul B B)

/-- A monomial in the leading atoms, from the atom `a` on, as a fraction. -/
def Data.frM (S : Data) (r : Ray) : ℕ → List ℕ → Poly × Poly
  | _, [] => ([([], 1)], [([], 1)])
  | a, k :: m => fmul (fpw (S.lN r a, S.lP r (S.at a).2) k) (S.frM r (a + 1) m)

/-- A polynomial in the leading atoms as a fraction. -/
def Data.frP (S : Data) (r : Ray) (p : Poly) : Poly × Poly :=
  p.foldr (fun m q => fadd (fmul ([([], m.2)], [([], 1)]) (S.frM r 0 m.1)) q) ([], [([], 1)])

/-- The part next to the leading one of a polynomial. -/
def Data.nP (S : Data) (r : Ray) (k : ℕ) : Poly := lead r.v (r.oP.getD k 0 + 1) (S.p k)

/-- The part next to the leading one of the numerator of an atom. -/
def Data.nN (S : Data) (r : Ray) (a : ℕ) : Poly := lead r.v (r.oN.getD a 0 + 1) (S.at a).1

/-- The coefficient of order `1` of the exponent. -/
def Data.ex1 (S : Data) (r : Ray) (l : List (ℕ × ℕ)) : Poly × Poly :=
  l.foldr (fun e q => if r.pc e = 0 then
      fadd (fq1 (S.lP r e.1) (S.nP r e.1) (S.lP r e.2) (S.nP r e.2)) q
    else if r.pc e = 1 then fadd (S.lP r e.1, S.lP r e.2) q else q) ([], [([], 1)])

/-- The first-order coefficient of a monomial in the atoms. -/
def dsym (r : Ray) (f : Fst) : List (ℕ × ℕ) → Poly
  | [] => []
  | (a, k) :: m => pmul [(symM r ((a, k - 1) :: m), (k : ℤ))] (f.at1.getD a []) ++
      pmul [(symM r [(a, k)], 1)] (dsym r f m)

/-- The product of a coefficient, a monomial, a number and a polynomial. -/
def mulC (c : List ℤ) (m : List ℕ) (z : ℤ) (p : Poly) : List (List ℕ × List ℤ) :=
  p.map fun q => (ladd m q.1, c.map fun x => z * q.2 * x)

/-- Twice the coefficient of order `0` of a term, in the leading atoms. -/
def Data.fst (S : Data) (r : Ray) (f : Fst) (k : ℕ) : List (List ℕ × List ℤ) :=
  (S.tm k).num.flatMap fun m =>
    if S.oM r (S.tm k) m.2 = 0 then mulC m.1 (symM r m.2) 2 [([], 1)]
    else if S.oM r (S.tm k) m.2 = -1 then mulC m.1 [] 2 (dsym r f m.2) ++
      mulC (0 :: m.1) (symM r m.2) (-1) (f.u1.getD k []) ++
      mulC m.1 (symM r m.2) (-2) (f.e1.getD k []) else []

/-- (V) at the orders `-1` and `0` for a class of terms. -/
def Data.class1OK (S : Data) (r : Ray) (f : Fst) (c : List ℕ) : Bool :=
  S.classOK r 1 c && (c.all fun i => S.sameExp r (S.tm i) (S.tm (c.headD 0))) &&
    ((c.flatMap (S.fst r f)).foldr (fun m p => insC m.1 m.2 p) []).all fun a =>
      a.2.all fun x => x == 0

/-- (V) for one ray with terms of order `-1`. -/
def Data.rayV1 (S : Data) (r : Ray) (f : Fst) : Bool :=
  (S.terms.all fun X => r.flat X || X.num.all fun m => decide (0 ≤ S.oM r X m.2 + 1)) &&
    (r.rep.length == S.atoms.length) && S.repOK r 0 r.rep &&
    ((List.range S.atoms.length).all fun a =>
      feqf (fq1 (S.lN r a) (S.nN r a) (S.lP r (S.at a).2) (S.nP r (S.at a).2))
        (S.frP r (f.at1.getD a []))) &&
    (r.cls.all fun c => S.class1OK r f c && c.all fun k =>
      feqf (S.nP r (S.tm k).u, S.lP r (S.tm k).u) (S.frP r (f.u1.getD k [])) &&
        feqf (S.ex1 r (S.tm k).ex) (S.frP r (f.e1.getD k [])))

end

/-! ### Fractions -/

/-- The fraction `p` has the value `c` at `x`. -/
@[expose] def FV (x : ℕ → ℂ) (p : Poly × Poly) (c : ℂ) : Prop := ev p.2 x ≠ 0 ∧ ev p.1 x = c * ev p.2 x

variable {x : ℕ → ℂ} {p q : Poly × Poly} {c c' : ℂ}

theorem ev_const (z : ℤ) (x : ℕ → ℂ) : ev [([], z)] x = z := by simp [ev, evM]

theorem FV.add (hp : FV x p c) (hq : FV x q c') : FV x (fadd p q) (c + c') := by
  refine ⟨by rw [fadd, ev_pmul]; exact mul_ne_zero hp.1 hq.1, ?_⟩
  simp only [fadd, ev_append, ev_pmul, hp.2, hq.2]; ring

theorem FV.mul (hp : FV x p c) (hq : FV x q c') : FV x (fmul p q) (c * c') := by
  refine ⟨by rw [fmul, ev_pmul]; exact mul_ne_zero hp.1 hq.1, ?_⟩
  simp only [fmul, ev_pmul, hp.2, hq.2]; ring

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
      have e1 : ∏ j, Function.update z i 1 j ^ idot m.1 (v j) = (∏ j, Function.update z i 1 j ^ o j) *
          ∏ j, Function.update z i 1 j ^ (idot m.1 (v j) - o j) := by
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
  refine ⟨by rw [fq1, ev_pmul]; exact mul_ne_zero n n, ?_⟩
  simp only [fq1, ev_append, ev_pneg, ev_pmul, ← e, h0]
  field_simp
  ring

/-- The exponent near the face. -/
theorem ex_der (l : List (ℕ × ℕ)) (hl : ∀ e ∈ l, e.1 < S.P.length ∧ e.2 < S.P.length)
    (hp : ∀ e ∈ l, 0 ≤ (R i).pc e) : ∃ c : ℂ,
    HasDerivAt (fun w => (l.map fun e => S.rex R e (Function.update z i w)).sum) c 0 ∧
      FV (xl R z i) (S.ex1 (R i) l) c := by
  induction l with
  | nil => exact ⟨0, by simpa using hasDerivAt_const (0 : ℂ) (0 : ℂ), by simp [Data.ex1, FV, ev, evM]⟩
  | cons e l ih =>
    obtain ⟨c, h1, h2⟩ := ih (fun e he => hl e (by simp [he])) fun e he => hp e (by simp [he])
    obtain ⟨c', h3, h4⟩ := quot_der g hz hn (rP_der g hz e.1) (ev_lP g hz e.1).symm (hl e (by simp)).2
    have h5 := (hasDeriv_zpow (hp e (by simp))).mul h3
    have e1 : ∀ w, S.rex R e (Function.update z i w) = w ^ (R i).pc e *
        ((∏ j, Function.update z i 1 j ^ (R j).oP.getD e.1 0) * S.rP R e.1 (Function.update z i w) /
          ((∏ j, Function.update z i 1 j ^ (R j).oP.getD e.2 0) *
            S.rP R e.2 (Function.update z i w))) := fun w => by
      rw [Data.rex, prod_upd, mul_div_mul_comm, ← prod_div_distrib, mul_assoc]
      congr 2
      exact prod_congr rfl fun j _ => zpow_sub₀ (upd_ne hz j) _ _
    have e2 : S.ex1 (R i) (e :: l) = if (R i).pc e = 0 then
        fadd (fq1 (S.lP (R i) e.1) (S.nP (R i) e.1) (S.lP (R i) e.2) (S.nP (R i) e.2))
          (S.ex1 (R i) l) else if (R i).pc e = 1 then fadd (S.lP (R i) e.1, S.lP (R i) e.2)
            (S.ex1 (R i) l) else S.ex1 (R i) l := rfl
    simp only [List.map_cons, List.sum_cons, e1, e2]
    refine ⟨_, h5.add h1, ?_⟩
    rw [← ev_lP g hz, ← ev_lP g hz]
    by_cases h6 : (R i).pc e = 0
    · simpa [h6] using h4.add h2
    rw [ite_eq_right h6, zero_zpow _ h6]
    by_cases h7 : (R i).pc e = 1
    · simpa [h7] using (FV.div (A := S.lP (R i) e.1) (ev_lP_ne g hz hn (hl e (by simp)).2)).add h2
    · simpa [h7] using h2

end QED.ThreeLoopE.ThmR
