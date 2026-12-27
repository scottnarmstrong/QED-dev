/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Compact

/-!
# Compact certificates in the variables `t` and `d - 4`

Certificates which are cut modulo a power of `d - 4` have `t` as their first and `d - 4` as their
second variable. `solves_sector` is stated for the variables `d` and `t`. Here `Term.shift` rewrites
the templates from the first form to the second, and `solves_sector_cut` transfers the hypotheses of
a certificate. All finite checks are those of `solves_sector`, for the rewritten templates.
-/

@[expose] public section

open QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussCert

/-- A coefficient in the variables `t`, `d - 4`, `z`, as coefficients in `d`, `t`, `z`. -/
def shiftLin (w : ℕ × ℕ × ℤ) : List (ℕ × ℕ × ℤ) :=
  if w.1 = 1 then [(2, w.2)] else
    if w.1 = 2 then [(1, w.2), (0, w.2.1, -4 * w.2.2)] else [w]

/-- A template in the variables `t`, `d - 4`, `z`, as a template in `d`, `t`, `z`. -/
def shiftTerm (u : Term) : Term := ⟨u.op, u.sh, u.lin.flatMap shiftLin⟩

theorem shiftTerm_coeff {K : Type*} [CommRing K] (u : Term) (d t z : K) (n : Fin 9 → ℤ) :
    (shiftTerm u).coeff d t z n = u.coeff t (d - 4) z n := by
  obtain ⟨o, sh, lin⟩ := u
  simp only [shiftTerm, Term.coeff]
  induction lin with
  | nil => simp
  | cons w l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    congr 1
    obtain ⟨i, j, c⟩ := w
    unfold shiftLin
    by_cases h1 : i = 1
    · subst h1; simp [var]
    · by_cases h2 : i = 2
      · subst h2; simp [var]; ring
      · rcases i with _ | _ | _ | i
        · simp [var]
        · exact absurd rfl h1
        · exact absurd rfl h2
        · simp [var]

theorem units_shift : (units 9).map shiftTerm = units 9 := rfl

theorem rowSum_shift {K : Type*} [CommRing K] (ts : List Term) (o : ℕ) (I : (Fin 9 → ℤ) → K)
    (d t z : K) (n : Fin 9 → ℤ) :
    rowSum (ts.map shiftTerm) o I d t z n = rowSum ts o I t (d - 4) z n := by
  rw [rowSum, rowSum, List.filter_map, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun u _ => by
    simp only [Function.comp_apply, shiftTerm_coeff]
    rfl)

/-- The hypotheses of a certificate in the variables `t`, `d - 4`, `z`. -/
theorem Solves.of_shift {K : Type*} [CommRing K] {rels : List Term} {zs : List ℕ} {rows : Tree}
    {i₀ R : ℕ} {I : (Fin 9 → ℤ) → K} {d t z : K}
    (h : Solves (rels.map shiftTerm) zs rows i₀ R I d t z) :
    Solves rels zs rows i₀ R I t (d - 4) z := by
  have e : units 9 ++ rels.map shiftTerm = (units 9 ++ rels).map shiftTerm := by
    rw [List.map_append, units_shift]
  refine ⟨fun i hi hj => ?_, fun i hi u hu ho hz => ?_⟩
  · rw [← rowSum_shift, ← e]
    exact h.rel i hi hj
  · exact h.zero i hi (shiftTerm u) (by rw [e]; exact List.mem_map_of_mem hu) ho hz

variable {P : Prob} {d t : ℝ} {k : ℕ}

/-- **The values of a sector may be used in a certificate that is cut modulo a power of `d - 4`**,
if the finite checks pass for the rewritten templates. -/
theorem solves_sector_cut (hd : 0 < d) (hd' : Irr d) (ht : 0 ≤ t) (hF : P.Fine d t k)
    (h9 : (P.sec k).N + (P.sec k).M = 9) {Bx : Box} {rels : List Term} {codes rows : Tree}
    {q : Poly3} {m a b c T M R : ℕ} (hm0 : 1 ≤ m)
    (hs : smallOk Bx m 9 (rels.map shiftTerm) codes rows q a b c T M R = true)
    {mv : List (ℕ × ℤ × Mov)} (hm : mv.all (relOk P k (rels.map shiftTerm)) = true)
    {sy : List (Perm × List (ℕ × ℕ))} (hy : sy.all (symOk P k (rels.map shiftTerm)) = true)
    (hr : rows.all (rowOk (P.sec k).N mv sy) = true) {zr : List Zer} {zs : List ℕ}
    (hz : zeroOk P k zr zs = true) (z : ℂ) :
    Solves rels zs rows (T + M) R (secVal P d t k) (t : ℂ) ((d : ℂ) - 4) z :=
  Solves.of_shift (solves_sector hd hd' ht hF h9 hm0 hs hm hy hr hz z)

end QED.DimReg.GaussCert
