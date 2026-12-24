/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3hSharpDefs
public import QED.ThreeLoopE.SetEGaussTop
import all QED.ThreeLoopE.SetEGaussBound
import QED.ChainProof.SetDDomPolySound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The numerator of f3h in block variables: the check at a fixed dimension

`hChk n` checks at the dimension `d = n` that the Gaussian mean `fhNum` of the lifted labels of f3h
is `d - 2` times the table `fhTabN`. The labels are taken at `d = n`, expanded (`eExpand`, nothing
dropped), averaged (`hMean`) and written in block variables (`hSub`). Digits `0`–`5` are then
`w₁ / 2`, `x₁`, `w₂ / 2`, `x₂`, `r / 2`, `y`. The other side is `hRhs`. Soundness is `hChk_sound`.
-/

public section

namespace QED.ThreeLoopE.SetEF3h

open MvPolynomial QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.ChainProof.SetDModel SetEGauss

/-! ### The kernel functions -/

@[expose] section Run

/-- The value of a polynomial at the integer `n`. -/
def hPoly (n : ℤ) (p : Poly) : ℤ := p.foldr (fun a q => Int.add a (Int.mul n q)) 0

/-- The labels at `d = n`. -/
def hLab (n : ℤ) (T : LinComb) : LinComb := T.map fun t => (t.1, [hPoly n t.2])

/-- Replace one factor `d` of each term by `n`. -/
def hAt (n : ℤ) (p : DomPoly) : DomPoly := p.map fun t =>
  bif Nat.beq (domDigit 9 t.1) 0 then t else (Nat.sub t.1 (domVar 9), Int.mul t.2 n)

/-- The Gaussian mean at `d = n`. -/
noncomputable def hMean (n : ℤ) (vs : List (ℕ × ℕ)) (p : DomPoly) : Option DomPoly :=
  eRun (fun _ v p => eAct (fun _ => true) (hAt n (eOps.getD v ([], [])).1,
    (eOps.getD v ([], [])).2) p) (fun _ p => eSmall p) (fun _ _ => true) 300 vs 0 (eForget p)

/-- The means and half covariances in block variables. -/
def hB : List DomPoly :=
  let v := domVar
  [[(v 5, 1)], [(v 1, 1), (v 1 + v 5, -1)], [(v 3, 1), (v 3 + v 5, -1)], [(v 4, 1)],
    [(v 1 + v 4, -1)], [(v 3 + v 4, -1)], [(v 0, 1), (2 * v 1 + v 4, 1)],
    [(v 1 + v 3 + v 4, 1)], [(v 2, 1), (2 * v 3 + v 4, 1)]]

/-- The substitution of the block variables. -/
noncomputable def hSub (vs : List (ℕ × ℕ)) (p : DomPoly) : Option DomPoly :=
  eRun (fun _ v p => eMul (fun _ => true) (hB.getD v []) p) (fun _ p => eSmall p)
    (fun _ _ => true) 300 vs 0 (eForget p)

/-- The sum. -/
noncomputable def oAdd : Option DomPoly → Option DomPoly → Option DomPoly
  | some a, some b => some (addE a b)
  | _, _ => none

/-- The product, if all monomials are small. -/
noncomputable def oMul : Option DomPoly → Option DomPoly → Option DomPoly
  | some a, some b => bif eSmall a && eSmall b then some (eMul (fun _ => true) a b) else none
  | _, _ => none

/-- One term in the first five variables. -/
def oTerm (a k b l j : ℕ) (c : ℤ) : Option DomPoly :=
  bif Nat.blt a 32 && (Nat.blt k 32 && (Nat.blt b 32 && (Nat.blt l 32 && Nat.blt j 32))) then
    some (eOne (a + 32 * (k + 32 * (b + 32 * (l + 32 * j)))) c) else none

/-- `(-1) ^ k (2 k - 1)!!`. -/
def hOdd : ℕ → ℤ
  | 0 => 1
  | k + 1 => hOdd k * -(2 * k + 1)

/-- `(n + 2 k) (n + 2 k + 2) ⋯`, with `m` factors. -/
def hRis (n : ℤ) (k : ℕ) : ℕ → ℤ
  | 0 => 1
  | m + 1 => hRis n k m * (n + 2 * k + 2 * m)

/-- The packed form of `fhMomA` with first index `0`. -/
noncomputable def hMom0 (n : ℤ) : ℕ → ℕ → ℕ → Option DomPoly
  | 0, m, l => bif Nat.beq (l % 2) 0 then
      oTerm 0 0 0 0 (m + l / 2) (hOdd (l / 2) * hRis n (l / 2) m) else some []
  | j + 1, m, l => oAdd (hMom0 n j (m + 1) l) (oAdd
      (oMul (some [(0, 2), (domVar 5, -2)]) (hMom0 n j m (l + 1)))
      (oMul (some [(domVar 5, 2), (2 * domVar 5, -1)]) (hMom0 n j m l)))

/-- The packed form of `fhMomA`. -/
noncomputable def hMom (n : ℤ) : ℕ → ℕ → ℕ → ℕ → Option DomPoly
  | 0, j, m, l => hMom0 n j m l
  | i + 1, j, m, l => oAdd (hMom n i j (m + 1) l) (oAdd
      (oMul (some [(domVar 5, -2)]) (hMom n i j m (l + 1)))
      (oMul (some [(2 * domVar 5, -1)]) (hMom n i j m l)))

/-- A row of the table. -/
noncomputable def hRow (n : ℤ) (t : List ℤ × Poly) : Option DomPoly :=
  match t.1 with
  | [a, k, b, l, i, j] => oMul (hMom n i.toNat j.toNat 0 0)
      (oTerm a.toNat k.toNat b.toNat l.toNat 0 (2 ^ (a.toNat + b.toNat) * hPoly n t.2))
  | _ => none

/-- `d - 2` times the value of the table, at `d = n`. -/
noncomputable def hRhs (n : ℤ) : Option DomPoly :=
  oMul (some (eOne 0 (n - 2))) (fhTabN.foldr (fun t o => oAdd (hRow n t) o) (some []))

/-- The order of the letters in the expansion. -/
def hOrd : List (ℕ × ℕ) :=
  [(5, 0), (8, 0), (4, 0), (3, 0), (6, 0), (1, 0), (2, 0), (0, 0), (7, 0)]

/-- The expanded labels at `d = n`. -/
noncomputable def hExp (n : ℤ) : Option DomPoly :=
  eExpand (eDens fhLine fhExt fun _ => 0) true 0 hOrd (eMat fhLiftSign fhNuL (hLab n fhLabels))

/-- **The check at `d = n`.** -/
noncomputable def hChk (n : ℤ) : Bool :=
  eMatOk fhNuL (hLab n fhLabels) && match hExp n with
  | none => false
  | some R => eSmall R &&
    match hMean n [(6, 0), (2, 0), (8, 0), (5, 0), (7, 0), (3, 0), (0, 0), (1, 0), (4, 0)] R with
    | none => false
    | some Q => eSmall Q &&
      match hSub [(6, 0), (1, 0), (4, 0), (8, 0), (2, 0), (0, 0), (5, 0), (3, 0), (7, 0)] Q with
      | none => false
      | some Z => match hRhs n with
        | none => false
        | some T => eSmall T && (addE Z (eShift (fun _ => true) 0 (-1) T)).isEmpty

end Run

/-! ### The Gaussian mean at the dimension `n` -/

/-- The multiples of `d - n`. -/
noncomputable def hJ (n : ℤ) : Ideal (MvPolynomial (Fin 10) ℤ) := Ideal.span {X 9 - C n}

theorem hAt_small {n : ℤ} {p : DomPoly} (hp : ∀ t ∈ p, domSmall t.1 = true) :
    ∀ t ∈ hAt n p, domSmall t.1 = true := fun t ht => by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  cases h : Nat.beq (domDigit 9 u.1) 0
  exacts [domSmall_sub (hp u hu) (Nat.ne_of_beq_eq_false h), hp u hu]

theorem hAt_val (n : ℤ) (p : DomPoly) : eFor (eVal p) - eFor (eVal (hAt n p)) ∈ hJ n := by
  induction p with
  | nil => rw [hAt, List.map_nil, sub_self]; exact zero_mem _
  | cons u p ih =>
    rw [hAt, List.map_cons, eVal_cons, eVal_cons, map_add, map_add, add_sub_add_comm]
    refine add_mem ?_ ih
    cases h : Nat.beq (domDigit 9 u.1) 0
    · refine Ideal.mem_span_singleton.2 ⟨u.2 * eFor (eMono (u.1 - domVar 9)), ?_⟩
      have e : ((Int.mul u.2 n : ℤ) : ERing) = u.2 * n := Int.cast_mul _ _
      have h9 : eFor (X ⟨9, by norm_num⟩) = X 9 := eFor_X 9
      simp only [Bool.cond_false, e, map_mul, map_intCast, Nat.sub_eq]
      rw [eMono_sub (v := 9) (by norm_num) (Nat.ne_of_beq_eq_false h), map_mul, h9,
        show (C n : MvPolynomial (Fin 10) ℤ) = n from rfl]
      ring
    · rw [Bool.cond_true, sub_self]; exact zero_mem _

/-- **The Horner scheme with nothing dropped.** -/
theorem hRun_sound {V : Type*} [AddCommGroup V] {val Ev : MvPolynomial (Fin 10) ℤ →+ V}
    {S : AddSubgroup V} {A : ℕ → V →+ V} {act : ℕ → DomPoly → DomPoly}
    (hd : ∀ j < 16, ∀ c, Ev (eFor (eVal [(j * domVar 9, c)])) =
      val (eFor (eVal [(j * domVar 9, c)])))
    (ha : ∀ v < 9, ∀ b, eSmall b = true →
      A v (val (eFor (eVal b))) - val (eFor (eVal (act v b))) ∈ S)
    (hS : ∀ v, ∀ y ∈ S, A v y ∈ S)
    (hX : ∀ v < 9, ∀ P, Ev (X (Fin.ofNat 10 v) * P) = A v (Ev P)) {vs : List (ℕ × ℕ)}
    (hvs : ∀ p ∈ vs, p.1 < 9) {R Q : DomPoly} (hR : eSmall R = true)
    (h : eRun (fun _ => act) (fun _ => eSmall) (fun _ _ => true) 300 vs 0 (eForget R) = some Q) :
    Ev (eFor (eVal R)) - val (eFor (eVal Q)) ∈ S := by
  let ε : ERing →+ MvPolynomial (Fin 10) ℤ := eFor.toRingHom.toAddMonoidHom
  rw [← eForget_val]
  refine eRun_sound (val := val.comp ε) (Ev := Ev.comp ε) (S := fun _ => S) (A := A)
    (good := fun c => ∃ j x, j < 16 ∧ c = [(j * domVar 9, x)]) ?_ (fun _ _ _ hm => by cases hm)
    300 vs 0 (eForget R) Q (fun p hp _ => ha _ (hvs p hp)) (fun p _ _ => hS p.1)
    (fun p hp => ⟨(hvs p hp).trans (by norm_num), fun P => ?_⟩) (fun t ht => ?_) h
  · rintro _ ⟨j, x, hj, rfl⟩
    exact ⟨hd j hj x, fun t ht => by rw [List.mem_singleton.1 ht]; exact small_d j hj⟩
  · have hv := hvs p hp
    have h1 : (⟨p.1, by omega⟩ : Fin 11) = (Fin.ofNat 10 p.1).castSucc :=
      Fin.ext (Nat.mod_eq_of_lt (show p.1 < 10 by omega)).symm
    change Ev (eFor (X _ * P)) = A p.1 (Ev (eFor P))
    rw [map_mul, h1, eFor_X, hX _ hv]
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact ⟨_, _, domDigit_lt (eSmall_spec hR u hu) (by norm_num), rfl⟩

/-- **The Gaussian mean at `d = n`.** -/
theorem hMean_sound {n : ℤ} {vs : List (ℕ × ℕ)} (hvs : ∀ p ∈ vs, p.1 < 9) {R Q : DomPoly}
    (hR : eSmall R = true) (h : hMean n vs R = some Q) :
    gE (eFor (eVal R)) - eFor (eVal Q) ∈ hJ n := by
  refine hRun_sound (val := AddMonoidHom.id _) (Ev := gE.toAddMonoidHom)
    (S := (hJ n).toAddSubgroup) (A := fun v => (gLet (Fin.ofNat 10 v)).toAddMonoidHom)
    (fun j hj c => gE_coef hj c) (fun v hv b hb => ?_) (fun v y hy => ?_)
    (fun v _ P => gE_X_mul _ P) hvs hR h
  · obtain ⟨h1, h2⟩ := eOps_small v hv
    have h3 := eAct_val (keep := fun _ => true) (S := ⊥) (fun _ _ hm => by cases hm)
      (o := (hAt n (eOps.getD v ([], [])).1, (eOps.getD v ([], [])).2)) (eSmall_spec hb)
      (hAt_small h1) h2
    rw [AddSubgroup.mem_bot, sub_eq_zero] at h3
    change gLet _ (eFor (eVal b)) - eFor (eVal _) ∈ hJ n
    rw [← h3, gLet_op hv, map_add, map_add, add_sub_add_right_eq_sub, map_mul, map_mul, ← sub_mul]
    exact Ideal.mul_mem_right _ _ (hAt_val n _)
  · obtain ⟨R, rfl⟩ := Ideal.mem_span_singleton.1 hy
    refine Ideal.mem_span_singleton.2 ⟨gLet (Fin.ofNat 10 v) R, ?_⟩
    have h9 : ∀ P, gLet 9 P = X 9 * P := fun P => by rw [← gEnd_X, gEnd_d]
    change gLet _ _ = _
    rw [sub_mul, sub_mul, map_sub, C_mul', C_mul', map_smul, ← h9, ← h9]
    exact congrArg (· - _) (LinearMap.congr_fun (gLet_comm _ 9) R)

/-! ### Values at a point -/

/-- The value of a polynomial at a point, without the recorded weight. -/
noncomputable def hVal (z : Fin 10 → ℂ) : ERing →ₐ[ℤ] ℂ := (aeval z).comp eFor

theorem hVal_mono (z : Fin 10 → ℂ) (m : ℕ) :
    hVal z (eMono m) = ∏ x : Fin 10, z x ^ domDigit x m := by
  have h : ∀ x : Fin 10, hVal z (X x.castSucc) = z x := fun x => by
    rw [hVal, AlgHom.comp_apply, eFor_X, aeval_X]
  have h' : hVal z (X (Fin.last 10)) = 1 := by
    rw [hVal, AlgHom.comp_apply, eFor, aeval_X, Fin.snoc_last, map_one]
  rw [eMono, map_prod, Fin.prod_univ_castSucc, map_pow, h', one_pow, mul_one]
  exact Finset.prod_congr rfl fun x _ => by rw [map_pow, h]; rfl

theorem hVal_mul {z : Fin 10 → ℂ} {D p : DomPoly} (hD : eSmall D = true) (hp : eSmall p = true) :
    hVal z (eVal (eMul (fun _ => true) D p)) = hVal z (eVal D) * hVal z (eVal p) := by
  have h := eMul_val (keep := fun _ => true) (S := ⊥) (fun _ _ h => by cases h)
    (eSmall_spec hD) (eSmall_spec hp)
  rw [AddSubgroup.mem_bot, sub_eq_zero] at h
  rw [← h, map_mul]

theorem hB_small : ∀ v < 9, eSmall (hB.getD v []) = true := by decide +kernel

/-- **The substitution of the block variables.** -/
theorem hSub_sound {vs : List (ℕ × ℕ)} (hvs : ∀ p ∈ vs, p.1 < 9) {x z : Fin 10 → ℂ}
    (h9 : x 9 = z 9) (hx : ∀ v : Fin 9, x v.castSucc = hVal z (eVal (hB.getD v [])))
    {R Q : DomPoly} (hR : eSmall R = true) (h : hSub vs R = some Q) :
    hVal x (eVal R) = hVal z (eVal Q) := by
  refine sub_eq_zero.1 (hRun_sound (val := (aeval z : _ →ₐ[ℤ] ℂ).toRingHom.toAddMonoidHom)
    (Ev := (aeval x : _ →ₐ[ℤ] ℂ).toRingHom.toAddMonoidHom) (S := ⊥)
    (A := fun v => AddMonoidHom.mulLeft (hVal z (eVal (hB.getD v [])))) (fun j hj c => ?_)
    (fun v hv b hb => sub_eq_zero.2 (hVal_mul (hB_small v hv) hb).symm) (fun v y hy => ?_)
    (fun v hv P => ?_) hvs hR h)
  · have e : eFor (X 9) = X 9 := eFor_X 9
    change aeval x _ = aeval z _
    rw [eVal_cons, eVal_nil, add_zero, eMono_d (by omega), map_mul, map_pow, map_intCast, e]
    simp [h9]
  · rw [(AddSubgroup.mem_bot.1 hy : y = 0), map_zero]; exact zero_mem _
  · change aeval x (X _ * P) = hVal z _ * aeval x P
    rw [map_mul, aeval_X, ← hx ⟨v, hv⟩]
    congr 2; exact Fin.ext (Nat.mod_eq_of_lt (by omega))

/-! ### The table -/

/-- The packed polynomial, if there is one, has the value `c` at `z`. -/
def ORep (z : Fin 10 → ℂ) (o : Option DomPoly) (c : ℂ) : Prop :=
  ∀ p, o = some p → hVal z (eVal p) = c

section Table
variable {z : Fin 10 → ℂ} {o o' : Option DomPoly} {c c' : ℂ}

theorem ORep.add (h : ORep z o c) (h' : ORep z o' c') : ORep z (oAdd o o') (c + c') := by
  rintro p hp
  rcases o with _ | a <;> rcases o' with _ | b <;> simp only [oAdd, reduceCtorEq] at hp
  rw [← Option.some.inj hp, eVal_addE, map_add, h a rfl, h' b rfl]

theorem ORep.mul (h : ORep z o c) (h' : ORep z o' c') : ORep z (oMul o o') (c * c') := by
  rintro p hp
  rcases o with _ | a <;> rcases o' with _ | b <;> simp only [oMul, reduceCtorEq] at hp
  cases h1 : eSmall a <;> cases h2 : eSmall b <;> simp [h1, h2] at hp
  rw [← hp, hVal_mul h1 h2, h a rfl, h' b rfl]

theorem ORep.nil : ORep z (some []) 0 := by
  rintro p hp; rw [← Option.some.inj hp, eVal_nil, map_zero]

theorem oTerm_rep (a k b l j : ℕ) (n : ℤ) : ORep z (oTerm a k b l j n)
    (n * (z 0 ^ a * z 1 ^ k * z 2 ^ b * z 3 ^ l * z 4 ^ j)) := by
  rintro p hp
  unfold oTerm at hp
  cases h : Nat.blt a 32 && (Nat.blt k 32 && (Nat.blt b 32 && (Nat.blt l 32 && Nat.blt j 32))) <;>
    rw [h] at hp
  · cases hp
  · simp only [Bool.and_eq_true, Nat.blt_eq] at h
    rw [← Option.some.inj hp, eVal_eOne, map_mul, map_intCast, hVal_mono]
    have e : ∀ m q, m < 32 → domDigit 0 (m + 32 * q) = m := fun m q h => by
      rw [domDigit_zero]; omega
    have e' : ∀ i m q, m < 32 → domDigit (i + 1) (m + 32 * q) = domDigit i q := fun i m q h => by
      rw [domDigit_succ]; congr 1; omega
    have e0 : ∀ i, j < 32 → domDigit (i + 1) j = 0 := fun i h => by
      rw [domDigit_succ, Nat.div_eq_of_lt h, domDigit_eq, Nat.zero_div, Nat.zero_mod]
    have ej : j < 32 → domDigit 0 j = j := fun h => by rw [domDigit_zero, Nat.mod_eq_of_lt h]
    simp [Fin.prod_univ_succ, h, e, e', e0, ej, mul_assoc]

/-- The value of an explicit packed polynomial. -/
theorem hLit (z : Fin 10 → ℂ) (p : DomPoly) : hVal z (eVal p) =
    (p.map fun t => (t.2 : ℂ) * ∏ x : Fin 10, z x ^ (t.1 / 32 ^ (x : ℕ) % 32)).sum := by
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [eVal_cons, map_add, ih, map_mul, map_intCast, hVal_mono, List.map_cons, List.sum_cons]
    simp only [domDigit_eq]

theorem hOdd_eq (k : ℕ) : (hOdd k : ℂ) =
    (-1) ^ k * 2 ^ k * ∏ t ∈ Finset.range k, (1 / 2 + (t : ℂ)) := by
  induction k with
  | zero => simp [hOdd]
  | succ k ih => rw [hOdd, Finset.prod_range_succ]; push_cast; rw [ih]; ring

theorem hRis_eq (n : ℤ) (k m : ℕ) : (hRis n k m : ℂ) =
    2 ^ m * ∏ t ∈ Finset.range m, ((n : ℂ) / 2 + k + (t : ℂ)) := by
  induction m with
  | zero => simp [hRis]
  | succ m ih => rw [hRis, Finset.prod_range_succ]; push_cast; rw [ih]; ring

theorem hMom0_rep (n : ℤ) : ∀ j m l, ORep z (hMom0 n j m l) (fhMomA (n : ℂ) (2 * z 4) (z 5) 0 j m l)
  | 0, m, l => by
    rw [hMom0, fhMomA, fhGauss]
    by_cases h : l % 2 = 0
    · rw [h, ite_eq_left rfl]
      change ORep z (oTerm 0 0 0 0 (m + l / 2) (hOdd (l / 2) * hRis n (l / 2) m)) _
      convert oTerm_rep (z := z) 0 0 0 0 (m + l / 2) (hOdd (l / 2) * hRis n (l / 2) m) using 1
      push_cast; rw [hOdd_eq, hRis_eq]; ring
    · rw [ite_eq_right h, show Nat.beq (l % 2) 0 = false from beq_eq_false_iff_ne.2 h]
      exact ORep.nil
  | j + 1, m, l => by
    rw [hMom0, fhMomA]
    convert (hMom0_rep n j (m + 1) l).add ((ORep.mul (c := 2 * (1 - z 5)) ?_
      (hMom0_rep n j m (l + 1))).add (ORep.mul (c := 2 * z 5 - z 5 ^ 2) ?_
      (hMom0_rep n j m l))) using 1
    · ring
    all_goals rintro p hp; rw [← Option.some.inj hp, hLit]; simp [Fin.prod_univ_succ, domVar]; try ring

theorem hMom_rep (n : ℤ) (j : ℕ) : ∀ i m l,
    ORep z (hMom n i j m l) (fhMomA (n : ℂ) (2 * z 4) (z 5) i j m l)
  | 0, m, l => hMom0_rep n j m l
  | i + 1, m, l => by
    rw [hMom, fhMomA]
    convert (hMom_rep n j i (m + 1) l).add ((ORep.mul (c := -2 * z 5) ?_
      (hMom_rep n j i m (l + 1))).add (ORep.mul (c := -z 5 ^ 2) ?_ (hMom_rep n j i m l))) using 1
    · ring
    all_goals rintro p hp; rw [← Option.some.inj hp, hLit]; simp [Fin.prod_univ_succ, domVar]

theorem hPoly_eq (n : ℤ) (p : Poly) : (hPoly n p : ℂ) = Poly.eval (n : ℂ) p := by
  induction p with
  | nil => simp [hPoly]
  | cons a p ih =>
    have h : hPoly n (a :: p) = a + n * hPoly n p := rfl
    rw [h, Poly.eval_cons, ← ih]; push_cast; ring

/-- The block variables at a point. -/
def hPt (z : Fin 10 → ℂ) : FHPt ℂ := ⟨2 * z 0, z 1, 2 * z 2, z 3⟩

theorem hRow_rep (n : ℤ) (t : List ℤ × Poly) : ORep z (hRow n t)
    (Poly.eval (n : ℂ) t.2 * fhMon (hPt z) (fhMom n (2 * z 4) (z 5)) t.1) := by
  unfold hRow
  split
  · rename_i a k b l i j ht
    convert (hMom_rep n j.toNat i.toNat 0 0).mul (oTerm_rep _ _ _ _ 0 _) using 1
    rw [ht]; simp only [fhMon, hPt, fhMom]; push_cast; rw [hPoly_eq]; ring
  · rintro p ⟨⟩

theorem hRows_rep (n : ℤ) : ∀ T : LinComb, ORep z (T.foldr (fun t o => oAdd (hRow n t) o)
    (some [])) (fhEv (n : ℂ) (hPt z) (fhMom n (2 * z 4) (z 5)) T)
  | [] => ORep.nil
  | t :: T => (hRow_rep n t).add (hRows_rep n T)

theorem hRhs_rep (n : ℤ) : ORep z (hRhs n)
    (((n : ℂ) - 2) * fhEv (n : ℂ) (hPt z) (fhMom n (2 * z 4) (z 5)) fhTabN) := by
  refine ORep.mul (fun p hp => ?_) (hRows_rep n _)
  rw [← Option.some.inj hp, eVal_eOne, eMono_zero, map_mul, map_intCast, map_one]; simp

end Table

/-! ### The check -/

theorem hExp_sound {n : ℤ} (hT : eMatOk fhNuL (hLab n fhLabels) = true) {R : DomPoly}
    (h : hExp n = some R) {x : Fin 10 → ℂ} (h9 : x 9 = n) :
    aeval x fhNum = aeval x (gE (eFor (eVal R))) := by
  have h1 := eExpand_sound fhLine fhExt (ω := fun _ => 0) (fun _ => by norm_num) fhLiftSign hT
    (by decide +kernel) h
  have h2 := sub_eq_zero.1 (support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun m hm =>
    Nat.not_lt_zero (m 10 + 0) (Nat.le_of_ble_eq_true (h1 m hm))))
  have h3 : ∀ P, eFor (eRec (fun _ => 0) P) = P := fun P => by
    have : eFor.comp (eRec fun _ => 0) = AlgHom.id ℤ _ := algHom_ext fun x => by
      rw [AlgHom.comp_apply, eRec, aeval_X, map_mul, eFor_X, map_pow, eFor, aeval_X,
        show (10 : Fin 11) = Fin.last 10 from rfl, Fin.snoc_last, one_pow, mul_one]; rfl
    exact DFunLike.congr_fun this P
  rw [← h2, h3, gE_gScal, fhNum, hLab]
  generalize fhLabels = T
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add, map_add,
      ih]
    simp [aeval_gDim, h9, hPoly_eq]

/-- **Soundness of the check at `d = n`.** -/
theorem hChk_sound {n : ℤ} (h : hChk n = true) {x z : Fin 10 → ℂ} (h9 : x 9 = n) (hz : z 9 = n)
    (hx : ∀ v : Fin 9, x v.castSucc = hVal z (eVal (hB.getD v []))) :
    aeval x fhNum = (n - 2) * fhEv (n : ℂ) (hPt z) (fhMom n (2 * z 4) (z 5)) fhTabN := by
  have hJ0 : ∀ P ∈ hJ n, aeval x P = 0 := fun P hP => by
    obtain ⟨R, rfl⟩ := Ideal.mem_span_singleton.1 hP; simp [h9]
  unfold hChk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hT, h⟩ := h
  split at h; · cases h
  rename_i R hR
  rw [Bool.and_eq_true] at h
  obtain ⟨sR, h⟩ := h
  split at h; · cases h
  rename_i Q hQ
  rw [Bool.and_eq_true] at h
  obtain ⟨sQ, h⟩ := h
  split at h; · cases h
  rename_i Z hZ
  split at h; · cases h
  rename_i T hT'
  rw [Bool.and_eq_true, List.isEmpty_iff] at h
  have e := congrArg (hVal z) (eVal_addE Z (eShift (fun _ => true) 0 (-1) T))
  rw [h.2, eShift_exact rfl (eSmall_spec h.1), eMono_zero, eVal_nil, map_zero, map_add, map_mul,
    hRhs_rep n T hT', ← hSub_sound (by decide) (h9.trans hz.symm) hx sQ hZ] at e
  have e' := hJ0 _ (hMean_sound (by decide) sR hQ)
  rw [map_sub] at e'
  rw [hExp_sound hT hR h9]
  change 0 = aeval x (eFor (eVal Q)) + _ at e
  simp only [Int.cast_neg, Int.cast_one, mul_one, map_neg, map_one] at e
  linear_combination e' - e

end QED.ThreeLoopE.SetEF3h
