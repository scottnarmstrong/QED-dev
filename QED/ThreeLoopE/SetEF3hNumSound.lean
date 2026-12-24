/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3hNumRun
public import QED.ThreeLoopE.SetEGaussTop
import all QED.ThreeLoopE.SetEGaussBound
import QED.ChainProof.SetDDomPolySound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The numerator of f3h in block variables: soundness of the check

If `hChk n` holds, the Gaussian mean `fhNum` of the lifted labels has at `d = n` the value
`(d - 2) * fhEv d v M fhTabN`, for all means and covariances of the block form `hB`
(`hChk_sound`). The step from the operators at general `d` to those at `d = n` is `hNu_let`.
-/

public section

namespace QED.ThreeLoopE.SetEF3h

open MvPolynomial QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.ChainProof.SetDModel SetEGauss

/-! ### The dimension `n` -/

/-- Put `d = n`. -/
noncomputable def hNu (n : ℤ) : MvPolynomial (Fin 10) ℤ →ₐ[ℤ] MvPolynomial (Fin 10) ℤ :=
  aeval fun x => if x = 9 then C n else X x

theorem hNu_split (n : ℤ) (Q : MvPolynomial (Fin 10) ℤ) :
    ∃ R, Q = hNu n Q + (X 9 - C n) * R := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨0, by rw [mul_zero, add_zero]; exact ((hNu n).commutes a).symm⟩
  | add p q hp hq =>
    obtain ⟨R, hR⟩ := hp; obtain ⟨S, hS⟩ := hq
    exact ⟨R + S, by rw [map_add]; linear_combination hR + hS⟩
  | mul_X p x hp =>
    obtain ⟨R, hR⟩ := hp
    by_cases h : x = 9
    · refine ⟨p + C n * R, ?_⟩
      rw [map_mul, h, show hNu n (X 9) = C n by simp [hNu]]
      linear_combination C n * hR
    · refine ⟨R * X x, ?_⟩
      rw [map_mul, show hNu n (X x) = X x by simp [hNu, h]]
      linear_combination X x * hR

/-- The insertions commute with `d = n`. -/
theorem hNu_let (n : ℤ) (v : Fin 10) (Q : MvPolynomial (Fin 10) ℤ) :
    hNu n (gLet v (hNu n Q)) = hNu n (gLet v Q) := by
  obtain ⟨R, hR⟩ := hNu_split n Q
  have h9 : ∀ P, gLet 9 P = X 9 * P := fun P => by rw [← gEnd_X, gEnd_d]
  have h1 : gLet v (X 9 * R) = X 9 * gLet v R := by
    rw [← h9, ← h9]; exact LinearMap.congr_fun (gLet_comm v 9) R
  have h2 : gLet v (C n * R) = C n * gLet v R := by rw [C_mul', C_mul', map_smul]
  conv_rhs => rw [hR]
  rw [map_add, sub_mul, map_sub, h1, h2, ← sub_mul, map_add, map_mul, map_sub,
    show hNu n (X 9) = C n by simp [hNu], show hNu n (C n) = C n from (hNu n).commutes n]
  ring

theorem hAt_small {n : ℤ} {p : DomPoly} (hp : ∀ t ∈ p, domSmall t.1 = true) :
    ∀ t ∈ hAt n p, domSmall t.1 = true := fun t ht => by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  cases h : Nat.beq (domDigit 9 u.1) 0
  · exact domSmall_sub (hp u hu) (Nat.ne_of_beq_eq_false h)
  · exact hp u hu

theorem hAt_val (n : ℤ) (p : DomPoly) :
    hNu n (eFor (eVal (hAt n p))) = hNu n (eFor (eVal p)) := by
  have h9 : hNu n (eFor (X 9)) = (n : MvPolynomial (Fin 10) ℤ) := by
    rw [show eFor (X 9) = X 9 from eFor_X 9]; simp [hNu]
  induction p with
  | nil => rfl
  | cons u p ih =>
    have e : hAt n (u :: p) = (bif Nat.beq (domDigit 9 u.1) 0 then u else
      (Nat.sub u.1 (domVar 9), Int.mul u.2 n)) :: hAt n p := rfl
    rw [e, eVal_cons, eVal_cons, map_add, map_add, map_add, map_add, ih]
    congr 1
    cases h : Nat.beq (domDigit 9 u.1) 0
    · rw [eMono_sub (v := 9) (by norm_num) (Nat.ne_of_beq_eq_false h)]
      have e2 : ((Int.mul u.2 n : ℤ) : ERing) = u.2 * n := Int.cast_mul _ _
      simp only [Bool.cond_false, e2, map_mul, map_intCast, Nat.sub_eq]
      erw [h9]
      ring
    · rfl

/-- **The Horner scheme with nothing dropped.** -/
theorem hRun_sound {V : Type*} [AddCommGroup V] {val Ev : MvPolynomial (Fin 10) ℤ →+ V}
    {A : ℕ → V →+ V} {act : ℕ → DomPoly → DomPoly}
    (hd : ∀ j < 16, ∀ c, Ev (eFor (eVal [(j * domVar 9, c)])) = val (eFor (eVal [(j * domVar 9, c)])))
    (ha : ∀ v < 9, ∀ b, eSmall b = true → A v (val (eFor (eVal b))) = val (eFor (eVal (act v b))))
    (hX : ∀ v < 9, ∀ P, Ev (X (Fin.ofNat 10 v) * P) = A v (Ev P)) {vs : List (ℕ × ℕ)}
    (hvs : ∀ p ∈ vs, p.1 < 9) {R Q : DomPoly} (hR : eSmall R = true)
    (h : eRun (fun _ => act) (fun _ => eSmall) (fun _ _ => true) 300 vs 0 (eForget R) = some Q) :
    Ev (eFor (eVal R)) = val (eFor (eVal Q)) := by
  let ε : ERing →+ MvPolynomial (Fin 10) ℤ := eFor.toRingHom.toAddMonoidHom
  rw [← eForget_val]
  refine sub_eq_zero.1 (eRun_sound (val := val.comp ε) (Ev := Ev.comp ε) (S := fun _ => ⊥) (A := A)
    (good := fun c => ∃ j x, j < 16 ∧ c = [(j * domVar 9, x)]) ?_ (fun _ _ _ hm => by cases hm)
    300 vs 0 (eForget R) Q (fun p hp _ b hb => sub_eq_zero.2 (ha _ (hvs p hp) b hb))
    (fun p _ _ y hy => ?_) (fun p hp => ?_) (fun t ht => ?_) h)
  · rintro _ ⟨j, x, hj, rfl⟩
    exact ⟨hd j hj x, fun t ht => by rw [List.mem_singleton.1 ht]; exact small_d j hj⟩
  · rw [(AddSubgroup.mem_bot.1 hy : y = 0), map_zero]; exact zero_mem _
  · have hv := hvs p hp
    refine ⟨by omega, fun P => ?_⟩
    have h1 : (⟨p.1, by omega⟩ : Fin 11) = (Fin.ofNat 10 p.1).castSucc :=
      Fin.ext (Nat.mod_eq_of_lt (show p.1 < 10 by omega)).symm
    change Ev (eFor (X _ * P)) = A p.1 (Ev (eFor P))
    rw [map_mul, h1, eFor_X, hX _ hv]
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact ⟨_, _, domDigit_lt (eSmall_spec hR u hu) (by norm_num), rfl⟩

/-- **The Gaussian mean at `d = n`.** -/
theorem hMean_sound {n : ℤ} {vs : List (ℕ × ℕ)} (hvs : ∀ p ∈ vs, p.1 < 9) {R Q : DomPoly}
    (hR : eSmall R = true) (h : hMean n vs R = some Q) :
    hNu n (gE (eFor (eVal R))) = hNu n (eFor (eVal Q)) := by
  let ν : MvPolynomial (Fin 10) ℤ →+ MvPolynomial (Fin 10) ℤ := (hNu n).toRingHom.toAddMonoidHom
  refine hRun_sound (val := ν) (Ev := ν.comp gE.toAddMonoidHom)
    (A := fun v => ν.comp (gLet (Fin.ofNat 10 v)).toAddMonoidHom)
    (fun j hj c => congrArg (hNu n) (gE_coef hj c)) (fun v hv b hb => ?_) (fun v _ P => ?_) hvs hR h
  · obtain ⟨h1, h2⟩ := eOps_small v hv
    have h3 := eAct_val (keep := fun _ => true) (S := ⊥) (fun _ _ hm => by cases hm)
      (o := (hAt n (eOps.getD v ([], [])).1, (eOps.getD v ([], [])).2)) (eSmall_spec hb)
      (hAt_small h1) h2
    rw [AddSubgroup.mem_bot, sub_eq_zero] at h3
    change hNu n (gLet _ (hNu n (eFor (eVal b)))) = hNu n (eFor (eVal _))
    rw [← h3, hNu_let, gLet_op hv]
    simp only [map_add, map_mul, hAt_val]
  · change hNu n (gE (X _ * P)) = hNu n (gLet _ (hNu n (gE P)))
    rw [gE_X_mul, hNu_let]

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
  refine hRun_sound (val := (aeval z : _ →ₐ[ℤ] ℂ).toRingHom.toAddMonoidHom)
    (Ev := (aeval x : _ →ₐ[ℤ] ℂ).toRingHom.toAddMonoidHom)
    (A := fun v => AddMonoidHom.mulLeft (hVal z (eVal (hB.getD v [])))) (fun j hj c => ?_)
    (fun v hv b hb => (hVal_mul (hB_small v hv) hb).symm) (fun v hv P => ?_) hvs hR h
  · have e : eFor (X 9) = X 9 := eFor_X 9
    change aeval x _ = aeval z _
    rw [eVal_cons, eVal_nil, add_zero, eMono_d (by omega), map_mul, map_pow, map_intCast, e]
    simp [h9]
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
    all_goals rintro p hp; rw [← Option.some.inj hp, hLit]; simp [Fin.prod_univ_succ, domVar]; try ring

theorem hPoly_eq (n : ℤ) (p : Poly) : (hPoly n p : ℂ) = Poly.eval (n : ℂ) p := by
  induction p with
  | nil => simp [hPoly]
  | cons a p ih =>
    have h : hPoly n (a :: p) = a + n * hPoly n p := rfl
    rw [h, Poly.eval_cons, ← ih]; push_cast; ring

/-- The block variables at a point. -/
def hPt (z : Fin 10 → ℂ) : FHPt ℂ := ⟨2 * z 0, z 1, 2 * z 2, z 3⟩

theorem hRow_rep {n : ℤ} {i j : ℕ} {t : List ℤ × Poly} (M : ℕ → ℕ → ℂ) {p : DomPoly}
    (h : hRow n i j t = some p) :
    M i j * hVal z (eVal p) = Poly.eval (n : ℂ) t.2 * fhMon (hPt z) M t.1 := by
  unfold hRow at h
  split at h
  · rename_i a k b l i' j' ht
    cases h1 : Nat.beq i'.toNat i && Nat.beq j'.toNat j <;> rw [h1] at h
    · cases h
    · rw [Bool.and_eq_true] at h1
      rw [oTerm_rep _ _ _ _ _ _ p h, ht, ← Nat.eq_of_beq_eq_true h1.1,
        ← Nat.eq_of_beq_eq_true h1.2]
      simp only [fhMon, hPt]; push_cast; rw [hPoly_eq]; ring
  · cases h

theorem hRows_rep {n : ℤ} {i j : ℕ} (M : ℕ → ℕ → ℂ) : ∀ (T : LinComb) {p : DomPoly},
    T.foldr (fun t o => oAdd (hRow n i j t) o) (some []) = some p →
      M i j * hVal z (eVal p) = LinComb.eval (fhMon (hPt z) M) (n : ℂ) T
  | [], p, h => by rw [← Option.some.inj h]; simp
  | t :: T, p, h => by
    rw [List.foldr_cons] at h
    generalize h2 : T.foldr (fun t o => oAdd (hRow n i j t) o) (some []) = o at h
    cases h1 : hRow n i j t <;> rcases o with _ | b <;> rw [h1] at h <;>
      simp only [oAdd, reduceCtorEq] at h
    rw [← Option.some.inj h, eVal_addE, map_add, mul_add, hRow_rep M h1, hRows_rep M T h2,
      LinComb.eval_cons]

theorem hTabs_rep (n : ℤ) : ∀ TT : List ((ℕ × ℕ) × LinComb),
    ORep z (TT.foldr (fun b o => oAdd (oMul (hMom n b.1.1 b.1.2 0 0)
      (b.2.foldr (fun t o => oAdd (hRow n b.1.1 b.1.2 t) o) (some []))) o) (some []))
      (fhEv (n : ℂ) (hPt z) (fhMom n (2 * z 4) (z 5)) (TT.flatMap Prod.snd))
  | [] => ORep.nil
  | b :: TT => by
    have ha : ∀ l l' : LinComb, fhEv (n : ℂ) (hPt z) (fhMom n (2 * z 4) (z 5)) (l ++ l') =
        fhEv (n : ℂ) (hPt z) (fhMom n (2 * z 4) (z 5)) l +
          fhEv (n : ℂ) (hPt z) (fhMom n (2 * z 4) (z 5)) l' := fun l l' => by
      simp only [fhEv]
      induction l with
      | nil => simp
      | cons t l ih => simp only [List.cons_append, LinComb.eval_cons, ih]; ring
    rw [List.foldr_cons, List.flatMap_cons, ha]
    refine ORep.add (fun p hp => ?_) (hTabs_rep n TT)
    generalize h : b.2.foldr (fun t o => oAdd (hRow n b.1.1 b.1.2 t) o) (some []) = o at hp
    rcases o with _ | q
    · cases h1 : hMom n b.1.1 b.1.2 0 0 <;> simp [h1, oMul] at hp
    · rw [((hMom_rep n _ _ 0 0).mul (o' := some q)
        (c' := hVal z (eVal q)) fun r hr => by rw [Option.some.inj hr]) p hp]
      exact hRows_rep (fhMom n (2 * z 4) (z 5)) b.2 h

theorem hRhs_rep (n : ℤ) : ORep z (hRhs n)
    (((n : ℂ) - 2) * fhEv (n : ℂ) (hPt z) (fhMom n (2 * z 4) (z 5)) fhTabN) := by
  have h : hTabs.flatMap Prod.snd = fhTabN := by
    simp only [hTabs, fhTabN, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
  rw [← h]
  refine ORep.mul (fun p hp => ?_) (hTabs_rep n _)
  rw [← Option.some.inj hp, eVal_eOne, eMono_zero, map_mul, map_intCast, map_one]; simp

end Table

/-! ### The check -/

theorem hExp_sound {n : ℤ} (hT : eMatOk fhNuL (hLab n fhLabels) = true) {R : DomPoly}
    (h : hExp n = some R) : hNu n fhNum = hNu n (gE (eFor (eVal R))) := by
  have h1 := eExpand_sound fhLine fhExt (ω := fun _ => 0) (fun _ => by norm_num) fhLiftSign hT
    (by decide +kernel) h
  have h2 : eRec (fun _ => 0) (gScal fhLine fhExt fhLiftSign (gPow fhNuL) (hLab n fhLabels)) =
      eVal R := by
    refine sub_eq_zero.1 (support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun m hm => ?_))
    exact Nat.not_lt_zero (m 10 + 0) (Nat.le_of_ble_eq_true (h1 m hm))
  have h3 : ∀ P, eFor (eRec (fun _ => 0) P) = P := fun P => by
    have : eFor.comp (eRec fun _ => 0) = AlgHom.id ℤ _ := algHom_ext fun x => by
      rw [AlgHom.comp_apply, eRec, aeval_X, map_mul, eFor_X, map_pow, eFor, aeval_X,
        show (10 : Fin 11) = Fin.last 10 from rfl, Fin.snoc_last, one_pow, mul_one]; rfl
    exact DFunLike.congr_fun this P
  have h4 : ∀ p, hNu n (gDim p) = C (hPoly n p) := fun p => by
    induction p with
    | nil => simp [gDim, hPoly]
    | cons a p ih =>
      have e : gDim (a :: p) = C a + X 9 * gDim p := rfl
      have e' : hPoly n (a :: p) = a + n * hPoly n p := rfl
      have e9 : hNu n (X 9) = C n := by simp [hNu]
      rw [e, e', map_add, map_mul, ih, e9, C_add, C_mul]
      exact congrArg (· + _) ((hNu n).commutes a)
  rw [← h2, h3, gE_gScal, fhNum]
  generalize fhLabels = T
  induction T with
  | nil => rfl
  | cons t T ih =>
    have e : hLab n (t :: T) = (t.1, [hPoly n t.2]) :: hLab n T := rfl
    rw [e, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add, map_add, ih]
    simp only [map_mul, h4]
    simp [hPoly]

/-- **Soundness of the check at `d = n`.** -/
theorem hChk_sound {n : ℤ} (hT : eMatOk fhNuL (hLab n fhLabels) = true) (h : hChk n = true)
    {x z : Fin 10 → ℂ} (h9 : x 9 = n) (hz : z 9 = n)
    (hx : ∀ v : Fin 9, x v.castSucc = hVal z (eVal (hB.getD v []))) :
    aeval x fhNum = (x 9 - 2) * fhEv (x 9) (hPt z) (fhMom (x 9) (2 * z 4) (z 5)) fhTabN := by
  have hν : ∀ P, aeval x (hNu n P) = aeval x P := fun P => by
    have : ((aeval x).restrictScalars ℤ).comp (hNu n) = aeval x := algHom_ext fun y => by
      by_cases hy : y = 9
      · subst hy; simp [hNu, h9]
      · simp [hNu, hy]
    exact DFunLike.congr_fun this P
  unfold hChk at h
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
  rw [← hν, hExp_sound hT hR, hMean_sound (by decide) sR hQ, hν, h9]
  change hVal x (eVal Q) = _
  simp only [Int.cast_neg, Int.cast_one, mul_one, map_neg, map_one] at e
  linear_combination -e

end QED.ThreeLoopE.SetEF3h
