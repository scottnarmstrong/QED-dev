/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussLit
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import all QED.ThreeLoopE.SetEF3hNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The leading part of a numerator as a literal of `ThmR.Data`

* `top_eq`: the part of a Gaussian mean with `M` covariances of the momenta of a block is the packed
  polynomial `q` for which the check `eTop` succeeds. The check integrates only the part of the
  integrand of top weight in these momenta.
* `wPart_val`: a homogeneous part of a packed polynomial is a filter of its list.
* `lOK_sound`: the check `lOK` compares `z * q` with a numerator literal.
* `tval_of_lit`: the value of a term of `ThmR.Data` from these facts.
-/

public section

namespace QED.ThreeLoopE.TermEq

open MvPolynomial QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector SetEF3h SetEGauss
  QED.ChainProof.SetDModel

@[expose] section Run

/-- The terms of a packed polynomial with the weight `M` for the weights `w` of the variables. -/
def wPart (w : Fin 10 → ℕ) (M : ℕ) (q : DomPoly) : DomPoly := q.filter fun t =>
  Nat.beq (((List.finRange 10).map fun v => Nat.mul (domDigit v.val t.1) (w v)).sum) M

/-- The packed polynomial `q`, times `z`, is the numerator `n`. -/
noncomputable def lOK (tab : List (ℕ × ℕ × ℤ)) (z : ℤ) (q : DomPoly) (n : NumL) : Bool :=
  eSmall q && (n.all (fun m => (lRow tab m).isSome) &&
    (addE (tree 40 (n.map fun m => (lRow tab m).getD []))
      (eShift (fun _ => true) 0 (-z) q)).isEmpty)

/-- The labels with the powers `js` of `d`. -/
def lPows (js : List ℕ) (T : LinComb) : LinComb := js.flatMap fun j => lPow j T

end Run

/-! ### Homogeneous parts -/

theorem weight_sum (w : Fin 10 → ℕ) (m : Fin 10 →₀ ℕ) :
    Finsupp.weight w m = ∑ v, m v * w v := by
  rw [Finsupp.weight_apply]
  exact Finsupp.sum_fintype _ _ fun _ => zero_smul _ _

theorem wPart_val (w : Fin 10 → ℕ) (M : ℕ) : ∀ q : DomPoly,
    weightedHomogeneousComponent w M (eFor (eVal q)) = eFor (eVal (wPart w M q))
  | [] => by simp [wPart]
  | t :: q => by
    classical
    have ih := wPart_val w M q
    have hs : ((List.finRange 10).map fun v => Nat.mul (domDigit v.val t.1) (w v)).sum =
        Finsupp.weight w (eExpF t.1) := by
      rw [weight_sum, ← List.ofFn_eq_map, List.sum_ofFn]; rfl
    have h1 : eFor ((t.2 : ERing) * eMono t.1) = monomial (eExpF t.1) t.2 := by
      rw [map_mul, eFor_eMono, map_intCast, ← map_intCast (C : ℤ →+* _), C_mul_monomial, mul_one,
        Int.cast_id]
    have h2 : weightedHomogeneousComponent w M (eFor ((t.2 : ERing) * eMono t.1)) =
        if Finsupp.weight w (eExpF t.1) = M then eFor ((t.2 : ERing) * eMono t.1) else 0 := by
      rw [h1]
      split_ifs with h
      · exact weightedHomogeneousComponent_of_mem
          ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial _ _ _ h))
          |>.trans (ite_eq_left rfl)
      · exact (weightedHomogeneousComponent_of_mem
          ((mem_weightedHomogeneousSubmodule _ _ _ _).2
            (isWeightedHomogeneous_monomial _ _ _ rfl))).trans (ite_eq_right fun h' => h h'.symm)
    have h3 : wPart w M (t :: q) = if Nat.beq (Finsupp.weight w (eExpF t.1)) M then
        t :: wPart w M q else wPart w M q := by
      rw [← hs]; exact List.filter_cons
    rw [eVal_cons, map_add, map_add, ih, h2, h3]
    by_cases h : Finsupp.weight w (eExpF t.1) = M
    · rw [ite_eq_left h, ite_eq_left (by rw [h]; exact Nat.beq_refl _), eVal_cons, map_add]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (Nat.eq_of_beq_eq_true h'), zero_add]

/-- **The leading part of a Gaussian mean is the mean of the leading part.** Here `w` counts the
covariances of the momenta of a block and `ω` is the weight of these momenta. -/
theorem top_eq {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {ω : Fin 3 → ℕ} (hω : ∀ a, ω a < 8)
    {sg : List ℤ → ℤ} {ν : List ℤ} {T : LinComb} {vs us : List (ℕ × ℕ)} {N M : ℕ} {ks : List ℕ}
    {q : DomPoly} {w : Fin 10 → ℕ}
    (hw : ∀ m : Fin 10 →₀ ℕ, Finsupp.weight w m = M → N ≤ Finsupp.weight (gWt ω) m ∧
      (Finsupp.weight (gWt ω) m = N → ∀ x : Fin 10, x.val ∈ ks → m x = 0))
    (hq : wPart w M q = q) (h : eTop L e sg ν T ω N vs ks us q = true) :
    weightedHomogeneousComponent w M (gE (gScal L e sg (gPow ν) T)) = eFor (eVal q) := by
  classical
  have h1 : weightedHomogeneousComponent w M
      (gE (gScal L e sg (gPow ν) T) - eFor (eVal q)) = 0 := by
    refine weightedHomogeneousComponent_eq_zero' _ _ fun m hm hM => ?_
    obtain ⟨h2, h3⟩ := hw m hM
    rcases eTop_sound hω h m hm with h4 | ⟨h4, x, hx, hx0⟩
    · omega
    · exact hx0 (h3 h4 x hx)
  rw [map_sub, wPart_val, hq, sub_eq_zero] at h1
  exact h1

theorem gScalP_pows (P : Fin 9 → MvPolynomial (Fin 10) ℤ) (sg : List ℤ → ℤ) (k : List ℤ → Fin 9 → ℕ)
    (T : LinComb) : ∀ js : List ℕ,
      gScalP P sg k (lPows js T) = (js.map fun j => gScalP P sg k (lPow j T)).sum
  | [] => by simp [lPows, gScalP]
  | j :: js => by
    rw [List.map_cons, List.sum_cons, ← gScalP_pows P sg k T js]
    simp [lPows, gScalP]

/-- `top_eq` with a separate check for each group `p.1` of powers of `d` in the labels. -/
theorem tops_eq {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {ω : Fin 3 → ℕ} (hω : ∀ a, ω a < 8)
    {sg : List ℤ → ℤ} {ν : List ℤ} {T : LinComb} {vs us : List (ℕ × ℕ)} {N M J : ℕ} {ks : List ℕ}
    {w : Fin 10 → ℕ} {G : List (List ℕ × DomPoly)}
    (hw : ∀ m : Fin 10 →₀ ℕ, Finsupp.weight w m = M → N ≤ Finsupp.weight (gWt ω) m ∧
      (Finsupp.weight (gWt ω) m = N → ∀ x : Fin 10, x.val ∈ ks → m x = 0))
    (hJ : ∀ t ∈ T, t.2.length ≤ J) (hG : G.flatMap Prod.fst = List.range J)
    (hq : ∀ p ∈ G, wPart w M p.2 = p.2)
    (h : ∀ p ∈ G, eTop L e sg ν (lPows p.1 T) ω N vs ks us p.2 = true) :
    weightedHomogeneousComponent w M (gE (gScal L e sg (gPow ν) T)) =
      eFor (eVal (tree 40 (G.map Prod.snd))) := by
  have h1 : gScalP (gDen L e) sg (gPow ν) T =
      (G.map fun p => gScalP (gDen L e) sg (gPow ν) (lPows p.1 T)).sum := by
    have h0 (f : ℕ → MvPolynomial (Fin 10) ℤ) :
        ∑ j ∈ Finset.range J, f j = ((List.range J).map f).sum := Multiset.sum_coe _
    rw [gScalP_pow _ sg ν hJ, h0, ← hG]
    clear hG hq h
    induction G with
    | nil => rfl
    | cons p G ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
        gScalP_pows]
  have h2 : gScal L e sg (gPow ν) T = gScalP (gDen L e) sg (gPow ν) T := rfl
  rw [h2, h1, eVal_tree, map_list_sum, map_list_sum, map_list_sum]
  simp only [List.map_map]
  refine congrArg _ (List.map_congr_left fun p hp => ?_)
  exact top_eq hω hw (hq p hp) (h p hp)

/-! ### The numerator literal -/

variable {x : Fin 10 → ℂ}

/-- **Soundness of the comparison with a numerator.** -/
theorem lOK_sound {A : ℕ → ℂ} {tab : List (ℕ × ℕ × ℤ)}
    (hA : ∀ a t, tab.lookup a = some t → A a = t.2 * x (Fin.ofNat 10 t.1))
    {z : ℤ} {q : DomPoly} {n : NumL} (h : lOK tab z q n = true) :
    z * aeval x (eFor (eVal q)) = lVal A (x 9) n := by
  simp only [lOK, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
  obtain ⟨h1, h3, h4⟩ := h
  have h6 := congrArg (hVal x) ((eVal_addE _ _).symm.trans (congrArg eVal h4))
  rw [eShift_exact rfl (eSmall_spec h1), eVal_tree, eMono_zero] at h6
  have h7 : hVal x ((n.map fun m => (lRow tab m).getD []).map eVal).sum = lVal A (x 9) n := by
    rw [map_list_sum, List.map_map, List.map_map, lVal]
    refine congrArg _ (List.map_congr_left fun m hm => ?_)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (h3 m hm)
    rw [lRow_val hA hr, Function.comp_apply, Function.comp_apply, hr]; rfl
  rw [← h7]
  simp only [map_add, map_mul, Int.cast_neg, map_neg, map_intCast, map_one, eVal_nil,
    map_zero] at h6
  have h8 : hVal x (eVal q) = aeval x (eFor (eVal q)) := rfl
  rw [h8] at h6
  linear_combination -h6

/-- **The value of a term of `ThmR.Data`** with the determinant `U`, the exponent `E` and the
numerator `z * q` at the point `x`. -/
theorem tval_of_lit (D : ThmR.Data) (X : ThmR.Term) (d : ℂ) {n : ℕ} (α : Fin n → ℝ)
    {tab : List (ℕ × ℕ × ℤ)} {z : ℤ} {q : DomPoly} (hx : x 9 = d) (hn : lOK tab z q X.num = true)
    (hA : ∀ p ∈ tab, ThmR.ev (D.at p.1).1 (ThmR.ext α) / ThmR.ev (D.p (D.at p.1).2) (ThmR.ext α) =
      p.2.2 * x (Fin.ofNat 10 p.2.1))
    {U E : ℝ} (hU : ThmR.ev (D.p X.u) (ThmR.ext α) = U)
    (hE : (X.ex.map fun e =>
      ThmR.ev (D.p e.1) (ThmR.ext α) / ThmR.ev (D.p e.2) (ThmR.ext α)).sum = (E : ℂ)) :
    D.tval X d (ThmR.ext α) =
      z * ((U : ℂ) ^ (-d / 2) * (Real.exp (-E) : ℂ) * aeval x (eFor (eVal q))) := by
  have hA' : ∀ a t, tab.lookup a = some t →
      ThmR.ev (D.at a).1 (ThmR.ext α) / ThmR.ev (D.p (D.at a).2) (ThmR.ext α) =
        t.2 * x (Fin.ofNat 10 t.1) := fun a t h => by
    obtain ⟨l, r, rfl, -⟩ := List.lookup_eq_some_iff.1 h
    exact hA (a, t) (by simp)
  have h := lOK_sound hA' hn
  rw [hx] at h
  have h' : (X.num.map fun m => ThmR.evC m.1 d * D.evA m.2 (ThmR.ext α)).sum =
      z * aeval x (eFor (eVal q)) := h.symm
  rw [ThmR.Data.tval, h', hU, hE]
  push_cast
  ring

/-! ### Values of polynomials and atoms -/

theorem evM_pos : ∀ (m : List ℕ) {x : ℕ → ℂ} {y : ℕ → ℝ}, (∀ i, x i = y i) → (∀ i, 0 < y i) →
    ∃ r : ℝ, 0 < r ∧ ThmR.evM m x = r
  | [], _, _, _, _ => ⟨1, one_pos, by simp [ThmR.evM]⟩
  | a :: m, x, y, h, hy => by
    obtain ⟨r, hr, e⟩ := evM_pos m (fun i => h (i + 1)) fun i => hy (i + 1)
    exact ⟨y 0 ^ a * r, mul_pos (pow_pos (hy 0) a) hr, by rw [ThmR.evM, e, h 0]; push_cast; rfl⟩

/-- A nonempty polynomial with positive coefficients does not vanish at positive parameters. -/
theorem ev_ne_zero {n : ℕ} {α : Fin n → ℝ} (h : ∀ i, 0 < α i) {p : ThmR.Poly} (hp : p ≠ [])
    (hc : ∀ m ∈ p, 0 < m.2) : ThmR.ev p (ThmR.ext α) ≠ 0 := by
  let y : ℕ → ℝ := fun i => if hi : i < n then α ⟨i, hi⟩ else 1
  have hy : ∀ i, 0 < y i := fun i => by simp only [y]; split_ifs; exacts [h _, one_pos]
  have hx : ∀ i, ThmR.ext α i = y i := fun i => by simp only [ThmR.ext, y]; split_ifs <;> simp
  have key : ∀ q : ThmR.Poly, (∀ m ∈ q, 0 < m.2) →
      ∃ r : ℝ, 0 ≤ r ∧ (q ≠ [] → 0 < r) ∧ ThmR.ev q (ThmR.ext α) = r := fun q => by
    induction q with
    | nil => exact fun _ => ⟨0, le_rfl, fun h => absurd rfl h, by simp [ThmR.ev]⟩
    | cons m q ih =>
      intro hq
      obtain ⟨r, hr, -, e⟩ := ih fun u hu => hq u (List.mem_cons_of_mem _ hu)
      obtain ⟨s, hs, e'⟩ := evM_pos m.1 hx hy
      have hm : (0 : ℝ) < m.2 := Int.cast_pos.2 (hq m List.mem_cons_self)
      have h0 : 0 < m.2 * s + r := by positivity
      refine ⟨m.2 * s + r, h0.le, fun _ => h0, ?_⟩
      rw [ThmR.ev, List.map_cons, List.sum_cons, e', show (List.map _ q).sum = (r : ℂ) from e]
      push_cast; rfl
  obtain ⟨r, -, hr, e⟩ := key p hc
  rw [e]; exact_mod_cast (hr hp).ne'

/-- A symbol of a block is twice a covariance. -/
theorem atom_c {n B j U : ℂ} (hB : B ≠ 0) (hU : U ≠ 0) (h : n * U = j * B) :
    n / B = ((2 : ℤ) : ℂ) * (j / (2 * U)) := by
  push_cast; field_simp; rw [h]; ring

/-- A symbol of a block is a mean. -/
theorem atom_s {n B j U : ℂ} (hB : B ≠ 0) (hU : U ≠ 0) (h : n * U = j * B) :
    n / B = ((1 : ℤ) : ℂ) * (j / U) := by
  push_cast; field_simp; rw [h]; ring

/-- The bound of the weights in the checks. -/
theorem lt8 {a b c : ℕ} (ha : a < 8) (hb : b < 8) (hc : c < 8) :
    ∀ i, (![a, b, c] : Fin 3 → ℕ) i < 8 := fun i => by
  fin_cases i <;> assumption

end QED.ThreeLoopE.TermEq
