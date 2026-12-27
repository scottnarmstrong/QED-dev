/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.F3cJetFamily
public import QED.DimReg.WeightPole

/-!
# Symbols of derivatives: exponents and bounded coefficients

A numerator of power `k_b` is a derivative of order `k_b` in the variable `b`. The symbol
`jetPow P k 1` of the derivatives of a power of `P` has monomials `x ^ α s ^ j`.

* `exists_exps`: `α + k` is a sum of `j` exponents of `P`, each of which contains a variable with
  `k_b ≥ 1`;
* `exists_entry`: a table for the powers still to be used and the slacks bounds each monomial;
* `JetParams.isBigO_jetJ`: the bound for the poles of the integrals with numerators;
* `bdd_jetPow`: if the coefficients of `P` are bounded functions of a parameter, so are
  those of the symbol.
-/

@[expose] public section

open Filter Topology Asymptotics MvPolynomial
open scoped Pointwise
open QED.DimReg.F3cJet
open QED.DimReg.LineCont.FacetPole

namespace QED.DimReg.LineCont.JetBound

variable {K : ℕ}

/-- `α + k` is the sum of `α none` exponents in `E`, each with a variable `b` where `k b ≥ 1`. -/
def IsSum (E : Set (Fin K →₀ ℕ)) (k : Fin K → ℕ) (α : Option (Fin K) →₀ ℕ) : Prop :=
  ∃ B : List (Fin K →₀ ℕ), B.length = α none ∧ (∀ β ∈ B, β ∈ E ∧ ∃ b, 1 ≤ k b ∧ 1 ≤ β b) ∧
    ∀ b, (B.map fun β => β b).sum = α (some b) + k b

theorem add_single_mem {σ : Type*} [DecidableEq σ] {Q : MvPolynomial σ ℂ} {i : σ} {α : σ →₀ ℕ}
    (h : α ∈ (pderiv i Q).support) : α + Finsupp.single i 1 ∈ Q.support := by
  rw [mem_support_iff, coeff_pderiv] at h
  exact mem_support_iff.2 (left_ne_zero_of_mul h)

/-- **The exponents of the symbol of the derivatives.** -/
theorem exists_exps (P : MvPolynomial (Fin K) ℂ) (k : Fin K → ℕ) :
    ∀ α ∈ (jetPow P k 1).support, IsSum (P.support : Set (Fin K →₀ ℕ)) k α := by
  classical
  induction k using jet_nat_induction with
  | h0 =>
    intro α hα
    rw [jetPow_zero, Module.End.one_apply] at hα
    obtain rfl : α = 0 := by
      have := support_monomial_subset (s := (0 : Option (Fin K) →₀ ℕ)) (a := (1 : ℂ)) hα
      exact Finset.mem_singleton.1 this
    exact ⟨[], rfl, by simp, by simp⟩
  | h1 k a ih =>
    intro α hα
    rw [jetPow_single_add, jetDer_apply] at hα
    rcases Finset.mem_union.1 (support_add hα) with hα | hα
    · -- the derivative of the symbol lowers `α a`
      obtain ⟨B, hB, h1, h2⟩ := ih _ (add_single_mem hα)
      refine ⟨B, by simpa using hB, fun β hβ => ?_, fun b => ?_⟩
      · obtain ⟨hE, b, hb, hβb⟩ := h1 β hβ
        exact ⟨hE, b, by simp only [Pi.add_apply]; omega, hβb⟩
      · rw [h2 b]
        by_cases hb : a = b
        · subst hb; simp [add_assoc, add_comm]
        · simp [Ne.symm hb]
    · -- the derivative of the power brings one more exponent of `P`
      obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hα)
      obtain ⟨β', hβ', δ, hδ, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hβ)
      rw [jetS, support_X, Finset.mem_singleton] at hδ
      subst hδ
      rw [jetC, support_rename_of_injective (Option.some_injective _), Finset.mem_image] at hβ'
      obtain ⟨u, hu, rfl⟩ := hβ'
      have hn : (Finsupp.mapDomain some u : Option (Fin K) →₀ ℕ) none = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by simp)
      obtain ⟨B, hB, h1, h2⟩ := ih γ hγ
      refine ⟨(u + Finsupp.single a 1) :: B, ?_, fun β hβ => ?_, fun b => ?_⟩
      · simp only [List.length_cons, hB, Finsupp.add_apply, hn, Finsupp.single_eq_same]
        omega
      · rcases List.mem_cons.1 hβ with rfl | hβ
        · exact ⟨add_single_mem hu, a, by simp, by simp⟩
        · obtain ⟨hE, b, hb, hβb⟩ := h1 β hβ
          exact ⟨hE, b, by simp only [Pi.add_apply]; omega, hβb⟩
      · simp only [List.map_cons, List.sum_cons, h2 b, Finsupp.add_apply,
          Finsupp.mapDomain_apply_of_injective (Option.some_injective _), Pi.add_apply]
        by_cases hb : a = b
        · subst hb; simp; ring
        · simp [Ne.symm hb]; ring

/-! ### Bounded coefficients -/

variable {X : Type*} {L : Filter X}

/-- All coefficients are bounded functions along `L`. -/
def Bdd {σ : Type*} (L : Filter X) (m : X → MvPolynomial σ ℂ) : Prop :=
  ∀ α, (fun x => (m x).coeff α) =O[L] fun _ => (1 : ℂ)

theorem Bdd.add {σ : Type*} {m m' : X → MvPolynomial σ ℂ} (h : Bdd L m) (h' : Bdd L m') :
    Bdd L fun x => m x + m' x := fun α => by
  refine ((h α).add (h' α)).congr_left fun x => ?_
  rw [AddMonoidAlgebra.coeff_add]
  rfl

theorem Bdd.mul {σ : Type*} {m m' : X → MvPolynomial σ ℂ} (h : Bdd L m) (h' : Bdd L m') :
    Bdd L fun x => m x * m' x := fun α => by
  classical
  simp only [coeff_mul]
  exact IsBigO.fun_sum fun p _ => by simpa using (h p.1).mul (h' p.2)

theorem Bdd.pderiv {σ : Type*} {m : X → MvPolynomial σ ℂ} (h : Bdd L m) (i : σ) :
    Bdd L fun x => MvPolynomial.pderiv i (m x) := fun α => by
  simp only [coeff_pderiv]
  simpa using (h (α + Finsupp.single i 1)).mul
    (isBigO_const_const (α i + 1 : ℂ) (one_ne_zero (α := ℂ)) L)

theorem bdd_const {σ : Type*} (m : MvPolynomial σ ℂ) : Bdd L fun _ => m := fun _ =>
  isBigO_const_const _ one_ne_zero _

theorem Bdd.jetC {Q : X → MvPolynomial (Fin K) ℂ} (h : Bdd L Q) :
    Bdd L fun x => F3cJet.jetC (Q x) := fun α => by
  by_cases hα : ∃ β : Fin K →₀ ℕ, Finsupp.mapDomain some β = α
  · obtain ⟨β, rfl⟩ := hα
    simpa only [F3cJet.jetC, coeff_rename_mapDomain _ (Option.some_injective _)] using h β
  · have h0 : ∀ x, (F3cJet.jetC (Q x)).coeff α = 0 := fun x =>
      coeff_rename_eq_zero _ _ _ fun β hβ => absurd ⟨β, hβ⟩ hα
    simpa only [h0] using isBigO_zero _ L

/-- **The coefficients of the symbol are bounded** if those of `P` are. -/
theorem bdd_jetPow {P : X → MvPolynomial (Fin K) ℂ} (hP : Bdd L P) (k : Fin K → ℕ) :
    Bdd L fun x => jetPow (P x) k 1 := by
  induction k using jet_nat_induction with
  | h0 => simpa only [jetPow_zero, Module.End.one_apply] using bdd_const 1
  | h1 k a ih =>
    simp only [jetPow_single_add, jetDer_apply]
    exact (ih.pderiv (some a)).add (((hP.pderiv a).jetC.mul (bdd_const _)).mul ih)


/-! ### One finite set for all exponents -/

/-- The exponents of all `m x` lie in one finite set. -/
def FinExps {σ : Type*} (m : X → MvPolynomial σ ℂ) : Prop :=
  ∃ S : Finset (σ →₀ ℕ), ∀ x, (m x).support ⊆ S

theorem fin_jetPow {P : X → MvPolynomial (Fin K) ℂ} (hP : FinExps P) (k : Fin K → ℕ) :
    FinExps fun x => jetPow (P x) k 1 := by
  classical
  obtain ⟨T, hT⟩ := hP
  induction k using jet_nat_induction with
  | h0 => exact ⟨(1 : JetSym K).support, fun x => by
      beta_reduce; rw [jetPow_zero, Module.End.one_apply]⟩
  | h1 k a ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨S.image (fun α => α - Finsupp.single (some a) 1) ∪
      ((T.image (fun β => (Finsupp.mapDomain some (β - Finsupp.single a 1) :
        Option (Fin K) →₀ ℕ))) + ({Finsupp.single none 1} : Finset (Option (Fin K) →₀ ℕ)) + S),
      fun x α hα => ?_⟩
    beta_reduce at hα
    rw [jetPow_single_add, jetDer_apply] at hα
    rcases Finset.mem_union.1 (support_add hα) with hα | hα
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, hS x (add_single_mem hα), ?_⟩)
      simp
    · refine Finset.mem_union_right _ ?_
      obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hα)
      obtain ⟨β', hβ', δ, hδ, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hβ)
      rw [jetS, support_X] at hδ
      rw [F3cJet.jetC, support_rename_of_injective (Option.some_injective _),
        Finset.mem_image] at hβ'
      obtain ⟨u, hu, rfl⟩ := hβ'
      refine Finset.add_mem_add (Finset.add_mem_add ?_ hδ) (hS x hγ)
      exact Finset.mem_image.2 ⟨_, hT x (add_single_mem hu), by simp⟩

/-! ### The table for the numerators -/

variable {N : ℕ}

/-- The raise of the slack of the row `u` by an exponent in all variables, on the face `g`. -/
def rowF (u : List ℤ) (g : Fin N → Fin K) (β : Fin K → ℕ) : ℤ :=
  ∑ i : Fin N, u.getD i 0 * (β (g i) : ℤ) + u.getD N 0

/-- The slacks at `d = 4`, cut off at `1 + |r| w u`. Here `r` are the powers of the numerators
that are still to be used, and `w u` bounds the loss of the slack of `u` for each unit of them, so
a slack above this number stays positive. -/
def full (U : List (List ℤ)) (w : List ℤ → ℤ) (r : Fin K → ℕ) (n : Fin N → ℤ) (j : ℕ) : List ℤ :=
  U.map fun u => min (slack4 N u n j) (1 + (∑ c, r c : ℕ) * w u)

/-- The powers of the numerators that remain after the exponent `e`. -/
def rest (g : Fin N → Fin K) (r e : Fin K → ℕ) : Fin K → ℕ :=
  fun c => if ∃ i, g i = c then 0 else r c - e c

/-- An exponent of the list `E` as a function. -/
def exF (K : ℕ) (e : List ℕ) : Fin K → ℕ := fun b => e.getD b 0

/-- **The check of an entry of the table for numerators.** `r` are the powers of the numerators
that are still to be used, `v` the slacks. If `r = 0`, the table `P` for the positive labels must
have an entry at most `p`. Otherwise each exponent of `E` that contains a chosen variable `b` with
`r b ≥ 1` and does not exceed `r` off the face leads to an entry at most `p`. -/
def numOk (U : List (List ℤ)) (w : List ℤ → ℤ) (g : Fin N → Fin K) (E : List (List ℕ))
    (P : List ℤ → Option (ℕ × ℕ)) (Q : (Fin K → ℕ) → List ℤ → Option ℕ)
    (r : Fin K → ℕ) (v : List ℤ) (p : ℕ) : Prop :=
  if r = 0 then ∃ q, P (v.map (min 1)) = some q ∧ q.1 ≤ p
  else ∃ b, 1 ≤ r b ∧ ∀ e ∈ E, exF K e b = 0 ∨ (∃ c, (∀ i, g i ≠ c) ∧ r c < exF K e c) ∨
    ∃ p' ≤ p, Q (rest g r (exF K e)) (List.zipWith (fun u s => min (s + rowF u g (exF K e))
      (1 + (∑ c, rest g r (exF K e) c : ℕ) * w u)) U v) = some p'

/-- The condition on `w`: an exponent lowers the slack of `u` by at most `w u` for each unit of its
powers off the face. -/
def LossOk (U : List (List ℤ)) (w : List ℤ → ℤ) (g : Fin N → Fin K) (E : List (List ℕ)) : Prop :=
  ∀ u ∈ U, ∀ e ∈ E, -((∑ c, if ∃ i, g i = c then 0 else exF K e c : ℕ) * w u) ≤ rowF u g (exF K e)

/-- The label `n` raised by the exponents of `B` on the face. -/
def addAll (g : Fin N → Fin K) (n : Fin N → ℤ) (B : List (Fin K → ℕ)) : Fin N → ℤ :=
  fun i => n i + ((B.map fun β => β (g i)).sum : ℕ)

/-- **The table for the numerators bounds each monomial.** -/
theorem exists_entry {U : List (List ℤ)} {w : List ℤ → ℤ} {g : Fin N → Fin K} {E : List (List ℕ)}
    {P : List ℤ → Option (ℕ × ℕ)} {Q : (Fin K → ℕ) → List ℤ → Option ℕ}
    (hQ : ∀ r v p, Q r v = some p → numOk U w g E P Q r v p)
    (hw : LossOk U w g E) (B : List (Fin K → ℕ)) :
    ∀ (r : Fin K → ℕ) (n : Fin N → ℤ) (j p : ℕ), (∀ i, r (g i) = 0) →
    (∀ β ∈ B, (∃ e ∈ E, exF K e = β) ∧ ∃ b, 1 ≤ r b ∧ 1 ≤ β b) →
    (∀ b, (∀ i, g i ≠ b) → (B.map fun β => β b).sum = r b) →
    Q r (full U w r n j) = some p →
    ∃ q, P (state U (addAll g n B) (j + B.length)) = some q ∧ q.1 ≤ p := by
  classical
  induction hl : B.length generalizing B with
  | zero =>
    intro r n j p hr _ hs hq
    obtain rfl := List.length_eq_zero_iff.1 hl
    have h0 : r = 0 := by
      funext b
      by_cases hb : ∃ i, g i = b
      · obtain ⟨i, rfl⟩ := hb; exact hr i
      · simpa using (hs b (by simpa using hb)).symm
    have h := hQ _ _ _ hq
    rw [numOk, ite_eq_left h0] at h
    obtain ⟨q, h1, h2⟩ := h
    refine ⟨q, ?_, h2⟩
    have ha : addAll g n [] = n := by funext i; simp [addAll]
    rw [← h1, ha, h0]
    simp only [state, full, List.map_map, Function.comp_def, Pi.zero_apply, Finset.sum_const_zero,
      Nat.cast_zero, zero_mul, add_zero]
    refine congrArg P (List.map_congr_left fun u _ => ?_)
    omega
  | succ l ih =>
    intro r n j p hr hB hs hq
    have h := hQ _ _ _ hq
    have h0 : r ≠ 0 := by
      rintro rfl
      obtain ⟨β, hβ⟩ := List.exists_mem_of_length_pos (l := B) (by omega)
      obtain ⟨-, b, hb, -⟩ := hB β hβ
      simp at hb
    rw [numOk, ite_eq_right h0] at h
    obtain ⟨b, hb, he⟩ := h
    have hbf : ∀ i, g i ≠ b := fun i hi => by
      have := hr i
      rw [hi] at this
      omega
    obtain ⟨β, hβ, hβb⟩ : ∃ β ∈ B, 1 ≤ β b := by
      by_contra hc
      have : (B.map fun β => β b).sum = 0 := List.sum_eq_zero fun z hz => by
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hz
        by_contra h1
        exact hc ⟨β, hβ, by omega⟩
      have := hs b hbf
      omega
    have hperm := List.perm_cons_erase hβ
    have hsum (c : Fin K) :
        (B.map fun β => β c).sum = β c + ((B.erase β).map fun β => β c).sum := by
      rw [(hperm.map _).sum_eq, List.map_cons, List.sum_cons]
    obtain ⟨⟨e, heE, rfl⟩, -⟩ := hB β hβ
    rcases he e heE with h1 | ⟨c, hc, h1⟩ | ⟨p', hp', h1⟩
    · omega
    · have := hs c hc
      have := hsum c
      omega
    · set r' : Fin K → ℕ := rest g r (exF K e) with hr'
      have hle : ∀ c, (∀ i, g i ≠ c) → r' c = ((B.erase (exF K e)).map fun β => β c).sum :=
        fun c hc => by
          have h2 := hs c hc
          have h3 := hsum c
          simp only [hr', rest, not_exists.2 hc, ite_false]
          omega
      have hdeg : ∑ c, r c = ∑ c, r' c + ∑ c, if ∃ i, g i = c then 0 else exF K e c := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : ∃ i, g i = c
        · obtain ⟨i, rfl⟩ := hc
          simp [hr', rest, hr i]
        · have h2 := hs c (by simpa using hc)
          have h3 := hsum c
          simp only [hr', rest, hc, ite_false]
          omega
      have hfull : List.zipWith (fun u s => min (s + rowF u g (exF K e))
          (1 + (∑ c, r' c : ℕ) * w u)) U (full U w r n j) =
          full U w r' (fun i => n i + (exF K e (g i) : ℤ)) (j + 1) := by
        simp only [full, List.zipWith_map_right, List.zipWith_self]
        refine List.map_congr_left fun u hu => ?_
        have h2 := hw u hu e heE
        have h3 : slack4 N u (fun i => n i + (exF K e (g i) : ℤ)) (j + 1) =
            slack4 N u n j + rowF u g (exF K e) := by
          simp only [slack4, rowF, mul_add, Finset.sum_add_distrib]
          push_cast
          ring
        have h4 : ((∑ c, r c : ℕ) : ℤ) * w u = (∑ c, r' c : ℕ) * w u +
            (∑ c, if ∃ i, g i = c then 0 else exF K e c : ℕ) * w u := by
          rw [hdeg, Nat.cast_add, add_mul]
        rw [h3]
        generalize ((∑ c, r c : ℕ) : ℤ) * w u = a at *
        generalize ((∑ c, r' c : ℕ) : ℤ) * w u = a' at *
        generalize ((∑ c, if ∃ i, g i = c then 0 else exF K e c : ℕ) : ℤ) * w u = a'' at *
        omega
      rw [hfull] at h1
      have hB' : ∀ γ ∈ B.erase (exF K e),
          (∃ e ∈ E, exF K e = γ) ∧ ∃ b, 1 ≤ r' b ∧ 1 ≤ γ b := fun γ hγ => by
        obtain ⟨h6, c, hc, hγc⟩ := hB γ (List.mem_of_mem_erase hγ)
        have hcf : ∀ i, g i ≠ c := fun i hi => by
          have := hr i
          rw [hi] at this
          omega
        refine ⟨h6, c, ?_, hγc⟩
        rw [hle c hcf]
        exact hγc.trans (List.le_sum_of_mem (List.mem_map.2 ⟨γ, hγ, rfl⟩))
      obtain ⟨q, h4, h5⟩ := ih (B.erase (exF K e)) (by rw [List.length_erase_of_mem hβ]; omega)
        r' _ _ p' (fun i => by simp [hr', rest]) hB' (fun c hc => (hle c hc).symm) h1
      refine ⟨q, ?_, h5.trans hp'⟩
      rw [← h4]
      congr 2
      · funext i
        simp only [addAll, hsum]
        push_cast
        ring
      · ring

/-! ### Integrals with numerators -/

open WeightFamily (Params)
open QED.DimReg.TwoLoopSESector (poch)
open QED.DimReg.ThreeLoop (mellinZeroExtend)

/-- **The data for numerators**: the variables of the face `g` belong to the family, the others
are numerators; `P x` is the polynomial in all variables, with exponents in the list `E`. -/
structure JetParams {F : FacetFamily N} (A : Params F L) (K : ℕ) where
  /-- The variables of the face. -/
  g : Fin N ↪ Fin K
  /-- The polynomial in all variables. -/
  P : X → MvPolynomial (Fin K) ℂ
  /-- On the face it is the polynomial of the family. -/
  face : ∀ x, ∀ z : Fin N → ℝ,
    eval (fun k => (mellinZeroExtend g z k : ℂ)) (P x) = (((A.fam x).g z : ℝ) : ℂ)
  bdd : Bdd L P
  /-- The exponents. -/
  E : List (List ℕ)
  exps : ∀ x, ∀ β ∈ (P x).support, ∃ e ∈ E, exF K e = β

namespace JetParams

variable {F : FacetFamily N} {A : Params F L} (J : JetParams A K)

/-- The powers of the numerators. -/
def negPart (n : Fin K → ℤ) (b : Fin K) : ℕ := (-n b).toNat

/-- The normalized value at a positive label of the face and the dimension `y x + 2 j`. -/
noncomputable def valJ (A : Params F L) (m : Fin N → ℤ) (j : ℕ) (x : X) : ℂ :=
  Complex.Gamma ((A.y x + 2 * j) / 2) * (∏ i, (Complex.Gamma (m i))⁻¹) * A.normJ m j x

open Classical in
/-- **The integral at a label that is positive on the face and nonpositive off the face**: the
combination of `JetFamily.jetVal`, for the family with real coefficients. -/
noncomputable def jetJ (n : Fin K → ℤ) (x : X) : ℂ :=
  (-1) ^ (∑ b, negPart n b) * jetLin (fun α => if ∀ b ∉ Set.range J.g, α (some b) = 0 then
    (-1) ^ α none * poch (F.Lp * A.y x / 2 - ∑ b, (n b : ℂ))
        (F.Lp * α none - (∑ b, α (some b) + ∑ b, negPart n b)) *
      (∏ i, poch (n (J.g i) : ℂ) (α (some (J.g i)))) *
      valJ A (fun i => n (J.g i) + (α (some (J.g i)) : ℤ)) (α none) x else 0)
    (jetPow (J.P x) (negPart n) 1)

/-- **The bound for the poles of the integrals with numerators.** `n` is positive on the face and
nonpositive off the face, and both tables pass their checks. -/
theorem isBigO_jetJ {P : List ℤ → Option (ℕ × ℕ)} {Q : (Fin K → ℕ) → List ℤ → Option ℕ}
    {w : List ℤ → ℤ}
    (hP : ∀ v p k, P v = some (p, k) →
      stepOk N F.U (FacetFamily.isDeg N F.Lp) (F.G.map Prod.fst) P v p k = true)
    (hQ : ∀ r v p, Q r v = some p → numOk F.U w J.g J.E P Q r v p)
    (hw : LossOk F.U w J.g J.E)
    {n : Fin K → ℤ} (hn : ∀ i, 1 ≤ n (J.g i)) {p : ℕ}
    (h : Q (negPart n) (full F.U w (negPart n) (fun i => n (J.g i)) 0) = some p) :
    J.jetJ n =O[L] fun x => ((A.y x - 4)⁻¹) ^ p := by
  classical
  have hne : ∀ᶠ x in L, A.y x ≠ 4 := by
    filter_upwards [A.irr] with x hx h4
    exact hx 4 (by simpa using h4)
  obtain ⟨T, hT⟩ : FinExps J.P := by
    refine ⟨(J.E.map fun e => Finsupp.equivFunOnFinite.symm (exF K e)).toFinset, fun x β hβ => ?_⟩
    obtain ⟨e, he, h1⟩ := J.exps x β hβ
    refine List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, ?_⟩)
    rw [h1]
    exact Finsupp.equivFunOnFinite.symm_apply_apply β
  obtain ⟨S, hS⟩ := fin_jetPow ⟨T, hT⟩ (negPart n)
  -- the sum over the exponents as a sum over a fixed finite set
  let φ (α : Option (Fin K) →₀ ℕ) (x : X) : ℂ :=
    if ∀ b ∉ Set.range J.g, α (some b) = 0 then
      (-1) ^ α none * poch (F.Lp * A.y x / 2 - ∑ b, (n b : ℂ))
          (F.Lp * α none - (∑ b, α (some b) + ∑ b, negPart n b)) *
        (∏ i, poch (n (J.g i) : ℂ) (α (some (J.g i)))) *
        valJ A (fun i => n (J.g i) + (α (some (J.g i)) : ℤ)) (α none) x else 0
  have hsum : ∀ x, J.jetJ n x = (-1) ^ (∑ b, negPart n b) *
      ∑ α ∈ S, (jetPow (J.P x) (negPart n) 1).coeff α * φ α x := fun x => by
    rw [jetJ, jetLin_apply]
    refine congrArg _ (Finset.sum_subset (hS x) fun α _ hα => ?_)
    rw [notMem_support_iff.1 hα, zero_mul]
  rw [funext hsum]
  refine IsBigO.const_mul_left (IsBigO.fun_sum fun α _ => ?_) _
  by_cases hx : ∃ x, α ∈ (jetPow (J.P x) (negPart n) 1).support
  swap
  · have h0 : ∀ x, (jetPow (J.P x) (negPart n) 1).coeff α = 0 := fun x =>
      notMem_support_iff.1 fun h' => hx ⟨x, h'⟩
    simpa only [h0, zero_mul] using isBigO_zero _ L
  obtain ⟨x₀, hx₀⟩ := hx
  by_cases hα : ∀ b ∉ Set.range J.g, α (some b) = 0
  swap
  · simpa only [φ, hα, ite_false, mul_zero] using isBigO_zero _ L
  have hneg : ∀ i, negPart n (J.g i) = 0 := fun i => by
    have := hn i
    simp only [negPart]
    omega
  obtain ⟨B, hB, h1, h2⟩ := exists_exps _ _ α hx₀
  obtain ⟨q, h3, h4⟩ := exists_entry hQ hw (B.map fun β : Fin K →₀ ℕ => ⇑β) (negPart n)
    (fun i => n (J.g i)) 0 p hneg (fun β hβ => by
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hβ
      obtain ⟨hE, hb⟩ := h1 γ hγ
      exact ⟨J.exps x₀ γ hE, hb⟩) (fun b hb => by
      have h5 := h2 b
      rw [hα b fun ⟨i, hi⟩ => hb i hi, zero_add] at h5
      rw [← h5, List.map_map]
      rfl) h
  have hlab : addAll J.g (fun i => n (J.g i)) (B.map fun β : Fin K →₀ ℕ => ⇑β) =
      fun i => n (J.g i) + (α (some (J.g i)) : ℤ) := by
    funext i
    have h5 := h2 (J.g i)
    rw [hneg i, add_zero] at h5
    simp only [addAll]
    rw [← h5, List.map_map]
    rfl
  rw [hlab, List.length_map, hB, zero_add] at h3
  have hJ := (A.isBigO_normJ hP (n := fun i => n (J.g i) + (α (some (J.g i)) : ℤ))
    (fun i => by have := hn i; omega) (p := q.1) (k := q.2) h3).trans
      (isBigO_mono A.tendsto hne h4)
  have hpoch : (fun x => poch (F.Lp * A.y x / 2 - ∑ b, (n b : ℂ))
      (F.Lp * α none - (∑ b, α (some b) + ∑ b, negPart n b))) =O[L] fun _ => (1 : ℂ) :=
    A.isBigO_one_of_continuous (f := fun d => poch (F.Lp * d / 2 - ∑ b, (n b : ℂ))
      (F.Lp * α none - (∑ b, α (some b) + ∑ b, negPart n b))) (by unfold poch; fun_prop)
  have hG : (fun x => Complex.Gamma ((A.y x + 2 * (α none : ℕ)) / 2)) =O[L] fun _ => (1 : ℂ) := by
    refine A.isBigO_one_of_continuous (f := fun d => Complex.Gamma ((d + 2 * (α none : ℕ)) / 2)) ?_
    refine ContinuousAt.comp_of_eq (y := ((2 + α none : ℕ) : ℂ))
      (Complex.differentiableAt_Gamma _ fun m => ?_).continuousAt (by fun_prop)
      (by push_cast; ring)
    exact_mod_cast (show ((2 + α none : ℕ) : ℤ) ≠ -m by omega)
  have hc := (bdd_jetPow J.bdd (negPart n) α)
  have key := ((hc.mul hpoch).mul hG).mul hJ
  simp only [one_mul] at key
  refine (key.const_mul_left ((-1) ^ α none * (∏ i, poch (n (J.g i) : ℂ) (α (some (J.g i)))) *
    ∏ i, (Complex.Gamma ((n (J.g i) + (α (some (J.g i)) : ℤ) : ℤ) : ℂ))⁻¹)).congr_left fun x => ?_
  simp only [φ]
  rw [ite_eq_left hα, valJ]
  push_cast
  ring

end JetParams

end QED.DimReg.LineCont.JetBound
