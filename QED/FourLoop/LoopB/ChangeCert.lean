/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.Number
public import QED.FourLoop.LoopB.Finite
public import QED.FourLoop.LoopB.RelOne
public import QED.FourLoop.Passage.Change

/-!
# Change of the functions: the hypotheses from certificates

`solution_of_change` gives a system for new functions `G = T F` from the system of the old functions
`F`. Here its hypotheses follow from certificates.

* `old_of_rows`: the system for the old functions, from the certificates of their derivatives;
* `pole_fam`, `pole_conv`: the poles of the old functions;
* `near_of_cert`: a new function as a row on the old ones, from one certificate for every mass;
* `row_one_of_cert`, `rel_of_cert`: the row of the target and relations at `x = 1`;
* `SolvedBy`, `SolvedBy.near`: what the data have to satisfy if the system of the functions and the
  row of the target come from a change of the functions, and not from certificates.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Filter Topology Set Matrix Asymptotics
open QED.Algebra.RowCert QED.FourLoop.Passage
open QED.FourLoop.SetThree.Num (Dims toFour toFour_dims toFour_pos irr_of_dims Near Small BigO)
open QED.DimReg (Ext)
open QED.FourLoop.LoopB.Families (prob baseTable slopeSide seedsOk seedsOk_spec OpFree zeroLab_eq
  packPole ext_side OpOne hasDerivAt_sideVal)

variable {M N : ℕ} {bad : Finset ℝ}

/-! ### Certificates for every mass -/

/-- **One certificate for every mass**: the combination `b`, divided by `(d - 4) ^ κ`, is a row
applied to the functions, up to a small remainder. No limit of the row is used. -/
theorem Cert.Ok.small {C : Cert M} {S : Fin M → Side} {b : Side} {κ : ℕ} (h : C.Ok S b κ)
    (hA : C.tab.All (OpFree C.P)) (lead : ∀ x : ℝ, 0 < x → x ∉ bad →
      ((C.P.pol C.g₀).coeff C.ρ).eval₂ (Int.castRingHom ℂ) (x : ℂ) ≠ 0) (k : Fin M → ℕ) :
    Small bad fun d x => (sideVal (lab d x) x ((d : ℂ) - 4) b).re / (d - 4) ^ κ -
      C.coeff k κ d x ⬝ᵥ fam S k d x := by
  intro x₀ h0 h1
  have hpos := toFour_pos x₀
  have h2 := (h.combOk (hA.imp fun _ _ h => h.1)).tendsto (l := toFour ×ˢ 𝓝 x₀)
    (I := fun p => lab p.1 p.2) (x := fun p => (p.2 : ℂ)) (y := fun p => (p.1 : ℂ) - 4)
    (x₀ := (x₀ : ℂ)) (by
      filter_upwards [toFour_dims.prod_mk (lt_mem_nhds h0)] with p hp
      exact Tab.sound (hA.imp fun _ _ h => h.2.2 _ _ (irr_of_dims hp.1)
        (zero_lt_four.trans hp.1.1) hp.2) fun L hL hz =>
          zeroLab_eq (irr_of_dims hp.1) (zero_lt_four.trans hp.1.1) hp.2 hL hz)
    ((Complex.continuous_ofReal.tendsto x₀).comp tendsto_snd) (tendsto_y x₀)
    (hpos.mono fun p hp => by exact_mod_cast hp.ne')
    (fun L hL => by
      obtain ⟨h3, h4⟩ := remLab_of_remS (Tab.seeds (hA.imp fun _ _ h => h.2.1)) h.labs hL
      exact packPole h3 h4 nhdsWithin_le_nhds (toFour_dims.mono fun d hd => irr_of_dims hd) h0)
    (lead x₀ h0 h1)
  have h3 := (Complex.continuous_re.tendsto 0).comp h2
  rw [Complex.zero_re] at h3
  refine h3.congr' ?_
  filter_upwards [hpos] with p hp
  exact re_relation C S k b κ hp.ne' p.2

theorem Cert.coeff_add (C : Cert M) (k : Fin M → ℕ) (s n : ℕ) (d x : ℝ) (j : Fin M) :
    C.coeff k (s + n) d x j = C.coeff k s d x j / (d - 4) ^ n := by
  rw [Cert.coeff, Cert.coeff, pow_add, div_div]

/-- **A new function as a row on the old ones**, for every mass and up to an error smaller than
`(d - 4) ^ K`. The new function is `b / (d - 4) ^ s`, for example one label. The row `t` is a
truncated expansion of the one in the certificate. -/
theorem near_of_cert {S : Fin M → Side} {k : Fin M → ℕ} {C : Cert M} {b : Side} {s K : ℕ}
    (h : C.Ok S b (s + K)) (tab : C.tab.All (OpFree C.P))
    (lead : ∀ x : ℝ, 0 < x → x ∉ bad →
      ((C.P.pol C.g₀).coeff C.ρ).eval₂ (Int.castRingHom ℂ) (x : ℂ) ≠ 0)
    {p : Fin M → ℕ} (pole : ∀ j, BigO bad (-(p j : ℤ)) fun d x => fam S k d x j)
    {t : ℝ → ℝ → Fin M → ℝ}
    (ht : ∀ j, BigO bad ((p j : ℤ) + K + 1) fun d x => C.coeff k s d x j - t d x j) :
    Small bad fun d x => ((sideVal (lab d x) x ((d : ℂ) - 4) b).re / (d - 4) ^ s -
      t d x ⬝ᵥ fam S k d x) / (d - 4) ^ K := by
  refine ((h.small tab lead k).add (small_row pole ht)).congr fun x₀ _ _ =>
    Eventually.of_forall fun q => ?_
  have h1 : C.coeff k (s + K) q.1 q.2 ⬝ᵥ fam S k q.1 q.2 =
      (C.coeff k s q.1 q.2 ⬝ᵥ fam S k q.1 q.2) / (q.1 - 4) ^ K := by
    simp only [dotProduct, Finset.sum_div, Cert.coeff_add]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : (fun j => C.coeff k s q.1 q.2 j - t q.1 q.2 j) ⬝ᵥ fam S k q.1 q.2 =
      C.coeff k s q.1 q.2 ⬝ᵥ fam S k q.1 q.2 - t q.1 q.2 ⬝ᵥ fam S k q.1 q.2 := by
    rw [← sub_dotProduct]
    rfl
  simp only [h1, h2]
  rw [pow_add, ← div_div]
  ring

/-! ### The poles of the old functions -/

theorem bigO_of_isBigO {f : ℝ → ℝ → ℝ} {n : ℕ} (h : ∀ x₀ : ℝ, 0 < x₀ →
    (fun p : ℝ × ℝ => (p.1 - 4) ^ n * f p.1 p.2) =O[toFour ×ˢ 𝓝 x₀] fun _ => (1 : ℝ)) :
    BigO bad (-(n : ℤ)) f := by
  intro x₀ h0 _
  obtain ⟨C, hC⟩ := (h x₀ h0).bound
  refine ⟨C, ?_⟩
  filter_upwards [hC, toFour_pos x₀] with p h1 h2
  have h3 := pow_pos h2 n
  rw [norm_mul, Real.norm_of_nonneg h3.le, norm_one, mul_one] at h1
  rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ h3, mul_comm]
  exact h1

/-- **Every function has a pole of the order at most `4 + k j`.** -/
theorem pole_fam {S : Fin M → Side} {k : Fin M → ℕ} (hS : ∀ i, seedsOk (S i) = true) (j : Fin M) :
    BigO bad (-((4 + k j : ℕ) : ℤ)) fun d x => fam S k d x j := by
  refine bigO_of_isBigO fun x₀ h0 => ?_
  have h1 := (ext_side (l := toFour) (S := S j) (fun u hu => by
    obtain ⟨i, hi⟩ := seedsOk_spec (hS j) u hu
    exact ⟨hi.fam ▸ i.2, hi.num⟩) nhdsWithin_le_nhds
      (toFour_dims.mono fun d hd => irr_of_dims hd) h0).re
  have h2 : Ext toFour x₀ 0 fun p : ℝ × ℝ =>
      (((p.1 - 4) ^ (4 + k j) * fam S k p.1 p.2 j : ℝ) : ℂ) := by
    obtain ⟨g, hg, h3⟩ := h1
    refine ⟨g, hg, ?_⟩
    filter_upwards [h3, toFour_pos x₀] with p h4 h5
    have h6 : (p.1 : ℂ) - 4 ≠ 0 := by exact_mod_cast h5.ne'
    rw [← h4, fam]
    push_cast
    rw [pow_zero, one_mul, pow_add, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ h6)]
    rfl
  exact Complex.isBigO_ofReal_left.1 ((h2.isBigO_one nhdsWithin_le_nhds).trans
    (isBigO_const_const _ one_ne_zero _))

/-- **A convergent label has no pole.** -/
theorem pole_conv {S : Fin M → Side} {k : Fin M → ℕ} {j : Fin M} (hk : k j = 0)
    (hS : ∀ u ∈ S j, u.1 / 16 ^ 14 < 8 ∧ prob.packConv 14 baseTable u.1 = true) :
    BigO bad (-((0 : ℕ) : ℤ)) fun d x => fam S k d x j :=
  bigO_of_isBigO fun _ h0 => (isBigO_conv hk hS h0).congr_left fun p => by rw [pow_zero, one_mul]

/-- **The system for the old functions**, from the certificates of their derivatives. The
certificate `j` has the order `c j`. The orders `p` of the poles are given for each function, by
`pole_fam` or `pole_conv`. Of the reduction `D` only the functions and the rows are used. -/
theorem old_of_rows {D : Red M} (seeds : ∀ i, seedsOk (D.S i) = true)
    (tab : ∀ i, (D.row i).tab.All (OpFree (D.row i).P))
    (lead : ∀ i, ∀ x : ℝ, 0 < x → x ∉ D.bad →
      (((D.row i).P.pol (D.row i).g₀).coeff (D.row i).ρ).eval₂ (Int.castRingHom ℂ) (x : ℂ) ≠ 0)
    {c p : Fin M → ℕ} (hr : ∀ i, (D.row i).Ok D.S (slopeSide (D.S i)) (D.k i + c i))
    (pole : ∀ j, BigO D.bad (-(p j : ℤ)) fun d x => fam D.S D.k d x j) :
    OldSystem (fam D.S D.k) D.rem D.sys p c D.bad where
  deriv := Near.of_forall fun d hd x hx => by
    refine hasDerivAt_pi.2 fun i => ?_
    refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_sideVal (irr_of_dims hd) (zero_lt_four.trans hd.1) hx ((d : ℂ) - 4)
        (seeds i))).div_const ((d - 4) ^ D.k i)).congr_deriv ?_
    simp [mulVec, dotProduct, Red.sys, Red.rem]
  rest i := by
    refine ((hr i).small (tab i) (lead i) D.k).congr fun x₀ _ _ =>
      (toFour_pos x₀).mono fun q hq => ?_
    simp only [Red.rem, Cert.coeff_add, sub_div, Finset.sum_div, dotProduct]
    congr 1
    · rw [pow_add, div_div]
    · exact Finset.sum_congr rfl fun j _ => by ring
  pole := pole

/-! ### The number -/

/-- **The row of the target** from one certificate at `x = 1` over the new functions. -/
theorem row_one_of_cert {T h : ℝ → ℝ} {S : Fin N → Side} {k : Fin N → ℕ} {C : Cert N} {b : Side}
    {h₀ : ℝ} (hC : C.Ok S b 0) (tab : C.tab.All (OpOne C.P))
    (lead : ((C.P.pol C.g₀).coeff C.ρ).eval₂ (Int.castRingHom ℂ) 1 ≠ 0)
    (table : ∀ d ∈ Dims, T d = h d * (sideVal (lab d 1) 1 ((d : ℂ) - 4) b).re)
    (factor : Tendsto h toFour (𝓝 h₀)) :
    Tendsto (fun d => T d - (fun j => h d * C.coeff k 0 d 1 j) ⬝ᵥ fam S k d 1) toFour (𝓝 0) := by
  have h3 := factor.mul (hC.tendsto_one tab lead k)
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [toFour_dims] with d hd
  rw [table d hd, pow_zero, div_one, mul_sub, dotProduct, dotProduct, Finset.mul_sum]
  simp only [mul_assoc]

/-- **A relation at `x = 1`** between the new functions, from one certificate for the combination
without labels. The row `τ` is the limit of its coefficients. -/
theorem rel_of_cert {S : Fin N → Side} {k : Fin N → ℕ} {C : Cert N} {o : Fin N → ℕ} {K : ℕ}
    {τ : Fin N → ℝ} (hC : C.Ok S [] 0) (tab : C.tab.All (OpOne C.P))
    (lead : ((C.P.pol C.g₀).coeff C.ρ).eval₂ (Int.castRingHom ℂ) 1 ≠ 0)
    (hτ : ∀ i, Tendsto (fun d => C.coeff k 0 d 1 i) toFour (𝓝 (τ i))) {g : ℕ → ℝ → Fin N → ℝ}
    (hg : Expansion (fam S k) K g) : ordRow o (fun _ => τ) 0 ⬝ᵥ coefs o g 1 = 0 := by
  -- the rows of the system are not used
  let D : Red N := ⟨S, k, fun _ => C, [], fun _ => 0, 0, C, ∅⟩
  exact (relAt_passed (D := D) hC tab lead hτ (by simp [sideVal])).eq_zero hg

/-- **What the data must satisfy**, if the system comes from a change of the functions. The
functions are `fam S k`, and `tar` is the row of the target. In place of the certificates of the
derivatives there is the statement `solution`, which follows from `solution_of_change`; `row_one`
and `rels` follow from `row_one_of_cert` and `rel_of_cert`. The other conditions are those of
`Solved`. -/
structure SolvedBy (T : ℝ → ℝ) (S : Fin N → Side) (k : Fin N → ℕ) (tar : ℝ → Fin N → ℝ)
    (J : Orders N) (W : RowData (Ord J.o)) (Φ : (Ord J.o → ℝ) → Prop) (c ε : ℝ) : Prop where
  seeds : ∀ i, seedsOk (S i) = true
  finite : ∀ i, ∃ X : Set ℝ, X.Finite ∧ ∀ x : ℝ, 0 < x → x ∉ X →
    (fun d : ℝ => fam S k d x i) =O[toFour] fun _ => (1 : ℝ)
  pole : J.P ≤ J.K
  /-- The coefficients of the functions solve the system. -/
  solution : ∀ g, Expansion (fam S k) J.K g → Solution J.e J.m (coefs J.o g)
  /-- The target is a row applied to the functions, up to a small error. -/
  row_one : Tendsto (fun d => T d - tar d ⬝ᵥ fam S k d 1) toFour (𝓝 0)
  /-- The expansion of the row of the target. -/
  target : ∀ i, ∀ n ≤ J.P, Tendsto (fun d => expRem (d - 4) (fun l => J.τ l i)
    ((d - 4) ^ J.P * tar d i) n) toFour (𝓝 (J.τ n i))
  targetClosed : ∀ i a, a ≤ J.P → J.o i + a < J.P → J.τ a i = 0
  /-- The condition at `x = 1`, for example `relCond` for a list of relations. -/
  rels : ∀ g, Expansion (fam S k) J.K g → Φ (coefs J.o g 1)
  row : W.Passed J.e J.m (ordRow J.o J.τ J.P) Φ
  one : W.p 0 = 1
  bounds : ∀ g, Expansion (fam S k) J.K g → Solution J.e J.m (coefs J.o g) →
    W.Bounded (coefs J.o g)
  start : ∀ g, Expansion (fam S k) J.K g → Solution J.e J.m (coefs J.o g) →
    Tendsto (fun x => W.lam W.K x ⬝ᵥ coefs J.o g x) atTop (𝓝 c)
  total : W.total ≤ ε

/-- **The number from the data.** -/
theorem SolvedBy.near {T : ℝ → ℝ} {S : Fin N → Side} {k : Fin N → ℕ} {tar : ℝ → Fin N → ℝ}
    {J : Orders N} {W : RowData (Ord J.o)}
    {Φ : (Ord J.o → ℝ) → Prop} {c ε A : ℝ}
    (h : SolvedBy T S k tar J W Φ c ε) (hA : Tendsto T toFour (𝓝 A)) : |A - c| ≤ ε := by
  choose X hf hb using h.finite
  obtain ⟨g, hg⟩ := exists_expansion h.seeds (finite_of_outside h.seeds hf hb) J.K
  have hs := h.solution g hg
  have h2 : Tendsto (fun d => T d - ((fun i => (d - 4) ^ J.P * tar d i) ⬝ᵥ fam S k d 1) /
      (d - 4) ^ J.P) toFour (𝓝 0) := by
    refine h.row_one.congr' ?_
    filter_upwards [toFour_ne] with d hd
    have h1 : (d - 4) ^ J.P ≠ 0 := pow_ne_zero J.P hd
    congr 1
    simp only [dotProduct, mul_assoc]
    rw [← Finset.mul_sum, mul_div_cancel_left₀ _ h1]
  have ht := hg.target_eq h.pole one_pos h.target h.targetClosed h2 hA
  have h1 := h.row.near hs (h.bounds g hg hs) (by
    rw [h.one]
    exact h.rels g hg) (h.start g hg hs)
  rw [h.one, ← ht] at h1
  exact h1.trans h.total

end QED.FourLoop.LoopB.Passage
