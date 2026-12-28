/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineOrder
public import QED.DimReg.HolJet
public import QED.DimReg.LineInterior

/-!
# Labels near `d = 4`: holomorphic extensions, and labels without a pole

* `Prob.Shell.ext_val`, `Prob.Shell.ext_pack`: **every label** is `(d - 4) ^ (-L)` times a function
  of the dimension and the parameter that is holomorphic near `(4, t₀)`. Here `L` is the number of
  the loop momenta;
* `Prob.Conv`: the strict inequalities in terms of the lines with positive powers;
* `Prob.Shell.ext_val_of_conv`: if they hold for each monomial of the symbol of the numerators, then
  the label has a holomorphic extension itself, so it has a limit for `d → 4`. Without numerators
  the only monomial is `1`.
-/

@[expose] public section

open Filter Topology Asymptotics Finset QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.LineCont.JetBound
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt idx)

namespace QED.DimReg.GaussCert

variable {P : Prob} {k : ℕ} {c D : ℤ}

/-- An irrational dimension is not `4`. -/
theorem ne_four_of_irr {l : Filter ℝ} (hi : ∀ᶠ d : ℝ in l, Irr d) : ∀ᶠ d in l, d ≠ 4 :=
  hi.mono fun d h h4 => h 4 (by rw [h4]; norm_num)

/-- **Every label of a family near `d = 4`**: `(d - 4) ^ L` times its value has a holomorphic
extension in the dimension and the parameter. -/
theorem Prob.Shell.ext_val (h : P.Shell k c D) {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ}
    (hn : Off (P.sec k).lines n) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : (c : ℝ) / D < t₀) :
    Ext l t₀ P.L fun x => P.val x.1 x.2 k n := by
  rcases h.exists_jet hn hl hi ht₀ with h1 | ⟨N, f, v, Hv, El, Phi, hK, h0, hv, hS, A, J, -, -, hn1,
    -, hy, hc, ⟨P₀, P₁, hP⟩, -, h1⟩
  · exact Ext.zero.congr h1.symm
  have ht : ∀ a b : ℂ, Ext l t₀ 0 fun x : ℝ × ℝ => a + b * (x.2 : ℂ) := fun a b =>
    .right (g := fun t => a + b * t) (.of_forall fun _ => by fun_prop)
  obtain ⟨m, h2⟩ := J.exists_ext_jetJ hl hy (fun e _ => by
      obtain ⟨α, β, h3⟩ := hc e.1
      refine (ht α β).congr (h3.mono fun x hx => ?_)
      beta_reduce
      rw [hx]
      push_cast
      rfl) (fun α => by
      refine (ht (P₀.coeff α) (P₁.coeff α)).congr (hP.mono fun x hx => ?_)
      beta_reduce
      rw [hx, AddMonoidAlgebra.coeff_add]
      exact congrArg (_ + ·) ((mul_comm _ _).trans (MvPolynomial.coeff_C_mul α (x.2 : ℂ) P₁).symm))
      hn1
  exact (h2.congr h1.symm).of_isBigO hl (ne_four_of_irr hi) (h.isBigO_val hn hl hi ht₀)

/-! ### Labels without a pole -/

/-- **The strict inequalities for a label** `n` with the lines `n i ≥ 1`, in the dimension
`4 + 2 j`. The bases use only these lines. The photons are the lines without the external momentum
and with the constant `0`. The number `c` is positive only if the sum of the powers is at least
`(2 + j) (L + 1)`; see `Conv`. -/
structure Prob.Conv (P : Prob) (k : ℕ) (n : Fin (P.sec k).N → ℤ) (j c : ℕ) : Prop where
  total : ∑ i with 1 ≤ n i, n i < (2 + j) * (P.L + 1) + c
  lower : ∀ S : Finset (Fin (P.sec k).N), (∀ i ∈ S, 1 ≤ n i) → S.Nonempty →
    ∃ b, IsBase (loopPart fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) b ∧
      (∀ j, 1 ≤ n (b j)) ∧ (2 + j) * (cnt b S : ℤ) < ∑ i ∈ S, n i
  upper : ∀ A E : Finset (Fin (P.sec k).N), (∀ i ∈ A ∪ E, 1 ≤ n i) →
    (∀ i ∈ A, ((P.sec k).var i).u.getD P.L 0 = 0 ∧ ((P.sec k).var i).a = 0 ∧
      ((P.sec k).var i).b = 0) → (∀ i ∈ E, ((P.sec k).var i).u.getD P.L 0 ≠ 0) → (A ∪ E).Nonempty →
    ∃ b, IsBase (loopPart fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) b ∧
      (∀ j, 1 ≤ n (b j)) ∧ ∃ g : ℕ,
        (∀ b', IsBase (loopPart fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) b' →
          (∀ j, 1 ≤ n (b' j)) → 2 * cnt b' A + cnt b' E + g ≤ 2 * cnt b (A ∪ E)) ∧
        2 * ∑ i ∈ A, n i + ∑ i ∈ E, n i < 2 * (2 + j) * (cnt b (A ∪ E) : ℤ) + c * g

/-- Only the positive powers occur in the inequalities. -/
theorem Prob.Conv.congr {n n' : Fin (P.sec k).N → ℤ} {j c : ℕ} (h : P.Conv k n j c)
    (h1 : ∀ i, 1 ≤ n i ↔ 1 ≤ n' i) (h2 : ∀ i, 1 ≤ n' i → n i = n' i) : P.Conv k n' j c := by
  have h3 (S : Finset (Fin (P.sec k).N)) (hS : ∀ i ∈ S, 1 ≤ n' i) :
      ∑ i ∈ S, n i = ∑ i ∈ S, n' i := sum_congr rfl fun i hi => h2 i (hS i hi)
  refine ⟨?_, fun S hS hne => ?_, fun A E hAE hA hE hne => ?_⟩
  · have h4 := h.total
    simp only [h1] at h4
    rwa [h3 _ fun i hi => (mem_filter.1 hi).2] at h4
  · obtain ⟨b, hb, h4, h5⟩ := h.lower S (fun i hi => (h1 i).2 (hS i hi)) hne
    exact ⟨b, hb, fun j => (h1 _).1 (h4 j), by rwa [h3 S hS] at h5⟩
  · obtain ⟨b, hb, h4, g, h5, h6⟩ := h.upper A E (fun i hi => (h1 i).2 (hAE i hi)) hA hE hne
    refine ⟨b, hb, fun j => (h1 _).1 (h4 j), g, fun b' hb' h7 => h5 b' hb' fun j => (h1 _).2 (h7 j),
      ?_⟩
    rwa [h3 A fun i hi => hAE i (mem_union_left _ hi),
      h3 E fun i hi => hAE i (mem_union_right _ hi)] at h6

/-- **A label without a pole.** The strict inequalities hold for each monomial of the symbol of the
numerators: the powers of the lines are raised by the exponents of the monomial, and the dimension
is raised by `2 j`, where `j` is the number of its factors. Then the value is bounded near
`d = 4`. -/
theorem Prob.Shell.isBigO_val_of_conv (h : P.Shell k c D)
    {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ} (hn : Off (P.sec k).lines n)
    (hC : ∀ α : Option (Fin ((P.sec k).N + (P.sec k).M)) →₀ ℕ,
      (∃ t : ℝ, α ∈ (F3cJet.jetPow (PolyJet.total ((P.sec k).form P.L t).polyU
        (((P.sec k).form P.L t).phi (-1))) (JetParams.negPart n) 1).support) →
      (∀ b, n b ≤ 0 → α (some b) = 0) →
        ∃ m, P.Conv k (fun i => n ((P.sec k).lines i) + (α (some ((P.sec k).lines i)) : ℤ))
          (α none) m)
    {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ}
    (ht₀ : (c : ℝ) / D < t₀) :
    (fun x : ℝ × ℝ => P.val x.1 x.2 k n) =O[l ×ˢ 𝓝 t₀] fun _ => (1 : ℂ) := by
  classical
  rcases h.exists_jet hn hl hi ht₀ with h1 | ⟨N, f, v, Hv, El, Phi, hK, h0, hv, hS, A, J,
    ⟨hv', hEl, hHv⟩, hJ, hn1, hoff, -, -, -, hT, h1⟩
  · exact (isBigO_zero _ _).congr' h1.symm .rfl
  refine (J.isBigO_jetJ_of_support fun α ⟨x, hx⟩ hα => ?_).congr' h1.symm .rfl
  obtain ⟨t, ht⟩ := hT x
  obtain ⟨m, hC⟩ := hC α ⟨t, ht ▸ hx⟩ fun b hb => hα b fun ⟨i, hi⟩ => by
    have := hn1 i
    rw [hi] at this
    omega
  let n' (b : Fin ((P.sec k).N + (P.sec k).M)) : ℤ := n b + (α (some b) : ℤ)
  have hpos : 0 < t₀ := lt_of_le_of_lt
    (div_nonneg (by exact_mod_cast h.num) (by exact_mod_cast h.den.le)) ht₀
  have hab (i : Fin (P.sec k).N) : (0 : ℝ) ≤ ((P.sec k).var i).a ∧
      (0 : ℝ) ≤ ((P.sec k).var i).b := by
    have h1 := h.shell.line i
    simp only [Var.isLine, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨by exact_mod_cast h1.2.1, by exact_mod_cast h1.2.2.1⟩
  have hf (i : Fin N) : 1 ≤ n' ((P.sec k).lines (f i)) := by
    have := hn1 i
    rw [hJ] at this
    simp only [n']
    omega
  have hf' (i : Fin (P.sec k).N) (hi : 1 ≤ n' ((P.sec k).lines i)) : ∃ j, f j = i := by
    by_contra h2
    have h3 := hoff ((P.sec k).lines i) (by
      rintro ⟨j, hj⟩
      rw [hJ] at hj
      exact h2 ⟨j, (P.sec k).lines.injective hj⟩)
    have h4 := hα ((P.sec k).lines i) (by
      rintro ⟨j, hj⟩
      rw [hJ] at hj
      exact h2 ⟨j, (P.sec k).lines.injective hj⟩)
    simp only [n', h4] at hi
    omega
  -- bases of the lines with positive powers
  have hbase (b : Fin P.L → Fin (P.sec k).N)
      (hb : IsBase (loopPart fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) b)
      (hp : ∀ j, 1 ≤ n' ((P.sec k).lines (b j))) :
      ∃ b' : Fin P.L → Fin N, IsBase v b' ∧ ∀ S : Finset (Fin N), cnt b' S = cnt b (S.map f) := by
    choose b' hb' using fun j => hf' (b j) (hp j)
    obtain rfl : f ∘ b' = b := funext hb'
    refine ⟨b', ?_, fun S => by simp [cnt_eq_sum]⟩
    have h2 : (fun j => v (b' j)) = fun j => loopPart
        (fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) ((f ∘ b') j) :=
      funext fun j => hv' (b' j)
    unfold IsBase at hb ⊢
    rw [h2]
    exact hb
  have hconv : LineCone.Conv v Hv El (fun i => n' (J.g i)) (α none) m := by
    have hsum (S : Finset (Fin N)) :
        ∑ i ∈ S, n' (J.g i) = ∑ i ∈ S.map f, n' ((P.sec k).lines i) := by
      rw [sum_map]
      exact sum_congr rfl fun i _ => by rw [hJ]
    refine ⟨?_, fun S hS => ?_, fun S E hA hE hne => ?_⟩
    · have h2 : (univ : Finset (Fin N)).map f =
          univ.filter fun i => 1 ≤ n' ((P.sec k).lines i) := by
        ext i
        simp only [Finset.mem_map, mem_univ, true_and, mem_filter]
        exact ⟨fun ⟨j, hj⟩ => hj ▸ hf j, hf' i⟩
      have h3 := hC.total
      rw [hsum, h2]
      linarith
    · obtain ⟨b, hb, h2, h3⟩ := hC.lower (S.map f) (fun i hi => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
        exact hf j) (hS.map)
      obtain ⟨b', hb', h4⟩ := hbase b hb h2
      refine ⟨b', hb', ?_⟩
      rw [hsum, h4]
      exact h3
    · have hA' : ∀ i ∈ S.map f, ((P.sec k).var i).u.getD P.L 0 = 0 ∧ ((P.sec k).var i).a = 0 ∧
          ((P.sec k).var i).b = 0 := fun i hi => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
        obtain ⟨h4, h5⟩ := hA j hj
        have h6 : ((P.sec k).var (f j)).vec P.L (Fin.last P.L) = 0 :=
          not_not.1 fun h => h5 ((hEl j).2 h)
        have h7 : ¬ 0 < (((P.sec k).var (f j)).a : ℝ) + ((P.sec k).var (f j)).b * t₀ :=
          fun h => h4 ((hHv j).2 ⟨h6, h⟩)
        obtain ⟨h8, h9⟩ := hab (f j)
        have h10 := mul_nonneg h9 hpos.le
        have h11 : (((P.sec k).var (f j)).b : ℝ) * t₀ = 0 := by linarith
        have h12 : (((P.sec k).var (f j)).a : ℝ) = 0 := by linarith
        refine ⟨?_, by exact_mod_cast h12, by
          exact_mod_cast (mul_eq_zero.1 h11).resolve_right hpos.ne'⟩
        rw [Var.vec, Fin.val_last] at h6
        exact_mod_cast h6
      have hE' : ∀ i ∈ E.map f, ((P.sec k).var i).u.getD P.L 0 ≠ 0 := fun i hi => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
        have h4 := (hEl j).1 (hE j hj)
        rw [Var.vec, Fin.val_last] at h4
        exact_mod_cast h4
      obtain ⟨b, hb, h2, g, h3, h3'⟩ := hC.upper (S.map f) (E.map f) (fun i hi => by
        rw [← map_union] at hi
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
        exact hf j) hA' hE' (by rw [← map_union]; exact hne.map)
      obtain ⟨b', hb', h4⟩ := hbase b hb h2
      refine ⟨b', hb', g, fun b₁ hb₁ => ?_, ?_⟩
      · have h5 (T : Finset (Fin N)) : cnt b₁ T = cnt (f ∘ b₁) (T.map f) := by
          simp [cnt_eq_sum]
        have h6 : IsBase (loopPart fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L)
            (f ∘ b₁) := by
          have h7 : (fun j => v (b₁ j)) = fun j => loopPart
              (fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) ((f ∘ b₁) j) :=
            funext fun j => hv' (b₁ j)
          unfold IsBase at hb₁ ⊢
          rw [h7] at hb₁
          exact hb₁
        rw [h4, h5, h5, map_union]
        exact h3 _ h6 fun j => hf (b₁ j)
      · rw [hsum, hsum, h4, map_union]
        linarith
  exact hconv.isBigO_normJ A fun i => by
    have := hn1 i
    simp only [n']
    omega

/-- **A label without a pole** has a holomorphic extension near `(4, t₀)`. -/
theorem Prob.Shell.ext_val_of_conv (h : P.Shell k c D)
    {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ} (hn : Off (P.sec k).lines n)
    (hC : ∀ α : Option (Fin ((P.sec k).N + (P.sec k).M)) →₀ ℕ,
      (∃ t : ℝ, α ∈ (F3cJet.jetPow (PolyJet.total ((P.sec k).form P.L t).polyU
        (((P.sec k).form P.L t).phi (-1))) (JetParams.negPart n) 1).support) →
      (∀ b, n b ≤ 0 → α (some b) = 0) →
        ∃ m, P.Conv k (fun i => n ((P.sec k).lines i) + (α (some ((P.sec k).lines i)) : ℤ))
          (α none) m)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ}
    (ht₀ : (c : ℝ) / D < t₀) : Ext l t₀ 0 fun x => P.val x.1 x.2 k n :=
  (h.ext_val hn hl hi ht₀).of_isBigO hl (ne_four_of_irr hi)
    (by simpa only [pow_zero] using h.isBigO_val_of_conv hn hC hl hi ht₀)

/-! ### Packed labels -/

theorem off_idx {N κ : ℕ} (hN : (P.sec k).K = N) (hκ : ∀ a < N, (P.sec k).N ≤ a → dgt κ a ≤ 6) :
    Off (P.sec k).lines (idx (P.sec k).K κ) := by
  intro b hb
  rw [mem_range_lines, not_lt] at hb
  have := hκ b (b.2.trans_eq hN) hb
  simp only [idx]
  omega

/-- **Every packed label** is `(d - 4) ^ (-L)` times a function with a holomorphic extension. -/
theorem Prob.Shell.ext_pack (h : P.Shell k c D) {N κ : ℕ} (hN : (P.sec k).K = N)
    (hk : κ / 16 ^ N = k) (hκ : ∀ a < N, (P.sec k).N ≤ a → dgt κ a ≤ 6) {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : (c : ℝ) / D < t₀) :
    Ext l t₀ P.L fun x => P.packVal N x.1 x.2 κ :=
  (h.ext_val (off_idx hN hκ) hl hi ht₀).congr
    (.of_forall fun x => (packVal_eq (d := x.1) (t := x.2) hN hk).symm)

end QED.DimReg.GaussCert

end
