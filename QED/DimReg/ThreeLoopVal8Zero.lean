/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8Rel
public import QED.DimReg.ThreeLoopZero

/-!
# IBP templates and scaleless sectors for the eight-variable face values

The convergent relations of `QED/DimReg/ThreeLoopTmplLP.lean` and
`QED/DimReg/ThreeLoopZero.lean` transfer to any integer label whose last
entry is nonpositive, including the labels of the full set (d) certificate.
-/

public section

open Complex QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.Algebra.IBPCert QED.ThreeLoopD.SetDCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.ThreeLoop

private theorem shZ_toVec_shift (σ : List ℤ) : shZ (toVec 9 σ) = shC σ := rfl

private theorem tcoef_eq_coeff8 (t : Term) (d : ℂ) (n : Fin 9 → ℤ) :
    tcoef t d (fun i => (n i : ℂ)) = t.coeff d n := by
  simp only [tcoef, Term.coeff, vecGet]
  split_ifs <;> push_cast <;> ring

private theorem differentiable_tcoef8 (t : Term) :
    Differentiable ℂ (fun p : (Fin 9 → ℂ) × ℂ => tcoef t p.2 p.1) := by
  unfold tcoef
  split_ifs <;> fun_prop

/-- Each IBP template holds for the continuation at every label in the last face. -/
theorem ibpHoldsAt_val8 {d₀ : ℂ} (hd : Irr d₀) {i j : ℕ} (hi : i < 3) (hj : j < 4)
    (n : Fin 9 → ℤ) (hn8 : n 8 ≤ 0) : lbl.IBPHoldsAt val8 d₀ i j n := by
  have he := rel_val8 (lbl.template i j) (fun t => toVec 9 t.shift) (fun _ => 0)
    (fun t ν d => tcoef t d ν) 1 (fun t ht => shift_bounds ht 8)
    (fun t _ => differentiable_tcoef8 t)
    (fun ν d _ h => by
      have ht := tmpl_lp hi hj ν d h
      simpa only [shZ_toVec_shift, Nat.cast_zero, mul_zero, add_zero] using ht)
    n hn8
    (fun t ht hp ν d hν => tcoef_eq_zero_of_raise ht hn8 hp d hν) hd
  show ((lbl.template i j).map fun t => t.coeff d₀ n * val8 (n + toVec 9 t.shift) d₀).sum = 0
  simpa only [tcoef_eq_coeff8, Nat.cast_zero, mul_zero, add_zero] using he

/-- **A scaleless sector vanishes for `val8`**: if `w·α = h` for every monomial `x^α` of `G`
not divisible by any `x_a`, `a ∈ S`, then `val8 n d₀ = 0` whenever `n_a ≤ 0` on `S`,
`n₈ ≤ 0` and `d₀ ∉ ℚ`. -/
theorem val8_eq_zero_of_euler (S : Finset (Fin 9)) (wL : List ℕ) (h : ℕ) (hh : 0 < h)
    (hspec : ∀ t ∈ lpPoly, wdot wL t.1 = h ∨ ∃ a ∈ S, 1 ≤ t.1.getD a 0)
    (n : Fin 9 → ℤ) (hn : ∀ a ∈ S, n a ≤ 0) (hn8 : n 8 ≤ 0) {d₀ : ℂ}
    (hd : Irr d₀) : val8 n d₀ = 0 := by
  suffices H : ∀ k, ∀ n : Fin 9 → ℤ, depth9 S n ≤ k → (∀ a ∈ S, n a ≤ 0) →
      n 8 ≤ 0 → ∀ d₀, Irr d₀ → val8 n d₀ = 0 from H _ n le_rfl hn hn8 d₀ hd
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n hk hn hn8 d₀ hd
  have hrel := rel_val8 (eulT wL h) eulσ eulj (eula wL h) 2 (fun t ht => eulσ_bounds wL h t ht 8)
    (fun t _ => differentiable_eula wL h t) (fun ν d hd' hc => euler_lp wL h ν d hd' hc) n
    hn8 (fun t ht => eula_zero wL h n t ht 8 (Or.inr rfl) hn8) hd
  simp only [eulT, List.map_cons, List.sum_cons, List.map_map] at hrel
  have hsum : ((rZ wL h).map ((fun t => eula wL h t (fun k => (n k : ℂ)) d₀ *
      val8 (n + eulσ t) (d₀ + 2 * eulj t)) ∘ some)).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    obtain ⟨u, hu, rfl⟩ := mem_rZ hs
    simp only [Function.comp_apply]
    rcases hspec u hu with hw | ⟨a, haS, ha⟩
    · simp [eula, hw]
    · set m := n + eulσ (some (u.1, (u.2 : ℤ) * ((wdot wL u.1 : ℤ) - h))) with hm
      have hma : ∀ b, m b = n b + u.1.getD b 0 := fun b => by simp [hm, eulσ]
      by_cases hin : (∀ b ∈ S, m b ≤ 0) ∧ m 8 ≤ 0
      · have hlt : depth9 S m < depth9 S n := by
          refine Finset.sum_lt_sum (fun b hb => ?_) ⟨a, haS, ?_⟩
          · have := hin.1 b hb
            rw [hma] at this ⊢
            omega
          · have := hin.1 a haS
            rw [hma] at this ⊢
            omega
        have hd2 : Irr (d₀ + 2 * ((eulj (some (u.1, (u.2 : ℤ) * ((wdot wL u.1 : ℤ) - h))) : ℕ) :
            ℂ)) := by
          simpa [eulj] using hd.add_two
        rw [ih _ (by omega) m le_rfl hin.1 hin.2 _ hd2, mul_zero]
      · rw [not_and_or] at hin
        obtain ⟨b, hb, hbm⟩ : ∃ b, n b ≤ 0 ∧ 0 < m b := by
          rcases hin with hin | hin
          · push Not at hin
            obtain ⟨b, hbS, hb⟩ := hin
            exact ⟨b, hn b hbS, hb⟩
          · exact ⟨8, hn8, by omega⟩
        rw [eula_some_eq_zero wL h _ hb hbm rfl d₀, zero_mul]
  rw [hsum, add_zero] at hrel
  have h0 : n + eulσ none = n := by funext k; simp [eulσ]
  simp only [h0, eula, eulj, Nat.cast_zero, mul_zero, add_zero] at hrel
  have hne : (∑ k : Fin 9, (wL.getD k 0 : ℂ) * (n k : ℂ)) - h * d₀ / 2 ≠ 0 := by
    intro h0
    have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    apply hd (2 * (∑ k : Fin 9, (wL.getD k 0 : ℤ) * n k : ℤ) / h)
    push_cast
    rw [eq_div_iff hh']
    linear_combination -2 * h0
  exact (mul_eq_zero.1 hrel).resolve_left hne

/-- **The declared scaleless sectors of `lbl` vanish for `val8`**, at labels with
`ν₈ ≤ 0` and `d₀ ∉ ℚ`. -/
theorem val8_zero_of_sector {d₀ : ℂ} (hd : Irr d₀) {S : List ℕ} (hS : S ∈ lbl.zeroSectors)
    (ν : Fin 9 → ℤ) (hν : ∀ a ∈ S, vecGet ν a ≤ 0) (h8 : ν 8 ≤ 0) :
    val8 ν d₀ = 0 := by
  rw [zeroSectors_eq, List.mem_map] at hS
  obtain ⟨e, he, rfl⟩ := hS
  have h1 := List.all_eq_true.1 zeroData_ok e he
  simp only [Bool.and_eq_true, Nat.blt_eq] at h1
  obtain ⟨⟨hE, hpos⟩, hlt⟩ := h1
  refine val8_eq_zero_of_euler (Finset.univ.filter fun a : Fin 9 => (a : ℕ) ∈ e.1) e.2.1 e.2.2
    hpos ?_ ν ?_ h8 hd
  · intro t ht
    have := List.all_eq_true.1 hE t (lpPoly_eq_lit ▸ ht)
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Nat.blt_eq] at this
    rcases this with hw | ⟨a, haS, ha⟩
    · exact Or.inl hw
    · right
      have ha9 : a < 9 := by simpa using List.all_eq_true.1 hlt a haS
      exact ⟨⟨a, ha9⟩, by simp [haS], ha⟩
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simpa [vecGet, a.isLt] using hν a ha

end QED.DimReg.ThreeLoop
