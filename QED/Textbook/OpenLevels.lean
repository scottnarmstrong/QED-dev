/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.OpenShell

/-! # Equality of vertex and electron field counterterms by induction on charge order -/

@[expose] public section

open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.LeptonFamilies
open scoped Classical

namespace QED.GradedProof.Bridge

noncomputable section

/-- The frozen one- and two-loop Ward identities imply equality of the two electron
counterterms at the first two levels whenever they are fixed by renormalization.
The equality extends to both regulator flavours. -/
theorem d₁_eq_d₂_below_two (P : Params) (hp : Regulated P) (D : Ct) (n : ℕ)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep n) :
    ∀ f k, k < n → k < 2 → D.d₁ f k = D.d₂ f k := by
  intro f k hk h₂
  have hf := hD.1 f k hk
  rw [rep_eq] at hf
  suffices he : D.d₁ electron k = D.d₂ electron k from hf.1.trans (he.trans hf.2.1.symm)
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  obtain ⟨hon₁, hK₁⟩ := (hD.2 1 (by omega) (by omega)).1 electron (rep_eq _)
  interval_cases k
  · exact d₁_eq_d₂_zero P _ D electron hp.he hp.hm hp.hγ hp.hΛ hon₁ hK₁
  · obtain ⟨hon₂, hK₂⟩ := (hD.2 2 (by omega) (by omega)).1 electron (rep_eq _)
    have hc := hA.charge electron (rep_eq _)
    have hm := hA.mass electron (rep_eq _)
    simp only [rep_eq] at hc hm
    exact d₁_eq_d₂_one P _ D electron hp.he hA.mass_pos hp.hγ hp.hΛ hc hm hon₁ hK₁ hon₂ hK₂

/-- With the frozen first two levels as the base of induction, a near-zero Ward relation
at each higher level with equal lower counterterms implies equality at every fixed level. -/
theorem d₁_eq_d₂_through_of_higher_openWard (P : Params) (hp : Regulated P) (D : Ct) (n : ℕ)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep n)
    (hW : ∀ k < n, 2 ≤ k → (∀ f l, l < k → D.d₁ f l = D.d₂ f l) →
      OpenWardNearOrigin P D (k+1)) :
    ∀ f k, k < n → D.d₁ f k = D.d₂ f k := by
  suffices h : ∀ k < n, ∀ f, D.d₁ f k = D.d₂ f k from fun f k hk => h k hk f
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk f
    by_cases hl : k < 2
    · exact d₁_eq_d₂_below_two P hp D n hD f k hk hl
    have hlow : ∀ f l, l < k → D.d₁ f l = D.d₂ f l :=
      fun f l hl' => ih l hl' (hl'.trans hk) f
    have hb : BlockedBelow D leptonRep (k+1) := fun f l hl' => hD.1 f l (by omega)
    obtain ⟨hon, hK⟩ := (hD.2 (k+1) (by omega) (by omega)).1 electron (rep_eq _)
    have he := openWard_level hp hb hon hK (hW k hk (by omega) hlow)
    have hf := hD.1 f k hk
    rw [rep_eq] at hf
    simpa only [Nat.add_sub_cancel] using (hf.1.trans (he.trans hf.2.1.symm))

/-- For renormalization through order six, only the order-seven zero-transfer vertex Ward
relation near zero is needed in addition to the frozen lower-order Ward identities. -/
theorem d₁_eq_d₂_three_of_openWard (P : Params) (hp : Regulated P) (D : Ct)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3)
    (hW : (∀ f l, l < 2 → D.d₁ f l = D.d₂ f l) → OpenWardNearOrigin P D 3) :
    ∀ f k, k < 3 → D.d₁ f k = D.d₂ f k := by
  apply d₁_eq_d₂_through_of_higher_openWard P hp D 3 hD
  intro k hk hk' hlow
  have he : k = 2 := by omega
  subst k
  exact hW hlow

end

end QED.GradedProof.Bridge

end
