module

public import QED.FourLoop.MuonTau.Fixed
public import QED.GradedProof.LeptonFamilies.Recursion
import QED.FourLoop.Groups.Relabel
import QED.FourLoop.OpenLine.OpenCodes
import QED.ChainProof.EG4Bridge

/-! Physical loop labels, the levels actually read, and convergence of the Wick integrals. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical

namespace QED.FourLoop.MuonTau

open WickModel (Params Contraction ClosedLoop IsOnePI loopCount lineMomentum₂)
open Graded
open Lepton (leptonFlavors HeavyLepton)
open PowerCounting (Color coloring level)
open LeptonFamilies (Blocks Blocked BlockedBelow)

variable {n N : ℕ} {κ : Fin N → Wick.VertexKind}
variable {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

/-- Forget the regulator index while retaining the physical species of each loop. -/
def species : Flavour n → Option (Fin n)
  | .inl _ => none
  | .inr (i, _) => some i

/-- Group the pointwise sum into complete regulator blocks on each closed cycle.
The function being summed may still contain counterterms of the full theory. -/
theorem cycle_sum {nf na : ℕ} (C : Contraction nf na κ)
    (Φ : Lepton.Flavors (Flavour n)) (A : Flavoring (Flavour n) κ → ℂ) :
    ∑ φ ∈ Finset.univ.filter (Preserves Φ C), (loopWeight Φ C φ : ℂ) * A φ =
      ∑ σ : ClosedLoop C → Option (Fin n),
        ∑ u ∈ (Finset.univ : Finset (Color C (Flavour n))).filter (fun x => species ∘ x = σ),
          (∏ z, (Φ.coeff (u z) : ℂ)) * A (coloring Φ u) := by
  rw [PowerCounting.color_sum]
  exact (Finset.sum_fiberwise Finset.univ (fun x : Color C (Flavour n) => species ∘ x)
    (fun u => (∏ z, (Φ.coeff (u z) : ℂ)) * A (coloring Φ u))).symm

theorem Fermions.blocks (hp : Fermions P H) : Blocks (leptonFlavors P H) leptonRep :=
  ⟨GradedProof.RPi4.leptonRep_idem,
    GradedProof.RPi4.leptonFlavors_blockPV₁ P H hp.electron.charge (fun i => (hp.pairs i).charge),
    GradedProof.RPi4.leptonFlavors_blockPV₂ P H hp.electron.mass (fun i => (hp.pairs i).mass)⟩

/-- Four units of order in a subset leave at most five for any other vertex. -/
private theorem low_level {g : Grading κ} (hg : gradedOrder κ g = 9) (S : Finset (Fin N))
    (hS : ∑ t ∈ S, vertexOrder g t = 4) (t : CtVertex κ) : g t < 2 := by
  have hc : 2 + 2 * g t ≤ vertexOrder g t.1 := by
    have h₂ : 2 ≤ (κ t.1).order := by
      have h := t.2
      revert h
      cases κ t.1 <;> decide
    rw [vertexOrder, dite_eq_left t.2]
    exact Nat.add_le_add_right h₂ _
  have htot : ∑ t, vertexOrder g t = 9 := (OpenCatalogue.sum_cost g).trans hg
  by_cases h : t.1 ∈ S
  · have := Finset.single_le_sum (f := vertexOrder g) (fun _ _ => Nat.zero_le _) h
    omega
  · have := Finset.sum_le_univ_sum_of_nonneg (f := vertexOrder g) (s := insert t.1 S)
      fun _ => Nat.zero_le _
    rw [Finset.sum_insert h] at this
    omega

/-- The only level above one can be the specified open-line insertion. -/
theorem Family.support {G : Family} {C : Contraction 1 1 κ} {g : Grading κ}
    (hs : G.select C g) (hg : gradedOrder κ g = 9) (t : CtVertex κ) :
    g t < 2 ∨ (G = .IIa ∨ G = .IIc) ∧ IsLevelTwoInsertion C g ∧ g t = 2 := by
  have ht (h : IsLevelTwoInsertion C g) : g t = 2 := by
    obtain ⟨t₀, h₂, h⟩ := h.2
    exact (congrArg g (h t)).trans h₂
  cases G with
  | Ia =>
    have h : VPChain.IsVPChain 3 C := hs.2
    left
    rw [ChainProof.EG4.grading_eq_zero_of_isVPChain h hg]
    exact Nat.zero_lt_succ _
  | Ib =>
    have h : IsSetIb C g := hs.2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, e, _⟩ := h
    exact .inl (low_level hg _ e.2.2.2.2 t)
  | IIa =>
    have h : IsSetIIa C g ∨ IsLevelTwoInsertion C g := hs.2
    rcases h with h | h
    · obtain ⟨_, _, _, _, _, _, e, _⟩ := h
      exact .inl (low_level hg _ e.2.2.2.2 t)
    · exact .inr ⟨.inl rfl, h, ht h⟩
  | IIc =>
    have h : IsSetIIc C g ∨ IsLevelTwoInsertion C g := hs.2
    rcases h with h | h
    · obtain ⟨_, x, _, x', _, _, _, _, e, _, hn, e', _⟩ := h
      left
      refine low_level hg (Finset.univ.filter (SameElement C x.1) ∪
        Finset.univ.filter (SameElement C x'.1)) ?_ t
      rw [Finset.sum_union]
      · exact congrArg₂ (· + ·) e.2.2.2.2 e'.2.2.2.2
      · refine Finset.disjoint_left.mpr fun v hv hv' => hn ?_
        exact (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hv').2.symm
    · exact .inr ⟨.inr rfl, h, ht h⟩

theorem Lower.shared (hd : Lower P H D) (s : ℝ × ℝ × ℝ) :
    BlockedBelow (D.withLevel 2 (fun _ => s) (D.d₃ 2)) leptonRep 3 := by
  intro f k hk
  by_cases h : k = 2
  · simp [Counterterms.withLevel, h]
  · simpa [Counterterms.withLevel, h] using hd.1 f k (by omega)

theorem Family.blocked {G : Family} {C : Contraction 1 1 κ} {g : Grading κ}
    (hs : G.select C g) (hg : gradedOrder κ g = 9) (hd : Lower P H D) :
    Blocked (leptonFlavors P H) (G.terms P H D) g leptonRep C := by
  intro φ _ t ht
  have hl : level g t.1 = g ⟨t.1, ht⟩ := by simp [level, ht]
  have h := support hs hg ⟨t.1, ht⟩
  rw [hl]
  cases G with
  | Ia | Ib => exact hd.1 _ _ (h.resolve_right (by simp))
  | IIa => exact hd.shared (Family.IIa.share P H) _ _ (by rcases h with h | ⟨_, _, h⟩ <;> omega)
  | IIc => exact hd.shared (Family.IIc.share P H) _ _ (by rcases h with h | ⟨_, _, h⟩ <;> omega)

/-- Both integration stages converge after summing all flavours. -/
def Genuine {nf na : ℕ} (P : Params) (H : Fin n → HeavyLepton) (D : Terms n)
    (C : Contraction nf na κ) (g : Grading κ) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (po pi : Fin nf → Momentum) (k : Fin na → Momentum)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4),
    TwoLoop.jointEnergyFirstIntegrable (loopCount C) fun ℓ =>
      (((2 * Real.pi) ^ (4 * loopCount C) : ℝ) : ℂ)⁻¹ *
        regulatedAmplitude { P with ε } (leptonFlavors P H) D C g pi k
          (lineMomentum₂ C po pi k ℓ) a b μ

theorem Family.genuine {G : Family} {C : Contraction 1 1 κ} {g : Grading κ}
    (hp : Physical P H) (hd : Lower P H D) (hs : G.select C g) (hg : gradedOrder κ g = 9) :
    Genuine P H (G.terms P H D) C g := by
  intro ε hε po pi k a b μ
  exact TwoLoop.ClassLimit.jointEnergyFirstIntegrable_const_mul _
    (LeptonFamilies.regularity (P := { P with ε }) po pi k a b μ hp.blocks
      (blocked hs hg hd) (.of_one hs.1 (by decide)) hε)

/-- This covers both share systems, including the self-energy and charge trees. -/
theorem share_genuine {na : ℕ} {C : Contraction 1 na κ} {g : Grading κ}
    (hp : Physical P H) (hd : Lower P H D) (s : ℝ × ℝ × ℝ)
    (hc : IsOnePI C) (hg : gradedOrder κ g ≤ 7) :
    Genuine P H (D.withLevel 2 (fun _ => s) (D.d₃ 2)) C g := by
  intro ε hε po pi k a b μ
  exact LeptonFamilies.integrable_below (P := { P with ε }) hp.blocks (hd.shared s)
    hε (.of_one hc (by omega)) g hg po pi k a b μ

end QED.FourLoop.MuonTau

end
