/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong

Adapted the orbit sum and the vertex proof from QED/ChainProof/EnumVertex.lean
and the list-index argument from QED/ChainProof/EnumSum.lean to uniform ternary codes.
-/
module

public import QED.FourLoop.SetOne.ChainPositions
public import QED.ChainProof.EnumLeptonRelabel
public import QED.Frozen.VPChain.VertexChain

/-!
# From a verified list of representatives to the graded family vertex

The certificate obligations are individual graph checks, distinct codes in
each list, and coverage of the whole ternary cube. Everything else, including
the factorial cancellation and the grading, is independent of the chain length.
-/

@[expose] public section

open Complex QED.WickModel QED.ChainProof.Enum QED.TwoLoop.Relabel

namespace QED.ChainPilot.Words

variable {n N : ℕ}

structure Entry (n N : ℕ) where
  kinds : Fin N → Wick.VertexKind
  rep : Contraction 1 1 kinds
  wit : ChainWitness n kinds
  body : ChainBody n rep wit
  onePI : IsOnePI rep
  loops : loopCount rep = N - n - 2
  sign : fermionSign rep = (-1) ^ (N - n - 3)

def Entry.word (R : Entry n N) := code R.wit

theorem Entry.order (R : Entry n N) : ∑ t, (R.kinds t).order = 2*n+3 :=
  ChainProof.Quick.order_sum_of_isVPChain ((isVPChain_iff n _).mpr ⟨_,R.body⟩)

structure Catalogue (n : ℕ) where
  entries : ∀ N, List (Entry n N)
  distinct : ∀ N, ((entries N).map Entry.word).Nodup
  cover : ∀ w : Fin n → Fin 3, ∃ N, w ∈ (entries N).map Entry.word

variable (T : Catalogue n) {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

theorem complete (ht : QED.VPChain.IsVPChain n C) :
    ∃ R ∈ T.entries N, ∃ (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ (π t) = R.kinds t),
      relabelK π hκ R.rep = C := by
  obtain ⟨W,h⟩ := (isVPChain_iff n C).mp ht
  obtain ⟨M,hM⟩ := T.cover (code W)
  obtain ⟨R,hR,he⟩ := List.mem_map.mp hM
  have hN : M = N := equal_size R.body h he
  subst M
  exact ⟨R,hR,iso R.body h he⟩

theorem unique {i j : Fin (T.entries N).length} {π π' : Equiv.Perm (Fin N)}
    (hκ : ∀ t, κ (π t) = ((T.entries N).get i).kinds t)
    (hκ' : ∀ t, κ (π' t) = ((T.entries N).get j).kinds t)
    (h : relabelK π hκ ((T.entries N).get i).rep = relabelK π' hκ' ((T.entries N).get j).rep) :
    i = j ∧ π = π' := by
  have hw := (((T.entries N).get i).body.relabelK_map π hκ).witness_eq
    (h ▸ ((T.entries N).get j).body.relabelK_map π' hκ')
  have he : ((T.entries N).get i).word = ((T.entries N).get j).word :=
    congrArg code hw
  have hi (k : Fin (T.entries N).length) :
      ((T.entries N).map Entry.word).get (k.cast (List.length_map _).symm) =
      ((T.entries N).get k).word := by simp
  have hk := (List.Nodup.get_inj_iff (T.distinct N)).mp ((hi i).trans (he.trans (hi j).symm))
  have hij : i = j := Fin.ext (by simpa using congrArg Fin.val hk)
  subst j
  exact ⟨rfl, faithful ((T.entries N).get i).body hκ hκ' h⟩

/-- For an invariant value, each representative occurs exactly N factorial times. -/
theorem sum_chain {instF : ∀ κ : Fin N → Wick.VertexKind, Fintype (Contraction 1 1 κ)}
    {instK : DecidablePred fun κ : Fin N → Wick.VertexKind => ∑ t, (κ t).order ≤ 2*n+3}
    {instC : ∀ κ : Fin N → Wick.VertexKind,
      DecidablePred fun C : Contraction 1 1 κ => IsOnePI C ∧ QED.VPChain.IsVPChain n C}
    (G : ∀ {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → ℂ)
    (hG : ∀ {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction 1 1 κ), IsOnePI C → G (relabelK π hκ C) = G C) :
    ∑ κ ∈ (Finset.univ : Finset (Fin N → Wick.VertexKind)).filter
        (fun κ => ∑ t, (κ t).order ≤ 2*n+3),
      ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 κ)).filter
          (fun C => IsOnePI C ∧ QED.VPChain.IsVPChain n C),
        ((fermionSign C : ℤ) : ℂ) * G C =
      (N.factorial : ℂ) * ∑ i : Fin (T.entries N).length,
        ((fermionSign ((T.entries N).get i).rep : ℤ) : ℂ) * G ((T.entries N).get i).rep := by
  set R : Fin (T.entries N).length → Entry n N := fun i => (T.entries N).get i with hRdef
  set g : Fin (T.entries N).length × Equiv.Perm (Fin N) → (Fin N → Wick.VertexKind) :=
    fun p => (R p.1).kinds ∘ p.2.symm with hg
  set F : Fin (T.entries N).length × Equiv.Perm (Fin N) → ℂ :=
    fun p => ((fermionSign (R p.1).rep : ℤ) : ℂ) * G (R p.1).rep with hF
  have hκ_of : ∀ {κ : Fin N → Wick.VertexKind} {p}, g p = κ → ∀ t, κ (p.2 t) = (R p.1).kinds t :=
    fun {κ} {p} hp t => by rw [← hp]; simp [hg]
  have inner : ∀ κ : Fin N → Wick.VertexKind,
      ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 κ)).filter
          (fun C => IsOnePI C ∧ QED.VPChain.IsVPChain n C), ((fermionSign C : ℤ) : ℂ) * G C =
        ∑ p ∈ (Finset.univ : Finset (Fin (T.entries N).length × Equiv.Perm (Fin N))).filter
          (fun p => g p = κ), F p := by
    intro κ
    symm
    refine Finset.sum_bij
      (fun p hp => relabelK p.2 (hκ_of (Finset.mem_filter.mp hp).2) (R p.1).rep) ?_ ?_ ?_ ?_
    · intro p hp
      have h1 := (R p.1).onePI
      have h2 := (R p.1).body
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact (isOnePI_relabelK_iff _ _ _).mpr h1
      · exact isVPChain_relabelK _ _ ((isVPChain_iff n _).mpr ⟨_, h2⟩)
    · intro p _ q _ hpq
      obtain ⟨h1, h2⟩ := unique T _ _ hpq
      exact Prod.ext h1 h2
    · intro C hC
      obtain ⟨R', hR', π, hκ, rfl⟩ := complete T (Finset.mem_filter.mp hC).2.2
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hR'
      refine ⟨(i, π), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      funext s
      simp only [hg, hRdef, Function.comp_apply]
      rw [← hκ, Equiv.apply_symm_apply]
    · intro p _
      have h1 := (R p.1).onePI
      simp only [hF, fermionSign_relabelK, hG _ _ _ h1]
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin (T.entries N).length × Equiv.Perm (Fin N))),
      g p ∈ (Finset.univ : Finset (Fin N → Wick.VertexKind)).filter
        (fun κ => ∑ t, (κ t).order ≤ 2*n+3) := by
    intro p _
    have h3 := (R p.1).order
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [hg, Function.comp_apply]
    rw [Equiv.sum_comp p.2.symm (fun t => ((R p.1).kinds t).order), h3]
  rw [Finset.sum_congr rfl fun κ _ => inner κ, Finset.sum_fiberwise_of_maps_to hmaps F,
    Fintype.sum_prod_type]
  simp only [hF, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, Finset.mul_sum]
  rfl

theorem vertex_eq (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : QED.Lepton.Flavors F) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    QED.VPChain.vertexChain n P Φ p' p μ =
      Matrix.of fun α β => (1 / I) * ∑ N ∈ Finset.range (2*n+3+1), ∑ i : Fin (T.entries N).length,
        ((fermionSign ((T.entries N).get i).rep : ℤ) : ℂ) *
          QED.Lepton.contractionValue₂ P Φ ((T.entries N).get i).rep (fun _ => p') (fun _ => p)
            (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ) := by
  ext α β
  simp only [QED.VPChain.vertexChain, QED.Lepton.onePIFamilyFunction₂, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun N _ => ?_
  have hmom : ∑ i : Fin 1, (fun _ => p') i =
      ∑ i : Fin 1, (fun _ => p) i + ∑ j : Fin 1, (fun _ => p' - p) j := by
    simp
  rw [sum_chain T (N := N) (fun C => QED.Lepton.contractionValue₂ P Φ C
      (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ))
    (fun π hκ C hC => contractionValue₂_relabelK_of_isOnePI_lepton Φ P π hκ hC hmom _ _ _)]
  have hN : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul]

open scoped Classical in
/-- Actual graded Wick sum at the natural order, for any finite flavour type.
A separate analytic result is needed to evaluate the representative integrals. -/
theorem graded_eq (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : QED.Lepton.Flavors F) (D : Graded.Counterterms F) (h₃ : P.δ₃ = P.e ^ 2 * D.d₃ 0)
    (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ VPChain.IsVPChain n C) (2 * n + 3) p' p μ =
      Matrix.of fun α β => (1 / I) * ∑ N ∈ Finset.range (2*n+3+1), ∑ i : Fin (T.entries N).length,
        ((fermionSign ((T.entries N).get i).rep : ℤ) : ℂ) *
          QED.Lepton.contractionValue₂ P Φ ((T.entries N).get i).rep (fun _ => p') (fun _ => p)
            (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ) := by
  rw [graded_chain_eq n P Φ D h₃, vertex_eq T]

end QED.ChainPilot.Words

end
