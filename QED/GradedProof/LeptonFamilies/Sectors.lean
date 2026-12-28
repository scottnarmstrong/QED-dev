/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.LineMass
public import QED.GradedProof.LeptonFamilies.Localize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The regulated amplitude, one assignment of leptons to loops at a time

A map `rep` sends each flavour to the lepton of its block. `Blocks` says that every block satisfies
the two Pauli–Villars conditions; `Blocked` says that the counterterms used at the vertices are
constant on the blocks. We extend the regulated amplitude to complex momenta (`amplitude`,
`regulatedAmplitude_eq`) and write it as a sum over the assignments `σ` of a lepton to each closed
loop (`amplitude_blocks`). In one summand the counterterms are uniform and each loop carries its own
Pauli–Villars family, so the partial-fraction expansion of the engine applies (`closed_family`).
-/

@[expose] public section

open QED.WickModel QED.Graded QED.GradedProof.X0 QED.TwoLoop.Routing QED.TwoLoop.Bridge
open QED.PowerCounting QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open Complex (I)
open scoped Classical

namespace QED.LeptonFamilies

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)

/-! ### Weights that depend on the loop -/

section Pool

variable [Fintype F] (c : ClosedLoop C → F → ℝ)

/-- The flavour sum with the weights `c z` on the closed loop `z`. -/
def familyPool (e : FermionLine C → ℕ) (k : Kernels (FermionLine C) F) : ℂ :=
  ∑ x : Color C F, (∏ z, (c z (x z) : ℂ)) *
    ∏ f, labelFactor Φ (e f) (coloring Φ x f.1) (k f)

theorem familyPool_cycles (e : FermionLine C → ℕ) (k : Kernels (FermionLine C) F) :
    familyPool Φ c e k = fixed Φ e k *
      ∏ z : ClosedLoop C, loop Φ.mass (c z) (degree e z) (fun i : Circuit z => k i.1) := by
  have hc (x : Color C F) (f : FermionLine C) :
      coloring Φ x f.1 = (cycleOf f).elim Φ.openLine x := rfl
  have hx (x : Color C F) :
      (∏ z, (c z (x z) : ℂ)) * ∏ f, labelFactor Φ (e f) (coloring Φ x f.1) (k f) =
        fixed Φ e k * ∏ z : ClosedLoop C, ((c z (x z) : ℂ) * (Φ.mass (x z) : ℂ) ^ degree e z) *
          ∏ i : Circuit z, k i.1 (x z) := by
    rw [split_prod (C := C) (fun f => labelFactor Φ (e f) (coloring Φ x f.1) (k f)),
      mul_left_comm, PowerCounting.fixed]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by rw [hc, i.2]; rfl
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun z _ => ?_
      rw [mul_assoc, degree, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
      rw [hc, i.2]
      rfl
  simp only [familyPool, hx, ← Finset.mul_sum]
  unfold loop
  rw [Fintype.prod_sum]

/-- The partial-fraction expansion, when each loop has its own Pauli–Villars family. -/
theorem closed_family (h : ∀ z, PV Φ.mass (c z)) (e : FermionLine C → ℕ)
    (he : ∀ z, Even (degree e z)) : Nonempty (LoopExpansion Φ e (familyPool Φ c e)) := by
  let W (z : ClosedLoop C) :=
    Classical.choice (gained (ι := Circuit z) Φ.openLine (h z) (he z))
  let K := (z : ClosedLoop C) → (W z).ι'
  let s (r : K) (z : ClosedLoop C) := (W z).den (r z)
  let w (r : K) (z : ClosedLoop C) := (W z).weight (r z)
  refine ⟨{ ι' := K, den := fun r => merge Φ.openLine (s r),
            weight := fun r => openWeight (Φ.mass Φ.openLine) e * ∏ z, w r z,
            pass := fun r => cover e _ _ (fun z => (W z).pass _),
            settled := fun r f hf => by simp [merge, hf], value := ?_ }⟩
  intro k hk
  rw [familyPool_cycles]
  have hi (z : ClosedLoop C) := (W z).value (fun i : Circuit z => k i.1)
    (fun i x y => hk i.1 (by rw [i.2]; exact Option.some_ne_none z) x y)
  simp only [hi, Fintype.prod_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => multiply Φ e (s r) (w r) k

end Pool

/-! ### The amplitude at complex momenta -/

variable (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
variable (pIn : Fin nf → Vec) (kIn : Fin na → Vec)
variable (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4)

/-- One spin and Lorentz component of the amplitude, for the flavour `x z` on each loop `z`. -/
def colorTerm (w : Line C → CVec) (ε : ℝ) (x : Color C F) : ℂ :=
  if Permitted α β C then
    reduced P Φ (carry P Φ D g (coloring Φ x)) (spot κ) α β lor w ε *
      ∏ f, labelFactor Φ (massCount (C := C) α β f) (coloring Φ x f.1)
        (kernels Φ ε (fun f => w (.inl f)) f)
  else 0

/-- One component of the amplitude with uniform counterterms `E` and the weights `c z` on the
closed loop `z`. -/
def sectorTerm [Fintype F] (E : Counterterms F) (h : Grading κ) (c : ClosedLoop C → F → ℝ)
    (w : Line C → CVec) (ε : ℝ) : ℂ :=
  if Permitted α β C then
    reduced P Φ E h α β lor w ε * familyPool Φ c (massCount (C := C) α β)
      (kernels Φ ε (fun f => w (.inl f)))
  else 0

variable [Fintype F] [DecidableEq F]

/-- The regulated amplitude at complex line momenta. -/
def amplitude (w : Line C → CVec) (ε : ℝ) : ℂ :=
  ∑ x : Color C F, (∏ z, (Φ.coeff (x z) : ℂ)) * ∑ a, ∑ b, ∑ l,
    boundary P Φ (carry P Φ D g (coloring Φ x)) (spot κ) a b l pIn kIn αOut βIn μ C *
      colorTerm P Φ D g a b l w ε x

omit [Fintype F] [DecidableEq F] in
theorem reduced_real (E : Counterterms F) (h : Grading κ) (k : Line C → Vec) (ε : ℝ) :
    reduced P Φ E h α β lor (fun i => cv (k i)) ε =
      skeleton {P with ε} Φ E h α β lor k := by
  unfold reduced skeleton
  simp only [lifted_real, dProdC_cv]
  rfl

omit [Fintype F] [DecidableEq F] in
theorem colorTerm_real (k : Line C → Vec) (x : Color C F) (ε : ℝ) :
    colorTerm P Φ D g α β lor (fun i => cv (k i)) ε x =
      skeleton {P with ε} Φ (carry P Φ D g (coloring Φ x)) (spot κ) α β lor k *
        ∏ f, massFactor Φ ε (massCount α β f) (coloring Φ x f.1) (k (.inl f)) := by
  unfold colorTerm
  split_ifs with h
  · rw [reduced_real]
    congr 1
    refine Finset.prod_congr rfl fun f _ => ?_
    simp only [labelFactor, massFactor, kernels, denC_cv, dProd, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rfl
  · rw [skeleton, forbidden {P with ε} Φ _ _ α β lor h (fun f => k (.inl f)), zero_mul, zero_mul]

/-- At real momenta `amplitude` is the frozen regulated amplitude (G₄). -/
theorem regulatedAmplitude_eq (k : Line C → Vec) {ε : ℝ} (hε : ε ≠ 0) :
    Graded.regulatedAmplitude {P with ε} Φ D C g pIn kIn k αOut βIn μ =
      amplitude P Φ D g pIn kIn αOut βIn μ (fun i => cv (k i)) ε := by
  unfold Graded.regulatedAmplitude amplitude
  rw [color_sum Φ C
    (fun φ => Graded.contractionAmplitude {P with ε} Φ D C φ g pIn kIn k αOut βIn μ)]
  refine Finset.sum_congr rfl fun x _ => congrArg (_ * ·) ?_
  rw [raw_eq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [← raw_local, unweighted {P with ε} Φ _ _ a b l pIn kIn k αOut βIn μ
    (carry_shared _ Φ D g _) hε (valid Φ x), colorTerm_real]
  rfl

/-! ### The sum over the leptons on the loops -/

/-- Every block of flavours satisfies the two Pauli–Villars conditions. -/
structure Blocks (rep : F → F) : Prop where
  idem : ∀ f, rep (rep f) = rep f
  charge : ∀ b, rep b = b → ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f = 0
  mass : ∀ b, rep b = b →
    ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f * Φ.mass f ^ 2 = 0

/-- The counterterms used at the vertices of `C` are constant on the blocks. -/
def Blocked (rep : F → F) (C : Contraction nf na κ) : Prop :=
  ∀ φ, Preserves Φ C φ → ∀ t : Wick.FermionVertex κ, κ t.1 ≠ .gauge →
    D.d₁ (φ t) (level g t.1) = D.d₁ (rep (φ t)) (level g t.1) ∧
    D.d₂ (φ t) (level g t.1) = D.d₂ (rep (φ t)) (level g t.1) ∧
    D.dm (φ t) (level g t.1) = D.dm (rep (φ t)) (level g t.1)

/-- The weights of the block `σ z` on each loop `z`. -/
def blockWeight (rep : F → F) (σ : Color C F) (z : ClosedLoop C) (f : F) : ℝ :=
  if rep f = σ z then Φ.coeff f else 0

variable {Φ D g} {rep : F → F}

theorem blockWeight_family (hB : Blocks Φ rep) (σ : Color C F) (z : ClosedLoop C) :
    PV Φ.mass (blockWeight Φ rep σ z) := by
  unfold blockWeight
  by_cases h : rep (σ z) = σ z
  · refine ⟨?_, ?_⟩
    · rw [← Finset.sum_filter]
      convert hB.charge _ h
    · simp only [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      convert hB.mass _ h
  · have hn (f : F) : rep f ≠ σ z := fun e => h (by rw [← e, hB.idem])
    exact ⟨by simp [hn], by simp [hn]⟩

omit [Fintype F] [DecidableEq F] in
theorem carry_block (h : Blocked Φ D g rep C) (x : Color C F) :
    carry P Φ D g (coloring Φ x) = carry P Φ D g (coloring Φ (rep ∘ x)) := by
  have key (d : F → ℕ → ℝ)
      (hd : ∀ t : Wick.FermionVertex κ, κ t.1 ≠ .gauge →
        d ((coloring Φ x : Flavoring F κ) t) (level g t.1) =
          d (rep ((coloring Φ x : Flavoring F κ) t)) (level g t.1)) :
      usedAt P Φ g d (coloring Φ x) = usedAt P Φ g d (coloring Φ (rep ∘ x)) := by
    funext j
    unfold usedAt
    split_ifs with hj hg
    · rfl
    · refine congrArg (fun y : ℝ => rescale P (level g ⟨j, hj⟩) j * y) ?_
      unfold flOf
      split_ifs with hp
      · rfl
      · have hh := hd ⟨⟨j, hj⟩, hp⟩ hg
        unfold coloring at hh ⊢
        cases ht : tag C (.inr ⟨⟨j, hj⟩, hp⟩) with
        | none => rfl
        | some z => rw [ht] at hh; exact hh
    · rfl
  have hx := h _ (valid Φ x)
  unfold carry
  congr 1
  · exact funext fun _ => key _ fun t ht => (hx t ht).1
  · exact funext fun _ => key _ fun t ht => (hx t ht).2.1
  · exact funext fun _ => key _ fun t ht => (hx t ht).2.2

/-- A sum over flavours of the loops, sorted by the blocks. -/
theorem sum_blocks (H : Color C F → Color C F → ℂ) :
    ∑ x : Color C F, (∏ z, (Φ.coeff (x z) : ℂ)) * H (rep ∘ x) x =
      ∑ σ : Color C F, ∑ x : Color C F, (∏ z, (blockWeight Φ rep σ z (x z) : ℂ)) * H σ x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (rep ∘ x)]
  · simp [blockWeight]
  · intro σ _ hσ
    obtain ⟨z, hz⟩ := Function.ne_iff.mp hσ
    rw [Finset.prod_eq_zero (Finset.mem_univ z), zero_mul]
    simp [blockWeight, show ¬ rep (x z) = σ z from fun e => hz e.symm]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The amplitude is a sum over the assignments of a lepton to each closed loop. -/
theorem amplitude_blocks (h : Blocked Φ D g rep C) (w : Line C → CVec) (ε : ℝ) :
    amplitude P Φ D g pIn kIn αOut βIn μ w ε =
      ∑ σ : Color C F, ∑ a, ∑ b, ∑ l,
        boundary P Φ (carry P Φ D g (coloring Φ σ)) (spot κ) a b l pIn kIn αOut βIn μ C *
          sectorTerm P Φ a b l (carry P Φ D g (coloring Φ σ)) (spot κ)
            (blockWeight Φ rep σ) w ε := by
  let H (σ x : Color C F) : ℂ := ∑ a, ∑ b, ∑ l,
    boundary P Φ (carry P Φ D g (coloring Φ σ)) (spot κ) a b l pIn kIn αOut βIn μ C *
      if Permitted a b C then
        reduced P Φ (carry P Φ D g (coloring Φ σ)) (spot κ) a b l w ε *
          ∏ f, labelFactor Φ (massCount (C := C) a b f) (coloring Φ x f.1)
            (kernels Φ ε (fun f => w (.inl f)) f)
      else 0
  have hh := sum_blocks (Φ := Φ) (rep := rep) H
  have he : amplitude P Φ D g pIn kIn αOut βIn μ w ε =
      ∑ x : Color C F, (∏ z, (Φ.coeff (x z) : ℂ)) * H (rep ∘ x) x := by
    unfold amplitude colorTerm H
    exact Finset.sum_congr rfl fun x _ => by rw [carry_block P h x]
  refine (he.trans hh).trans (Finset.sum_congr rfl fun σ _ => ?_)
  unfold H
  rw [sum_inside]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun l _ => ?_
  unfold sectorTerm familyPool
  split_ifs
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  · simp

end

end QED.LeptonFamilies

end
