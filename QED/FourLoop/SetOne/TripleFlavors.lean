/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.TriplePath

/-!
# Fermionic cycles and the Pauli–Villars sum

One free regulator flavor per bubble. The bijection with the actual quotient
of closed cycles is proved using flavor preservation and separation.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
namespace QED.ChainPilot.Spectral
noncomputable section

open QED.ChainPilot.Words QED.ChainProof.Enum QED.TwoLoop.Routing QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration

namespace Path

variable {N n d : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
  {S : Shape n d}

variable {X : Data C n d}

def tint (x : Fin n → Fin 3) : Site n → Fin 3
  | .inl _ => 0
  | .inr (i,_) => x i

namespace Valid
variable (h : Valid X S)
include h

def flav (x : Fin n → Fin 3) : Flavoring κ :=
  ⟨fun t => tint x (h.sites.symm t), fun t ht => by
    obtain ⟨s,rfl⟩ := h.fermions.2 t
    exact absurd (h.gauge s) ht⟩

theorem flav_at (x : Fin n → Fin 3) (s : Site n) : (h.flav x).1 (X.v s) = tint x s := by
  simp only [flav,h.pre_v]

theorem preserves (x : Fin n → Fin 3) : Preserves C (h.flav x) := by
  rintro (i|t)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [h.output,fermionFlavor,fermionFlavor,h.flav_at,tint]
  obtain ⟨s,rfl⟩ := h.fermions.2 t
  rcases s with i | ⟨i,b⟩
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · rw [h.input,fermionFlavor,fermionFlavor,h.flav_at,tint]
    · rw [show C.1.1 (.inr (X.v (.inl 1))) = .inr (X.v (.inl 0)) from h.internal (.inl 0),
          fermionFlavor,fermionFlavor,h.flav_at,h.flav_at,tint,tint]
    · rw [show C.1.1 (.inr (X.v (.inl 2))) = .inr (X.v (.inl 1)) from h.internal (.inl 1),
          fermionFlavor,fermionFlavor,h.flav_at,h.flav_at,tint,tint]
  · rw [show C.1.1 (.inr (X.v (.inr (i,b)))) = .inr (X.v (.inr (i,!b))) from h.internal (.inr (i,b)),
        fermionFlavor,fermionFlavor,h.flav_at,h.flav_at,tint,tint]

theorem unique_flav {φ : Flavoring κ} (hh : Preserves C φ) :
    h.flav (fun i => φ.1 (X.v (.inr (i,false)))) = φ := by
  have h0 := hh (.inr (X.v (.inl 0)))
  have h1 := hh (.inr (X.v (near (.inl 0))))
  have h2 := hh (.inl 0)
  rw [h.input,fermionFlavor,fermionFlavor] at h0
  rw [h.internal,fermionFlavor,fermionFlavor] at h1
  rw [h.output,fermionFlavor,fermionFlavor] at h2
  apply Subtype.ext
  funext t
  obtain ⟨s,rfl⟩ := h.fermions.2 t
  rw [h.flav_at]
  rcases s with i | ⟨i,b⟩
  · fin_cases i
    · exact h0
    · exact h0.trans h1
    · exact h2.symm
  · cases b
    · rfl
    · have he := hh (.inr (X.v (near (.inr (i,true)))))
      rw [h.internal,fermionFlavor,fermionFlavor] at he
      exact he

theorem sum_flav [Fintype (Flavoring κ)] [DecidablePred (Preserves C)] (F : Flavoring κ → ℂ) :
    ∑ φ ∈ (Finset.univ : Finset (Flavoring κ)).filter (Preserves C), F φ =
      ∑ x : Fin n → Fin 3, F (h.flav x) := by
  refine Finset.sum_nbij' (fun φ i => φ.1 (X.v (.inr (i,false)))) h.flav
    (fun _ _ => Finset.mem_univ _)
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.preserves x⟩)
    (fun φ hh => h.unique_flav (Finset.mem_filter.mp hh).2) ?_ ?_
  · intro x _
    funext i
    rw [h.flav_at,tint]
  · intro φ hh
    rw [h.unique_flav (Finset.mem_filter.mp hh).2]

abbrev Orbit (C : Contraction 1 1 κ) := Quotient (Equiv.Perm.SameCycle.setoid C.1.1)

def bubbleCycle (i : Fin n) : ClosedLoop C :=
  ⟨Quotient.mk _ (.inr (X.v (.inr (i,false)))),fun j he => by
    have hf := fermionFlavor_eq_of_sameCycle (h.preserves (fun _ => 1)) (Quotient.exact he)
    rw [fermionFlavor,fermionFlavor,h.flav_at,tint] at hf
    exact zero_ne_one hf⟩

theorem cycle_inj : Function.Injective h.bubbleCycle := by
  intro i j he
  by_contra hn
  have hf := fermionFlavor_eq_of_sameCycle (h.preserves (fun k => if k = j then 1 else 0))
    (Quotient.exact (congrArg Subtype.val he))
  simp only [fermionFlavor,h.flav_at,tint,hn,ite_false,ite_true] at hf
  exact zero_ne_one hf

omit h in
theorem step {x y : Fin 1 ⊕ Wick.FermionVertex κ} (hx : C.1.1 x = y) :
    (Quotient.mk _ x : Orbit C) = Quotient.mk _ y := by
  subst y
  exact Quotient.sound (Equiv.Perm.SameCycle.refl C.1.1 x).apply_right

theorem cycle_surj : Function.Surjective h.bubbleCycle := by
  rintro ⟨q,hq⟩
  obtain ⟨y,rfl⟩ := Quotient.exists_rep q
  rcases y with i | t
  · exact absurd rfl (hq i)
  obtain ⟨s,rfl⟩ := h.fermions.2 t
  rcases s with i | ⟨i,b⟩
  · exfalso
    apply hq 0
    fin_cases i
    · exact (step h.input).symm
    · exact (step h.output).trans (step (h.internal (.inl 1)))
    · exact step h.output
  · refine ⟨i,Subtype.ext ?_⟩
    cases b
    · rfl
    · exact step (h.internal (.inr (i,false)))

theorem weight (P : Params) (x : Fin n → Fin 3) :
    loopWeight P C (h.flav x) = ∏ i, P.loopCoeff (x i) := by
  classical
  unfold loopWeight
  rw [← (Equiv.ofBijective _ ⟨h.cycle_inj,h.cycle_surj⟩).prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hv := fermionFlavor_eq_of_sameCycle (h.preserves x)
    (Quotient.exact (Quotient.out_eq (h.bubbleCycle i).1))
  change P.loopCoeff (fermionFlavor (h.flav x) (h.bubbleCycle i).1.out) = _
  rw [hv]
  exact congrArg P.loopCoeff (h.flav_at x (.inr (i,false)))
end Valid

end Path

end
end QED.ChainPilot.Spectral
end
