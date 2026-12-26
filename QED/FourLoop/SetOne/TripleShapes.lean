/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.TripleContract
public import QED.FourLoop.SetOne.BubbleNested

/-!
# Rerouting data and the homogeneous photon counterterm

Coordinates of the three insertions are partitioned into bubbles and
counterterms. The orientation stays in the word. Each bubble has its
own fermion loop momentum.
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

structure Shape (n d : ℕ) where
  size : n+d = 3
  bubble : Fin n → Fin 3
  ct : Fin d → Fin 3
  cover : (List.ofFn bubble ++ List.ofFn ct).Perm (List.ofFn (id : Fin 3 → Fin 3))

variable {n d : ℕ}

def Fits (S : Shape n d) (w : Word) : Prop :=
  (∀ i, w (S.bubble i) = 0) ∧ (∀ i, w (S.ct i) ≠ 0)

theorem perm (S : Shape n d) (f : Fin 3 → ℂ) :
    (∏ i, f i) = (∏ i, f (S.bubble i)) * (∏ i, f (S.ct i)) := by
  simpa only [List.map_append, List.map_ofFn,List.prod_append,List.prod_ofFn,Function.comp_def,id]
    using (S.cover.map f).prod_eq.symm

def counter (P : Params) (a : Fin d → Pair) (k : Vec) :=
  ∏ i, photonCtFactor P.δ₃ k (a i).1 (a i).2

def selection (a : Pair) (x : Option Pair) := x.getD a

def co (P : Params) (a : Pair) (x : Option Pair) : ℂ :=
  -(I/2) * P.δ₃ *
    (match x with
     | none => -1
     | some b => (Minkowski.metric a.1 a.2 : ℂ) * (Minkowski.metric b.1 b.2 : ℂ))

theorem ct_sum (P : Params) (a : Pair) (k : Vec) :
    photonCtFactor P.δ₃ k a.1 a.2 = ∑ x : Option Pair, co P a x *
      ((k (selection a x).1 : ℂ) * (k (selection a x).2 : ℂ)) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [selection,Option.getD_none,Option.getD_some,co,photonCtFactor,Minkowski.dot,
    ofReal_mul,ofReal_sub,ofReal_add,Fin.sum_univ_four]
  ring

def mono (a : Fin d → Pair) (x : Fin d → Option Pair) : Fin (2*d) → Index :=
  fun j =>
    let q := finProdFinEquiv.symm j
    let b := selection (a q.2) (x q.2)
    if q.1 = 0 then b.1 else b.2

theorem monomial (a : Fin d → Pair) (x : Fin d → Option Pair) (k : Vec) :
    (∏ j, (k (mono a x j) : ℂ)) =
      ∏ i, (k (selection (a i) (x i)).1 : ℂ) * (k (selection (a i) (x i)).2 : ℂ) := by
  rw [← (finProdFinEquiv (m:=2) (n:=d)).prod_comp (fun j => (k (mono a x j) : ℂ)),
    Fintype.prod_prod_type,Fin.prod_univ_two,Finset.prod_mul_distrib]
  simp [mono]

theorem polynomial (P : Params) (a : Fin d → Pair) (k : Vec) :
    counter P a k = ∑ x : Fin d → Option Pair,
      (∏ i, co P (a i) (x i)) * ∏ j, (k (mono a x j) : ℂ) := by
  unfold counter
  simp_rw [ct_sum P (a _) k]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [monomial,Finset.prod_mul_distrib]

end
end QED.ChainPilot.Spectral
end
