/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixContact

/-!
# Differentiability at all simultaneous tilts in the rectangle
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

open QED.TwoLoop QED.ChainProof.SetANest KS Dispersion
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

open QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
open QED.TwoLoop.Bridge
open Energy (Mom arg rotate)
noncomputable section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


def Diff (F : Clegs d) : Prop :=
  ∀ {u : ℝ} {z : ℂ}, z ∈ rotRect u → ∀ (k : Vec) (q : Fin d → Vec),
    DifferentiableAt ℂ (Function.uncurry F) (tilt z k,tilt z ∘ q)

theorem Diff.scale {F : Clegs d} (h : Diff F) (c : ℂ) :
    Diff (fun k q => c * F k q) := by
  intro u z hz k q
  exact (h hz k q).const_mul c

section Factor
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}

theorem pair_diff {k : E → Mom} (hk : DifferentiableAt ℂ k x)
    (hn : NZ P.ε (k x)) (m : ℝ) (a : Id) :
    DifferentiableAt ℂ (fun y => pairC P m a (k y)) x :=
  (differentiableAt_const (gamma a)).mul (differentiableAt_epC m P.ε hk (hn m))

theorem extra_diff {k : E → Mom} (hk : DifferentiableAt ℂ k x)
    (hn : NZ P.ε (k x)) (m : ℝ) (c : Extra) :
    DifferentiableAt ℂ (fun y => extraC P m (k y) c) x := by
  rcases c with _|⟨a,b⟩
  · exact differentiableAt_const _
  · unfold extraC kinC
    exact (((differentiableAt_const (a:ℂ)).smul (differentiableAt_slashC hk)).add
      (differentiableAt_const (((b*m:ℝ):ℂ) • (1:Mat)))).mul (differentiableAt_epC m P.ε hk (hn m))

theorem pv_diff {f : E → ℝ → ℂ} (P : Params)
    (h : ∀ m, DifferentiableAt ℂ (fun y => f y m) x) :
    DifferentiableAt ℂ (fun y => pv P (f y)) x := by
  unfold pv
  exact DifferentiableAt.fun_sum fun i _ => (h (P.mass i)).const_mul _

theorem two_diff {l r : E → Mom} (hl : DifferentiableAt ℂ l x)
    (hr : DifferentiableAt ℂ r x) (nl : NZ P.ε (l x)) (nr : NZ P.ε (r x))
    (a : Duo) (c : Extra) :
    DifferentiableAt ℂ (fun y => twoC P a c (l y) (r y)) x := by
  unfold twoC
  apply pv_diff
  exact fun m => differentiableAt_trace (((pair_diff hl nl m _).mul
    (pair_diff hr nr m _)).mul (extra_diff hr nr m _))

theorem four_diff {k : E → Mom} {L : E → Id → Mom} (hk : DifferentiableAt ℂ k x)
    (hl : ∀ i, DifferentiableAt ℂ (fun y => L y i) x) (hn : NZ P.ε (k x))
    (hL : ∀ i, NZ P.ε (L x i)) (a : Id → Id → Id → Id) :
    DifferentiableAt ℂ (fun y => fourC P a (L y) (k y)) x := by
  unfold fourC
  refine DifferentiableAt.fun_sum fun u _ => DifferentiableAt.fun_sum fun v _ =>
    (differentiableAt_phC P.mγ P.Λ _ hk hn _ _).mul ?_
  apply pv_diff
  intro m
  have h (i : Id) := pair_diff (hl i) (hL i) m (a u v i)
  exact differentiableAt_trace ((((h 0).mul (h 1)).mul (h 2)).mul (h 3))

end Factor

theorem contact_diff (P : Params) (D : Ct) (g : ℕ) (a : Duo) :
    Diff (contactC P D g a) := by
  intro u z hz k q
  unfold Function.uncurry contactC dotC
  fun_prop

theorem one_diff (he : 0 < P.ε) (a : Duo) (c : Extra) (s : Bool) :
    Diff (oneC P a c s) := by
  intro u z hz k q
  unfold Function.uncurry oneC
  apply two_diff
  · cases s <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  · fun_prop
  · cases s
    · simpa only [sub_eq_add_neg,tilt_add,tilt_neg,Bool.false_eq_true,↓reduceIte,Function.comp_apply] using tilt_nonzero hz he (q 0-k)
    · exact (tilt_add z (q 0) k) ▸ tilt_nonzero hz he (q 0+k)
  · exact tilt_nonzero hz he (q 0)

theorem double_diff (he : 0 < P.ε) (T : Diagram) (a : Duo) :
    Diff (T.doubleC P a) := by
  intro u z hz k q
  unfold Function.uncurry Diagram.doubleC
  apply four_diff
  · cases T <;> unfold Diagram.photon Diagram.shift <;> fun_prop
  · intro i
    cases T <;> fin_cases i <;> simp [Diagram.points] <;> fun_prop
  · have e : T.photon (tilt z k) (tilt z ∘ q) = tilt z (T.photon k q) := by
      cases T <;> simp [Diagram.photon,Diagram.shift,tilt_sub]
    rw [e]
    exact tilt_nonzero hz he _
  · intro i
    have e : T.points (tilt z k) (tilt z ∘ q) i = tilt z (T.points k q i) := by
      cases T <;> fin_cases i <;> simp [Diagram.points,tilt_add,tilt_sub]
    rw [e]
    exact tilt_nonzero hz he _

end

end QED.ChainPilot.Mixed
end
