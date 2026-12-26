/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RayVertex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A two-estimate charge test for arbitrary electron and vertex functions
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded QED.Numerical.Level
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
open QED.ChainProof.SetCLink QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration

namespace QED.OrderNine.Campaign.Source.Reduction
noncomputable section

open VertexReduction


variable {nf na N k l : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction nf na κ} {g : Grading κ}


namespace Lines

open Matrix QED.Dirac QED.Numerical.Level.Ward QED.GradedProof.GEx2

abbrev Vector := Fin 4 → ℂ

def line (F : Electron) (p r : Momentum) (u w : Vector) : Family :=
  fun t ε => sand u w (F ε (p + t • r))

def probe (G : Vertex) (p r : Momentum) (u w : Vector) : Family :=
  fun t ε => contract r (fun μ => sand u w (G ε (p + t • r) p μ))

def Criterion (e m : ℝ) (F : Electron) (G : Vertex) : Prop :=
  ∀ p : Vec, Minkowski.dot p p = -m^2 → 0 < p 0 →
    ∀ u w : Vector, slash p *ᵥ u = -((m : ℂ) • u) →
      w ᵥ* slash p = -((m : ℂ) • w) →
        ∀ r : Vec, r = p ∨ Minkowski.dot p r = 0 →
          Tests e (line F p r u w) (probe G p r u w)

variable {F : Electron} {G : Vertex} {d : ℝ × ℝ} {m e : ℝ} {p : Vec} {u w : Vector}

theorem Criterion.add {X : Electron} {Y : Vertex}
    (h : Criterion e m F G) (g : Criterion e m X Y) : Criterion e m (F+X) (G+Y) := by
  intro p hp hp0 u w hu hw r hr
  have he : line (F+X) p r u w = line F p r u w + line X p r u w := by
    funext t ε
    simp only [line,sand,Pi.add_apply,add_mulVec,dotProduct_add]
  have hv : probe (G+Y) p r u w = probe G p r u w + probe Y p r u w := by
    funext t ε
    simp only [probe,contract,sand,Pi.add_apply,add_mulVec,dotProduct_add,mul_add,
      Finset.sum_add_distrib]
  rw [he,hv]
  exact (h p hp hp0 u w hu hw r hr).add (g p hp hp0 u w hu hw r hr)

theorem Criterion.along (h : Criterion e m F G) (hs : S m F d)
    (hm : 0 < m) (hp : Minkowski.dot p p = -m^2) (hp0 : 0 < p 0)
    (hu : slash p *ᵥ u = -((m : ℂ) • u))
    (hw : w ᵥ* slash p = -((m : ℂ) • w))
    (r : Vec) (hr : r = p ∨ Minkowski.dot p r = 0) :
    Tendsto (fun ε => contract r (fun μ => sand u w (G ε p p μ))) (𝓝[>] 0)
      (𝓝 (-((e*d.2:ℝ):ℂ) * contract r (fun μ => sand u w (Dirac.gamma μ)))) := by
  obtain ⟨l,hl,A,B,hlim,_,hd⟩ := hs
  obtain ⟨hrm,hn⟩ := h p hp hp0 u w hu hw r hr
  let g := fun t : ℝ => sand u w (shape A B m (p+t • r))
  have hg : ∀ᶠ t in 𝓝 0, Tendsto (line F p r u w t) (𝓝[>] 0) (𝓝 (g t)) := by
    filter_upwards [ray_near p r hm hp hl] with t ht
    exact sand_lim (A:=fun ε => F ε (p+t • r)) (hlim _ ht) u w
  rw [gamma_contract]
  have h0 : probe G p r u w 0 =
      (fun ε => contract r (fun μ => sand u w (G ε p p μ))) := by funext ε; simp [probe]
  rw [← h0]
  apply hrm.transfer hg hn
  dsimp only [g]
  rcases hr with rfl|ht
  · apply average_deriv
    simp_rw [radial A B hp hu]
    rw [sand,hu,dotProduct_neg,dotProduct_smul,smul_eq_mul]
    convert shell_deriv hd e u w using 1
    push_cast
    ring
  · rw [tangent_spin hm ht hu hw,mul_zero]
    exact tendsto_const_nhds.congr (fun t => (average_even
      (S:=fun t => -(e:ℂ) * sand u w (shape A B m (p+t • r)))
      (fun t => by rw [tangent_even A B hm ht hu hw]) t).symm)

theorem Criterion.value (h : Criterion e m F G) (hs : S m F d) (hm : 0 < m) :
    V m (diag G) (-(e*d.2)) := by
  intro p hp hp0 μ u w hu hw
  let c := Minkowski.dot p (axis μ)/m^2
  have hc : Minkowski.dot p (axis μ + c • p) = 0 := by
    have hl : Minkowski.dot p (axis μ+c • p) = Minkowski.dot p (axis μ) + c*Minkowski.dot p p := by
      simp only [Minkowski.dot_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hl,hp]
    unfold c
    field_simp
    ring
  have ht := h.along hs hm hp hp0 hu hw _ (.inr hc)
  have hr := h.along hs hm hp hp0 hu hw p (.inl rfl)
  have hl := ht.sub (hr.const_mul (c:ℂ))
  simp only [contract_add,contract_axis,add_sub_cancel_right] at hl
  have he : ∀ x y : ℂ, -((e*d.2:ℝ):ℂ)*(x+c*y) - c*(-((e*d.2:ℝ):ℂ)*y) =
      ((-(e*d.2):ℝ):ℂ)*x := by intro x y;push_cast;ring
  rw [he] at hl
  exact hl

end Lines
end
end QED.OrderNine.Campaign.Source.Reduction
end
