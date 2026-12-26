/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopeWick
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform denominators for the Gaussian recurrence
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open QED.ChainProof.SetDWard QED.Integration.LoopParam Matrix
open QED.Integration.LoopWick QED.ChainProof.SetDModel MvPolynomial MeasureTheory
namespace QFT.Slopes
noncomputable section

variable {n L d r : ℕ} {a : Rows n L} {p : External n} {M : Weights n} {q : External n}
variable {x : Point n} {f g : Point n → ℂ}

structure Regular (a : Rows n L) (p : External n) (M : Weights n) : Prop where
  valid : Valid a p M
  pd : ∀ x ∈ inside n, (A a x).PosDef
  pos : ∀ x ∈ inside n, 0 < v a p M x

abbrev MomentForm (a : Rows n L) (p : External n) (M : Weights n) (d r : ℕ)
    (f : Point n → ℂ) :=
  Numerator ((d+r)*L) (den a p M d r) f

def moment (a : Rows n L) (p : External n) (M : Weights n) (q : External n)
    (r : ℕ) (P : Poly L) (x : Point n) : ℂ :=
  wickIntegral (A a x) (v a p M x : ℂ) (2*L+r) (trans (loopParamShift a q x) P)

variable (h : Regular a p M)

theorem MomentForm.zero (a : Rows n L) (p : External n) (M : Weights n) (d r : ℕ) :
    MomentForm a p M d r (fun _ => 0) := by
  simp only [MomentForm,Numerator,zero_mul]
  exact Form.zero _ _

theorem MomentForm.congr (hf : MomentForm a p M d r f) (hh : ∀ x ∈ inside n, f x = g x) :
    MomentForm a p M d r g :=
  Form.congr hf fun x hx => by simp only [hh x hx]

theorem MomentForm.left (hf : MomentForm a p M d r f) (c : ℂ) :
    MomentForm a p M d r (fun x => c * f x) := Numerator.left hf c

theorem MomentForm.sub (hf : MomentForm a p M d r f) (hg : MomentForm a p M d r g) :
    MomentForm a p M d r (fun x => f x - g x) := by
  simpa only [MomentForm,Numerator,sub_mul] using Form.sub hf hg

theorem MomentForm.sum {ι : Type} (s : Finset ι) {u : ι → Point n → ℂ}
    (hu : ∀ i ∈ s, MomentForm a p M d r (u i)) :
    MomentForm a p M d r (fun x => ∑ i ∈ s, u i x) := Numerator.sum s hu

include h

theorem MomentForm.shift (hf : MomentForm a p M d r f) (q : External n) (i : Index L) :
    MomentForm a p M (d+1) r (fun x => slot (loopParamShift a q x) i * f x) := by
  have hm := Form.mul (translated a h.valid.U.pos q i) hf
  rw [show L + (d+r)*L = (d+1+r)*L by ring] at hm
  refine hm.congr fun x _ => ?_
  simp only [den,slot,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem MomentForm.pair (hf : MomentForm a p M d r f) (i j : Index L) :
    MomentForm a p M (d+2) (r+1) (fun x => wickCovContraction (A a x) i j * f x) := by
  have hm := Form.mul (Form.mul (Form.mul (cof a h.valid.U.pos j.1 i.1)
    h.valid.U.poly) h.valid.F.poly) hf
  have he : L-1+L+(L+1)+(d+r)*L = (d+2+(r+1))*L := by
    have ht := i.1.isLt
    rw [Nat.add_mul,Nat.add_mul]
    ring_nf
    omega
  rw [he] at hm
  refine (hm.right ((QED.Minkowski.metric j.2 i.2 : ℝ):ℂ)).congr fun x _ => ?_
  simp only [den,wickCovContraction,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

def factor (L r : ℕ) := (Real.pi : ℂ) ^ (2*L) *
  (Complex.Gamma ((↑(2*L+r : ℕ):ℂ)-2*L) / Complex.Gamma (↑(2*L+r : ℕ):ℂ))

theorem scalar (q : External n) (d : ℕ) (hr : 0 < r) (c : ℂ) :
    MomentForm a p M d r (moment a p M q r (C c)) := by
  have ht := (Form.pow h.valid.U.poly (d+r)).left (c*factor L r)
  refine ht.congr fun x hx => ?_
  have hu : (u a x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.valid.U.pos _ hx).ne'
  have hv : (v a p M x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.pos _ hx).ne'
  dsimp only [moment]
  rw [trans_C,sdModel_wickIntegral_C_of_pos (h.pd _ hx) (h.pos _ hx) (by omega),
    sdModelWickScalar, show (A a x).det = u a x by rfl,
    show (2:ℂ)*L - ↑(2*L+r : ℕ) = -(r:ℂ) by push_cast;ring,
    Complex.cpow_neg,Complex.cpow_natCast]
  simp only [den,second,factor,Complex.ofReal_pow,Complex.ofReal_mul]
  rw [mul_pow, pow_add, pow_add]
  field_simp

end
end QFT.Slopes
end
