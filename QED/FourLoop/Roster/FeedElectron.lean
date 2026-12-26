/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.FeedTests
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Taking sums preserves the on-shell derivative as well as the limit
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


open QED.GradedProof.GEx2

variable {m : ℝ} {f g : Electron} {a b : ℝ × ℝ}

theorem S.add (hm : 0 < m) (h : S m f a) (k : S m g b) : S m (f+g) (a+b) := by
  obtain ⟨r,hr,A,B,hlim,hv,hd⟩ := h
  obtain ⟨t,ht,X,Y,klim,kv,kd⟩ := k
  refine ⟨min r t,lt_min hr ht,A+X,B+Y,?_,?_,?_⟩
  · intro p hp i j
    have le1 : -(m+r)^2 ≤ -(m+min r t)^2 :=
      neg_le_neg (pow_le_pow_left₀ (by have : 0 < min r t := lt_min hr ht; positivity)
        (by gcongr; exact min_le_left _ _) 2)
    have le2 : -(m+t)^2 ≤ -(m+min r t)^2 :=
      neg_le_neg (pow_le_pow_left₀ (by have : 0 < min r t := lt_min hr ht; positivity)
        (by gcongr; exact min_le_right _ _) 2)
    simp only [Pi.add_apply,Matrix.add_apply]
    convert (hlim p (le1.trans_lt hp) i j).add (klim p (le2.trans_lt hp) i j) using 2
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  · simp only [Pi.add_apply,Prod.fst_add,Complex.ofReal_add,← hv,← kv]
    ring
  · have he : shellFun (A+X) (B+Y) m = shellFun A B m + shellFun X Y m := by
      funext z
      simp only [shellFun,Pi.add_apply]
      ring
    rw [he,Prod.snd_add,Complex.ofReal_add]
    exact hd.add kd

theorem S.scale (c : ℝ) (h : S m f a) : S m (c • f) (c • a) := by
  obtain ⟨r,hr,A,B,hlim,hv,hd⟩ := h
  refine ⟨r,hr,(c:ℂ) • A,(c:ℂ) • B,?_,?_,?_⟩
  · intro p hp i j
    simp only [Pi.smul_apply,Matrix.smul_apply,Complex.real_smul]
    convert (hlim p hp i j).const_mul (c:ℂ) using 2
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  · simp only [Pi.smul_apply,Prod.smul_fst,smul_eq_mul,Complex.ofReal_mul,← hv]
    ring
  · have he : shellFun ((c:ℂ) • A) ((c:ℂ) • B) m = fun z => (c:ℂ) * shellFun A B m z := by
      funext z
      simp only [shellFun,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he,Prod.smul_snd,smul_eq_mul,Complex.ofReal_mul]
    exact hd.const_mul _

def self (hm : 0 < m) : Test Electron (ℝ × ℝ) where
  holds := S m
  add := S.add hm
  scale := fun c _ _ h => S.scale c h

end
end QED.OrderNine.Campaign.Source.Reduction
end
