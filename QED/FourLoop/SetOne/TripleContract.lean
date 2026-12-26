/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.TripleTensor

/-!
# From a sum over six insertion indices to the effective photon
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

abbrev Index := Fin 4
abbrev Pair := Index × Index
abbrev Assign := Fin 3 → Pair

def wiring : (Index × Index × Index × Index × Index × Index) ≃ Assign where
  toFun x := ![(x.1,x.2.2.2.2.1), (x.2.2.2.2.2,x.2.2.1), (x.2.2.2.1,x.2.1)]
  invFun w := ((w 0).1,(w 2).2,(w 1).2,(w 2).1,(w 0).2,(w 1).1)
  left_inv _ := rfl
  right_inv w := by funext i; fin_cases i <;> rfl

def strand (D : Tensor) (u v : Index) (a : Assign) :=
  D u (a 0).1 * D (a 0).2 (a 1).1 * D (a 1).2 (a 2).1 * D v (a 2).2

def boundTensor (D : Tensor) (T : Fin 3 → Tensor) (u v : Index) :=
  ∑ a : Assign, strand D u v a * ∏ i, T i (a i).1 (a i).2

theorem bound_eq (D : Tensor) (T : Fin 3 → Tensor) (u v : Index) :
    boundTensor D T u v = sandwich D (join D (join D (T 0) (T 1)) (T 2)) u v := by
  unfold boundTensor
  rw [← wiring.sum_comp]
  have hw (x) : wiring x = ![(x.1,x.2.2.2.2.1),(x.2.2.2.2.2,x.2.2.1),(x.2.2.2.1,x.2.1)] := rfl
  have he (a b : Pair) : Matrix.vecHead (Matrix.vecTail ![a,b]) = b := rfl
  simp only [Fintype.sum_prod_type, hw, strand,Fin.prod_univ_three,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,he,sandwich,join,
    Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

def closed (P : Params) (ε : ℝ) (k : Vec) (l : Fin 3) : Tensor :=
  if l = 0 then HCBB.bbT P ε k else photonCtFactor P.δ₃ k

def insertions (P : Params) (w : Word) (ε : ℝ) (k : Vec) (i : Fin 3) (x y : Index) :=
  1/I * closed P ε k (w i) x y

variable {P : Params} (hp : ChainAdmissible P) (w : Word) {ε : ℝ}

theorem insertion_eq (hε : 0 < ε) (k : Vec) (i : Fin 3) :
    insertions P w ε k i =
    vpT (A hp (w i) ε (Minkowski.dot k k)) (E hp (w i) ε (Minkowski.dot k k)) k := by
  funext x y
  unfold insertions closed A E
  split
  · simp only [polar_at hp hε,remainder_at hp hε]
    simp only [HCBB.bbT,vpT,HCBB.bbA,HCBB.bbB]
    have hi := Complex.I_ne_zero
    field_simp
  simp only [photonCtFactor,vpT,ofReal_mul, zero_mul,add_zero]
  have hi := Complex.I_ne_zero
  field_simp

theorem to_photon (hε : 0 < ε) (k : Vec) (u v : Index) :
    boundTensor (prop P ε k) (insertions P w ε k) u v =
      photon P (metricF hp w) (longitudinal hp w) ε k u v := by
  rw [bound_eq,insertion_eq hp w hε k 0,insertion_eq hp w hε k 1,
    insertion_eq hp w hε k 2,triple_merge]
  simp only [photon,metricF,longitudinal]
  ring

theorem even (P : Params) (ε : ℝ) (w : Word) (k : Vec) :
    boundTensor (prop P ε (-k)) (insertions P w ε (-k)) =
      boundTensor (prop P ε k) (insertions P w ε k) := by
  have ht : insertions P w ε (-k) = insertions P w ε k := by
    funext i x y
    unfold insertions closed
    split
    · rw [HCBB.bbT_neg]
    rw [photonCtFactor_neg]
  have hd : prop P ε (-k) = prop P ε k := by
    funext u v
    exact photonPropagator_neg' ..
  rw [ht,hd]

def line (P : Params) (w : Word) (p' p : Vec) (ε : ℝ) (k : Vec) (μ i j : Index) : ℂ :=
  ∑ u, ∑ v, ∑ a : Assign,
    kap P.e * ((gamma v * electronPropagator P.m ε (p'-k) * gamma μ *
      electronPropagator P.m ε (p-k) * gamma u) i j) * strand (prop P ε k) u v a *
      ∏ n, insertions P w ε k n (a n).1 (a n).2

def singly (P : Params) (w : Word) (p' p : Vec) (ε : ℝ) : VM :=
  fun μ => Matrix.of fun i j => (1/I) * energyFirstIntegral fun k => line P w p' p ε k μ i j

theorem to_entry (hε : 0 < ε) (p' p k : Vec) (μ i j : Index) :
    line P w p' p ε k μ i j =
      entry P (metricF hp w) (longitudinal hp w) p' p ε (-k) μ i j := by
  have he : photon P (metricF hp w) (longitudinal hp w) ε (-k) =
      boundTensor (prop P ε k) (insertions P w ε k) :=
    (funext fun u => funext fun v => (to_photon hp w hε (-k) u v).symm).trans (even P ε w k)
  unfold entry
  rw [he]
  simp only [vertexChain,line,kap,boundTensor,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum,sub_eq_add_neg]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem to_integrated (hε : 0 < ε) (p' p : Vec) :
    singly P w p' p ε = integrated P (metricF hp w) (longitudinal hp w) p' p ε := by
  funext μ
  ext i j
  simp only [singly,integrated,Matrix.of_apply,to_entry hp w hε]
  rw [energyFirstIntegral_neg_eq_self
    (fun k => entry P (metricF hp w) (longitudinal hp w) p' p ε k μ i j)]

end
end QED.ChainPilot.Spectral
end
