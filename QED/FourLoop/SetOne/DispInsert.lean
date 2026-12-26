/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.DispResult

/-!
# Insertion of a one-loop polarization into a spectral tensor

The metric coefficient F and the coefficient G in F g − G k k
obey closed degree bounds. The second one-loop coefficient B includes
the prescription correction, so transversality is unnecessary at
positive prescription.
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
open QED.ChainProof.SetASpec QED.Integration.Feynman QED.ChainPilot.Spectral
namespace QED.ChainPilot.Dispersion
noncomputable section


structure Pair (m : ℝ) (n : ℕ) where
  F : Scalar
  G : Scalar
  metric : Series m (2*n) F
  longitudinal : Series m (2*n-1) G

variable {m : ℝ} {n : ℕ} {A B : Scalar} {P : Params}

def combineF (F A B : Scalar) : Scalar :=
  fun ε s => F ε s * ((s:ℂ) * A ε s + B ε s)

def combineG (F G A B : Scalar) : Scalar :=
  fun ε s => F ε s * A ε s + G ε s * B ε s

def Pair.insert (hm : 0 < m) (h : m ≤ P.m) (hn : 1 ≤ n) (U : Pair m n)
    (ha : Built P.m 1 A) (hb : Built P.m 1 B) : Pair m (n+1) where
  F := combineF U.F A B
  G := combineG U.F U.G A B
  metric := by
    have h1 := (U.metric.bubble hm h ha).shift
    have h2 := (U.metric.bubble hm h hb).mono (show 2*n+1 ≤ 2*n+2 by omega)
    convert h1.add h2 using 1
    funext ε s
    unfold combineF
    ring
  longitudinal := by
    have h1 := (U.metric.bubble hm h ha).mono (show 2*n+1 ≤ 2*(n+1)-1 by omega)
    have h2 := (U.longitudinal.bubble hm h hb).mono (show 2*n-1+1 ≤ 2*(n+1)-1 by omega)
    exact h1.add h2

def Pair.times (U : Pair m n) (c : ℂ) : Pair m n :=
  ⟨fun ε s => c * U.F ε s,fun ε s => c * U.G ε s,U.metric.times c,U.longitudinal.times c⟩

def Pair.add (U V : Pair m n) : Pair m n :=
  ⟨fun ε s => U.F ε s + V.F ε s,fun ε s => U.G ε s + V.G ε s,
    U.metric.add V.metric,U.longitudinal.add V.longitudinal⟩

def Pair.zero (m : ℝ) (n : ℕ) : Pair m n := ⟨_,_,Series.zero,Series.zero⟩

def Pair.tensor (U : Pair m n) (ε : ℝ) (k : Vec) : Tensor :=
  let s := Minkowski.dot k k
  vpT (U.G ε s) (U.F ε s - (s:ℂ) * U.G ε s) k

theorem Pair.tensor_apply (U : Pair m n) (ε : ℝ) (k : Vec) (u v : Fin 4) :
    U.tensor ε k u v =
    U.F ε (Minkowski.dot k k) * (Minkowski.metric u v:ℂ) -
      U.G ε (Minkowski.dot k k) * (k u:ℂ) * (k v:ℂ) := by
  unfold tensor vpT
  push_cast
  ring

theorem Pair.add_tensor (U V : Pair m n) (ε : ℝ) (k : Vec) (u v : Fin 4) :
    (U.add V).tensor ε k u v = U.tensor ε k u v + V.tensor ε k u v := by
  simp only [tensor_apply,add]
  ring

theorem Pair.scale_tensor (U : Pair m n) (c : ℂ) (ε : ℝ) (k : Vec) (u v : Fin 4) :
    (U.times c).tensor ε k u v = c * U.tensor ε k u v := by
  simp only [tensor_apply,times]
  ring

theorem Pair.insert_tensor (hm : 0 < m) (h : m ≤ P.m) (hn : 1 ≤ n) (U : Pair m n)
    (ha : Built P.m 1 A) (hb : Built P.m 1 B) (ε : ℝ) (k : Vec) (u v : Fin 4) :
    let V := vpT (A ε (Minkowski.dot k k)) (B ε (Minkowski.dot k k)) k
    let T := photonScalar P.mγ P.Λ ε k * (U.insert (P:=P) hm h hn ha hb).tensor ε k u v
    Spectral.join (prop P ε k) (U.tensor ε k) V u v = T ∧
      Spectral.join (prop P ε k) V (U.tensor ε k) u v = T := by
  intro V T
  simp only [V,T,tensor,pair_merge,insert,combineF,combineG,mergeA,vpT]
  constructor <;> ring
end
end QED.ChainPilot.Dispersion
end
