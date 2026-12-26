/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.DispInsert

/-!
# The two-point tensor before the outer photon propagators

A spectrum counts irreducible insertions. Each gap contributes one
photon propagator. Scalar multiplication, addition, and attaching a
one-loop insertion on either side preserve the representation.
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


abbrev Current := ℝ → Vec → Tensor

def gap (P : Params) (n : ℕ) (U : Pair (floor P) n) : Current := fun ε k u v =>
  photonScalar P.mγ P.Λ ε k ^ (n-1) * U.tensor ε k u v

def HasSpectrum (P : Params) (n : ℕ) (B : Current) : Prop :=
  ∃ U : Pair (floor P) n, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k, B ε k = gap P n U ε k

def Attach (P : Params) (T V : Current) : Current :=
  fun ε k => Spectral.join (prop P ε k) (T ε k) (V ε k)

def Simple (P : Params) (T : Current) : Prop :=
  ∃ A B : Scalar, Built P.m 1 A ∧ Built P.m 1 B ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k : Vec,
      T ε k = vpT (A ε (Minkowski.dot k k)) (B ε (Minkowski.dot k k)) k

variable {P : Params} {n : ℕ} {T V : Current}

theorem HasSpectrum.add (h : HasSpectrum P n T) (g : HasSpectrum P n V) :
    HasSpectrum P n (T + V) := by
  obtain ⟨U,hU⟩ := h
  obtain ⟨W,hW⟩ := g
  refine ⟨U.add W,fun ε hε h1 k => ?_⟩
  funext u v
  simp only [Pi.add_apply,hU ε hε h1,hW ε hε h1,gap,Pair.add_tensor,mul_add]

theorem HasSpectrum.attach (hp : Positive P) (hn : 1 ≤ n)
    (h : HasSpectrum P n T) (g : Simple P V) :
    HasSpectrum P (n+1) (Attach P T V) ∧ HasSpectrum P (n+1) (Attach P V T) := by
  obtain ⟨U,hU⟩ := h
  obtain ⟨A,B,ha,hb,hV⟩ := g
  have hf : floor P ≤ P.m := min_le_left _ _
  let W := U.insert (P:=P) hp.lo hf hn ha hb
  have hx (ε : ℝ) (k : Vec) (u v : Fin 4) :=
    U.insert_tensor (P:=P) hp.lo hf hn ha hb ε k u v
  have he (ε : ℝ) (k : Vec) (u v : Fin 4) :
      gap P (n+1) W ε k u v = photonScalar P.mγ P.Λ ε k ^ (n-1) *
        (photonScalar P.mγ P.Λ ε k * W.tensor ε k u v) := by
    rw [gap,← mul_assoc,← pow_succ, Nat.sub_add_cancel hn,Nat.add_sub_cancel]
  refine ⟨⟨W,fun ε hε h1 k => ?_⟩,⟨W,fun ε hε h1 k => ?_⟩⟩
  · funext u v
    rw [Attach,hU ε hε h1,hV ε hε h1,he]
    change _ = _ * (photonScalar _ _ _ _ * (U.insert (P:=P) hp.lo hf hn ha hb).tensor ε k u v)
    rw [← (hx ε k u v).1]
    simp only [Spectral.join,gap,Finset.mul_sum,mul_assoc]
  · funext u v
    rw [Attach,hU ε hε h1,hV ε hε h1,he]
    change _ = _ * (photonScalar _ _ _ _ * (U.insert (P:=P) hp.lo hf hn ha hb).tensor ε k u v)
    rw [← (hx ε k u v).2]
    simp only [Spectral.join,gap,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def dressed (P : Params) (T : Current) : Current := fun ε k =>
  sandwich (prop P ε k) (T ε k)

theorem dressed_gap (P : Params) (hn : 1 ≤ n) (U : Pair (floor P) n)
    (ε : ℝ) (k : Vec) : dressed P (gap P n U) ε k = photon P n U.F U.G ε k := by
  funext u v
  let s := Minkowski.dot k k
  let c := photonScalar P.mγ P.Λ ε k
  let D := prop P ε k
  let A := U.G ε s
  let B := U.F ε s - (s:ℂ)*A
  have ht := sandwich_vpT P.mγ P.Λ ε A B k u v
  simp only [photonPropagator_neg'] at ht
  have he : n+1 = (n-1)+2 := by omega
  calc
    _ = c^(n-1) * (∑ i, ∑ j, D u i * vpT A B k i j * D v j) := by
      simp only [dressed,sandwich,gap,Pair.tensor,Finset.mul_sum,c,D,A,B,s]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      unfold D prop
      rw [ht,photon,he,pow_add]
      unfold A B s c Spectral.lower
      ring
end
end QED.ChainPilot.Dispersion
end
