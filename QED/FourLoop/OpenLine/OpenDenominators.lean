/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenNumerator

/-!
# Twenty-four denominator factors for an open graph after the spin projection
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop.Insertion (photonScalar)
open Families OpenPilot OpenPilot.Examples
variable {R : RepC 9} {a : Index}
open SetEFixed (VertexFun EntryLim)
open JointIntegralInvariance (matrixAct matrixAct_apply)
open QED.Integration.LoopParam (pvL)

abbrev Label := (Fin 8 × Fin 2) ⊕ (Fin 4 × Fin 2)
def idx : Label ≃ Fin (23+1) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
def en (i : Fin 8) (b : Fin 2) := idx (.inl (i,b))
def ph (c : Fin 4) (b : Fin 2) := idx (.inr (c,b))

namespace Index
variable (a : Index) (g u : ℝ)

def system : ProjLines 4 (Fin (23+1)) where
  row x := Sum.elim (fun i => a.bit i.1.rev) (fun j c => if c = j.1 then 1 else 0) (idx.symm x)
  q x := Sum.elim (fun _ => restU) 0 (idx.symm x)
  c := 0
  M x := Sum.elim (fun _ => 1) (fun j => if j.2 = 0 then g else u) (idx.symm x)

theorem span (y : Fin 4 → ℝ)
    (hy : ∀ i, ∑ s, ((a.system g u).row i s:ℝ) * y s = 0) : y = 0 := by
  funext j
  simpa [ph,system] using hy (ph j 0)

theorem sys_e (x : Fin 4 → Vec) (i : Fin 8) (b : Fin 2) :
    (a.system g u).den 0 0 0 (fun s => cx (x s)) (en i b) = a.den x i := by
  have he : (a.system g u).qx 0 0 (fun s => cx (x s)) (en i b) = a.v x i := by
    funext μ
    simp [ProjLines.qx,system,en,v,q,shift,cx,Finset.sum_apply,add_comm]
  rw [ProjLines.den,he]
  simp [den,system,en]

theorem sys_p (x : Fin 4 → Vec) (j : Fin 4) (b : Fin 2) :
    (a.system g u).den 0 0 0 (fun s => cx (x s)) (ph j b) =
      dotV (cx (x j)) (cx (x j)) + ((if b = 0 then g else u:ℝ):ℂ)^2 := by
  have he : (a.system g u).qx 0 0 (fun s => cx (x s)) (ph j b) = cx (x j) := by
    funext μ
    simp [ProjLines.qx,system,ph]
  rw [ProjLines.den,he]
  simp [system,ph]

def Pfull : MvPolynomial (Fin 4 × Lor) ℂ :=
  MvPolynomial.C (((u:ℂ)^2 - (g:ℂ)^2)^4) * a.P

theorem full_degree : (a.Pfull g u).totalDegree + 4 * 4 < 2 * (23+1) := by
  have h : (a.Pfull g u).totalDegree ≤ 24 :=
    (MvPolynomial.totalDegree_mul ..).trans (by rw [MvPolynomial.totalDegree_C,zero_add]; exact a.degree)
  omega

end Index

def rescale (Q : Params) := {Q with m:=1,mγ:=Q.mγ/Q.m,Λ:=Q.Λ/Q.m}

theorem rescale_safe {Q : Params} {β : Fin L → ℝ}
    (h : Safe Q (fun j => Q.m * β j)) : Safe (rescale Q) β := by
  refine ⟨zero_lt_one,fun j => neg_of_mul_neg_right (h.down j) h.mass.le,fun j => ?_,
    fun j => ?_,?_⟩
  · rw [rescale]
    exact (lt_div_iff₀ h.mass).mpr (by simpa only [neg_mul,mul_comm (β j)] using h.low j)
  · rw [rescale]
    exact (lt_div_iff₀ h.mass).mpr (by simpa only [neg_mul,mul_comm (β j)] using h.high j)
  · have ht := h.total
    rw [← Finset.mul_sum] at ht
    apply lt_of_mul_lt_mul_left _ h.mass.le
    simpa [rescale] using ht

theorem Match.sys_gap (m : Match R a) {Q : Params} {β : Fin 4 → ℝ}
    (h : Safe Q (fun j => Q.m * β j)) : (a.system (Q.mγ/Q.m) (Q.Λ/Q.m)).Gap β := by
  have hg := m.std.open_gap m.labels m.data (rescale Q) a.side rfl (rescale_safe h)
  intro i
  obtain ⟨⟨j,b⟩|⟨c,b⟩,rfl⟩ := idx.surjective i
  · simpa [ProjLines.off,projLines,m.el_row,Index.system,rescale,restMomentum,restU] using
      hg (.inl j)
  · have hp (k : Fin 4) : row m.labels (.inr (m.data.phot c)) k =
        if k=c then 1 else 0 := photon_row m.labels c k
    simpa [ProjLines.off,projLines,hp,Index.system,rescale] using hg (.inr (c,decide (b ≠ 0)))

end
end QED.OpenCatalogue.Routing
end
