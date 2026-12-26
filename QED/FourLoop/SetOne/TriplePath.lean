/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.TripleBridge
public import QED.ChainProof.HCBBAmplitude

/-!
# Incidence and ordering certificates for three insertions

The open-line sites are input, probe and output. Insertion positions here run
from input to output, the reverse of the enumeration witness. Each bubble's
false site faces the input and its true site faces the output. Photons are
numbered from the input. The map for each kind of line is required to be
bijective onto the original Wick type.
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

abbrev Site (n : ℕ) := Fin 3 ⊕ (Fin n × Bool)
abbrev Edge (n : ℕ) := Fin 2 ⊕ (Fin n × Bool)
abbrev Port := Site 3

def start : Fin 4 → Port :=
  ![.inl 0, .inr (1,false), .inr (2,false), .inl 2]
def finish : Fin 4 → Port :=
  ![.inr (0,false), .inr (0,true), .inr (1,true), .inr (2,true)]

def near : Edge n → Site n
  | .inl i => .inl i.succ
  | .inr b => .inr b

def far : Edge n → Site n
  | .inl i => .inl i.castSucc
  | .inr (i,b) => .inr (i,!b)

def useSlot (S : Shape n d) : Site n → Port
  | .inl i => .inl i
  | .inr (i,b) => .inr (S.bubble i,b)

structure Data (C : Contraction 1 1 κ) (n d : ℕ) where
  v : Site n → Wick.FermionVertex κ
  z : Fin d → Fin N
  a : Port → Wick.PhotonSlot κ
  e : Edge n → FermionLine C
  g : Fin 4 → PhotonLine C

variable {X : Data C n d}

def Data.chord (X : Data C n d) : Fin (n+1) → Line C :=
  Fin.cases (.inl (X.e (.inl 0))) fun i => .inl (X.e (.inr (i,true)))

structure Valid (X : Data C n d) (S : Shape n d) : Prop where
  vertices : Function.Bijective (Sum.elim (fun i => (X.v i).1) X.z)
  fermions : Function.Bijective X.v
  slots : Function.Bijective X.a
  electrons : Function.Bijective X.e
  photons : Function.Bijective X.g
  gauge : ∀ i, κ (X.v i).1 = .gauge
  kind : ∀ i, κ (X.z i) = .photonCt
  attach : ∀ i, (X.a (useSlot S i)).1 = (X.v i).1
  attachCt : ∀ i b, (X.a (.inr (S.ct i,b))).1 = X.z i
  src : ∀ j, (X.g j).1 = X.a (start j)
  dst : ∀ j, (X.g j).head = X.a (finish j)
  head : ∀ j, (X.e j).1 = X.v (near j)
  tail : ∀ j, (X.e j).tail = X.v (far j)
  output : C.1.1 (.inl 0) = .inr (X.v (.inl 2))
  input : C.1.1 (.inr (X.v (.inl 0))) = .inl 0
  internal : ∀ j, C.1.1 (.inr (X.v (near j))) = .inr (X.v (far j))
  probe : C.1.2 (.inl 0) = .inr (X.a (.inl 1))
  cycle : ∀ f : Line C, IsChord f ↔ ∃ i, f = X.chord i
  ordered : ∀ i j, (X.chord i).label < (X.chord j).label ↔ i < j

namespace Valid
variable (h : Valid X S)
include h

def sites : Site n ≃ Wick.FermionVertex κ := Equiv.ofBijective _ h.fermions
def ports : Port ≃ Wick.PhotonSlot κ := Equiv.ofBijective _ h.slots
def lines : Edge n ≃ FermionLine C := Equiv.ofBijective _ h.electrons
def photonsEquiv : Fin 4 ≃ PhotonLine C := Equiv.ofBijective _ h.photons

theorem pre_v (s : Site n) : h.sites.symm (X.v s) = s := h.sites.symm_apply_apply s
theorem pre_a (s : Port) : h.ports.symm (X.a s) = s := h.ports.symm_apply_apply s
theorem pre_e (s : Edge n) : h.lines.symm (X.e s) = s := h.lines.symm_apply_apply s
theorem pre_g (s : Fin 4) : h.photonsEquiv.symm (X.g s) = s :=
  h.photonsEquiv.symm_apply_apply s

theorem splits {M : Type} [CommMonoid M] (F : Fin N → M) :
    (∏ v, F v) = (∏ s, F (X.v s).1) * ∏ i, F (X.z i) := by
  rw [← (Equiv.ofBijective _ h.vertices).prod_comp F,Fintype.prod_sum_type]
  rfl

theorem sum_e {M : Type} [AddCommMonoid M] [Fintype (FermionLine C)] (F : FermionLine C → M) :
    (∑ e, F e) = ∑ i, F (X.e i) := (h.lines.sum_comp F).symm

theorem sum_g {M : Type} [AddCommMonoid M] [Fintype (PhotonLine C)] (F : PhotonLine C → M) :
    (∑ g, F g) = ∑ i, F (X.g i) := (h.photonsEquiv.sum_comp F).symm

theorem prod_e {M : Type} [CommMonoid M] [Fintype (FermionLine C)] (F : FermionLine C → M) :
    (∏ e, F e) = ∏ i, F (X.e i) := (h.lines.prod_comp F).symm

theorem prod_g {M : Type} [CommMonoid M] [Fintype (PhotonLine C)] (F : PhotonLine C → M) :
    (∏ g, F g) = ∏ i, F (X.g i) := (h.photonsEquiv.prod_comp F).symm

theorem on_gauge (i : Site n) :
    X.a (useSlot S i) = pg κ (X.v i).1 (by rw [h.gauge]; decide) :=
  ps_eq_of_gauge (h.attach i) (by rw [h.attach]; exact h.gauge i)

end Valid

end Path

end
end QED.ChainPilot.Spectral
end
