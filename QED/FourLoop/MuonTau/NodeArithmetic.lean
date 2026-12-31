module

public import QED.Numerics.Interval
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FinCases

/-! # Interval arithmetic for projected trapezoid summands -/

@[expose] public section

open QED.Numerics

namespace QED.FourLoop.MuonTau

/-- The nonzero group and species columns in table order. -/
inductive Row where
  | IaMuon | IaTau | IaMixed | IbMuon | IbTau | IbMixed | IIaMuon | IIaTau
  | IIcMuon | IIcTau | IIcMixed
  deriving DecidableEq

/-- All the nonzero columns, in order. -/
def Row.all : List Row := [.IaMuon, .IaTau, .IaMixed, .IbMuon, .IbTau, .IbMixed,
  .IIaMuon, .IIaTau, .IIcMuon, .IIcTau, .IIcMixed]

/-- The two insertions for each species, the photon weight, the vertex weight,
and the quadrature weight at a photon node. -/
structure PhotonNode (A : Type) where
  w : A
  dx : A
  lam : A
  p : A
  q : A
  m : A
  b : A
  t : A
  c : A

/-- The expanded sum for one column, including the quadrature weight. -/
def rowValue {A : Type} [Add A] [Mul A] [OfNat A 2] [OfNat A 3]
    (r : Row) (n : PhotonNode A) : A :=
  match r with
  | .IaMuon => n.dx * n.w * n.m * (3 * n.p * n.p + 3 * n.p * n.m + n.m * n.m)
  | .IaTau => n.dx * n.w * n.t * (3 * n.p * n.p + 3 * n.p * n.t + n.t * n.t)
  | .IaMixed => n.dx * 3 * n.w * n.m * n.t * (2 * n.p + n.m + n.t)
  | .IbMuon => n.dx * 2 * n.w * (n.p * n.b + n.m * n.q + n.m * n.b)
  | .IbTau => n.dx * 2 * n.w * (n.p * n.c + n.t * n.q + n.t * n.c)
  | .IbMixed => n.dx * 2 * n.w * (n.m * n.c + n.t * n.b)
  | .IIaMuon => n.dx * n.lam * n.b
  | .IIaTau => n.dx * n.lam * n.c
  | .IIcMuon => n.dx * n.lam * n.m * (2 * n.p + n.m)
  | .IIcTau => n.dx * n.lam * n.t * (2 * n.p + n.t)
  | .IIcMixed => n.dx * 2 * n.lam * n.m * n.t

/-- Fixed-point scale used for the node arithmetic. -/
def nodeScale : ℕ := 2 ^ 256

instance : NeZero nodeScale := ⟨by decide⟩

abbrev NodeInterval := Interval nodeScale

/-- Construct an interval from scaled integer endpoints. -/
def nodeInterval (lo hi : ℤ) : NodeInterval := ⟨lo, hi, true⟩

/-- Componentwise enclosure of a real photon node. -/
structure PhotonNode.Contains (I : PhotonNode NodeInterval) (n : PhotonNode ℝ) : Prop where
  w : n.w ∈ I.w
  dx : n.dx ∈ I.dx
  lam : n.lam ∈ I.lam
  p : n.p ∈ I.p
  q : n.q ∈ I.q
  m : n.m ∈ I.m
  b : n.b ∈ I.b
  t : n.t ∈ I.t
  c : n.c ∈ I.c

/-- Evaluating a projected summand with interval operations encloses the real summand. -/
theorem rowValue_mem {I : PhotonNode NodeInterval} {n : PhotonNode ℝ}
    (h : I.Contains n) (r : Row) : rowValue r n ∈ rowValue r I := by
  obtain ⟨hw, hdx, hlam, hp, hq, hm, hb, ht, hc⟩ := h
  cases r <;> simp only [rowValue] <;> interval_mem

/-- Sum the enclosures at consecutive nodes. -/
def sumRow (r : Row) : List (PhotonNode NodeInterval) → NodeInterval
  | [] => 0
  | n :: ns => rowValue r n + sumRow r ns

/-- Sum the corresponding real values. -/
def sumRealRow (r : Row) : List (PhotonNode ℝ) → ℝ
  | [] => 0
  | n :: ns => rowValue r n + sumRealRow r ns

/-- The sum of the interval summands encloses the real sum whenever all its nodes are enclosed. -/
theorem sumRow_mem (r : Row) {I : List (PhotonNode NodeInterval)} {n : List (PhotonNode ℝ)}
    (h : List.Forall₂ PhotonNode.Contains I n) : sumRealRow r n ∈ sumRow r I := by
  induction h with
  | nil => exact Interval.mem_zero
  | cons h _ ih => exact Interval.mem_add (rowValue_mem h r) ih

/-- Compute the eleven row sums for a block of nodes. -/
def rowSums (ns : List (PhotonNode NodeInterval)) : List NodeInterval :=
  Row.all.map fun r => sumRow r ns

/-- The exact integer endpoints and validity flag of an enclosure. -/
def intervalTriple (I : NodeInterval) : ℤ × ℤ × Bool := (I.lo, I.hi, I.ok)

/-- Sum the block enclosures without forming a single long list. -/
def sumBlocks (r : Row) : List (List (PhotonNode NodeInterval)) → NodeInterval
  | [] => 0
  | ns :: nss => sumRow r ns + sumBlocks r nss

end QED.FourLoop.MuonTau
end
