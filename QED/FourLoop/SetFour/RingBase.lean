/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetTwo.MarkedAmplitude

/-!
# An open electron line and one closed electron loop with marked photon insertions

`Marked.Host` describes a graph whose closed loops all belong to vacuum-polarization insertions. In
the light-by-light groups there is one more closed loop, which carries several photons and possibly
the external one. The structure `Host` here has this loop as a second ordered list of sites. A graph
is compared with a host by `Data` and `Valid`, which are finite checks.

The proofs in this directory follow `QED/FourLoop/SetTwo/Marked*.lean`.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
open QED.ChainPilot
open QED.ChainPilot.Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell
  Colors Match on Linear basis realize atV Orbit step weight)
open QED.ChainPilot.Marked (Rule Tip)
open QED.Graded QED.OrderNine QED.TwoLoop.Routing

namespace QED.FourLoop.Ring

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

/-- The data of a graph with an open line, one closed loop, and `r` vacuum-polarization insertions
`A i`:
* the open line has the sites `0, …, m`, from the input to the output, and the loop has the sites
  `0, …, c`, in cyclic order;
* `b` is the number of internal photon ports on the open line and on the loop together, and `rule`,
  `ringRule` say which port or which counterterm a site has; `none` is the external photon, which is
  at the site `probe`;
* `w` photon lines run from `start` to `stop`; an end is one of the `b` ports, or one of the two
  ports of an insertion;
* `electron`, `ring`, `light`, `feed` are the momenta of the electron lines, the loop lines, the
  photon lines and the insertions, as integer combinations of the `l` loop momenta and the two
  external momenta. Electron line `j` of the open line ends at the site `j + 1`, and line `j` of the
  loop ends at the site `j`;
* `s` of the loop momenta are those of the host, `mainLoop`, the others belong to the insertions. -/
structure Host where
  m : ℕ
  c : ℕ
  b : ℕ
  w : ℕ
  r : ℕ
  s : ℕ
  l : ℕ
  A : Fin r → Piece
  rule : Fin (m + 1) → Rule b
  ringRule : Fin (c + 1) → Rule b
  probe : Fin (m + 1) ⊕ Fin (c + 1)
  start : Fin w → Tip b r
  stop : Fin w → Tip b r
  electron : Fin m → Linear l
  ring : Fin (c + 1) → Linear l
  light : Fin w → Linear l
  feed : Fin r → Linear l
  mainLoop : Fin s → Fin l
  localLoop : (i : Fin r) → Fin (A i).d → Fin l

abbrev Leg (H : Host) := (i : Fin H.r) × Fin (H.A i).r
abbrev Site (H : Host) := Fin (H.m + 1) ⊕ Fin (H.c + 1) ⊕ Leg H
abbrev Blank (H : Host) := (i : Fin H.r) × Fin (H.A i).c
abbrev Port (H : Host) := Option (Fin H.b) ⊕ (i : Fin H.r) × (H.A i).Photon
abbrev ELine (H : Host) := Fin H.m ⊕ Fin (H.c + 1) ⊕ Leg H
abbrev PLine (H : Host) := Fin H.w ⊕ (i : Fin H.r) × Fin (H.A i).h
abbrev Loops (H : Host) := (i : Fin H.r) × Fin (H.A i).n
abbrev Local (H : Host) := (i : Fin H.r) × Fin (H.A i).d

variable {H : Host}

def outerPort : Tip H.b H.r → Port H
  | .inl j => .inl (some j)
  | .inr (i, j) => .inr ⟨i, .inl j⟩

def start : PLine H → Port H
  | .inl i => outerPort (H.start i)
  | .inr ⟨i, j⟩ => .inr ⟨i, .inr (j, false)⟩

def stop : PLine H → Port H
  | .inl i => outerPort (H.stop i)
  | .inr ⟨i, j⟩ => .inr ⟨i, .inr (j, true)⟩

def head : ELine H → Site H
  | .inl i => .inl i.succ
  | .inr j => .inr j

def tail : ELine H → Site H
  | .inl i => .inl i.castSucc
  | .inr (.inl i) => .inr (.inl (i + 1))
  | .inr (.inr ⟨i, j⟩) => .inr (.inr ⟨i, (H.A i).next j⟩)

def probeSite (H : Host) : Site H := H.probe.elim .inl fun j => .inr (.inl j)

def pick (j : Blank H) (a : Fin 2) : Port H := .inr ⟨j.1, (H.A j.1).ctSlot a⟩

def src (i : PLine H) (b : Bool) := if b then stop i else start i
def dst (i : PLine H) (b : Bool) := if b then start i else stop i

def branches (H : Host) (k : Fin H.s ⊕ Local H) : Fin H.l :=
  match k with
  | .inl i => H.mainLoop i
  | .inr ⟨i, j⟩ => H.localLoop i j

/-! ### The comparison with a contraction -/

def SiteRule {b : ℕ} (v : Wick.FermionVertex κ) (a : Option (Fin b) → Wick.PhotonSlot κ)
    (r : Rule b) : Prop :=
  match r with
  | .gauge u => κ v.1 = .gauge ∧ (a u).1 = v.1
  | .current u => κ v.1 = .gaugeCt ∧ (a u).1 = v.1
  | .kinetic => κ v.1 = .fermionCt

instance {b : ℕ} (v : Wick.FermionVertex κ) (a : Option (Fin b) → Wick.PhotonSlot κ)
    (r : Rule b) : Decidable (SiteRule v a r) := by
  cases r <;> unfold SiteRule <;> infer_instance

/-- The vertices, photon fields and lines of `C` that belong to the sites, ports and lines of the
host. `rev` says that a photon line of `C` is labelled at the other end, and `labels` lists the
lines that carry the loop momenta of the frozen routing. -/
structure Data (C : Contraction 1 1 κ) (H : Host) where
  v : Site H → Wick.FermionVertex κ
  z : Blank H → Fin N
  a : Port H → Wick.PhotonSlot κ
  e : ELine H → FermionLine C
  g : PLine H → PhotonLine C
  rev : PLine H → Bool
  labels : Fin H.l → ELine H

def Data.chord (X : Data C H) (i : Fin H.l) : Line C := .inl (X.e (X.labels i))
def Data.side (X : Data C H) (i : Fin H.r) (j : (H.A i).Photon) := X.a (.inr ⟨i, j⟩)

/-- `C` with the levels `gr` is the graph of the host. The sign says that the loop of the host
contributes one factor `-1`. -/
structure Valid (X : Data C H) (gr : Graded.Grading κ) : Prop where
  vertices : Function.Bijective (Sum.elim (fun i => (X.v i).1) X.z)
  fermions : Function.Bijective X.v
  slots : Function.Bijective X.a
  electrons : Function.Bijective X.e
  photons : Function.Bijective X.g
  basic : ∀ i, SiteRule (X.v (.inl i)) (X.a ∘ Sum.inl) (H.rule i)
  basicRing : ∀ i, SiteRule (X.v (.inr (.inl i))) (X.a ∘ Sum.inl) (H.ringRule i)
  level0 : ∀ i, on gr (X.v i).1 = 0
  legs : ∀ i j, Match (X.v (.inr (.inr ⟨i, j⟩))) (X.side i) ((H.A i).rule j)
  kind : ∀ i, κ (X.z i) = .photonCt
  grade : ∀ i, on gr (X.z i) = (H.A i.1).grade
  ct : ∀ i j, (X.a (pick i j)).1 = X.z i ∧ (X.a (pick i j)).2.val = j.val
  fromPort : ∀ j, (X.g j).1 = X.a (src j (X.rev j))
  toPort : ∀ j, (X.g j).head = X.a (dst j (X.rev j))
  heads : ∀ j, (X.e j).1 = X.v (head j)
  tails : ∀ j, (X.e j).tail = X.v (tail j)
  output : C.1.1 (.inl 0) = .inr (X.v (.inl (Fin.last _)))
  input : C.1.1 (.inr (X.v (.inl 0))) = .inl 0
  internal : ∀ j, C.1.1 (.inr (X.v (head j))) = .inr (X.v (tail j))
  probe : C.1.2 (.inl 0) = .inr (X.a (.inl none))
  probe_site : (X.a (.inl none)).1 = (X.v (probeSite H)).1
  cycle : ∀ f : Line C, IsChord f ↔ ∃ i, f = X.chord i
  ordered : ∀ i j, (X.chord i).label < (X.chord j).label ↔ i < j
  sign : fermionSign C = -∏ i, (-1 : ℤˣ) ^ (H.A i).n
  split : Function.Bijective (branches H)
  count : H.l = H.s + ∑ i, (H.A i).d

variable {X : Data C H} {gr : Graded.Grading κ}

namespace Valid

variable (h : Valid X gr)
include h

/-! ### Bijections -/

noncomputable def sites : Site H ≃ Wick.FermionVertex κ := Equiv.ofBijective _ h.fermions
noncomputable def ports : Port H ≃ Wick.PhotonSlot κ := Equiv.ofBijective _ h.slots
noncomputable def lines : ELine H ≃ FermionLine C := Equiv.ofBijective _ h.electrons
noncomputable def photonsEquiv : PLine H ≃ PhotonLine C := Equiv.ofBijective _ h.photons

theorem pre_v (s : Site H) : h.sites.symm (X.v s) = s := h.sites.symm_apply_apply s
theorem pre_a (s : Port H) : h.ports.symm (X.a s) = s := h.ports.symm_apply_apply s
theorem pre_e (s : ELine H) : h.lines.symm (X.e s) = s := h.lines.symm_apply_apply s
theorem pre_g (s : PLine H) : h.photonsEquiv.symm (X.g s) = s :=
  h.photonsEquiv.symm_apply_apply s

theorem splits {M : Type} [CommMonoid M] (F : Fin N → M) :
    (∏ v, F v) = (∏ s, F (X.v s).1) * ∏ i, F (X.z i) := by
  rw [← (Equiv.ofBijective _ h.vertices).prod_comp F, Fintype.prod_sum_type]
  rfl

theorem sum_e {M : Type} [AddCommMonoid M] [Fintype (FermionLine C)] (F : FermionLine C → M) :
    (∑ e, F e) = ∑ i, F (X.e i) := (h.lines.sum_comp F).symm

theorem sum_g {M : Type} [AddCommMonoid M] [Fintype (PhotonLine C)] (F : PhotonLine C → M) :
    (∑ g, F g) = ∑ i, F (X.g i) := (h.photonsEquiv.sum_comp F).symm

theorem prod_e {M : Type} [CommMonoid M] [Fintype (FermionLine C)] (F : FermionLine C → M) :
    (∏ e, F e) = ∏ i, F (X.e i) := (h.lines.prod_comp F).symm

theorem prod_g {M : Type} [CommMonoid M] [Fintype (PhotonLine C)] (F : PhotonLine C → M) :
    (∏ g, F g) = ∏ i, F (X.g i) := (h.photonsEquiv.prod_comp F).symm

theorem chord_inj : Function.Injective X.chord := by
  have hh : StrictMono (fun j => (X.chord j).label) := fun a b hlt => (h.ordered a b).mpr hlt
  exact fun _ _ e => hh.injective (congrArg Line.label e)

theorem loops : loopCount C = H.l := by
  rw [TwoLoop.Enumeration.loopCount_eq_card]
  have he : Finset.univ.filter (fun f : Line C => IsChord f) = Finset.univ.image X.chord := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.cycle, Finset.mem_image]
    exact exists_congr fun _ => eq_comm
  rw [he, Finset.card_image_of_injective _ h.chord_inj, Finset.card_univ, Fintype.card_fin]

theorem chord_momentum (r : Fin H.l → Momentum) (i : Fin H.l) :
    chordMomentum r (X.chord i) = r i := by
  classical
  have inj := h.chord_inj
  have hf : (Finset.univ.filter fun g : Line C =>
      IsChord g ∧ g.label < (X.chord i).label) = (Finset.Iio i).image X.chord := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.cycle, Finset.mem_image,
      Finset.mem_Iio]
    constructor
    · rintro ⟨⟨j, rfl⟩, hlt⟩
      exact ⟨j, (h.ordered _ _).mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, (h.ordered _ _).mpr hj⟩
  have hc := congrArg Finset.card hf
  rw [Finset.card_image_of_injective _ inj, Fin.card_Iio] at hc
  unfold chordMomentum
  split_ifs with hh
  · congr 1
    exact Fin.ext (by convert hc)
  · exact absurd (by convert i.isLt using 2; convert hc) hh

end Valid

/-! ### Momenta -/

def part (H : Host) (i : Fin H.r) (j : Fin (H.A i).d) : Linear H.l := basis (.inl (H.localLoop i j))

def pF : ELine H → Linear H.l
  | .inl j => H.electron j
  | .inr (.inl j) => H.ring j
  | .inr (.inr ⟨i, j⟩) => (H.A i).electron (H.feed i) (part H i) j

def pG : PLine H → Linear H.l
  | .inl j => H.light j
  | .inr ⟨i, j⟩ => (H.A i).photon (H.feed i) (part H i) j

def atSite (v u : Fin N) (k : Linear H.l) : Linear H.l := if u = v then k else 0

def balance (X : Data C H) (v : Fin N) : Linear H.l :=
  (∑ j : ELine H, (atSite (H := H) v (X.v (head j)).1 (pF j) -
    atSite (H := H) v (X.v (tail j)).1 (pF j))) +
  (∑ j : PLine H, (atSite (H := H) v (X.a (stop j)).1 (pG j) -
    atSite (H := H) v (X.a (start j)).1 (pG j))) +
  (atSite (H := H) v (X.v (.inl 0)).1 (basis (.inr false)) +
    atSite (H := H) v (X.v (probeSite H)).1 (basis (.inr true) - basis (.inr false)) -
    atSite (H := H) v (X.v (.inl (Fin.last _))).1 (basis (.inr true)))

/-- Momentum is conserved at every vertex. -/
def Conserved (X : Data C H) := ∀ v j, balance X v j = 0

def matrix (X : Data C H) : Matrix (Fin H.l) (Fin H.l) ℤ :=
  Matrix.of fun i j => pF (X.labels i) (.inl j)

noncomputable def offset (X : Data C H) (p' p : Momentum) (i : Fin H.l) :=
  pF (X.labels i) (.inr false) • p + pF (X.labels i) (.inr true) • p'

/-- The loop momenta of the host and those of the frozen routing are related by an integer matrix
with integer inverse. -/
def Invertible (X : Data C H) :=
  ∃ M : Matrix (Fin H.l) (Fin H.l) ℤ, ∀ i j, (matrix X * M) i j = (1 : Matrix _ _ ℤ) i j

theorem Invertible.unit (hi : Invertible X) : IsUnit (matrix X).det := by
  obtain ⟨M, hM⟩ := hi
  have h : (matrix X).det * M.det = 1 := by
    rw [← Matrix.det_mul, Matrix.ext hM, Matrix.det_one]
  exact ⟨⟨_, M.det, h, (mul_comm ..).trans h⟩, rfl⟩

variable (p' p : Momentum) (ℓ : Fin H.l → Momentum)

noncomputable def feed (H : Host) (p' p : Momentum) (ℓ : Fin H.l → Momentum) (i : Fin H.r) :=
  realize p' p ℓ (H.feed i)

abbrev pickLoop {M : Type} (H : Host) (ℓ : Fin H.l → M) (i : Fin H.r) := ℓ ∘ H.localLoop i

theorem realize_part (i : Fin H.r) : realize p' p ℓ ∘ part H i = pickLoop H ℓ i := by
  funext j
  simp [realize, basis, part, pickLoop]

theorem side_e (i : Fin H.r) (j : Fin (H.A i).r) :
    realize p' p ℓ (pF (H := H) (.inr (.inr ⟨i, j⟩))) =
      (H.A i).electron (feed H p' p ℓ i) (pickLoop H ℓ i) j := by
  rw [pF, Mixed.Piece.map_electron, realize_part]
  rfl

theorem side_g (i : Fin H.r) (j : Fin (H.A i).h) :
    realize p' p ℓ (pG (H := H) (.inr ⟨i, j⟩)) =
      (H.A i).photon (feed H p' p ℓ i) (pickLoop H ℓ i) j := by
  rw [pG, Marked.map_photon, realize_part]
  rfl

theorem realize_atSite (v u : Fin N) (k : Linear H.l) :
    realize p' p ℓ (atSite (H := H) v u k) = atV v u (realize p' p ℓ k) := by
  unfold atSite atV
  split <;> simp

namespace Valid

variable (h : Valid X gr)
include h

noncomputable def mom (p' p : Momentum) (ℓ : Fin H.l → Momentum) : Line C → Momentum
  | .inl e => realize p' p ℓ (pF (h.lines.symm e))
  | .inr g =>
    let i := h.photonsEquiv.symm g
    if X.rev i then -realize p' p ℓ (pG i) else realize p' p ℓ (pG i)

theorem mom_e (j : ELine H) : h.mom p' p ℓ (.inl (X.e j)) = realize p' p ℓ (pF j) := by
  rw [mom, h.pre_e]

theorem mom_g (j : PLine H) : h.mom p' p ℓ (.inr (X.g j)) =
    if X.rev j then -realize p' p ℓ (pG j) else realize p' p ℓ (pG j) := by
  simp only [mom, h.pre_g]

theorem input_iff (t : Wick.FermionVertex κ) :
    C.1.1 (.inr t) = .inl 0 ↔ t = X.v (.inl 0) :=
  ⟨fun e => Sum.inr.inj (C.1.1.injective (e.trans h.input.symm)), fun e => e ▸ h.input⟩

theorem external (v : Fin N) :
    externalMomentum C (fun _ => p') (fun _ => p) (fun _ => p' - p) v =
      atV v (X.v (.inl 0)).1 p + atV v (X.v (probeSite H)).1 (p' - p) -
        atV v (X.v (.inl (Fin.last _))).1 p' := by
  have ex := h.probe_site
  rw [TwoLoop.Insertion.externalMomentum_one_one]
  simp only [h.input_iff, h.output, h.probe, Sum.inr.injEq, exists_eq_right, exists_eq_right', ex,
    atV]

theorem links (j : PLine H) (Y : Wick.PhotonSlot κ → Momentum → Momentum)
    (hn : ∀ a m, Y a (-m) = -Y a m) :
    Y (X.g j).head (h.mom p' p ℓ (.inr (X.g j))) - Y (X.g j).1 (h.mom p' p ℓ (.inr (X.g j))) =
      Y (X.a (stop j)) (realize p' p ℓ (pG j)) - Y (X.a (start j)) (realize p' p ℓ (pG j)) := by
  rw [h.fromPort, h.toPort, src, dst, h.mom_g]
  cases X.rev j <;> simp only [↓reduceIte, Bool.false_eq_true, hn]
  abel

theorem conserved (ha : Conserved X) :
    IsConserved C (fun _ => p') (fun _ => p) (fun _ => p' - p) (h.mom p' p ℓ) := by
  classical
  intro v
  rw [inflow, Fintype.sum_sum_type]
  simp only [Line.ends]
  change (∑ e : FermionLine C, (atV v e.1.1 (h.mom p' p ℓ (.inl e)) -
      atV v e.tail.1 (h.mom p' p ℓ (.inl e)))) +
    (∑ g : PhotonLine C, (atV v g.head.1 (h.mom p' p ℓ (.inr g)) -
      atV v g.1.1 (h.mom p' p ℓ (.inr g)))) + _ = _
  rw [h.sum_e, h.sum_g, h.external]
  have link (j : PLine H) := h.links p' p ℓ j (fun a => atV v a.1) (fun _ => Mixed.atV_neg v _)
  have hu : realize p' p ℓ (balance X v) = 0 :=
    (congrArg (realize p' p ℓ) (show balance X v = 0 from funext (ha v))).trans (map_zero _)
  have h₁ : realize p' p ℓ (basis (.inr false)) = p := by simp [realize, basis]
  have h₂ : realize p' p ℓ (basis (.inr true)) = p' := by simp [realize, basis]
  simp only [balance, map_add, map_sub, map_sum, realize_atSite, h₁, h₂] at hu
  simp only [h.heads, h.tails, h.mom_e, link]
  exact hu

theorem map (f : Line C) (hf : IsChord f) :
    h.mom p' p ℓ f = chordMomentum ((fun i => ∑ j, matrix X i j • ℓ j) + offset X p' p) f := by
  obtain ⟨i, rfl⟩ := (h.cycle f).mp hf
  rw [h.chord_momentum, Data.chord, h.mom_e]
  rfl

end Valid

/-! ### Flavours -/

/-- One flavour for the loop of the host, `none`, and for each loop of an insertion. -/
abbrev Paint (H : Host) := Option (Loops H) → Fields

def startSite : Option (Loops H) → Site H
  | none => .inr (.inl 0)
  | some j => .inr (.inr ⟨j.1, (H.A j.1).origin j.2⟩)

def tint (x : Paint H) : Site H → Fields
  | .inl _ => .inl 0
  | .inr (.inl _) => x none
  | .inr (.inr ⟨i, j⟩) => x (some ⟨i, (H.A i).cycle j⟩)

theorem tint_at (x : Paint H) (j : Option (Loops H)) : tint x (startSite j) = x j := by
  rcases j with _ | ⟨i, j⟩
  · rfl
  · simp only [startSite, tint, Mixed.Piece.root]

/-- A function on the sites of a cycle that agrees at neighbours is constant. -/
theorem around {α : Type*} {n : ℕ} {f : Fin (n + 1) → α} (h : ∀ i, f (i + 1) = f i)
    (i : Fin (n + 1)) : f 0 = f i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i hi =>
    refine hi.trans (((h i.castSucc).symm).trans (congrArg f ?_))
    exact Fin.coeSucc_eq_succ

namespace Valid

variable (h : Valid X gr)
include h

noncomputable def flav (x : Paint H) : Graded.Flavoring Fields κ := tint x ∘ h.sites.symm

theorem flav_at (x : Paint H) (s : Site H) : h.flav x (X.v s) = tint x s := by
  simp only [flav, h.pre_v, Function.comp_apply]

theorem preserves (P : Params) (x : Paint H) : Graded.Preserves (flavors P) C (h.flav x) := by
  rintro (i | t)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [h.output, Graded.fermionFlavor, Graded.fermionFlavor, h.flav_at, tint]
    rfl
  obtain ⟨s, rfl⟩ := h.fermions.2 t
  have he (j : ELine H) :
      Graded.fermionFlavor (flavors P) (h.flav x) (C.1.1 (.inr (X.v (head j)))) =
      Graded.fermionFlavor (flavors P) (h.flav x) (Sum.inr (X.v (head j)) :
        Fin 1 ⊕ Wick.FermionVertex κ) := by
    rw [h.internal, Graded.fermionFlavor, Graded.fermionFlavor, h.flav_at, h.flav_at]
    rcases j with j | j | ⟨i, j⟩ <;> simp only [head, tail, tint, Mixed.Piece.one]
  rcases s with i | j
  · refine Fin.cases ?_ (fun j => he (.inl j)) i
    rw [h.input, Graded.fermionFlavor, Graded.fermionFlavor, h.flav_at, tint]
    rfl
  exact he (.inr j)

theorem unique_flav {P : Params} {φ : Graded.Flavoring Fields κ}
    (hh : Graded.Preserves (flavors P) C φ) :
    h.flav (fun i => φ (X.v (startSite i))) = φ := by
  have h0 := hh (.inr (X.v (.inl 0)))
  rw [h.input, Graded.fermionFlavor, Graded.fermionFlavor] at h0
  funext t
  obtain ⟨s, rfl⟩ := h.fermions.2 t
  rw [h.flav_at]
  have he (j : ELine H) : φ (X.v (tail j)) = φ (X.v (head j)) := by
    have hc := hh (.inr (X.v (head j)))
    rw [h.internal, Graded.fermionFlavor, Graded.fermionFlavor] at hc
    exact hc
  rcases s with i | i | ⟨j, i⟩
  · have all (j : Fin (H.m + 1)) : (Sum.inl 0 : Fields) = φ (X.v (.inl j)) := by
      induction j using Fin.induction with
      | zero => exact h0
      | succ k hk => exact hk.trans (he (.inl k))
    exact all i
  · exact around (f := fun i => φ (X.v (.inr (.inl i)))) (fun k => he (.inr (.inl k))) i
  exact (H.A j).along (fun i => φ (X.v (.inr (.inr ⟨j, i⟩)))) (fun k => he (.inr (.inr ⟨j, k⟩))) i

theorem sum_flav (P : Params) [Fintype (Graded.Flavoring Fields κ)]
    [DecidablePred (Graded.Preserves (flavors P) C)] (F : Graded.Flavoring Fields κ → ℂ) :
    ∑ φ ∈ (Finset.univ : Finset (Graded.Flavoring Fields κ)).filter
      (Graded.Preserves (flavors P) C), F φ = ∑ x : Paint H, F (h.flav x) := by
  refine Finset.sum_nbij' (fun φ i => φ (X.v (startSite i))) h.flav
    (fun _ _ => Finset.mem_univ _)
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.preserves P x⟩)
    (fun φ hh => h.unique_flav (Finset.mem_filter.mp hh).2) ?_ ?_
  · intro x _
    funext i
    rw [h.flav_at, tint_at]
  · intro φ hh
    rw [h.unique_flav (Finset.mem_filter.mp hh).2]

noncomputable def orbit (P : Params) (j : Option (Loops H)) : ClosedLoop C :=
  ⟨Quotient.mk _ (.inr (X.v (startSite j))), fun _ he => by
    have hf := GradedProof.VP2.fermionFlavor_eq_of_sameCycle _ (h.preserves P (fun _ => .inl 1))
      (Quotient.exact he)
    rw [Graded.fermionFlavor, Graded.fermionFlavor, h.flav_at, tint_at] at hf
    exact zero_ne_one (Sum.inl.inj hf)⟩

theorem bijective (P : Params) : Function.Bijective (h.orbit P) := by
  constructor
  · intro i j he
    by_contra hn
    let f : Paint H := fun k => if k = j then .inl 1 else .inl 0
    have hf := GradedProof.VP2.fermionFlavor_eq_of_sameCycle _ (h.preserves P f)
      (Quotient.exact (congrArg Subtype.val he))
    change h.flav f (X.v (startSite i)) = h.flav f (X.v (startSite j)) at hf
    rw [h.flav_at, h.flav_at, tint_at, tint_at] at hf
    simp [f, hn] at hf
  rintro ⟨q, hq⟩
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  rcases y with i | t
  · exact absurd rfl (hq i)
  obtain ⟨s, rfl⟩ := h.fermions.2 t
  rcases s with i | i | ⟨j, i⟩
  · exfalso
    apply hq 0
    clear hq
    induction i using Fin.induction with
    | zero => exact (step h.input).symm
    | succ i hi => exact hi.trans (step (h.internal (.inl i))).symm
  · refine ⟨none, Subtype.ext ?_⟩
    exact around (f := fun k => (Quotient.mk _ (.inr (X.v (.inr (.inl k)))) : Orbit C))
      (fun k => (step (h.internal (.inr (.inl k)))).symm) i
  refine ⟨some ⟨j, (H.A j).cycle i⟩, Subtype.ext ?_⟩
  exact (H.A j).along (fun k => (Quotient.mk _ (.inr (X.v (.inr (.inr ⟨j, k⟩)))) : Orbit C))
    (fun k => (step (h.internal (.inr (.inr ⟨j, k⟩)))).symm) i

theorem weights (P : Params) (x : Paint H) :
    (Graded.loopWeight (flavors P) C (h.flav x) : ℂ) =
      ((flavors P).coeff (x none) : ℂ) *
        ∏ i, weight P (fun j => x (some ⟨i, j⟩) : Colors (H.A i)) := by
  classical
  unfold Graded.loopWeight
  rw [← (Equiv.ofBijective _ (h.bijective P)).prod_comp, Complex.ofReal_prod]
  have he : ∀ i, Graded.fermionFlavor (flavors P) (h.flav x) (h.orbit P i).1.out = x i := by
    intro i
    have hv := GradedProof.VP2.fermionFlavor_eq_of_sameCycle _ (h.preserves P x)
      (Quotient.exact (Quotient.out_eq (h.orbit P i).1))
    rw [hv]
    exact (h.flav_at x (startSite i)).trans (tint_at x i)
  rw [Fintype.prod_option, Fintype.prod_sigma]
  refine congrArg₂ _ (congrArg (fun r => ((flavors P).coeff r : ℂ)) (he none)) ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  exact congrArg (fun r => ((flavors P).coeff r : ℂ)) (he (some ⟨i, j⟩))

end Valid

end QED.FourLoop.Ring

end
