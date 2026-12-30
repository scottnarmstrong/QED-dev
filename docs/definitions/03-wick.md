# Wick contractions, signs and irreducible diagrams

[All definitions](README.md) · [Momentum and integrals](04-integrals.md)

Let $V_F,V_A$ be the fermion vertex and photon slot sets of D22–23. Write $x_i$ for the external fermion pair labels and $z_j$ for external photons. Use $X=\{x_i\}\sqcup V_F$ for the labels of each of the two sorts of fermion field and $Y=\{z_j\}\sqcup V_A$ for photon labels. In permutation examples $x$ denotes one external fermion pair.

## D28

**All full pairings**

[Contraction.lean](../../QED/Frozen/WickModel/Contraction.lean#L35)

```lean
abbrev Contraction (nf nA : ℕ) {N : ℕ} (κ : Fin N → Wick.VertexKind) : Type :=
  {c : Equiv.Perm (Fin nf ⊕ Wick.FermionVertex κ) × Equiv.Perm (Fin nA ⊕ Wick.PhotonSlot κ) //
    ∀ b, c.2 (c.2 b) = b ∧ c.2 b ≠ b}
```

A full Wick contraction is a pair of permutations $C=(\sigma,\tau)$ of $X,Y$, with $\tau^2=1$ and $\tau(a)\ne a$ for every photon label. The fermion pairing connects $\Psi_a$ with $\bar\Psi_{\sigma(a)}$. Each two-element orbit of $\tau$ is one photon contraction.

**Books and conversion.** PS (4.109–111), p. 116 and W §6.1, p. 262 give full pairings of the time-ordered expansion. LL (77.1), p. 305 uses one fermion bilinear per ordinary vertex. S (58.18), p. 348 has a photon source exponential with quadratic coefficient $1/2$: its order-$r$ term supplies $1/(2^r r!)$, canceled by ordering within and among the $r$ pairs. Fermion pairings carry D41's sign. BS (22.11), p. 217 differentiates contractions for derivative interactions, as in D25. We allow pairings within an ordinary interaction product. W's footnote to (6.1.14), p. 262 and BS (23.3), p. 231 use normal ordering. The effect on the relevant graphs is explained in D40.

**Check.** One ordinary vertex and one external pair and photon give two fermion permutations and one photon pairing. The transposition attaches the external pair to the vertex. The identity gives a free external fermion line and a tadpole. With four photons there are three pairings (PS (4.40), p. 89).

**Result.** Our choice (covariant Wick expansion with ordinary interaction products)

## D29

**Internal fermion lines**

[FermionLine.lean](../../QED/Frozen/WickModel/FermionLine.lean#L28)

```lean
abbrev FermionLine {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf nA κ) : Type :=
  {t : Wick.FermionVertex κ // (C.1.1 (.inr t)).isRight}
```

Internal fermion lines are indexed by $t\in V_F$ with $\sigma(t)\in V_F$.

**Books and conversion.** LL (77.4), p. 307 represents each internal fermion contraction by a solid line. Its unbarred field uniquely supplies our index.

**Check.** With $\sigma=(x\ 1\ 2)(3)$ the internal lines have indices 1 and 3.

**Result.** Bookkeeping

## D30

**The barred end of a fermion line**

[FermionLineTail.lean](../../QED/Frozen/WickModel/FermionLineTail.lean#L27)

```lean
def FermionLine.tail {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf nA κ}
    (f : FermionLine C) : Wick.FermionVertex κ :=
  (C.1.1 (.inr f.1)).getRight f.2
```

The barred endpoint of the line indexed by $t$ is $\sigma(t)$, extracted from the internal summand.

**Books and conversion.** LL p. 307 below (77.4) directs its arrow from the barred field; this is the tail in D34.

**Check.** The tails in D29's example are 2 and 3 respectively.

**Result.** Bookkeeping

## D31

**Internal photon lines**

[PhotonLine.lean](../../QED/Frozen/WickModel/PhotonLine.lean#L29)

```lean
abbrev PhotonLine {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf nA κ) : Type :=
  {a : Wick.PhotonSlot κ // ∃ b, C.1.2 (.inr a) = .inr b ∧ Wick.photonKey a < Wick.photonKey b}
```

An internal photon line is indexed by $a\in V_A$ when $\tau(a)\in V_A$ and the key of $a$ is smaller than that of $\tau(a)$.

**Books and conversion.** LL p. 307 leaves photon direction free. The injective key D24 chooses one member of each unordered pair, including a pair of slots on one vertex.

**Check.** Pair $(2,0)$ with $(2,1)$. Keys 4 and 5 give exactly one line, indexed by $(2,0)$.

**Result.** Bookkeeping

## D32

**The other photon slot**

[PhotonLineHead.lean](../../QED/Frozen/WickModel/PhotonLineHead.lean#L27)

```lean
def PhotonLine.head {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf nA κ}
    (g : PhotonLine C) : Wick.PhotonSlot κ :=
  (C.1.2 (.inr g.1)).getRight (Sum.isRight_iff.mpr (g.2.imp fun _ h => h.1))
```

The other photon slot is $\tau(a)$, extracted from the internal summand.

**Books and conversion.** LL (77.4), p. 307 has one line per pair. This definition recovers its second slot.

**Check.** The head in D31's example is $(2,1)$.

**Result.** Bookkeeping

## D33

**Internal lines of both kinds**

[Line.lean](../../QED/Frozen/WickModel/Line.lean#L28)

```lean
abbrev Line {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf nA κ) : Type :=
  FermionLine C ⊕ PhotonLine C
```

The internal line set is the disjoint union of the fermion and photon lines, $E=E_F\sqcup E_A$.

**Books and conversion.** LL §77 rules 5–6, p. 310 give distinct propagation factors for the two sorts of lines. The tags preserve that distinction even for coincident endpoints.

**Check.** With two gauge vertices, $\sigma=(x\ 1\ 2)$ and their photons paired, there are two internal lines between the same vertices.

**Result.** Bookkeeping

## D34

**Orientation of internal lines**

[LineEnds.lean](../../QED/Frozen/WickModel/LineEnds.lean#L32)

```lean
def Line.ends {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf nA κ} :
    Line C → Fin N × Fin N
  | .inl f => (f.tail.1, f.1.1)
  | .inr g => (g.1.1, g.head.1)
```

The directed endpoints are $(\sigma(t),t)$ for a fermion line and $(t,s)$ for a photon whose two ordered slots belong to $t,s$.

**Books and conversion.** PS (4.106), p. 115 has the contraction of $\psi(x)$ with $\bar\psi(y)$. Substituting $X_{PS}=-\gamma^\mu p_\mu=-X_p$ and $p_{PS}^2=-p^2$ gives the factor $-i(m-X_p)/(p^2+m^2-i\varepsilon)$ and phase $e^{ip\cdot(x-y)}$. S (58.19), p. 348 uses this phase. Momentum enters the unbarred end. LL below (77.4), p. 307 agrees and leaves the photon direction free.

**Check.** If $\sigma(1)=2$, the arrow goes $2\to1$, with propagator row the unbarred index at 1 and column the barred index at 2. A photon from $s$ to $t$ injects $-k,+k$ at these vertices.

**Result.** Same after change of conventions

## D35

**Labels for lines**

[LineLabel.lean](../../QED/Frozen/WickModel/LineLabel.lean#L29)

```lean
def Line.label {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf nA κ} :
    Line C → ℕ
  | .inl f => f.1.1.val
  | .inr g => N + Wick.photonKey g.1
```

The internal line label is $t$ for a fermion indexed by $t$, and $N+2t+j$ for a photon indexed by $(t,j)$.

**Books and conversion.** LL §77 rule 7, p. 310 allows free choice of independent momentum variables. Distinct integer labels order the lines for D48.

**Check.** At $N=3$, a fermion indexed by 2 has label 2 and a photon indexed by $(0,0)$ has label 3. All fermion labels are below $N$.

**Result.** Bookkeeping

## D36

**Adjacency after line deletion**

[Joined.lean](../../QED/Frozen/WickModel/Joined.lean#L27)

```lean
def Joined {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf nA κ)
    (S : Set (Line C)) (u w : Fin N) : Prop :=
  ∃ f : Line C, f ∉ S ∧ (f.ends = (u, w) ∨ f.ends = (w, u))
```

For deleted line set $S$, vertices $u,w$ are adjacent when an edge of $E\setminus S$ has endpoints $(u,w)$ or $(w,u)$.

**Books and conversion.** W §10.3, p. 439 uses connectedness after cutting a line. The symmetric adjacency tests both directions while keeping parallel lines distinct.

**Check.** Delete one of D33's parallel edges: the two vertices are still adjacent. Delete both: they are not.

**Result.** Bookkeeping

## D37

**Connected vertices**

[VerticesConnected.lean](../../QED/Frozen/WickModel/VerticesConnected.lean#L27)

```lean
def VerticesConnected {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf nA κ) :
    Prop :=
  ∀ u w : Fin N, Relation.ReflTransGen (Joined C ∅) u w
```

Every pair of vertices must have a finite walk along the internal lines. Reflexive-transitive closure counts the walk of length zero.

**Books and conversion.** W §10.3, p. 439 requires connectedness. Since D36 is symmetric, these walks give the usual connectivity test.

**Check.** Arrows $1\to2$ and $3\to2$ give the walk $1,2,3$. One vertex is connected by a zero-length walk.

**Result.** Bookkeeping

## D38

**External fields attached**

[ExternalsAttached.lean](../../QED/Frozen/WickModel/ExternalsAttached.lean#L28)

```lean
def ExternalsAttached {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf nA κ) :
    Prop :=
  (∀ i j : Fin nf, C.1.1 (.inl i) ≠ .inl j) ∧ ∀ i j : Fin nA, C.1.2 (.inl i) ≠ .inl j
```

Every external unbarred label has an internal barred partner, and every external photon has an internal partner. Bijectivity also forces internal partners for external barred labels.

**Books and conversion.** W (6.1.13), p. 262 gives the free initial-to-final pairing, which is excluded from connected scattering on p. 270. LL below (77.5), p. 307 attaches the external operators to vertex fields. D55 removes the free external line factors.

**Check.** Of D28's two fermion pairings only the transposition passes. If the number of external fermion pairs exceeds the number of fermion vertices, attachment is impossible.

**Result.** Same

## D39

**A bridge**

[IsBridge.lean](../../QED/Frozen/WickModel/IsBridge.lean#L28)

```lean
def IsBridge {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf nA κ}
    (f : Line C) : Prop :=
  ¬ Relation.ReflTransGen (Joined C {f}) f.ends.1 f.ends.2
```

An internal line is a bridge if, after deleting it, no walk connects its two endpoints.

**Books and conversion.** PS p. 219 and W p. 439 give the single-line cut test. If an alternative walk exists, replacing each occurrence of the deleted line by that walk preserves all previously connected vertex pairs.

**Check.** A lone edge between distinct vertices is a bridge. Neither parallel edge in D33 is a bridge, and a self-loop has an alternative walk of length zero.

**Result.** Bookkeeping

## D40

**One-particle irreducibility**

[IsOnePI.lean](../../QED/Frozen/WickModel/IsOnePI.lean#L31)

```lean
def IsOnePI {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf nA κ) : Prop :=
  ExternalsAttached C ∧ VerticesConnected C ∧ ∀ f : Line C, ¬ IsBridge f
```

A contraction is one-particle irreducible (1PI) when all external fields attach, the vertices are connected, and no internal line is a bridge.

**Books and conversion.** PS p. 219, (7.21) and W §10.3, p. 439 define the single internal line cut test for connected graphs with external propagators removed. S §14, p. 110 includes a single counterterm. D38 handles attachment and D55 handles omission of external propagator factors.

The completely empty diagram, with no vertices or external fields, satisfies D40 vacuously. The textbook insertions have vertices. The statements use correlators with external fields and positive interaction order, so the empty diagram never enters them. Self-contractions at a single fermion-bearing gauge vertex lead to a bridge or isolated component in the vertex sum. A closed fermion cycle with an odd number of photon attachments cancels against its reversal (Furry's theorem). Reversing a single cycle changes the sign even when there are two odd cycles. The finite-prescription algebra uses $C(\gamma^\mu)^tC^{-1}=-\gamma^\mu$ and $C\widetilde S(p)^t C^{-1}=\widetilde S(-p)$; two-point insertions transform without an additional minus sign. The change of independent momenta preserves the staged integral (D51).

**Check.** For three gauge vertices, $\sigma=(x\ 2\ 1\ 3)$, external photon at 1 and photon pair $(2,3)$ form a triangle. Deleting any line leaves a walk. Moving the external photon to an end of the fermion path instead creates a bridge.

**Result.** Different for the completely empty graph. Same on the nonempty graphs used here, with odd-loop cancellation.

## D41

**Fermionic Wick sign**

[FermionSign.lean](../../QED/Frozen/WickModel/FermionSign.lean#L32)

```lean
def fermionSign {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf nA κ) : ℤ :=
  (-1) ^ Fintype.card (Wick.FermionVertex κ) * (Equiv.Perm.sign C.1.1 : ℤ)
```

For $v=\lvert V_F\rvert$, the Wick sign is $(-1)^v\operatorname{sgn}(\sigma)$.

**Books and conversion.** W (6.1.25–26), p. 270 and PS (4.119–120), p. 120 show the closed-loop minus sign and external fermion exchange sign. Starting with the ordered external products $\Psi\bar\Psi$ and vertex bilinears $\bar\Psi\Psi$, exchange each vertex pair to get $(-1)^v$. Permute the barred positions to match $\sigma$, giving its parity. For one external pair, a closed fermion cycle of length $r$ contributes $(-1)^r(-1)^{r-1}=-1$, whereas the open cycle contributes $+1$.

**Check.** With one external pair and three vertices, $\sigma=(x\ 1)(2\ 3)$ has even parity. The full sign is $(-1)^3=-1$.

**Result.** Same

## D42

**Closed fermion loops**

[ClosedLoop.lean](../../QED/Frozen/WickModel/ClosedLoop.lean#L30)

```lean
abbrev ClosedLoop {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf nA κ) : Type :=
  {q : Quotient (Equiv.Perm.SameCycle.setoid C.1.1) //
    ∀ i : Fin nf, Quotient.mk _ (Sum.inl i) ≠ q}
```

Take the permutation cycles of $\sigma$ and retain those containing no external labels. A fixed point is a one-element cycle.

**Books and conversion.** W (6.1.25), p. 270 gives the closed chain of propagators; LL p. 308 gives its spinor trace. Following each pairing then the bilinear traverses a permutation cycle. Cutting at external labels produces open paths; those cycles with no cut give closed traces.

**Check.** For $(x_1\ 1\ x_2\ 2)(3\ 4)(5)$, the closed cycles are $\{3,4\}$ and $\{5\}$.

**Result.** Same

## D43

**Flavours at vertices**

[Flavoring.lean](../../QED/Frozen/Graded/Flavoring.lean#L20)

```lean
abbrev Flavoring (F : Type) {N : ℕ} (κ : Fin N → Wick.VertexKind) : Type :=
  Wick.FermionVertex κ → F
```

A flavouring is a function $\phi:V_F\to F$. A vertex bilinear has one species, with the same label for its two fields. Fermion counterterms also carry a label.

**Books and conversion.** PS (10.38), p. 331 supplies the bilinears. Repeat these for each species and convert its fermion counterterm via $X_{PS}=-X_p$ and $\delta_{m,PS}=M_f\delta_m$. BS (33.17), p. 336 uses regulator species in loops. Extending the counterterm vertices to them is a scheme choice.

**Check.** A vertex counterterm with flavour mass $M_f$ has mass insertion $-iM_f\delta_m$. If $\delta_m$ is common, the auxiliary masses enter the factors individually, as in D14. The same sharing of the gauge counterterm preserves $\sum_f c_f\delta_1=\delta_1\sum_f c_f=0$.

**Result.** Our choice (regulator species have counterterm vertices too)

## D44

**External and internal field flavours**

[FermionFlavor.lean](../../QED/Frozen/Graded/FermionFlavor.lean#L18)

```lean
def fermionFlavor {F : Type} (Φ : Lepton.Flavors F) {nf N : ℕ} {κ : Fin N → Wick.VertexKind}
    (φ : Flavoring F κ) : Fin nf ⊕ Wick.FermionVertex κ → F
  | .inl _ => Φ.openLine
  | .inr t => φ t
```

Extend $\phi$ to $h:X\to F$ with $h(x_i)=f_0$ for every external pair and $h(t)=\phi(t)$ internally.

**Books and conversion.** W (6.1.13), p. 262 includes the Kronecker delta on species; LL §77, p. 305 requires paired operators of the same species. Here the external species is common to all external pairs.

**Check.** If $f_0=0$ and $\phi(1)=2$, then $h(x)=0$, $h(1)=2$.

**Result.** Same for the specified same-species external pairs

## D45

**Flavour-conserving pairings**

[Preserves.lean](../../QED/Frozen/Graded/Preserves.lean#L19)

```lean
def Preserves {F : Type} (Φ : Lepton.Flavors F) {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction nf nA κ) (φ : Flavoring F κ) : Prop :=
  ∀ a, fermionFlavor Φ φ (C.1.1 a) = fermionFlavor Φ φ a
```

A contraction preserves $\phi$ if $h(\sigma(a))=h(a)$ for every $a\in X$.

**Books and conversion.** W (6.1.13–16), p. 262 and LL p. 305 impose species conservation. The species-diagonal Dirac inverse gives a product of deltas $\prod_a\delta_{h(a),h(\sigma(a))}$, precisely the filter in this definition.

**Check.** With $\sigma=(x\ 1)(2\ 3)$, $f_0=0$ and three flavours, the allowed vertex labels are $(0,0,0),(0,1,1),(0,2,2)$.

**Result.** Same

## D46

**Weight of closed fermion loops**

[LoopWeight.lean](../../QED/Frozen/Graded/LoopWeight.lean#L22)

```lean
noncomputable def loopWeight {F : Type} (Φ : Lepton.Flavors F) {nf nA N : ℕ}
    {κ : Fin N → Wick.VertexKind} (C : Contraction nf nA κ) (φ : Flavoring F κ) : ℝ :=
  ∏ q : ClosedLoop C, Φ.coeff (fermionFlavor Φ φ q.1.out)
```

For each closed cycle $q$ choose a representative $r_q$. The weight is $\prod_q c_{h(r_q)}$.

**Books and conversion.** BS (33.17–18), p. 336 places one weight outside each trace. Its fraction becomes D26 by $p_{BS}^2=-p^2$, $X_{BS}=-X_p$ and the pairing factor $1/i$ (24.4), p. 231. D45 makes the label constant around a cycle, so the weight is independent of the representative. D41 supplies the separate minus sign.

**Check.** At masses $1,2,3$ take weights $1,-8/5,3/5$. Both moment sums vanish. A two-vertex closed cycle gives $T_0-8T_1/5+3T_2/5$, where $T_f$ is its fixed-flavour trace. With no cycles the empty product is 1.

**Result.** Same after change of conventions, on the preserving flavourings
