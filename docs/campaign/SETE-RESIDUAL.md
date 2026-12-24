# Route K, set (e): does the divergent residual cancel in both schemes?

Date: 2026-12-24. Packet sete-residual. Offline computation; no Lean was compiled and nothing here is
a formal proof. Status marks: **[C]** computed (exact, mod p, or numerical as stated), **[A]** argued
on paper, **[O]** open.

## 1. Verdict

**Two loops: holds. Three loops: no obstruction left in the parts tested, provided the soft terms are
redefined (section 7a). Still undecided as a whole, because the f3h region C₂ is not done.**

- **Two loops [C].** Face values plus counterterms tend to **−67/3** in both schemes (units (α/4π)²)
  with the original soft terms, and the subtracted integrals supply the rest of the known coefficient.
- **Three loops, UV and mass part.** [C] factorization checks on the families, plus an [A] forest
  argument. All UV constants cancel, and no pole times O(d−4) term is left.
- **Three loops, one soft photon.** Holds where tested [C] (section 6); f3i C is argued.
- **Three loops, two soft photons.** With the *original damped* soft terms a scheme-dependent
  combination `r₂` survives, whose agreement was never computed (section 7). With *undamped* soft
  terms the two-soft coefficients in F₂ and F₁ are equal label by label **[C]**, so `r₂` is
  identically absent.
- **Open [O]:** the f3h mass/soft region C₂, and with it the soft label (3,1). See section 8.
- **The bare projected sum does not give `a1SixSetE` in DR.** Mass counterterms and the Ward
  (charge) terms are needed there too, and they are the same polynomial as in the model.
- D-67's phrase "a commutative-ring identity valid in both schemes" is justified only with the
  undamped soft terms. With the damped ones the remainder contains scheme-dependent soft products.

If (HE₆) is true and all the majorants exist, the two residuals must agree. That cannot be used in
the proof.

## 2. What each side contains

Notation: `F1_n`, `F2_n` are the n-loop unrenormalized form factors at q → 0 without fermion loops,
per (α/4π)ⁿ; `F′`, `F″` are their one- and two-fold mass insertions; `m_n` are the on-shell mass
shifts.

**Model.** With vertices `1+δ₁`, lines `(1+δ₂)k̸ + (1+δ_m)m`, no photon counterterm and no fermion loop,
the set (e) data at `noLoopRemainder` give, at order e⁶, with `F̂` the mass-renormalized functions,

    a = F̂2/(1 + F̂1),
    a₃ = F2_3 + m₁F2_2′ + m₁²F2_1″ + m₂F2_1′ − F1_1·a₂ − (F1_2 + m₁F1_1′)·F2_1,
    a₂ = F2_2 + m₁F2_1′ − F1_1·F2_1.

- The equality of the counterterm polynomial with this expression was checked symbolically to order
  e⁶ **[C]**. It uses δ₁ = δ₂ and the charge condition. At order e⁴ it reproduces
  `(3d₁ − 2d₂)F₂ + (d₂ − d_m)F₂*`.
- The level-1 remainder enters as `(3d₁ − 2d₂)F2_1 + (d₂ − d_m)F2_1*` with the no-loop order-e⁴
  constants. That `noLoopRemainder` equals those constants is [A], from its definition.
- The level-2 `gaugeCt` enters F₁ only.

**DR.** `setECombination` contains the same terms. The coefficient files state "Ward-identity charge
renormalization, the on-shell mass counterterms", and the pieces are the certificates
`SetECertF1a*`, `F2a*`, `F2b*` (`V0`, `V1`, `V2`, `S0`, `S1`).

From those certificates, `Γ(1+ε)` per loop removed, d = 4 − 2ε **[C]**:

| quantity | value |
|---|---|
| m₁ = F1_1 | 3/ε + 4 + 8ε + … |
| m₂ | −9/(2ε²) − 45/(4ε) − 15.831… |
| F2_2 bare | 18/ε + 54.4933… |
| m₁F2_1′ and −F1_1F2_1 | −12/ε − 28 and −6/ε − 32 |
| a₂/16 | **−0.3441663874382965**, equal to the known no-loop value to 16 digits |
| counterterm part of a₃/64 | −9/(32ε³) − 201/(64ε²) − 10.21099…/ε + O(1) |

The bare ten-family sum therefore has the opposite poles, starting at `+9/(32ε³)`. This is inferred
from the finiteness of a₃; the poles were not computed from the ten families. The sunset expansion
with three massive lines was recalled from the literature; the a₂ value checks it to the order used.

## 3. Two loops (validation)

Families: rainbow f2b (forest {1,A}·{1,D}) and crossed f2a ({1,P,Q}). The d-dependent scaleless
completions of both numerators were fitted from traces in dimensions 3–7 **[C]**; the quartic
polynomials in d pass through all five points, with no spare point. Units (α/4π)².

| | DR, ε → 0 | model, (λ, Λ⁻¹) → 0 | direct quadrature, d = 4 |
|---|---|---|---|
| subtracted f2b | 9.0000000 (bare − faces) | same integral | 8.99999 |
| subtracted f2a | 7.8266711 (bare − faces) | same integral | 7.827 ± 0.034 |
| residual (faces + counterterms) | −22.33333334 | −22.3333333 | — |
| sum | −5.5066622 | −5.5066622 | known: −5.5066622 |

- In the model the faces and counterterms reach several hundred each. The residual depends only on
  λ, with error O(λ): −22.3326, −22.33326, −22.333326 at λ = 10⁻⁵, 10⁻⁶, 10⁻⁷, and it does not
  change visibly between Λ = 10⁶ and 10⁹.
- So −67/3 is obtained from two independent sets of one-loop integrals. The rational form is read
  off from the digits.

## 4. UV faces at three loops

Test: the leading coefficient of each face is a matrix (block parameters × remaining parameters) mod
2⁶¹ − 1. I computed its rank, and compared its row space with complete lower-loop projected
integrands lifted to the same parent. All at d = 4 **[C]**.

| face | rank | what the remaining factor is |
|---|---|---|
| one-loop vertex blocks: f3a A,B; f3b B; f3d A; f3i A,B | 1 | exactly the full F₂ integrand of f2a or f2b |
| two-loop vertex blocks: f3a P,Q; f3b P; f3c P,Q; f3d P,Q; f3g P | 1 | exactly the one-loop F₂ integrand |
| one-loop self-energy blocks: f3b, f3g, f3j A; f3h A,B | 2 | `m(1+3x) + w(3x−2)`, see below |
| two-loop self-energy blocks: f3i, f3j P | 3 | F2_1, F2_1′ and one contact function |

f3e and f3f follow by mirror symmetry [A]. f3g Q was not run separately.

**Self-energy blocks.** In all five cases

    m = 2·(mass insertion on that line) − (2/3)·(lower-loop graph),

the counterterm diagrams. (In f3h the coefficient is 1 on the symmetric sum over both outer lines,
which is the same statement.) The row `w` is not a combination of counterterm diagrams: it contains a
**contact term**, produced by the lift. Its weight `∫x(3x−2)dx` vanishes, so its coefficient has no
UV logarithm.

The contact coefficient was compared at two loops, for f2b A with d symbolic: on the one-loop labels
(1,2), (1,1), (0,2) it is **(256, −128, 128) in both schemes**. The two schemes reach it differently:
DR through the d-dependence of the numerator, the model through the Pauli–Villars term. The other
coefficients have logarithmic parts 3 (mass) and −1 (F₂), as the counterterms require.

**Consequence [A].** Grouping the forest by its innermost block, each UV constant multiplies the
*K-subtracted* lower-loop object, not the bare one. After adding the counterterms it appears only as
(on-shell constant) − (K constant), which is finite with a common integrand. So a pole never
multiplies an O(d−4) remainder. This is the usual Bogoliubov argument; I checked its inputs, not
every coefficient of the three-loop sum.

## 5. The ring identity

Let `K1, K2` be the form factors after subtraction with *independent* constants u, v, w, q for
external vertex, internal vertex, k̸ and mass. Exactly, to order x³ (x = e²) **[C]**:

    a(x) = K2(y; μ)/(1 + K1(y; μ)),   y = x(1 + t₁x + t₂x² + …),
    t₁ = 2(w₁ − v₁),   μ₁ = m₁ − q₁ + w₁,
    t₂ = 2(w₂ − v₂) + 7v₁² − 12v₁w₁ + 5w₁²,
    μ₂ = m₂ − q₂ + w₂ + w₁² − w₁q₁ + 2v₁(q₁ − w₁).

The K constants need not satisfy the Ward identity. The atoms are t₁, t₂, μ₁, μ₂ and the
K-renormalized `K1_n`, `K2_n` with their mass insertions. The external constant u drops out, and the
contact terms add finite coefficients (section 4).

**Lower-loop majorants this requires (d = 4 ray margins) [C]:**

| object | forest | min margin |
|---|---|---|
| δ_m⁽²⁾: S of f2a, f2b | UV only | 1 |
| F1 of f2a | 13 terms, with one- and two-photon soft terms | 1 |
| F1 of f2b | bare soft margin **−1**; 10 terms with on-shell mass and two-order soft term | 1 |
| F2′ of f2a | 10 terms | 1 |
| F2′ of f2b, insertions on all lines | f3h recipe as it stands | **−1** (fails) |

The last row can be avoided. Subtract the **on-shell** mass, not the K mass, in *every* self-energy
block; then `m₁F2_2′` and `m₁²F2_1″` cancel against the mass faces identically [A]. The three-loop
margins survive this change: minimum margin 1 for f3j (12 terms), f3g (8) and f3b (18) **[C]**; f3e
by mirror.

## 6. Soft faces with one soft photon or a one-loop interior

The inner factor is not pointwise the lower-loop integrand; it agrees after integration.

- f2b D: inner factor = −8·F2_1 exactly, at d = 3.5, 3.7, 4.3 and at two regulator pairs (15 digits).
- f3j, f3g, f3b, f3h D (inner one-loop block): proportional to F2_1, with the same constant in all
  four, at four regulator pairs (defect 10⁻³⁵).
- f3b E: a combination of F2_1 and the **on-shell** mass shift m₁ (defect 10⁻³⁴). The mass part is
  what `m₁F2_2′` needs.
- f3j C (two-loop interior): proportional to F₂ of f2b on both masters, with the same d-independent
  ratio at three random d (IBP reduction mod p).

All **[C]**. Not tested: C of f3i (interior f2a) and C₂ of f3h. The factorization of the hard vertex
block in f3b E is argued.

## 7. Two soft photons, original (damped) soft terms

Let `s`, `s′` be the one-photon soft factors in F₁ and F₂, `c₁ = s′ − s`, and `S₂`, `S₂′` the
two-photon soft factors: E-type faces of F1 of f2a, f2b, and D-type faces of f3b, f3e, f3g, f3h, f3j.
With `J_n`, `j_n` the soft-subtracted F₂ and F₁, the following is exact **[C]**, given the
factorizations of section 6:

    a₂ = J₂ − j₁F2_1 + c₁F2_1,
    a₃ = J₃ − j₁J₂ + (j₁² − j₂)F2_1 + c₁(J₂ − j₁F2_1) + F2_1·(S₂′ − S₂ − s·c₁).

- If the soft factors were literally equal, every soft term would drop out identically. They are
  not: lift and damping break the equality.
- Computed **[C]**: `c₁ = −ε` in DR and `c₁ ≈ (π/2)λ` in the model. This vanishes at two loops, which
  is why the two-loop test cannot see the problem.
- The combination `J₂ − j₁F2_1` is UV finite, so the `c₁(J₂ − j₁F2_1)` term vanishes in both schemes.
- In the last bracket `s = 2/ε + …`, so `s·c₁ → −2` in DR; in the model `s·c₁ ~ λ ln λ → 0`. Hence
  `S₂′ − S₂` must itself differ by −2 between the schemes for the residuals to agree. **Not
  computed.**

**What would have to be shown with these soft terms.** `lim_{ε→0}(S₂′ − S₂ − s·c₁)` in DR equals `lim_{λ→0}(S₂′ − S₂)` in the
model. These are integrals over two soft photons and two or three electron lines, with one-loop
interiors already factored out.

### 7a. Undamped soft terms: r₂ disappears

Take as soft term the full lift of a plain label (complete propagators, no damping) times the inner
factor. A label is written by its electron powers. The integral J(label) does not depend on the
parent, so the same numbers appear in F₁ and F₂.

**Coefficients [C]** (mod p, d = 4; every face is spanned by the labels shown and by no other tried):

| label | F₂ side, coefficient of J(label)·F2_1 | F₁ side, coefficient of J(label) |
|---|---|---|
| (2,2) nested | f3j D: 16 | f2b: 16 |
| (3,1) nested | f3h D: 16, f3h E: 16 | f2b: 32 |
| (1,2,1) crossed | f3g D: 16 | f2a: 16 |
| (1,1,2) and (2,1,1) crossed | f3b D: 16; f3e by mirror [A] | f2a: 16 each |

- One soft photon: −4·J on both sides, in F1_1 against f2b D, and in f3j C against F2_2[f2b] (random d,
  both masters). So 16 = (−4)².
- The sign of the F₁ column was checked separately: the embedded two-loop families carry a factor −1
  from the auxiliary tadpole line, confirmed against the direct densities of f2a and f2b.
- f3j D gives exactly 16 at two random d. The other rows are d = 4 only, because the completions of
  f3b, f3g, f3h are known only there; for DR they are [A].

**Consequence.** `s′ = s` and `S₂′ = S₂` in each scheme, before any limit, so
`a₃ = J₃ − j₁J₂ + (j₁² − j₂)F2_1`. No limit of soft constants is needed. [C] for the ring identity;
[A] for DR beyond f3j.

**Two loops with the new term [C].** The f2b subtracted integral becomes 29 (28.99998 by quadrature,
29.0000000 as bare − faces in DR). The residual moves by −20 in both schemes, so the total is unchanged.

**Ray margins with undamped terms, d = 4, on-shell mass [C]:**

| object | terms | coverage | min margin |
|---|---|---|---|
| f3j | 12 | all 518 vectors, ray entries ≤ 4 | 1 |
| f3b | 18 | 390 of 1394, ray entries ≤ 3 | 1 |
| f3g | 8 | 410 of 1071, ray entries ≤ 3 | 1 |
| F1 of f2a | 13 | all 753, ray entries ≤ 3 | 1 |

No nonpositive margin was found. The f3b and f3g rows are samples, not complete checks.

## 8. f3h

- **Mass.** With on-shell mass subtraction in A and B, the double pole on line 3 cancels against
  `m₁F2_2′` and `m₁²F2_1″` before any limit [A]. This is necessary: the bare margin is −1.
- **The same structure occurs in F1 of f2b.** The two-order recipe gives margin 1 there with the
  *damped* soft term (section 5), with a much smaller integrand.
- **D and E faces.** Coefficients match F1 of f2b (section 7a) [C].
- **C₂ face [O].** The s⁰ coefficient of the two-order soft term was not factored. The expected value
  is (soft factor) × (one-loop on-shell constants) × F2_1, cancelling with f3b and f3e by δ₁ = δ₂ [A].
- **Label (3,1) [O].** Alone among the labels it has a logarithmic UV subdivergence and a
  power-divergent region when the outer photon is softest. Undamped, it needs its own mass and C₂
  subtractions. No margin was computed for it, in f3h or in F1 of f2b.

**Smallest open statement.** For F1 of f2b, find undamped E and C₂ terms with on-shell mass in A such
that the margin is ≥ 1; then check that the f3h C₂ face has the same coefficients times F2_1. This is
a two-loop calculation first, and a one-face three-loop check second.

## 9. What changes in route K

1. **Replace the damped soft terms** by lifts of plain labels, with the coefficients of section 7a. The
   factor (lead U_S/U_S)⁴ goes away, together with the need for a "two-soft constant" lemma.
2. **Use the on-shell mass** in all five self-energy blocks.
3. **Add packets for the two-loop constants** of section 5; they were not in the E6P0 plan.
4. **Order of work:** settle section 8 offline before e6j-dom is started for f3h, f3b or f3e. f3j is
   the best supported family, but its majorant must be built for the new soft terms: the E6P0
   certificates for damped terms do not carry over.
5. **Close by sums, not by families:** only the ten-family sum with the counterterms has a finite
   residual.

## 10. Limits

- Not tested: f3i C (interior f2a), f3g Q, f3h C₂, margins of f3h with the new terms, margins of f3a,
  f3c, f3d, f3f, f3i after this change (their soft terms, if any, were not redone).
- Factorization checks are at d = 4, except f2b A, f3j C and f3j D (generic d). Ranks and spans are mod
  2⁶¹ − 1 with random points; the error probability is negligible, but this is not a proof.
- Margins are ray margins at d = 4, as in SETE-E6P0; no majorant was constructed.
- The f2a quadrature has heavy tails, so its quoted error may be too small.
- That the soft terms used for the lower-loop margins are the ones inherited from the three-loop
  faces is argued, not checked.

Orchestrator check, 2026-12-24: the counterterm formula for a₃ (section 2) and the soft identity of
section 7 were rederived separately by series expansion, the known two-loop value was recomputed from
its closed form, and `dr3.py` was rerun. The face coefficients and margins of section 7a were not
independently checked.

## 11. Reproduction

A copy of the scripts is in the untracked folder `.scratch/set_e_residual/` of the laptop checkout.

Scripts in `/private/tmp/claude-501/s/967245993285/scratchpad/residual/` (temporary):

| script | content |
|---|---|
| `dr3.py` | section 2, DR table |
| `ring4.py`, `soft3.py` | ring identities (sections 2, 5, 7) |
| `rfull.py`, `fb_int.py`, `fa_int2.py` | section 3 |
| `fac.py`, `fac3.py`, `restL.py`, `restd.py` | section 4 |
| `low_m.py`, `low_m2.py`, `f1b.py`, `run2.py` | margins of section 5 |
| `inner.py`, `softIn.py`, `softC.py`, `softC2.py` | section 6 |
| `c1.py` | c₁ and s of section 7 |
| `eik.py`, `eik2.py`, `sgn.py`, `gend.py` | coefficients and signs of section 7a |
| `newsoft2.py`, `ns3.py` | two-loop test with the undamped term |
| `nsm.py`, `f1a_new.py` | margins of section 7a |
