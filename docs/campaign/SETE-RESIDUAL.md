# Route K, set (e): does the divergent residual cancel in both schemes?

Date: 2026-12-24. Packet sete-residual. Offline computation; no Lean was compiled and nothing here is
a formal proof. Status marks: **[C]** computed (exact, mod p, or numerical as stated), **[A]** argued
on paper, **[O]** open.

> **Engine fault found on 2026-12-24.** The margins below that come from `forest.py`, `nsm.py` and `nsmd.py` in
> families with soft terms (f3b, f3g, f3i, f3j; also F1 of f2a) could miss dropped series terms and are not
> established by those runs. f3h (`hmar.py`) uses other code. Repaired reruns:
> [SETE-MARGINS-SHARP.md](SETE-MARGINS-SHARP.md). Face identities and integrals do not use the margin scans.

## 1. Verdict

**Two loops: holds. Three loops: every face tested cancels, with undamped soft terms (sections 7a, 8), and
no known obstruction is left. This is not yet a proof: the items marked [A] and [O] below remain.**

- **Two loops [C].** Face values plus counterterms tend to **−67/3** in both schemes (units (α/4π)²)
  with the original soft terms, and the subtracted integrals supply the rest of the known coefficient.
- **Three loops, UV and mass part.** [C] factorization checks on the families, plus an [A] forest
  argument. All UV constants cancel, and no pole times O(d−4) term is left.
- **Three loops, one soft photon.** f3i C and f3j C are −4·J·F2_2 of their interiors at random d; f3h C₂
  and f3b E match F1 at d = 4 **[C]**.
- **Three loops, two soft photons.** All coefficients are 16·J(label)·F2_1, at d = 4 and at random d,
  and equal those of F1 **[C]**. The combination `r₂` of section 7 is identically absent.
- **f3h [C].** Closed-form undamped terms, margin 1 at d = 4. No damped term is kept anywhere.
- **Ten-family bookkeeping (section 9b.2).** All 111 forest terms are listed and typed; the face counts
  equal the counterterm insertion counts. Every one-loop finite constant is scheme independent [C].
- **Two-loop scheme constants (section 9c).** `Δt₂·F2_1 + Δμ₂·F2_1′ + Δcontact₂ = 0`, with no
  numerical error, but by an argument [A] resting on one exact computation [C]. For large Λ the model
  equals DR with photon mass λ plus local heavy-photon insertions V, W, Q. Those insertions satisfy
  V = W at one and two loops (60 digits, three values of d) [C], so on-shell renormalization absorbs
  them. Δt₂, Δμ₂ and Δcontact₂ were **not** computed separately.
- **Open [O], precisely:** (i) a proof of the large-Λ expansion used in 9c, which is standard but
  argued here; (ii) the one-soft faces f3h C₂, f3b E, f3e E and the matching F₁ faces at d ≠ 4, which
  this packet did not reach. All majorants remain to be built.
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
| two-loop vertex blocks: f3a P,Q; f3b P; f3c P,Q; f3d P,Q; f3g P,Q | 1 | exactly the one-loop F₂ integrand |
| one-loop self-energy blocks: f3b, f3g, f3j A; f3h A,B | 2 | `m(1+3x) + w(3x−2)`, see below |
| two-loop self-energy blocks: f3i, f3j P | 3 | F2_1, F2_1′ and one contact function |

f3e and f3f follow by mirror symmetry [A].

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
| (1,1,2) and (2,1,1) crossed | f3b D: 16; f3e D: 16 (random d) | f2a: 16 each |

- One soft photon: −4·J on both sides, in F1_1 against f2b D, and in f3j C against F2_2[f2b] (random d,
  both masters). So 16 = (−4)².
- The sign of the F₁ column was checked separately: the embedded two-loop families carry a factor −1
  from the auxiliary tadpole line, confirmed against the direct densities of f2a and f2b.
- **In DR [C]:** all six D-type faces (f3j, f3g, f3b, f3e, f3h twice) give exactly 16 at two random d,
  from the target labels alone. Labels whose hard part is scaleless vanish there, so no completion is
  needed. For crossed labels the comparison uses the eikonal relation D₄ = D₃ + D₆ (f3g) or its
  analogue. The F₁ column was read off the target labels at symbolic d: it is independent of d.
- **f3i C [C]:** −4·J(1,2)·F2_2[f2a] on all five masters at two random d.

**Consequence.** `s′ = s` and `S₂′ = S₂` in each scheme, before any limit, so
`a₃ = J₃ − j₁J₂ + (j₁² − j₂)F2_1`. No limit of soft constants is needed. [C], for the ring identity
and for both columns of coefficients in both schemes.

**Two loops with the new term [C].** The f2b subtracted integral becomes 29 (28.99998 by quadrature,
29.0000000 as bare − faces in DR). The residual moves by −20 in both schemes, so the total is unchanged.

**Ray margins with undamped terms [C]** (on-shell mass in the one-loop self-energy blocks, d = 4 unless stated):

| object | terms | coverage | min margin |
|---|---|---|---|
| f3j | 12 | all 518 vectors, ray entries ≤ 4 | 1 |
| f3j, random d, K mass in A | 12 | all 518 vectors, ray entries ≤ 4 | 1 |
| f3b | 18 | all 1394 vectors, ray entries ≤ 3 | 1 |
| f3g | 8 | all 1071 vectors, ray entries ≤ 3 | 1 |
| f3i | 12 | all 382, ray entries ≤ 3 | 1 |
| F1 of f2a | 13 | all 753, ray entries ≤ 3 | 1 |
| f3h, F1 of f2b | — | section 8 | 1 |

No nonpositive margin was found. The entry bound is below the largest ray entry found in SETE-E6P0
(7), so "all" means all rays of the enlarged fan within the stated bound.

## 8. f3h and the label (3,1): settled at d = 4

Block variables: for a self-energy block (photon a, electron e), `w = 1/(a+e)`, `x = e/(a+e)`,
`δ = a·x`. `D₀ = k²`, `D₃ = (k−p)²+1` for the outer loop. After the inner loops are integrated at fixed
k, each density is a polynomial in `w, x, D₀, D₃` with weight
`exp(−Σ e²w − a₀D₀ − bD₃)`, `b = a₃ + Σδ`. A monomial `D₃ⁿ` *is* a plain label of the outer loop.

Write `ρ = x(1+x)(2−x)` and `m̂ = 2w + 2x − x²` (the on-shell label (1,1) of the inner loop).

**On-shell mass is pointwise [C].** In F1[f2b] the most singular coefficient is exactly
`−256[w(1+3x) + ρ]`, the integrand of m₁. With on-shell mass in A it cancels identically.

**F1 of f2b, closed form [C]** (raw normalization, factor −1/8 to F1):

    E  : −256·[(1−x)²D₃ + m̂] − 128·D₃,   b = a₃+δ      labels 2×(3,1) and (2,2)
    AE : −256·m̂,                          b = a₃        its on-shell mass part
    C₂ : D₃·κ,  b = a₃,
         κ = −384 + 256·δ·ρ + (1280/3)x + (3712/3)x² − (3520/3)x³
    C₂E: D₃·[−256(1−x)² − 128 + 256·δ·m̂], b = a₃

Subtracted density: `(1,A,P,PA) − (E−AE) − C₂ + C₂E`; C₂ is taken after the A subtraction.
**Margin 1 on all 735 admissible integer directions with entries −6…3.** Omitting E or C₂ gives 0.

**f3h, closed form [C].** After on-shell mass subtraction in A and B, C-orders 0 and 1 and D-orders 0
and 1 vanish identically, so the feared power divergence is absent.

    D  : 1536·x₂(2−x₂²)·D₃·[(1−x₁)²D₃ + m̂₁],  b = a₃+δ₁;   AD: same with D₃·m̂₁ only,  b = a₃
    C₂ : D₃²·K(x₁,x₂,δ₁,δ₂),  b = a₃              label (1,2) only, no D₀ term
    C₂D: 1536·x₂(2−x₂²)·D₃²·[(1−x₁)² − δ₁m̂₁], b = a₃       and 1↔2 for E

K is a symmetric polynomial with 25 terms, variable `CC` of `hC2.py`.

**Coefficients of the C₂ faces [C]**, integrated over the hard blocks with a photon mass and a
Pauli–Villars photon, bare density minus on-shell mass, exact to 10⁻³¹ at further regulators:

| | coefficient |
|---|---|
| F1[f2b], normalized | 4·(F1_1 − m₁/3) |
| f3h | 8·F2_1·(F1_1 − m₁/3) |
| f3b E, F2_1 part | F2_1 × (C₁ face of F1[f2a]), equal pointwise mod p |

- The m₁/3 term comes from the `−(2/3)·graph` part of the K mass row (section 4). It has the same
  relative size in both.
- f3h has 8, not 4: it contains both outer positions of the external vertex, `−4·2σ` with `σ = −F1_1`.
  The middle position of F1[f2b] (−4·F1_1) belongs to f3j C. So the f3h coefficient alone is *not*
  F1[f2b]·F2_1; the sum over families is.
- Sum over F1: `4 − 4 − 4 = −4` times F1_1 (f2b, and two faces of f2a). Sum over f3h, f3b, f3e:
  `8 − 4 − 4 = 0`. Together with f3j C and f3i C this is `−4·J·F2_2`, as the ring identity needs.
  The value −4·F1_1 for one f2a face is [A] (δ₁ = δ₂), not integrated.

**f3h margins with these terms [C]:** 1 on all 45 vectors (all fan rays with entries ≤ 6), and 1 on 1773 random
admissible directions. Controls: bare −1; without C₂ 0; without the C₂D terms 0.

f3h keeps no damped term.

## 9. What changes in route K

1. **Replace the damped soft terms** by the closed forms of sections 7a and 8. The factor
   (lead U_S/U_S)⁴ goes away, together with the need for a "two-soft constant" lemma.
2. **Use the on-shell mass** in all five one-loop self-energy blocks.
3. **Add packets for the two-loop constants** of section 5; they were not in the E6P0 plan.
4. **Close by sums, not by families:** only the ten-family sum with the counterterms has a finite
   residual.

### Can f3j start now as the pilot?

**Yes, for the domination part of f3j near d = 4 with the undamped terms and the on-shell mass. Not for a closing lemma, which
needs all families.** It does not depend on f3h: the f3j terms use label (2,2) and label (1,2), and the
shared label (2,2) is fixed on the F₁ side by the `−128·D₃` part of f2b E.

Evidence it rests on:

- subtracted f3j, 12 undamped terms: margin 1 on all 518 vectors, at d = 4 and at two random d with
  the on-shell mass in A (closed form for all d, section 9b.1), and at a random d with the K mass in A
  (ray entries ≤ 4) [C]. So no (d−4)ᵏ coefficient has margin below 1;
- its D face is 16·J(2,2)·F2_1 and its C face −4·J(1,2)·F2_2[f2b] at random d [C], and F1 of f2b carries
  the matching coefficient of label (2,2) at symbolic d [C];
- f3j's completion is known for all d, unlike those of f3b, f3g, f3h, f3i;
- the two-loop analogue f2b with an undamped soft term was carried through to the right number (section 7a) [C];
- the soft terms of f3h, now fixed, have margin 1 and do not alter any f3j term (section 8) [C].

What it does not rest on, and could still go wrong: no majorant has been built; margins are ray checks,
not a proof of integrability; the E6P0 certificates for the damped terms do not carry over; the f3j
block P uses the K mass at two loops, and the finite constant this leaves (μ₂ of section 5) is needed only
at closing time. Its scheme independence is open (section 9b.2); that affects the closing value, not the
f3j domination.

## 9b. f3j with on-shell mass at generic d, and the ten-family bookkeeping

### 9b.1 On-shell mass at generic d [C]

> **Correction, 2026-12-24.** The non-mass shape that matches the counterterms exactly away from d = 4 is
> **(d+2)x − 4**, not 3x − 2 (they agree at d = 4 up to a factor 2). The mass row `f_d`, `ρ_d` stands, but
> the coefficient M must be read off with the new shape. The margins stated here are 1 with the new shape
> too. Reason, evidence and consequences: [SETE-MARGINS-D.md](SETE-MARGINS-D.md).

The one-loop on-shell mass integrand is `[2 + (d−2)x]·V^(−d/2)·e^(−Vx²)` (labels of `F1aS0`: 4, d−2, 2−d on (1,1), (0,1), (1,0),
fitted at d = 3…7). Lifted to the parent powers (1,2) it is, exactly,

    α_e · V^(−d/2) · [ f_d(x)/V + ρ_d(x) ] · e^(−Vx²),
    f_d = 2 + (d²−4)x/2,   ρ_d = x(2−x)(2 + (d−2)x).

At d = 4 this is `2[(1+3x)/V + (1+x)x(2−x)]`, the recipe of SETE-E6P0. The leading A coefficient of
f3j times V³ is linear in x at a random d as at d = 4, so it splits uniquely as
`M·f_d/2 + N·(3x−2)`. Here `(3x−2)` is the unique linear shape whose UV weight vanishes for every d.
The on-shell term `M·μ_d` is therefore defined for all d.

**f3j margins, 12 undamped terms, on-shell mass with these shapes:** 1 on all 518 vectors at d = 4,
d ≡ 987654321 and d ≡ 55555555557 (mod 2⁶¹−1). At d = 4 the generic code reproduces the earlier run.

**O(d−4) terms.** Every Laurent coefficient along a ray is a polynomial in d. Its value at a random d
is nonzero unless the polynomial vanishes, so the random-d margin is the minimum of the margins of
all its (d−4)ᵏ coefficients. Hence no (d−4)ᵏ coefficient has margin below 1 at any ray in the list.
d = 4 + (small rational) is just another generic residue mod p, so the residues tested are not near 4.
Caveat: the engine keeps the power U⁻² of d = 4. The factor U^((4−d)/2) moves every ray order by
O(d−4), so the statement is for d near 4, which is all that is needed.

### 9b.2 Ten-family bookkeeping

Sign of a forest term: (−1)^(number of elements). Each term's integrated value is the product of the
element constants times the reduced object. Forests (SETE-E6P0 and sections 7a, 8):

| family | forests (111 terms in all) | elements |
|---|---|---|
| f3a | 1 P Q A B AB PA QB | A,B 1-loop vertex → f2a; P,Q 2-loop vertex → F2_1 |
| f3b | 1 P B A PA BA, ×{1, D, E, DE} (18) | B vertex → f2b; A SE → f2a; P 2-loop vertex; D two-soft (1,1,2); E one-soft |
| f3c | 1 P Q | P,Q 2-loop vertex |
| f3d, f3f | 1 P Q A PA QA | A vertex → f2a; P,Q 2-loop vertex |
| f3e | mirror of f3b (18) | A vertex → f2b; B SE → f2a; D two-soft (2,1,1); E one-soft |
| f3g | 1 P Q A PA QA D AD | A SE → f2a; P,Q 2-loop vertex; D two-soft (1,2,1) |
| f3h | 1 A B AB, ×{1, C₂, D, E}, DC₂ ADC₂ EC₂ BEC₂ (20) | A,B SE → f2b; C₂ one-soft (two-order); D,E two-soft (3,1) |
| f3i | 1 P A B PA PB C PC AC BC PAC PBC | A,B vertex → f2b; P 2-loop SE → F2_1; C one-soft → F2_2[f2a] |
| f3j | 1 P A PA C PC AC PAC D AD CD ACD | A SE → f2b; P 2-loop SE; C one-soft → F2_2[f2b]; D two-soft (2,2) |

**Counts [C]** (`book.py`, from the forest lists). They equal the counterterm insertions of the
quenched theory:

| face type | reduced object | found | counterterm insertions |
|---|---|---|---|
| one-loop vertex | f2a, f2b | 4, 4 | 4 internal vertices of each two-loop graph |
| one-loop SE | f2a, f2b | 3, 3 | 3 internal electron propagators of each |
| two-loop vertex | one-loop graph | 12 | 6 two-loop vertex graphs × 2 vertices |
| two-loop SE | one-loop graph | 2 | 2 two-loop SE graphs × 1 propagator |
| one-soft | F2_2[f2a], F2_2[f2b]; F₁ faces of f2a (2), f2b (1) | 5 | external-vertex positions; F1_1·a₂ soft part |
| two-soft | F2_1 | 6 | F1_2·F2_1 soft part, label by label |

**Pairing with the counterterm polynomial.** Vertex and k̸ faces enter only through
`t₁ = 2(w₁−v₁)`, `t₂`; mass faces through `μ₁ = m₁ − Y₁`, `μ₂`; soft faces drop out by `s′ = s`,
`S₂′ = S₂` (section 7a); contact rows are finite. `ring4.py` checks the identity
`a = K2(y; μ)/(1 + K1(y; μ))` exactly to order x³, with independent K constants **[C]**.

**One-loop constants are scheme independent [C]** (`sch1.py`, `sch2.py`). For each face row, compare
the finite part (DR, Γ(1+ε) removed, minus the model, log Λ² removed) with its pole coefficient. The
block integral factorizes as (block scale integral) × (reduced integral at d), so this is a
one-dimensional computation:

| row | pole | DR − model | ratio |
|---|---|---|---|
| vertex block (f2a, both) | 1 | −1/2 | −1/2 |
| SE graph row (f2b A) | −1 | 1/2 | −1/2 |
| SE mass row (f2b A) | 3 | 5/2 | 5/6 |
| on-shell m₁ | 3 | 5/2 | 5/6 |
| contact rows | 0 | 0 | — |

Within each Ward class the ratio is the same, so every pole-free combination has no scheme
difference: `t₁` and `μ₁` are the same in both schemes. The vertex row includes the d-dependence of
its reduced integrand, `(d−2)²(d+2)(d+4)/8` times F2_1's (exact, pointwise).

**Two-loop constants [O].** With the one-loop constants written as pole × (L + ρ_class) + finite
(`cas.py`), `t₂ − 2(w₂−v₂)` and `μ₂ − (m₂−q₂+w₂)` still contain L and ρ. Their scheme independence
therefore rests on the two-loop K constants v₂, w₂, q₂ of the twelve two-loop vertex blocks and two
two-loop SE blocks, together with m₂ in both schemes. None of these was computed. They multiply only
F2_1 and F2_1′, so a₃ in the two schemes can differ at most by one number of the form
`Δt₂·F2_1 + Δμ₂·F2_1′ + Δ(two-loop contact)`.

**Status of every input:**
- generic d [C]: f2b A rows; f3j C, f3i C; all six two-soft faces and F₁'s two-soft function; one-loop
  scheme constants; f3j margins.
- d = 4 only [C]: the other UV face factorizations; f3h C₂, f3b E (f3e E by mirror); margins of f3b,
  f3g, f3h, f3i.
- argued [A]: the forest grouping (Bogoliubov); one f2a one-soft face −4·F1_1.
- open [O]: one-soft faces f3h C₂, f3b E, f3e E and F₁'s one-soft faces at d ≠ 4. The two-loop
  constants are replaced by section 9c.

## 9c. Two-loop scheme constants via heavy-photon insertions

**Why not block by block.** The 12 + 2 two-loop K constants are needed in both schemes, each to a
finite part under poles up to 1/ε². Their differences enter t₂ and μ₂ next to the one-loop constants
(`cas.py`). That would be about 30 two-loop projective integrals with large cancellations, so it was
not attempted. The formulation below computes the scheme difference by itself.

**Formulation [A].** Write the model photon as `1/(k²+λ²) − 1/(k²+Λ²)`. Then expand a model
integral for Λ ≫ m, λ by regions. This is the standard large-mass expansion; it is argued here, not
proven.
- **All loop momenta soft.** The Pauli–Villars term is a power series in 1/Λ², so this region is the
  DR integral with photon mass λ at leading power.
- **Some loops heavy.** The heavy loops form 1PI subgraphs of the electron line. Expanded in m and in
  their external momenta at leading power, a self-energy subgraph gives `W·k̸ + Q·m`, and a vertex
  subgraph gives `V·γ^μ`.
- **Massless photon pairs.** A term with two massless photons in the doubly heavy region is scaleless.
  The pairs (PV, PV), (PV, 0) and (0, PV) carry the signs +, −, −.
- **Result.** In the model, each n-loop subgraph acts as the DR one with an extra local counterterm
  `(δ₁, δ₂, δ_m) += (V_n, W_n, Q_n)`, for n = 1, 2. Three-loop insertions multiply F2_0 = 0, or enter
  1 + F̂1 only at e⁸.
- **Why it is absorbed.** If `V_n = W_n`, every graph of order e^{2n} carries 2n internal vertices
  and 2n internal propagators. The extra counterterm then multiplies the whole vertex function by one
  factor `Z_h = 1 + W₁ + W₂`, and the mass shifts by `(1+Q)/Z_h`. `a = F̂2/(1+F̂1)` is blind to
  `Z_h`, which is ring4's statement that u drops out. The on-shell condition fixes the mass in each
  scheme.
- **Conclusion.** Hence `a₃(model; λ, Λ) = a₃(DR with photon mass λ) + O(1/Λ)`, identically.
- **Link to route K.** The subtracted integrals are common, and `s′ = s`, `S₂′ = S₂` hold in each
  scheme. By section 9b.2 the difference is therefore exactly `Δt₂·F2_1 + Δμ₂·F2_1′ + Δcontact₂`, so
  that combination is 0.
- **IR step [A].** This compares the model with DR at photon mass λ. The UV block constants are
  continuous as λ → 0, so the same holds against DR with a massless photon.

**Computed [C]** (`heavy.py`, `heavy2.py`). Dirac traces are done symbolically in d. The vacuum
integrals are exact Γ-function formulas: one-loop tadpole, two-loop with one or two massive lines.
Everything is evaluated at d = 3.7183, 4.3141 + 0.2i and 5.137 with 60 digits.
- `V₁ − W₁ = 0` to 10⁻⁶⁰.
- `V₂ − W₂ = 0` to 10⁻⁵⁸. This holds separately for each photon assignment (PV, PV), (PV, 0) and
  (0, PV), and separately for the rainbow and the crossed topology (V summed over insertion points).
- V is the zero-momentum vertex insertion; W is ∂/∂p, including the photon line of the crossed
  graph. Their equality after integration is therefore a real Ward-identity check of the code.

**Validation [C]** (`heavy_m2.py`). The model on-shell mass is computed as
`m_n(model) = m_n(DR) + heavy insertions`, with `L = ln Λ²`.
- **One loop.** The result is `3L + 3/2`, the textbook Pauli–Villars mass shift. It also agrees with
  section 9b.2 (model finite part 3/2).
- **Two loops.** The input is the DR value m₂ = −9/(2ε²) − 45/(4ε) − 15.8310029 from the certificates
  (closed form 199/8 − 5π² + 8π² ln 2 − 12ζ₃). The poles cancel against the heavy two-loop pieces as
  ε → 0: the result is stable to 10⁻⁵ at ε = 10⁻⁶ and extrapolates in ε.
- **Model value.** In the certificate's sign convention, m₂(model) = −(9/2)L² − 3L + 11.7794587. The
  cubic check is 10⁻²⁴. The L² coefficient 9/2 = 3²/2 is the one fixed by the one-loop logarithm. No
  outside value of the constant 11.77946 was found to compare with.
- `a1SixSetE` was not used anywhere.

**What this does not give.** It does not give the separate numbers Δt₂, Δμ₂, Δcontact₂, which
depend on how K splits blocks. It gives only their combination in a₃.

**For the formal proof.** The smallest reformulation that avoids two-loop K constants is to prove
the model-side statement above instead. Model bare quantities equal DR(λ) bare quantities with
counterterm-shaped insertions V = W, Q. This needs the ten closed-form heavy constants (V, W, Q at one
and two loops, and the three photon assignments) and a large-Λ bound for the soft region. It replaces
scheme constants block by block.

## 10. Limits

- Section 9c: the large-Λ expansion is argued, not proven. V = W was checked numerically at three
  values of d, not symbolically. The IR step from DR(λ) to DR with a massless photon is argued.
- Not tested: f3h C₂ and f3b E in DR at d ≠ 4; f3e margins (mirror of f3b [A]); f3b, f3g, f3h, f3i
  margins with undamped terms at d ≠ 4.
- f3a, f3c, f3d, f3f have no soft term and no one-loop self-energy block, so nothing changes for them
  and the margins 1 of SETE-E6P0 stand.
- Factorization checks are at d = 4, except f2b A and the C and D faces of section 7a (generic d). Ranks and spans are mod
  2⁶¹ − 1 with random points; the error probability is negligible, but this is not a proof.
- Margins are ray margins at d = 4, as in SETE-E6P0; no majorant was constructed.
- The f2a quadrature has heavy tails, so its quoted error may be too small.
- That the soft terms used for the lower-loop margins are the ones inherited from the three-loop
  faces is argued, not checked.

Orchestrator check, 2026-12-24: the counterterm formula for a₃ (section 2) and the soft identity of
section 7 were rederived separately by series expansion, the known two-loop value was recomputed from
its closed form, and `dr3.py` was rerun. The face coefficients and margins of section 7a were not
independently checked.

Second orchestrator check, same day, by rerunning the study's own scripts (not independent code):
F1[f2b] margins (`f1b_new.py`), f3h margins with the controls bare and without C₂ (`hmar.py`), and the
f3h C₂ coefficient `8·F1_1 − (8/3)·m₁` (`hint.py`) all reproduce.

Third orchestrator check, same day: the one-loop scheme differences of section 9b.2 for the mass (5/2)
and the graph row (1/2) agree with the textbook on-shell mass shift and Z₂ in the two schemes, computed
separately. `book.py` and `ring4.py` were rerun and reproduce.

Fourth orchestrator check, same day: V₁ = W₁ was rederived by hand in dimension d, and the closed form of
m₂ was re-evaluated. `heavy2.py` and `heavy_m2.py` were rerun and reproduce. The large-Λ expansion and the
infrared step of section 9c remain arguments, not checked results.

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
| `nsm.py`, `nsmd.py`, `f1a_new.py` | margins of section 7a (d = 4; random d; F1 of f2a) |
| `gend2.py`, `f1d.py`, `softCi2.py`, `gq.py` | D faces, F₁ two-soft function and f3i C at random or symbolic d; f3g Q |
| `nsmd.py` (`DIMD`, on-shell at d), `lin.py`, `osd.py` | section 9b.1 |
| `book.py`, `cas.py`, `sch1.py`, `sch2.py` | section 9b.2 |
| `heavy.py`, `heavy2.py`, `heavy_m2.py` | section 9c: heavy insertions, V = W, model mass shift |
| `rb2.py`, `ser.py`, `f1b_new.py` | section 8: outer-loop representation, F1 of f2b |
| `h3.py`, `hC2.py`, `hint.py`, `bE.py`, `hmar.py`, `hbf.py` | section 8: f3h and f3b E |
