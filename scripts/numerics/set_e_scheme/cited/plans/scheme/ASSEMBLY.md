# Assembly: `hresM` and `hresD` in the shape Lean now has

Packet `scheme`, 2026-12-24. Paper only: no Lean, no commit, not refereed. **`hresM`, `hresD` and (HE₆) are open.** This file reduces them to a list of inputs (section 5).
Target: `isFormFactorPair_vertexSetE_pauli_limit_of_diagrams` (`QED/ChainProof/SetECtTotalMain.lean`).
Marks: **[P]** proved on paper, **[X]** exact computation, **[N]** numerical, **[A]** argued, **[S]** from another session, **[L]** proved in Lean, **[O]** open.
ROUTE = `plans/scheme/ROUTE.md`; ROUTE-B, PROOF-SOFT, PROOF-TWOSOFT, CORRECTIONS-SOFT are in `plans/schemeB/`; Astra = `plans/astra3/RESULT.md` (audit in progress).

## 0. Result

    64c = −j₁* a₂* − j₂* F* + y₂* F′* + e*,        e* = lim E(u) (E = 0 for the sharp scheme, under audit)

    64c = 401/2 − (251/3)π² − 150 ζ(3) + 100 π² ln 2 = −121.4565906460,      **c = −1.897759228844**   (sharp damping, all ten families)
    with the pilot subtractions of f3c and f3j:                               **c_pilot = −4.146881252**

- The new number is **j₂* = (−35 + 29π² + 48ζ(3) − 32π² ln 2)/2 = 45.0012140699** (section 3).
- **c has now one independent numerical check [N], passed** (FIN.md, 2026-12-24). The known total enters only through c = a1SixSetE − Σ fin f, which predicts Σ fin f = 2.802738498 (sharp). The ten interior integrals, computed from own Feynman-graph densities, give **2.8112 ± 0.0148**, difference 0.57σ. An error of c below about 0.03 would not be seen. With the pilots' damping the prediction is 5.051860522; that column shares eight families with the first and is not a second test.
- `hmodel` and `hDR` contain no face identity once rm f and rd f are defined as below. All of the comparison sits in `hresM`.
- **Rule for the family packets (section 4, F0): the nested soft term must be T_C applied to the full D letter, exponentials included.** Any other choice leaves a logarithm in f3h and in j₂.

## 1. Definitions

Units: m = P₀.m, λ = m_γ/m, Λ̂ = Λ/m (written Λ below), x = e²/(16π²) per loop. R_u(a) = ∏_i(e^{−λ²a_i} − e^{−Λ²a_i}) over the photon parameters, 0 ≤ R_u ≤ 1, R_u → 1.
g_{f,d} is the subtracted density of family f, of ROUTE 6a, integrated over all Schwinger parameters, with external momenta on shell with mass 1.
I_f(4,λ,Λ) := ∫R_u g_{f,4}. **I_f(d,0,∞) := ∫g_{f,d}** (the integral itself, not a continued value). Any factor that is continuous in d with value 1 at d = 4 belongs to g_{f,d}.
The factor 1/64: 64π⁶x³/e⁶ = 1/64, so the coefficient `a f` of `FamilyDiagLink` is (1/64)·(x³ coefficient of F₂).

| | sharp scheme | f3c, f3j with the pilots' damping (other eight sharp) |
|---|---|---|
| g_{f,d} | UV letters (D1)–(D4), soft letters (D6), nested soft letters (F0) of section 4 | f3c: `cSub d`, f3j: `jSub d` (with their constant prefactors) |
| `a f mγ Λ` | five diagrams of family f; = (1/64)∫R_u·(bare density), if the family link is proved | the same |
| `rm f mγ Λ` | `a f mγ Λ − (1/64)·I_f(4, λ, Λ)` | for f = c, j: `a f − (1/64)·I_f^pilot(4,λ,Λ)`, so rm_f^pilot = rm_f + (1/64)E_f(4,λ,Λ) |
| `dr f d` | any functions with `hasm`; only their sum is used | the same |
| `rd f d` | `dr f d − (1/64)·I_f(d,0,∞)` | rd_f^pilot = rd_f + (1/64)E_f(d,0,∞) |
| `fin f` | (1/64)∫g_{f,4} | fin_f^pilot = fin_f − E_f/64: +0.515591079 is subtracted for f3c, −2.764713103 for f3j |
| E_f := I_f(sharp) − I_f(pilot) | 0 | E_f3c = 32.997829081, E_f3j = −176.941638590 [N], sum −143.943809509 |
| `c` | −1.897759228844 | c + (E_f3c + E_f3j)/64 = −4.146881252 |
| Σ fin f (prediction) | 2.802738498 | 5.051860522 |
| extra input | domination of the sharp f3c and f3j densities | E_f admissible (ROUTE 6b), and the identity for E_f. No independent recomputation of two numbers in E_f3j yet |

If the sharp f3c and f3j densities are dominated, then E_f is admissible, because the pilot densities are dominated in Lean. So the second column costs one more domination run per pilot, and the first column costs the same.
The advantage of the first column is that no E_f has to be evaluated or identified. With the abstract form of `hresM` the values E_f are not needed in either column, only their admissibility.

**Consequences [P].**
1. `hmodel` for f: a f − rm f = (1/64)∫R_u g_{f,4} → fin f. This is `interior_limits` [L] applied to the domination of f. No information about `a f` is used. The same holds for `hDR`.
2. `hresD` follows from `hDR`, `hasm`, `h1`, `hN`, `hN0` with c := a1SixSetE − Σ fin f (ROUTE-B Lemma 1). So Lean may drop it, and `hresM` must then be proved with this c.
3. Proving `hresM` with *this* c needs the D side too: a second evaluation of Σ rd f through the lower-loop functions (TOT-D). See section 5, last remark.

## 2. (TOT-M): the counterterm coefficient

**Notation.** m = 1. F₂ₙ(h), F₁ₙ(h) are the n-loop bare functions of ROUTE section 1 with internal mass 1 + h, at (4, λ, Λ); no argument means h = 0; F′ = ∂_h F_{2,1}(0).
On shell, h = h₁x + h₂x² + …. δ = δ₂ and μ = δm − δ are the level-0 counterterms, δ′ and μ′ the level-1 ones.

**Theorem TOT-M [P, given (i)–(iii)].** For e ≠ 0, m > 0, 0 < λ < Λ, λ < 2, exactly,

    ctCoeff P₀ mγ Λ = (1/64)·( a₃(λ,Λ) − F_{2,3}(λ,Λ; h = 0) ).

*Inputs.* (i) the values `onePv`, `twoPv` are the one- and two-loop functions, with these factors:

    m⁴ onePv(1,0,0) = i e x F_{2,1},     m⁴ onePv(0,1,0) = i e x ∂_hF_{2,1},     m⁴ onePv(0,0,1) = i e x ½∂_h²F_{2,1},
    m⁸ Σ_s twoPv_s(1,0) = i e x² F_{2,2},     m⁸ Σ_s twoPv_s(0,1) = i e x² ∂_hF_{2,2}      (s = 0 is f2a, s = 1 is f2b).

(ii) the on-shell conditions in `IsCtSplit` say 1 + δ_tot = 1/(1 + F̂₁(x; h(x))) and 1 + h = (1 + δm_tot)/(1 + δ_tot), with h the on-shell shift. (iii) δ₁ = δ₂ at both levels [L: `total_ward`].

*Proof.* A vertex carries 1 + δ, an internal line (1+δ)k̸ + (1+δm), that is (1+δ)·(k̸ + 1 + h). A graph with n photons has 2n lines, 2n internal vertices and the external one, so
renormalized F₂ = (1+δ(x))·F̂₂(x; h(x)). By (ii) this is a(x), so its x³ coefficient is a₃. Now expand. With δ = xδ₍₁₎, μ = xh₁, δ′ = x²δ₍₂₎ and μ′ = δm′ − δ′ we have x²h₂ = μ′ − μδ. The x³ coefficient minus F_{2,3} is

    δ₍₁₎F_{2,2} + h₁∂_hF_{2,2} + δ₍₁₎h₁∂_hF_{2,1} + h₂∂_hF_{2,1} + h₁²·½∂_h²F_{2,1} + δ₍₂₎F_{2,1},      and   δ₍₁₎h₁ + h₂ = μ′/x².

The products δμ cancel. What is left is, term by term, the argument of `ctTotalValue`: `twoPv ![δ, δm−δ]`, `onePv ![0,0,(δm−δ)²]`, `onePv ![δ′, δm′−δ′, 0]`. The factor is e⁻¹·e·x³·64π⁶/e⁶ = 1/64, and the imaginary part removes i. ∎

*Explicit counterterms* (from (ii)): δ₍₁₎ = −F_{1,1}, h₁ = −m₁, δ₍₂₎ = F_{1,1}² − F_{1,2} − h₁∂_hF_{1,1}, μ′/x² = h₂ − h₁F_{1,1}. The existence of the split is in Lean; these formulas are not, and they are needed only to connect with a₃ as a ratio.
(F′ has limit +4 and equals 0.959 at the test point. The study's m_n and its F′ carry the opposite sign, ROUTE section 1.)

**Numerical check at the point of `plans/p10d`** (m = 1.3, m_γ = 1.1, Λ = 4, e = 0.9; λ² = 121/169, Λ̂² = 1600/169) [N], `work/asm/totm.py`, `totm.out`. Left column: own parametric densities. Right: p10d, evaluated from the Lean definitions.

| quantity, divided by i | from F-functions | p10d | relative |
|---|---|---|---|
| m⁴ onePv(1,0,0)/e | 2.044498289e−3 | 2.044498289e−3 | 9e−16 |
| m⁴ onePv(0,1,0)/e | 4.919613090e−3 | 4.919613090e−3 | 2e−15 |
| m⁴ onePv(0,0,1)/e | −9.249604890e−3 | −9.249604890e−3 | 7e−15 |
| m⁸ twoPv₁(1,0) | 6.270710961e−5 | 6.270710237e−5 | 1.2e−7 |
| m⁸ twoPv₁(0,1) | −3.389332559e−4 | −3.389332272e−4 | 8.5e−8 |
| m⁸ twoPv₀(1,0) | 3.831342430e−5 | 3.831069116e−5; 3.831211895e−5 (its second method) | 7e−5; 3e−5 |
| m⁸ twoPv₀(0,1) | 8.809104e−6 | 8.802529103e−6; 8.807774141e−6 | 7e−4; 1.5e−4 |
| δ = −xF_{1,1} | −5.033442183e−3 | −5.03344e−3 | 4e−7 |
| δm = −x(F_{1,1} + m₁) | −3.156976941e−2 | −3.156977e−2 | 2e−8 |
| whole bracket, p10d's trial level-1 values | −2.8592556e−4 | −2.859253700e−4; −2.8592554e−4 | 6e−7; 5e−8 |
| (64π⁶/e⁶)·x³·64 | 1 | – | 2e−16 |

- The crossed graph (s = 0) agrees only to 4 digits. The difference between p10d's two methods has the same size, so I read it as quadrature error, but it is the weakest entry.
- With the true level-1 values (δ′/x² = −1.51701004, μ′/x² = 16.30576742) **ctCoeff = 0.54233584** at this point, and (a₃ − F_{2,3})/64 gives the same to 16 digits. That last agreement tests only the algebra, since both sides use the same F-functions. *Corrected 2026-12-24:* the first version had 0.54233707. The error was in the f2a mass derivative of F₂, 0.37199837 instead of 0.3720134738, and to a smaller part in F₂ itself, 1.6179975135 instead of 1.6179976187 (found by the laptop session [S]). `totm.py` uses at most 41 nodes for the derivative, and at that step F₂ itself is still wrong by 3e−6. The corrected digits are the laptop session's; I checked that they give ctCoeff = 0.5423358456 in my formula, but did not recompute the derivative on a converged grid. Neither c nor the prediction 2.802738498 uses these numbers: `j2_const.py` reads only `dr_vals.pkl` (DR integrals at d ≠ 4) and closed forms.

**Corollary [P].** If also Σ a f = F_{2,3}(h=0)/64 (this is what `hdiag` with the bare integrals means), then Σ_f a f + ctCoeff = a₃/64, and by ROUTE-B Lemma 4 with J₃ = Σ I_f + E

    **Σ_f rm f + ctCoeff = (1/64)·( E − j₁a₂ − j₂F_{2,1} + y₂F′ )(4, λ, Λ),      exactly, for every 0 < λ < Λ, λ < 2.**

**Powers of 1/m_γ.** ctCoeff contains them: μ²·½∂_h²F_{2,1} behaves like 1/λ (½∂_h²F_{2,1} ~ −(π/2)/λ), and μ∂_hF_{2,2} has one as well. So ctCoeff has no limit, and neither has Σ rm f. Σ rm f contains the opposite powers, because the mass rows
are subtracted inside I_f. The corollary is an identity at fixed (λ, Λ), so nothing is assumed about "logarithms only". What must be true is that each function on the right has a limit, which is section 3.
The mass row must have the on-shell coefficient. The powers cancel with row M as well as with the true insertion, since they differ by a multiple of the reduced graph; only the constant changes. (PROOF-SOFT section 8 says otherwise; withdrawn, CORRECTIONS-SOFT item 1.)

## 3. (LOW): the lower-order functions

Needed: joint limits along `𝓝[>] 0 ×ˢ atTop` of **F = F_{2,1}, F′, j₁, a₂, j₂, y₂** at d = 4, and the same limits for (d, 0, ∞), d → 4. **J₂ is not needed**: the corollary contains a₂, and a₂ is the renormalized two-loop coefficient.

| function | limit | model side | DR side |
|---|---|---|---|
| F | 2 | **[P]** below | [X] |
| F′ | 4 | **[P]** below | [X]; a density for complex d is in `plans/astra3/LIMITS.md` (not read by me) |
| j₁ | 9/2 | **[P]** below | [X] |
| a₂ | −31 + (20/3)π² − 8π² ln 2 + 12ζ(3) = −5.5066621990 | the joint limits of the ladder, S + C and crossed units exist in Lean, `QED/TwoLoop/Unit*`; the packet is to glue them to a₂ | [X] `work/asm/j2_dr.py` |
| j₂ | 45.0012140699 | **[O]** majorant; consistent numerically | [X] up to a PSLQ fit |
| y₂ | (39 − 37π² − 72ζ(3) + 48π² ln 2)/6 = −14.0585356004 | **[O]** majorant; not computed at finite (λ, Λ) | [N]; regulator-free quadrature at d = 4 agrees to 6 digits |

Check of a₂ in the same scheme: J₂* − j₁*F* = 3.4933378 − 9 = −5.5066622 [N] (J₂*: f2a 1.4933378, f2b 2).

### 3.1 One loop, with proofs [P]

Put Q_s(y) = y² + s²(1−y) and D(y) = 1/Q_λ − 1/Q_Λ. By the usual one-loop formulas

    F  = 4∫₀¹ y²(1−y) D dy,          F′ = 8∫₀¹ y(1−y)² (λ²/Q_λ² − Λ²/Q_Λ²) dy,
    j₁ = 2∫₀¹ y ln(Q_Λ/Q_λ) dy − ln((1+Λ²)/(1+λ²)) + 2∫₀¹ y²(2+y) D dy.

They agree with the density values at the test point to 12 digits (F = 0.398585467943, F′ = 0.959103901326, F_{1,1} = 0.981295468986; `work/asm/low1.py`).

**Lemma L1.** As (λ, 1/Λ) → (0, 0) jointly: F → 2, F′ → 4, j₁ → 9/2.
*Proof.* Take λ ≤ 1 ≤ Λ. Note Q_λ ≥ y² and Q_Λ ≥ Λ²(1−y).
- *Λ parts.* 4∫y²(1−y)/Q_Λ ≤ 4/(3Λ²). 8Λ²∫y(1−y)²/Q_Λ² ≤ 4/Λ². For j₁: 1/Q_Λ ≤ 1/y² and 1/Q_Λ → 0 for y in (0,1), so 2∫y²(2+y)/Q_Λ → 0 by dominated convergence with bound 2(2+y).
- *F.* The integrand 4y²(1−y)/Q_λ is ≤ 4(1−y) and tends to 4(1−y). Integral 2.
- *F′.* Put y = λu. The λ part is 8∫₀^{1/λ} u(1−λu)²/(u² + 1 − λu)² du. Since λu ≤ min(1, u), u² + 1 − λu ≥ u² + 1 − u ≥ (u²+1)/2, so the integrand is ≤ 32u/(u²+1)², which is integrable. The limit is 8∫₀^∞ u/(u²+1)² du = 4.
- *j₁.* 2∫y²(2+y)/Q_λ → 2∫(2+y) = 5, bound 2(2+y). For the logarithms write 2∫y ln(Q_Λ/Λ²) − 2∫y ln Q_λ + ln(Λ²(1+λ²)/(1+Λ²)); note 2∫y dy = 1. The last term → 0.
  1−y ≤ Q_Λ/Λ² ≤ 2 and y² ≤ Q_λ ≤ 2 give the integrable bounds y(1 + |ln(1−y)|) and y(1 + 2|ln y|). The limit is 2∫y ln(1−y) − 4∫y ln y = −3/2 + 1 = −1/2. Total 9/2. ∎

*Second form of F′.* PROOF-TWOSOFT section 2 gives F′ = 2∫₀^∞ da R_u(a) g(a), g(a) = ∫₀^∞ dB (4aB/s³)(1 − B²/s)e^{−B²/s}, s = a + B (factor 2: units α/4π). With a = s(1−y), B = sy and the s-integral done it is the formula above, so the two agree [P]. It is admissible:
|g| ≤ 2 (from |1−t|e^{−t} ≤ 1 and ∫aB(a+B)⁻³dB = ½), and g = O(a^{−3/2}), because with B = √a·t the leading term is 4a⁻¹∫t(1−t²)e^{−t²}dt = 0. The joint density in (a, B) is not absolutely integrable at λ = 0. **So a Lean packet should use the formula in y with y = λu.**

**Statements for a Lean packet.** With r = (mγ, Λ), all along `𝓝[>] 0 ×ˢ atTop`:

    tendsto_F21      : Tendsto (fun r => 4 * ∫ y in 0..1, y^2*(1-y)*(1/Q r.1 y - 1/Q r.2 y)) _ (𝓝 2)
    tendsto_F21'     : Tendsto (fun r => 8 * ∫ y in 0..1, y*(1-y)^2*(r.1^2/(Q r.1 y)^2 - r.2^2/(Q r.2 y)^2)) _ (𝓝 4)
    tendsto_j1       : Tendsto (fun r => 2 * ∫ y in 0..1, (y*log (Q r.2 y/Q r.1 y) + y^2*(2+y)*(1/Q r.1 y - 1/Q r.2 y)) - log ((1+r.2^2)/(1+r.1^2))) _ (𝓝 (9/2))
    tendsto_a2       : Tendsto a2 _ (𝓝 (-31 + 20/3*π^2 - 8*π^2*log 2 + 12*zeta3))        -- from the two-loop units
    exists_dom_j2    : ∃ r > 0, ∃ G integrable, ∀ d, ‖d − 4‖ ≤ r → ‖j2Dens d α‖ ≤ G α   (a.e. α)
    exists_dom_y2    : the same for y2Dens; both with measurability, and with analyticity in d for a.e. α

### 3.2 j₂

K₁(x) = R₁(x; y₁x), 1 + j = (1 + K₁)/S, S = 1 + S₁x + S₂x². So **j₂ = K_{1,2} − S₁j₁ − S₂**, with

    K_{1,2} = F_{1,2} + h₁∂_hF_{1,1} − V♯₂ − V♯₁F_{1,1} + (V♯₁)²,     S₁ = −4J(1,2),     S₂ = L + S₁² − T_C L.

L is the sum of the five D labels of F₁ (f2a: (2,1,1), (1,2,1), (1,1,2); f2b: (2,2), (3,1), with the mass row of the inner photon):
L = 16(J₂₂ + J₁₂₁ + J₁₁₂ + J₂₁₁) + 32(J₃₁ − J₁₃·J₁₁), and T_C L = 48J₁₂² + 32J₁₂B′, B′ = −∫y(1−y)D dy = −J₁₂ + ∫y²D dy; in DR ∫y²D = 1/(1−2ε). As a density j₂ has 13 forests for f2a and 10 for f2b.

- *DR* [X]: all poles cancel. S₂ = 2/ε² + (8 − 2π²) + O(ε). The finite value was obtained with about 15 digits and fitted (PSLQ) by (−35 + 29π² + 48ζ(3) − 32π² ln 2)/2. The program reproduces the known a₂, the known two-loop constants of Z₂ and δm, and y₂.
- *Model* [N], `work/asm/j2_model.py`, at finite regulators with λΛ = 10:

  | λ | Λ | j₂ | (45.0012 − j₂)/λ | with S₂ = L only (rule F0 violated) |
  |---|---|---|---|---|
  | 0.1 | 100 | 31.390 | 136.1 | −34.9 |
  | 0.05 | 200 | 36.567 | 168.7 | −53.7 |
  | 0.025 | 400 | 39.918 | 203.3 | −74.4 |
  | 0.0125 | 800 | 42.017 | 238.7 | −95.9 |

  The scaled distance grows by 33 to 35 per halving, as for an error λ(A ln(1/λ) + B). Three extrapolations with such forms give 44.96, 45.09 and 45.13. So the model limit agrees with j₂* to about 0.3 percent; it is a consistency check, not a precise value.

- S₂ here is not ½S₁² as in PROOF-TWOSOFT: with the exact denominators it differs by the constant 8 − 2π². A different lift changes j₂ and the family integrals by compensating amounts, so **c depends on the lift**. The value above belongs to the exact-denominator letters.
- *Suggested proof.* A domination run as for the pilots, on two-loop densities. By Lemma U below it is a finite certificate per forest group. Margin scans with the repaired engine (laptop session, not mine; SETE-MARGINS-SHARP.md section 7) give minimum margin 1 for j₂ (f2a 13 forests, 64 vectors; f2b 10 forests, 32 vectors; d = 4 and three random d) and for y₂ (f2a 79 vectors, f2b 37; largest ray entry 2; d = 4 and two random d); all controls fail. For y₂ the density f_d w + ρ_d needs electron power 2 in block A. These are ray checks [S], not majorants. The mass row in D of f2b cancels between DA and DAC, so the scans do not test it. The older scans used the faulty engine and do not count.

### 3.3 y₂

From 1 + h = (1+y)(1+W♯)/(1+Q♯): y₁ = h₁ + Q♯₁ − W♯₁ and **y₂ = h₂ + h₁Q♯₁ + Q♯₂ − W♯₂ − y₁W♯₁**, with h₂ from the two-loop on-shell self-energy. No soft letter occurs, only UV blocks with the sharp damping, and the one-loop mass is on shell.
y₁ → −3/2 with the proof of Lemma L1: m₁ = 2∫(1+y)ln(Q_Λ/Q_λ)dy and y₁ = −m₁ + 3 ln((1+Λ²)/(1+λ²)), so y₁ → −2∫(1+y)[ln(1−y) − 2 ln y]dy = −3/2 [P].

### 3.4 Lemma for all of them

**Lemma L2 [P]** (ROUTE-B Lemma 3). If q(u) = ∫R_u q_d with |q_d| ≤ G ∈ L¹ for complex |d−4| ≤ r and q_d analytic in d for a.e. α, then q → ∫q₄ along both paths. Limits pass to sums and products. So `hresM` needs no single density for the products j₁a₂, j₂F, y₂F′.

## 4. (FAM): what a family packet must deliver

**F0. Letters.** UV letters first, by (D1)–(D4) of ROUTE 6a: damping e^{−Σ photons of the block}, one-loop mass row = true insertion with on-shell coefficient, two-loop self-energy blocks with sharp mass, T_{PA} = T_A(T_P ·). Then the two-soft letter D, then the one-soft letter C. Soft letters carry no damping of their own.

> **The nested term is T_C applied to the D letter as it stands, with its exact denominators and exponentials**: T_{DC} := T_C(T_D N). It is not allowed to lift the product coefficient T_D T_C separately.

*Reason [P].* In the variables of PROOF-TWOSOFT section 5 let G̃_D(ε₁, ε₂) be the lifted D letter; G̃_D = G on ε₂ = 0. In G − G(0,·) − G̃_D + N the remainder is O(ε₁ε₂) only if N(ε₂) = G̃_D(0, ε₂). With another N that agrees at ε₂ = 0 only, a term O(ε₂) remains at ε₁ = 0. It is
integrable in the second photon but multiplies ∫da₁/a₁. *Size.* For the label (3,1) with its row (f2b in F₁; f3h D and E) the missing constant is ∫∫β²(a+β)⁻³e^{−β²/(a+β)} dβ da = 1 at d = 4, and 1/(1−2ε) in DR. So j₂ keeps a pole −16/ε. The model values with S₂ = L alone also run away (table in 3.2).
For (2,2) (f3j) both orders agree, so `jSub` is not affected. Astra found the same surviving edge independently (05:58) and calls the exact-denominator remark (b) of PROOF-TWOSOFT section 5 false with the product nested term. With homogeneous letters the coefficients commute and the question does not arise.
With this rule E = 0 for the nested terms follows from the two-soft relation P-d1 label by label, since T_C acts on both sides alike [P, given P-d1 with rows].

**The interface.** One statement for every f. Let n_f be the number of merged parameters, X_f = (0,∞)^{n_f}, 𝓕_f the forest list of the campaign (SETE-RESIDUAL 9b.2).

    FamilyPacket f :=
     (F1) densities   g f d = Σ_{S ∈ 𝓕_f} (−1)^{|S|} T_S f d          on X_f, explicit, T_∅ = the bare merged density
     (F2) domination  ∃ r > 0, ∃ G ∈ L¹(X_f), ∀ d ∈ ℂ, |d − 4| ≤ r → |g f d α| ≤ G α for a.e. α;  g f d measurable;  d ↦ g f d α analytic for a.e. α
     (F3) link        a f mγ Λ = (1/64) ∫ R_u · T_∅ f 4               for 0 < λ < Λ, λ < 2, as limit of cut-off integrals {a_i > η}, η → 0
     (F4) UV faces    for every S ∈ 𝓕_f without soft letters, S ≠ ∅, as an identity of densities after the change of variables to block variables:
                      T_S f 4 = (density of the constant of S) ⊗ (density of the reduced graph, with its insertion)
     (F5) soft faces  the same for S with a soft letter, in the form (soft density) ⊗ (hard density), pointwise in all photon parameters
     (F6) value       not needed for `hresM`; optional check: fin f = (1/64)∫ g f 4

- (F2) alone gives `hmodel` and `hDR` for f, through `interior_limits`. Lean needs only continuity at d = 4; analyticity is needed if a DR value is defined by continuation.
- (F2) must hold **in all parameters at once**. Lemma F and Lemma F2 of schemeB are proved at fixed hard photon parameters b, with a constant C(b) that is only known to be polynomial in b, 1/b. They do **not** give (F2). They show which letters are needed and that the soft rays are harmless.
- (F4): after integration, with ROUTE Proposition I, each term is a product of V♯, W♯, Q♯ or the on-shell one-loop mass with a lower function. Proposition I is one statement for all families, so the packet owes only the polynomial identity.
- (F5) enters only through the sum over f (E = 0). A packet delivers its own faces; the sum is one separate packet. f3a, f3c, f3d, f3f have none.
- `hresM` uses: (F2) for the limits, (F3) + TOT-M for Σ a f + ctCoeff = a₃/64, (F4) + (F5) summed for J₃ = Σ I_f + E.
- Mirror images: f3e from f3b, f3f from f3d (`SetEMirror.lean`), so of the eight held families six are to be done: a, b, d, g, h, i.
- *Pilots.* (F2) for f3c: `cSub_dominated`, |d−4| ≤ 1/48. For f3j: `jSub_dominated`, |d−4| ≤ 1/50. Both [L] for the pilot damping, with continuity instead of analyticity. (F3)–(F5) are not in Lean for any family; (F4) for f3c and f3j is checked by exact computation (ROUTE 3a, 6b).

**How (F2) becomes finite, once for all families.** The following handles the uniformity in the hard parameters.

**Lemma U (margin criterion) [P].** Let M(α) = ∏α_i^{ν_i−1} ∏_j P_j(α)^{−k_j} on (0,∞)ⁿ, with ν_i, k_j real and P_j ≠ 0 polynomials with nonnegative coefficients. For v ∈ ℝⁿ put τ_j(v) = min{⟨v,β⟩ : α^β occurs in P_j} and
m(v) = ⟨ν,v⟩ − Σk_jτ_j(v). Then ∫M < ∞ if and only if m(v) > 0 for all v ≠ 0. It is enough to test m on the finitely many rays of any fan with pointed cones on whose cones all τ_j are linear.
*Proof.* Put α_i = e^{−x_i}. Then c_j e^{−τ_j(x)} ≤ P_j ≤ C_j e^{−τ_j(x)}, so M∏dα_i is e^{−m(x)}dx up to factors bounded above and below. m is continuous and homogeneous of degree 1. If m > 0 on the unit sphere, then m(x) ≥ c|x| and the integral converges.
If m(x₀) ≤ 0 with x₀ ≠ 0, then m ≤ C on the tube {sx₀ + z : s ≥ 0, |z| ≤ 1}, since m is Lipschitz and m(sx₀) ≤ 0; the tube has infinite volume. On a cone where all τ_j are linear m is linear, so it is positive there if it is positive on the rays. ∎
*Additions.* (a) Exponentials: e^{−A/U} ≤ C_N (U/(U+A))^N, and U + A has nonnegative coefficients, so they are of the allowed form. For the ten full graphs all coefficients of U and of A = F at λ = 0 are ≥ 1 [X] (`work/asm/pos_check.py`).
(b) An integration ∫₀¹dt from Taylor's formula is one more variable, t = s/(1+s), dt = ds/(1+s)², if the interpolated polynomials have nonnegative coefficients in (α, t).
(c) Complex d: |P^{−d/2}| ≤ P^{−(4−r)/2} + P^{−(4+r)/2}, and m changes by at most Cr|v|. So strict positivity at d = 4 gives an r > 0 and one majorant for all |d−4| ≤ r.

**Hence (F2) is reduced to (F2′) [P]:** *an exact identity g_{f,d} = finite sum of terms, with coefficients polynomial in d (or rational without pole near 4), each bounded in absolute value by some M as above with m > 0 on the rays.* This is a finite certificate, uniform in every parameter.
What Lemma U does **not** do is find the identity. A margin scan of the signed sum g is evidence, not a proof: m must be positive for each term of the decomposition separately. I have no argument that such a decomposition always exists. The f3j proof (`jSub_eq`, four parts) is of this kind, from its statements.

**Start condition.** A family packet can start from F0–F5 when the damping is decided. Order by risk [A]: d, a (vertex blocks only, no soft letters), then i, then b and g, then h (label (3,1), two-order soft letter, F0 essential).
Known scan results for the *sharp* letters are in `SETE-MARGINS-SHARP.md`; in f3j the order "P first, then A" is necessary there too.

## 5. Status of every input

| input | status |
|---|---|
| `ctTotalLink`, `ctTotalValue` = i·real, δ₁ = δ₂ at both levels | **Lean** |
| `interior_limits`, `tendsto_sum_of_family_limits`, mirror symmetry | **Lean** |
| `cSub_dominated`, `jSub_dominated` (pilot damping) | **Lean** |
| bounds and value `a1SixSetE` | **Lean** |
| `hN`, `hN0` | choice of N; trivial once N is fixed |
| `h1` (value of I₁ at 0) | open in Lean (own packet) |
| `hasm` | open (value functions of the families) |
| `hdiag` = (F3), ten families | open; exact numerators exist |
| `hmodel`, `hDR` | follow in Lean from (F2). f3c, f3j: only the application is missing, for the pilot damping. Other eight, and sharp f3c, f3j: open |
| `hresD` | proved on paper (Lemma 1 of ROUTE-B) from `hDR`, `hasm`, `h1`, `hN`, `hN0`, with c = a1SixSetE − Σ fin f |
| V♯ = W♯; ratio identity (ROUTE Lemma 2) | proved on paper, audited |
| Lemma 4 of ROUTE-B | proved on paper, also checked symbolically |
| Proposition I (UV faces) | proved on paper, audited, given (N) = exact check of the ten numerators; the cut-off limit (I′) is assumed |
| E = 0, sharp scheme, under (H1), (H2), (H4) | **proved on paper, audit running.** P-d1, P-d3, fact (ii), (H3) by hand in PROOF-TWOSOFT; formal chain confirmed by Astra with repairs (interim, 05:58); Lemma F2 needs its repaired exponents. For exact denominators rule F0 is required |
| (TOT-M) | proved on paper given (i)–(iii), e ≠ 0, m > 0; **audited by the laptop session: holds** [S]. (iii) in Lean; (i) numerical, 4 to 15 digits; (ii) argued from `IsRenormalizedThrough`, the explicit level-1 formulas are not in Lean |
| (TOT-D): Σ dr f = a₃(d,0,∞)/64 with the on-shell ratio at d ≠ 4 | open; ratio identity [P], identification with `setECombination` only as in `hasm` |
| F, F′, j₁ (and y₁), model side | **proved on paper here**, not audited |
| a₂, model side | limits of the units in Lean; gluing to a₂ open |
| j₂, y₂: values | j₂ exact computation + fit, one program; y₂ numerical, two methods |
| j₂, y₂: majorants, model side and d → 4 | **open**; ray scans with the repaired engine give margin 1 for both [S] (section 3.2) |
| (F2) in all parameters, sharp letters | **open** for all ten; reduced by Lemma U to a certificate |
| (F4) | exact computation at d = 4 for the blocks listed in ROUTE 3a; not in Lean |
| E_f3c, E_f3j (only for the second column) | numerical; admissibility open; n♯ and b of f3j computed once |
| (HE₆) | open |

**Value of c.** −(9/2)a₂* = 24.7799798956, −2j₂* = −90.0024281398, 4y₂* = −56.2341424018, e* = 0. Sum −121.4565906460; divided by 64: **−1.897759228844**. What is tested: at two loops the same formula reproduces the known a₂*; the poles of j₂ and y₂ cancel;
j₂ is consistent with the model values. c itself is tested against a1SixSetE = 0.904979269167… only numerically, at the level 0.015 (FIN.md): Σ fin f = 2.8112 ± 0.0148 against 2.802738.

**What closes `hresM`.** On the model side: TOT-M, F3–F5, E = 0, and the limits of section 3 give Σ rm f + ctCoeff → c with c = (−j₁*a₂* − j₂*F* + y₂*F′*)/64. For the Lean theorem the same c must come from the D side. Two ways:
(A) majorants for j₂, y₂ for complex d near 4, plus (TOT-D); then no value is needed. (B) limits at d = 4 only, plus closed forms of j₂(d), y₂(d) at d → 4 from two-loop masters, plus (TOT-D). I recommend (A): the certificates are those of the families, with fewer parameters.
Using `hresD` by Lemma 1 does not avoid this: it fixes c as a1SixSetE − Σ fin f, and equality with the model value is exactly the open comparison.

## 6. Scripts

In `plans/scheme/work/asm/`: `totm.py` (section 2), `low1.py` (3.1), `dr_red.py`, `j2_dr.py`, `poles.py`, `j2_const.py` (j₂*, y₂*, c), `j2_model.py` (3.2), `dens4f.py`, `model_point.py` (densities), `pos_check.py` (Lemma U (a)). All runs with one thread per process and at most 14 processes; no ray scans.
