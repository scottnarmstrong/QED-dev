# Details of the v2 audit, Lemmas V and F2

The input is [PROOF-SOFT-v2.snapshot.md](PROOF-SOFT-v2.snapshot.md). [D] denotes an exact derivation and [X] an exact computation with scope specified. [N] denotes numerical evidence and [A] an input. The arguments concern the fixed-parameter chain. The separate question of identification with all the packet densities is important here.

## 1. Lemma V, 169–181 [D]

There are two distinct operations.

1. In lines 52–57 take UV first. Then cut the undamped coefficient at joint degree ≤0 with the exact soft labels, carrying along the separate sharp exponential.
2. In `sharp/hs.py` 83–96 at 422fb2d the A operation is applied to the full joint representative. The very same C acts on that result. This ordering can **add terms** to the individual D and DC.

V is a cancellation statement. It gives no inference from equality of D−DC to equality of D or of DC separately.

### UV first

For a one-loop logarithmic sharp block with its leading degree taken in four dimensions, restore a_s^((4−d)/2) in 174, or state that it is stripped as at 44. With t_e=α_e/a_s, the electron weight in logarithmic differentials contributes ∏t_e^ν_e. The remaining shape is regular at zero **for the specified ordinary polynomial lifts**. Indeed the leading Schwinger Gaussian has the photon term in its determinant. After scaling its loop by a_s^(−1/2), the inverse contains powers of 1/(1+Σ t_e), and Wick moments and local insertions give polynomials over those powers. Nonnegative numerator powers of canceled lines introduce no negative powers of t_e if kept as Gaussian moments. The same conclusion follows directly from D2 for the one-loop sharp mass compensation. This supplies the omitted regularity proof. Homogeneity alone would allow, for example, an integrable t_e^(−1/2) in the shape. H3 at 25, if only an equality **after integration**, does not prove such a property before projection for an unspecified lift.

With the common dimensional power removed, each such monomial on the block has integer soft degree at least Σν_e>0. On a separated product with the other soft variable, every term retained by D has degree ≤−1 on that other variable, hence is retained by its C. Conversely C on the block sees strictly positive degree. This proves V, including the spectator exponential, provided the extensions preserve that support in the individual variables. This last provision follows from exact independent monomials on the reduced chain. It should be checked or put in H3 if a different lifted extension is used. The identity holds for the product before applying a linear trace whenever its factorization and powers already hold there.

For the stated cases the broader claim about every lift is unnecessary. [SHARP.md](SHARP.md) §13 gives the case checks. The b,e and crossed charge vertex blocks yield zero. In particular [support_check.py](support_check.py) reads the 909 completed labels for each mirror and proves the raw b,e support cancellation as a polynomial identity [X]. For the lower charge rainbow the sharp leading and compensation terms have block degree at least 2 while the residual power is at worst −1. Its only retained on-shell term has its ordered partner. For the overall two-loop **charge** vertex the two photon diagonals again remain nonzero after joint rescaling. The remaining electron powers give strictly positive order. For a nested local term the two disconnected leading blocks use the same argument on each block, with the on-shell piece separately of positive degree. The proof here concerns an overall *vertex*, without an overall mass row.

With the actual h parent the soft self-energy has electron power 2. At fixed other hard photon parameter, after grouping the hard row, the remaining projected insertion is at worst of order −1, including with a hard current. Thus the sharp block alone of degree ≥2 supplies no canonical joint term in this UV-first count. The mass piece supplies the degree-one factor in 160. The generic statement that a nonzero D term must still be present in h needs the order specified.

### Additional independent charge check [D,X]

[charge_uv_check.py](charge_uv_check.py) evaluates the scaled determinant, sources and logarithmic measure directly for both vertices of the crossed charge parent, both nested directions and D alone. All six powers are +1 before numerator moments. The scaled inverse and sources are bounded, so no moment can turn these terms into degree zero. Removing the vertex direction gives prefactor degree −2, a check that the argument really uses the UV direction.

For the rainbow contract the inner block to a unit on the outer line. Take the external momentum to r p and put D=r²−2r p·k+k²−1, A=(2−d)(r−p·k)+d. Contracting with the external charge state gives A for the photon sandwich of the free numerator. The Ward derivative sums the placements of the current. For one unit and for the reduced graph, respectively, form

    −D³ ∂_r (2A/D² + d/D),       −D³ ∂_r (A/D).

At r=1, the constant coefficients in D,k² are 16 and 0, for general d. In the parent of powers (1,3) outside and (1,2) inside, the outer base degree is −1 and the inner is 0. Multiplying by the D2 mass row and extracting all nonpositive joint degrees leaves **64x**, where x is the inner electron fraction. This is the normalized charge result before the subtraction sign. Both sharp contributions vanish. C on the outer photon retains 64x, while C on the inner one kills it. To lift the retained coefficient to the full label use 32(h/V+2x−x²) with the common electron weight βY. Its leading term is 64x and its integral is 32∫Y by ∂_βY=−(h/V+2x−x²)Y. This is exactly the two outside placements in the [3,1,0] row. The separate sharp and mass modes for the order with A following D have no outer numerator power in this parent and are preserved by the outer cut as well. See [charge-uv.out](charge-uv.out) for the exact assertions.

### A after D for h

Use b for the inner photon parameter of A and let β be its electron parameter. Put h=d/2, V=b+β, w=1/V, x=β/V, Y=V^(−h)exp(−β²/V), f=1+(h²−1)x and ρ=x(2−x)(1+(h−1)x). Put X=D₃ in Euclidean notation, the outer inverse electron denominator. The parent has four powers of X in its denominator.

From `hs.py` 89–95, after stripping the common hard coefficient, the joint h term and the doubled true insertion used by A are

    Dl = X[(1−x)²X + h w + 2x−x²],       DI = X.

The equality of the two normalizations after hard integration follows from the eikonal factor 16 for the marked gap and 2·(2·4)=16 for the doubled unit on the same line. Alternatively keep different coefficients G,H in front of the two objects to prove just the support identity, as in [SHARP](SHARP.md). [uv_order_check.py](uv_order_check.py) also checks the relative coefficient at a field point from both placements using the independent local Clifford code [X].

The A operation takes the leading w term and adds the two mass-correction pieces. This gives, with common electron weight βV^(−h) dβ,

    DA = X { [h−f]w exp(−b) + [fw+ρ] exp(−β²/V) }.

All terms have exactly one X. No δX shift of either mode remains. C on the outer line is the identity, and C on the inner block sees only degrees ≥1. This proves the claimed cancellation by inspection in both modes, including the sharp terms alone. Thus the result holds even with different G,H. The corresponding symbolic checks and 48-decimal direct quadrature are in [uv-order.out](uv-order.out).

**Counterexample to treating the two orders as the same D.** At fixed b, strip X. The sharp part integrates to −exp(−b)b^(1−h)/h by the two elementary beta integrals of [CHAIN](CHAIN.md) §2. The on-shell part integrates to ∫[1+(h−1)x]Y dβ by the one-loop lift IBP. The mass subtraction of the canonical joint cut [3,1,0] has inner coefficient ∫Y dβ. Thus their row difference is

    Δ(b) = (h−1)∫₀^∞ xY dβ − exp(−b)b^(1−h)/h.

At d=4 its large-b behavior is 1/(2b²)+O(b^(−5/2)), so it is not identically zero. At b=1 it is −0.02550793565649 [N, 14 decimals]. This compares the rows, before the minus sign used to subtract the row. It is additional to the already corrected ordered logarithm of the original proof.

With the outer parameter a, the extra piece has factor J(1,3)(a) ∼ √π a^(−1/2)/8 at d=4. Dividing by W=(ab)⁻¹ therefore gives growth like √a at fixed b. Consequently the assertions in 225–226 that the separate letters divided by W are smooth and that only the label σ is needed in C cannot be applied directly to this form of D. The piece is exactly its own outer overlap. **Remove the equal D and DC additions together before the smoothness argument.** This is a genuine simplification of the full forest expression, with no change of the remainder. When converting the post-A representative to the canonical one, replace the whole extra pair, including the on-shell difference in Δ.

For the other UV convention in 179 the sharp term is zero by flatness. The conclusion about the combined D−DC is valid in either convention. It would take a matching argument on the charge side with the same added terms to conclude an individual D equality or a separate DC equality in an arbitrary convention. It suffices for S to use the two equalities on the canonical representatives and cancellation of the extras on each side separately.

## 2. Lemma F2, 207–233 [D]

The exponent r/2 correction and the new overlap rule remove the two original counterexamples. The following details specify the scope of this proof.

* Interpret T_C and T_D on graphs with their momentum or Schwinger representations attached. An equality of already integrated functions by itself does not specify a decomposition into labels. Work on the projected groups with all hard rows. Use the representative of D just described.
* In the sector a₁≥a₂ let τ=a₂^(−1/2), θ=(a₂/a₁)^(1/2), W=(a₁a₂)^(1−d/2). After the common W and finite explicit integer Laurent powers have been removed, the scaled Gaussian terms are smooth on the closed square. In 210 a single-coordinate trial uses the **total** source on that coordinate. It gives at least the corresponding bound for any subset. For coordinate 2 this must include the mixed electrons assigned to it. The first coordinate controls the lines carrying 1 alone. The hard trial controls all hard electrons. For every finite number of derivatives the common tail is a polynomial times exp(−cY−c min(T₁²,T₁)−c min(T₂²,T₂)). Here T₂ includes the mixed lines. See [ANALYSIS](ANALYSIS.md) §§2–3. Use a separate polynomial for each derivative order.
* The exterior-momentum assertion in 211 with Y alone applies to analytic **hard** subintegrals. For example with only soft electrons Y=0 and varying the external square does change the exponent. For all lines at fixed positive parameters use the sum of all the affected electron parameters in that variation bound. On a shell-preserving transverse derivative use the explicit numerator and denominator count. These corrections avoid a false uniformity claim.
* For sharp blocks use Proposition I(b) separately. On a complex disk interpolate the polynomial part in d on real nodes to the left where the determinant is ≥1, to the right where it is <1, as in [ANALYSIS](ANALYSIS.md) §1. A fixed number of photon derivatives costs momentum powers controlled by retaining half the Gaussian. The resulting polynomial growth times exp(−a_s) is flat on the corresponding boundary. If it is only the *other* variable that is sharp, still subtract the edge in the nonsharp variable. Flatness in one variable alone gives no integrability in the other.
* Negative integer powers vanish on each open axis by the grouped one-soft and joint calculations. This is a family-by-family property of the projected rows, stronger than cancellation in the total sum. All derivatives needed to test the missing powers vanish at the corner by continuity. Divide first by the relevant θ powers using Taylor with integral remainder and then by the τ powers, keeping enough differentiability. For the h pair the exact factorization at 225 cancels its would-be negative θ power. This yields a C² function after division by W for g and the canonical D.
* Put R=(g−D)/W and define Ĉ_i R := C_i(W R)/W to keep units consistent in 228–230. By construction R(θ,0)=0. The only surviving one-soft label in either grouped term is σ. Its electron-integrated shape relative to the leading power is L(s)=2s^(2−d)J(s⁻²)=1+O(s), smooth by rescaling β=t/s. The transverse average of the h edge produces precisely the extra p·k₂ term in (1). Thus

      R−Ĉ₁R = R(θ,τ)−R(0,τ)+(1−L(θτ))R(0,τ) = O(θτ),
      Ĉ₂R   = L(τ) R_reverse(0,θτ) = O(θτ).

  The first difference uses the mixed derivative since R(θ,0)=R(0,0)=0. The second estimate uses the **reverse** sector function, which vanishes at its corner. There is no W in either normalized expression. Multiply both estimates by |W| once. This yields exactly 220. At r>0 the final outer integral has exponent −3/2+r, and r=0 gives a logarithmic factor with exponent −3/2. The result is uniform on compact positive hard sets, without an integrable hard majorant.

## 3. Independent F2 experiment on an actual lower graph [N]

[rainbow_check.py](rainbow_check.py) uses no project data. It computes the charge rainbow with the true inner mass and sharp kinetic row, summing all three current gaps, without the whole-graph vertex letter. This tests a nontrivial g−D and the two soft orderings, in addition to the scalar edge checks. It does not implement all three-loop hard vertices.

The derivation uses the Ward derivative of the outer self-energy at external momentum r p, r=1, normalized to unit charge tree. Let a,b be the outer and inner photon parameters, s,t the corresponding electron parameters. Put Y_a(s)=(a+s)^(−h)exp(−s²/(a+s)), v=a/(a+s), H_a(s)=2svY_a(s), P_a(s)=(1+v)H_a(s)+vY_a(s). These are obtained by differentiating exp(−s+sa r²/(a+s)) with numerators 1 and 1+r v. For the inner line put x=t/(b+t), δ=bx, A=(2−d)(1−x), m=A+d. Its subtracted self-energy between the two outer propagators contains the two terms A exp(δD)S and m(exp(δD)−1)S², plus the kinetic subtraction. Here D is the Minkowski shell denominator. With S²=2N/D²+1/D and the Wick signs the normalized charge graph is

    g = −∫ ds dt Y_b(t) { A P_a(s+δ)
        + m[H_a(s+δ)−H_a(s)−2s(P_a(s+δ)−P_a(s))] } + w_chain(b)∫ P_a(s) ds.

Using the same notation the independent scalar labels give

    D  = 16∫ ds dt Y_b(t) s [tY_a(s+δ)+s(Y_a(s+δ)−Y_a(s))],
    C  = −4J(a)κ(b),     κ = ∫ Y_b(t)[A+2δm]dt−w_chain(b),
    DC = 16J(a)[−J(b)+2U(b)].

In this orientation C on the inner photon alone vanishes. The script uses separate 108- and 158-node rules with a split to resolve t of order √a when b≫a. [rainbow.out](rainbow.out) reports the absolute value of (g−C−D+DC)/W times √max(a,b). Some entries, rounded to six decimals, follow.

| d | a=10⁶,b=1 | a=b=10⁶ | a=1,b=10⁶ | a=10³,b=10⁶ |
|---|---:|---:|---:|---:|
| 4 | 2.090748 | 7.250479 | 6.078982 | 13.476675 |
| 3.65+0.15i | 2.519713 | 7.253261 | 7.210554 | 13.569474 |
| 4.32−0.12i | 1.747675 | 7.247917 | 5.220795 | 13.392378 |

The two rules differ by less than 10⁻⁸ on the displayed scaled samples. Omitting the U term at d=4, b=1 gives an **unscaled** error relative to W of 2.391402 at a=10⁶, approaching 16U(1)=2.394553. With rule 4 the corresponding error is 0.002091. The proof of the bound is §2 above.

## 4. Why H3 at 25 must include the soft representatives [D]

This is a counterexample to using the shorter, UV-only reading of the hypothesis. It is **not** a counterexample to the matching of the identical canonical words in 153–156. With the exact denominators of 42, omit the common photons and put

    Z = [3,0,1] − [3,1,0] + [2,1,1] + 2 k₁·k₂ [3,1,1] = 0.

This is an identity even before integration. The first three terms have joint degree zero. The last has degree one. Rule 2 at 55 applied to the displayed expansion drops the last term and, by keeping denominators exact, gives D₀=[3,0,1]−[3,1,0]+[2,1,1]. Applied to the simplified zero it gives zero. No ambiguity about arithmetic limits is involved. Thus joint truncation followed by the full extension is a rule on a specified presentation, and does not descend to arbitrary equivalent densities.

The discrepancy even survives the **combined** operation. By (1), C₁D₀=p·k₂[2,2,0] and C₂D₀=0. The difference in X is D₀−J₁U₂ after electron integration. For k₂ alone soft, D₀=−2 k₁·k₂[3,1,1] has degree 2, giving O(a₂⁻²) at fixed a₁>0 by the same Taylor estimate retained to that order. But J₁U₂ has a nonzero a₂^(−3/2) coefficient. At a₁=a₂=1 the difference is −0.0192799084 [N, ten decimals, [s2.out](s2.out)].

One can also integrate the discrepancy exactly. In the notation of [S2.md](S2.md) §§2–4, add this orientation and its reflection. On R≥S replace the continuous weight in (a) by R+S−2t and the endpoint weight by (R−S)²/2. The subtraction now has half the previous coefficient and the two explicit integrable remainders have total −1. The Fubini estimate is unchanged in order. The sector integral becomes

    ∫₀¹ dz/z² {∫₀^z (1+z−2y)log((1+z)/(1+z−2y)) dy + (1−z)² L/2 − z}
       = ∫₀¹ dz/z² {−z/2 + (1−z)² L/4} = Q₀−1.

The two orientations therefore give 2(Q₀−1)−1 = −π²/4, or **−π²/8 per orientation**. This also excludes a cure by symmetrization alone.

For a precise hypothesis, prescribe the expansion on the ordered propagator words with the stated row factorizations, before soft partial fractions or cancellations changing that representative. Require the integrated letters of each packet to match those specified full representatives, or require equality of the combined subtraction after proving the extra pieces cancel. Line 282 is closer to this requirement than 25. Equality for N and its UV letters at fixed positive parameters alone cannot imply it.
