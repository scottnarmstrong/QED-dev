# Supplemental comparison with sharp damping

This is separate from the eleven corrections submitted for review. The material is [CORRECTIONS-SOFT.0600-addendum.md](CORRECTIONS-SOFT.0600-addendum.md) 31–50, `wt/verify/docs/campaign/SETE-MARGINS-SHARP.md`, and the indicated definitions in `sharp/` at 422fb2d. This note treats identities after electron integration and a short list of mixed UV/soft terms. It does not validate a complete family packet.

## 12. Inner coefficient of h, lines 33–40 [D,X]

The d=4 expression in SETE-MARGINS-SHARP 71–88 agrees for **all positive** a₁,a₂. Use the common electron weight e de/(a+e)², x=e/(a+e), E=exp(−ax²/(1−x)), S=exp(−a). Define

    I_n = ∫₀¹ x^(n+1)/(1−x) E dx,      H_n = (I_n−I_(n+1)−S/(n+2))/a.

Each xⁿ without w yields I_n. Each w xⁿ yields H_n by the E−S rule. Replace δ by ax. The one-loop formulas in [LIMITS](LIMITS.md) §2 and the Ward relation in [CHAIN](CHAIN.md) §2 give

    V = 192(I₁−I₂),       κ = 4I₀−4I₁−2I₂−2H₀.

In particular κ = −F₁ + W♯ in ROUTE-A's positive W♯ convention. The chain coefficient of slash(P) in the sharp self-energy is −W♯. Integrate ∂_x[xⁿ(1−x) E] from 0 to 1. Its integral is −1 for n=0 and zero for n=1,2,3. Thus

    I_−1 = 1+I₀−a(2I₀−I₁),
    a(2I_n−I_(n+1)) = n I_(n−2)−(2n+1) I_(n−1)+(n+1) I_n       (n=1,2,3).

[sharp_check.py](sharp_check.py) substitutes these identities into the printed 768K polynomial. [sharp.out](sharp.out) gives the zero **rational expression** for 768K+4(κ₁V₂+κ₂V₁). The two factors of the raw Pauli normalization and the Euclidean soft-label sign are accounted for by V=48F and −4J=4σ. There is no spectator tadpole here. ∫V da=96 follows exactly. For other d the comparison in item 12 supplies sampled identities [X, reported], with no all-d conclusion from those samples.

## 13. A UV block inside the soft set, lines 41–47

**The distinction in line 43 is real.** A soft coefficient of an already exponentially damped term vanishes. Extracting a coefficient and only then attaching its UV exponential may give a nonzero term. A restriction on which parameter is damped does not prove agreement. Below, orders mean the integer four-dimensional powers used in the cuts, keeping d symbolic in Gaussian moments. The common (d−4) determinant powers are restored after extraction. The checks concern the exceptional forests listed in SETE-MARGINS-SHARP 55–63.

### h on F₂ [D]

Use `hs.py` 51–55, 61–82, 83–96. Let X=D₃, m=h w₁+2x₁−x₁², h=d/2 here. With coefficient functions G,H on the second block, the objects fed to the A operation have the form

    Dl = G X [(1−x₁)² X + m],       DI = H X.

T_A takes the w₁ coefficient of Dl (with w₁ retained) and adds the two insertion pieces using DI. Hence every resulting monomial has exactly one X and no D₀. Its first mode is S or F. Its second mode is also S or F since the second block has already been evaluated on shell. There is **no** residual K mode, so there is no shift of the exponent in C. The C cut 2·deg D₀+deg X ≤ 2 retains the whole object. Therefore T_C DA = DA up to the same identity wδ=x(1−x) on both sides. This works for each mode, including the sharp terms separately, without knowing G or H, and it works on reflecting the two blocks. It does not imply T_C Dl = Dl. The missing shift of Dl would lose precisely the contribution in [TWOSOFT](TWOSOFT.md) §1.

### Charge side [D]

For the lower rainbow in its parent (ν₃,ν₄)=(3,2), a monomial w₁^i x₁^j D₀^l D₃^m has C order −1+2l+m and joint order −1+2i+j+2l+m. The UV leading polynomial and sharp compensation have i≥1 and therefore no joint cut. Among the on-shell terms only i=0,j=1,l=m=0 can survive, since their i=0 part starts with x₁. It is independent of the outer momentum and is kept by C without a shift. So D−CD annihilates the row in these modes. This argument uses just the exponents of the parent and D2. For the older unseparated row representation compare `plans/study/residual/f1b_new.py` 20–26,44–47, where C2(EA,False)=EA directly.

For the crossed F₁ parent the two photon powers are 1 and the three electron powers are 2. Use zero-based indices 0,1 for photons and 3,4,5 for electrons. With UV vertex (0,3,4), the simultaneous D+UV weights of the five parameters are (−1,−2,0,0,−1). Adding the one-soft direction on 1 gives (−1,−4,0,0,−2), or on 0 gives (−3,−2,−1,0,−1). Here weight w means parameter proportional to t^w as t→0. In every case the logarithmic measure ∏α_i^ν_i times the determinant to power −2 has order **+1**. The two photon diagonal terms govern the determinant. Rescale each loop by the inverse square root of its photon parameter. The scaled quadratic form is bounded below by the identity, the linear sources are bounded and all numerator moments are bounded. Thus all three raw coefficients at nonpositive order vanish, including any of the nested terms used. The other vertex is the reflected case. A spectator tadpole carries no scaling. These arguments give the missing F₁ check for the stated prescriptions. The later `schemeB/soft/f1_uvsoft.out` at d=4,7 is consistent [X, reported].

### b,e on F₂ [D,X]

For these terms I used the actual polynomials, separate from the scan engine. The definition under examination is the raw coefficient at nonpositive order for the sum of the indicated forest directions, with the plain-label and sharp factors attached after extraction. See `forest.py` at `raw`, `scan.py` at `tseries` and `pieces`, `sh.py` 17–43 and `uv.py` at `UVS, IRS`. Interpreting the campaign numerator as its completed polynomial assumes the corresponding input (N). The finite algebra below checks that polynomial, without assuming the author's sampled zeros.

For b the vertex among the soft lines is B=(0,3,4). The hard UV block is A=(2,6). The soft letters are D=(0,1,3,4,5) and E=(1,5). For u=0,1 and r=1,2 take D+B+uA+(r−1)E. The parent powers and combined parameter weights on indices 0,…,6 are

    ν = (1,1,1,2,2,3,2),       w = (−1,−2r,u,0,0,−r,u).

Write t=z². Scale the three loop momenta as z, z^(2r), z^(−u). The scaled quadratic form contains a fixed positive diagonal and the remaining coefficients and linear sources are bounded. The logarithmic weight times the four-dimensional determinant power contributes z^(2(1−r+u)). For the parent polynomial ∑ c_n(d) ∏D_i^(ν_i−n_i) the lower bounds on the nine individual D_i powers in z are

    (2,4r,−2u,1,1,2r,−2u,−2u,−2u).

These follow from the denominators in `SetECertF3bFamily.lean` 14–17. [support_check.py](support_check.py) parses the target, adds the d-dependent completion from `plans/dcompB/data` and checks the mirror, using no project imports. In [support.out](support.out) three cases have **zero candidates** for a nonpositive power. With A and E both present, 14 terms remain to check. Substitution of the nine denominators into their sum and expansion through degree zero gives the zero polynomial in d and all the scalar products, before Gaussian averaging. Removing a candidate breaks this zero. There are 909 completed labels for each mirror. These zeros do not depend on any ray sample.

For the two extra terms in D2 that use the true insertion at A, its block variables separate. The remaining parent has photon powers (1,1) and electron powers (2,2,3). Its prefactor is z^(2(1−r)). At generic scaled momenta, D₃,D₄ have order 1 and D₅ has order 2r. There are two electron lines on the end block and two on the outside line split by the unit, before the current insertion. A transverse denominator derivative does not worsen the count. If the current lies in the end block, converting to the parent leaves at least 1+2r numerator powers in z. If it lies outside, the conversion leaves at least 2 powers. At equality all projected matrices are at zero momenta, including the unit. Eikonal sandwiches reduce them to a scalar times the tree through first order in q. Acting on its scalar denominators also gives zero by H3. Thus in that case the power is strictly above 2. This generic-momentum count holds for the polynomial since the parent denominators have already been cleared. The resulting raw order is strictly positive even for r=2. Any independent UV scalar multiplying it leaves its zero unchanged. Reflection handles e. This last argument uses the true inserted chain in its remaining parent, as required in D1.

**Consequence.** For the displayed prescriptions the extra mixed terms vanish or cancel on both sides. One can supply this separate argument to Lemma N. It still matters whether the general nested letter takes C of the exact D, and the calculation does not identify all remaining UV and soft coefficients of the campaign.

## 14–15. Normalization and T_A [D]

`SETE-MARGINS-D.md` 61–63 uses the tree trace +8 and a spectator of power 3 in its **embedded two-loop** charge calculation. The additional sign is (−1)³. Its quoted −1/4 and −1/8 therefore become 2 and 1. The raw tree in the plain chain calculation stays +8. `SETE-MARGINS-SHARP.md` 8–16 has I_A = M/2 + (d−2)²G/(4(d−1)). Substitution of L_A = w[(M/2)f_d + N s_d] into its two exponential coefficients gives D2 term by term. Its stated P-before-A order for j agrees with D4.
