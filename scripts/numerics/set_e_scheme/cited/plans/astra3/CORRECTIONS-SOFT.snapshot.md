# Corrections to PROOF-SOFT.md

schemeB, 2026-12-24. They refer to the frozen text (sha256 55e795d4…, the same as `plans/astra3/PROOF-SOFT.snapshot.md`). `PROOF-SOFT.md` itself is unchanged. "Astra" = interim `plans/astra3/RESULT.md` as of 05:42.

**Wrong statements**

1. **§8, "Where they cancel" (and my report to the coordinator): the claim that (FAM) would be false with the study's row M is wrong.** By ROUTE-A (D1), M/2 = Ins − cG with c = (d−2)²/(4(d−1)). So row M contains the true mass insertion with the correct coefficient, plus a
   multiple of the reduced graph G. G has one soft pole less, so it changes κ and not the power faces. Power faces cancel with row M as well. What row M does change is the constant: E ≠ 0 at two loops (−1, ROUTE §4).
   The true statement is that the coefficient of Ins must be the on-shell density; a *sharp* mass coefficient would leave the power face.
2. **§4, Lemma C(b), Lemma R and Theorem O (class β): the two-loop self-energy has a sharp mass row** (ROUTE-A D3), so Lemma R does not apply to the whole block, and a term c·S·1·S with three soft poles remains. Found by me while writing `PROOF-TWOSOFT.md`, and by Astra. The conclusion for F₂ stands, because
   one mass insertion has no F₂ face at ω ≤ 0 (`PROOF-TWOSOFT.md`, Lemma M, now proved by hand). For F₁ the power face is really there; F₁ at three loops is not used. The sentence in §7 that fact (ii) is needed only for the P, PA, PB terms is therefore also wrong.
3. **§2, Lemma F: the majorant does not follow from the quoted bound on Φ.** With β = 0 the bound is (Σα)²/(4(a + Σb)), which gives no decay in the hard α uniformly in a. Repair: Φ is a supremum; use one trial point with only the hard ℓ nonzero and one with only the soft ℓ nonzero, and average
   (`PROOF-TWOSOFT.md`, section 5, step 2). Also found by Astra.
4. **§2: orders for d ≠ 4.** The text defines ω with d and later uses the four-dimensional order. Use ω = 2 + 2a_s − n_s throughout and put a factor a^{(4−d)/2} in front of the whole expansion; the remainder is O(a^{−3/2+(4−d)/2}). Found by Astra.
5. **§5: "32 structures, 0 mismatches"** overstates the test. 7 of the 32 are nonzero, 25 are zero on both sides (`soft/count_ss_41.out`). The same sentence is in `SOFT.md`.
6. **§8, list for μV21:** the single rows A → I and B → I of f3h are missing (found by Astra). The list is: single rows of h, b, e with one soft photon; rows of the hard photon in the two-soft and nested terms.

**Gaps**

7. **§5: P-d1 was run without the rows of soft photons, P-d3 with them.** The combination X needs both in the same convention, so the two runs on disk did not yet give X_{F₂} = X_{F₁}F_{2,1}. Closed twice: the bare P-d3 runs are now on disk (`soft/nest_test_bare_51.out`, `nest_test_bare_52.out`), and
   `PROOF-TWOSOFT.md` section 4 proves the relation with rows, without rows, and for the rows alone. The quoted "first runs" are replaced by these files.
8. **§1, Lemma L:** it gives equality almost everywhere. For "every fixed b" add that both densities are continuous in b > 0 (Gaussian integrals with the majorant of item 3). The bound near b = 0 needed for the Laplace integral is not contained in Proposition I(b), which is for b ≥ η. For b → 0 the hard densities have their UV
   behaviour; the lemma should be applied to b·f(b), or to a Laplace transform differentiated often enough. Not written out. Found by Astra. The proofs by hand (Theorem O, Theorem 2) work at fixed b and do not use Lemma L; it is needed only to read the computations.

**Updates**

9. P-d1, P-d3, fact (ii), the property (H3) of the projector, and Lemma F for two soft photons are now proved by hand (`PROOF-TWOSOFT.md`). The marks [X], [A] in the table of §0 and item 5 of the list in §8 change accordingly.
10. §8, item 2: F′ has a representation as one density, integrable at λ = 0 after the electron integration, with an explicit formula (`PROOF-TWOSOFT.md`, end of section 2). This answers audit item 6 at d = 4 for the one-loop F′.
11. Sign: with p′ = p + q the denominator is D′ = D − 2q·k, not D + 2q·k (§4, Lemma C(c)). No consequence.
