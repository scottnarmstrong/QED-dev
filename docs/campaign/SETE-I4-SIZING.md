# I₄ (packet A4): sizing and route for the second coefficient

Offline notes of the packet; the scripts named below are not in the repository.

## Recommendation (one page)

| Coefficient | Status | Route |
|---|---|---|
| P1 `iteratedDeriv 1 i4PInt 0 = i4P1` | **PROVED** (this packet, commit fc68a42) | existing exact evaluator + new fast checker |
| P2 `iteratedDeriv 2 i4PInt 0 / 2 = i4P2` | **OPEN** | finish the pointwise ray identity, four sectors, packets below |

1. **P1 needed only a faster checker.** What was missing was one finite identity,
   `i4ExactP1MappedValue = i4ExactP1Expected` for y > 0. The old checker (rational lists, expand first,
   collect last) needed 493 s of kernel builds for 32 of the 62 atoms of one endpoint of eight. The new one
   (`i4KronEqual`: collect at every node, polynomials packed in base 2^256) does a whole endpoint in
   48-82 s. Do not extend the `OuterExactP1Group*` files; nothing uses them now.
   Theorem: `QED.ThreeLoopE.iteratedDeriv_one_i4PInt_zero`, in `SetEMastersI4PlanP1Value.lean`.
2. **P2: finish the ray identity**
   `forall x in (0,1), i4P2MappedRay x = i4P2HPLDensity x`. Everything before and after it is proved.
   Work sector by sector with reciprocal words, and compute the endpoint words with one recursive function
   instead of tables. Packets P2a-P2e below: about 6,000-9,000 new lines, of which 1,500-3,000 generated.
3. **No cheaper IBP route for P2 was found.** A single dot does not help (I4 coefficient O(eps), or an
   IR-divergent integral), and a scan of 88 families found no integral with an I4 coefficient of
   order eps^-2. Two finite integrals exist, but each still needs a new weight-5 number.
4. **Main risk in P2**: the x -> 0 asymptotics of the endpoint words in the two wide sectors (0,K) and
   (z,1-z), where roots merge and log x appears. Do packet P2c first; it decides the route.
5. `i4KronEqual` is stated for `I4ExactFiniteValue`; its packing layer (`I4Kron`) is generic
   and can be reused by other packets (A3, A7) that have finite reflective identities.

## 1. State of the I4 files (244 files, 38,183 lines before this packet)
Import closures:
- P1 proof and its evaluation: 119 files, 22,140 lines. Further P2 reduction and evaluation: 20 files, 3,510.
- Exact-evaluator files outside those closures: 42 files, 5,459 lines. This includes word files shared with P2.
  Used by the new proof: Combined0-2, Prune, Common, FastResolve and their imports.
  Superseded: `P1Group00At00`, `P1Grouped00At00..03B1`.
- P2 infrastructure not yet joined to a P2 result: 62 files, 6,440 lines (Reciprocal*, Sector*, Tangent*, Regular*,
  Narrow*, TwoRoot*, P2OuterLeaf*, P2OuterScale*, P2OuterPrimitiveData300).
- Unused by all of these: `P1OuterFiniteLogProductCell` (634 lines).

P2, proved: `i4P2_MappedRay` (second derivative = 2 * integral of `i4P2MappedRay`),
`i4P2_mapped_ray_integrable`, `i4_integral_p2_hpl_density`, `i4_p2_coefficient_value`.
P2, missing: only the pointwise identity in item 2 above.

## 2. Numerics (independent of the repository's closed forms)
- 4-D Gauss quadrature from U, F, degree 56: P0 error 2e-18, P1 error 3e-18, P2 error 3e-17.
- Mapped ray against HPL density by 2-D quadrature: P1 at x = 1/7, 3/7, 5/7 to 2e-25;
  P2 at x = 1/7, 3/7, 5/7 to 3e-23. (`num/`)
- `i4P2` equals the `laportaC1/C2` form exactly.
- P2 route, end to end, **at symbol level** (`p2size/size.py, prim.py, cmp.py`): density on each sector ->
  p-primitive in words -> endpoint words -> ray words -> sum. The result matches all 40 HPL terms, with
  rational coefficients tested at the single point x = 2/5. The letter 1+x+x^2 cancels in the sum.
  Not covered: terms carrying pi^2 or zeta3, and the constants at x = 0. The quadrature above covers the total.

## 3. Sizes
### P1, measured
| endpoint | atoms | raw monomials (old checker) | collected | build of new certificate |
|---|---|---|---|---|
| low 0+ | 62 | 7452 | 57 | 49 s |
| low K- | 62 | 7574 | 131 | 77 s |
| low K+ | 62 | 8424 | 131 | 82 s |
| low z- | 62 | 2682 | 58 | 53 s |
| mid z+ | 62 | 3026 | 47 | 50 s |
| mid c- | 62 | 3042 | 52 | 50 s |
| high c+ | 68 | 3178 | 62 | 48 s |
| high 1- | 68 | 7511 | 126 | 70 s |

Final combination against the expected value: 26 s. Total new: 13 files, 2,205 lines (1,211 of them
certificates). Peak memory of the largest certificate file: 7.8 GB, imports included.
Old method, scaled by atoms from its first 32 (493 s, 318 lines) to all 508: about 2.2 hours of build time
and 5,000 lines.

### P2, generated offline at symbol level
| sector | primitive words (weight 1,2,3,4) | coefficient monomials | ray-word terms of all endpoint words |
|---|---|---|---|
| (0,K) | 105 (4,14,30,56) | 211 | 1,410 |
| (K,z) | 113 (4,14,38,56) | 364 | 3,335 |
| (z,1-z) | 122 (4,14,34,69) | 260 | 612 |
| (1-z,1) | 140 (4,15,38,82) | 299 | 604 |

- Total 480 words, 1,134 coefficient monomials, about 6,000 ray-word terms. Allow up to a factor 2 for the
  omitted pi^2, zeta3 terms (a guess, not measured).
- Alphabets: p-letters {0, 1, z, 1-z, z(1-z)}; ray letters {x, 1+x, 1-x, 1+x+x^2}.
- Existing data: `P2OuterPrimitiveData300` holds 57 words of the last sector in 355 lines, so 480 words is
  about 3,000 lines in that style, about 1,500 in the compact style of the P1 certificates.
- Kernel time for the endpoint words: about 80,000 monomial insertions; at the P1 rate (roughly 5 ms each)
  about 7 minutes, split over 8-10 files. This is extrapolated, not measured. The density check in two variables
  (z,p) was not timed.

## 4. Routes examined
| Route | Finding | Verdict |
|---|---|---|
| One dot on I4 | electron dots: I4 coefficient O(eps), no gain. Photon D6, D8: I4 absent. D7: IR divergent | no |
| J_A = I4 plus line D1 (7 lines, finite) | I4 coefficient O(1/eps). P1 would follow from finiteness plus lower masters; P2 needs J_A(0) = 17/12 pi^2 zeta3 - 45/4 zeta5 and I7 at order eps^1 | fallback only |
| Extra line (p-k2)^2+1, F = photon-dressed kite | I4 coefficient O(1), other masters have at most 5 lines. Needs F(0) (weight 4) and F'(0) (weight 5); finiteness not checked. I6 precedent: 17,653 lines | reserve |
| Families I4 + 3 lines, 88 families | I4 coefficient never of order eps^-2 (a few reductions per family were incomplete) | no |
| Dispersion or bubble insertion | three-mass cut, elliptic off shell | no |
| Differential equation | not worked out; the ray word recursion is already one | no |

The J_A(0) value comes from pole cancellation with the table, not from a direct quadrature. Any IBP route
also needs a generator for the repository's `GBlock` certificates (not in the repository) and expansions
of I9, I10, I12, I12 dotted, I15, I16, I17, I18 to the needed order.

Useful to other packets: undotted 7-line integrals {1,2,4,5,6,7,8} (I3, I7) and {1,2,3,5,6,7,8} (I5, I6) are
also finite with 1/eps master coefficients. Finiteness alone gives the eps^0 coefficients of I3, I6, I7.

## 5. Packets for P2 (files `QED/ThreeLoopE/SetEMastersI4P2Ray*.lean`)
Notation: S_j(w)(x) = `i4OuterSectorGPL j w (i4OuterHalfMap x)`.

- **P2c, first. Endpoint asymptotics.** Files `P2RayLimit*`.
  Target: for each sector j and word w of length <= 4, `I4OuterLogExpansion (nhdsWithin 0 (Ioi 0))`
  of S_j(w) with an explicit computable log polynomial. Narrow sectors: limits done
  (`i4_outer_narrow_sector_gpl_limit`). Wide sectors: only length 1 done
  (`i4_outer_sector_gpl_single_at_zero`); Tangent*, Regular* and `ReciprocalCut` were written for this.
  1,000-2,000 lines. Risk: high.
- **P2b. Ray words.** Files `P2RayWord*`. Depends on P2c.
  Target: computable `i4P2RayWord j w` and
  `forall x in (0,1), S_j(w)(x) = value of i4P2RayWord j w at x`, by induction on w from
  `i4_hasDerivAt_outer_sector_gpl_mapped` and P2c. 800-1,500 lines. Risk: medium.
- **P2a. Density as words.** Files `P2RayDensity*`. Independent of P2b, P2c.
  Target, for each j: a word list W_j with `i4P2ScaleClosed z p` = value of W_j on sector j, for z in (0,1/2).
  Inputs: the 80 leaf factorizations, `i4_p2_physical_{log,dilog,trilog}_words_eq`,
  `i4_reciprocal_sum_mul_value`. 1,500-2,500 lines. Risk: medium (side conditions of the trilogarithm lemma).
- **P2d. Primitives.** Files `P2RayPrimitive*`. Depends on P2a.
  Target, for each j: `i4OuterSectorPolyDensity j z U_j t` = chart length times the density, then
  `i4_outer_sector_poly_integral`. Needs a two-variable version of `I4Kron`.
  1,500-3,000 lines, mostly generated. Risk: low to medium.
- **P2e. Assembly.** File `P2RayValue`. Depends on all.
  Target: the ray identity, then `iteratedDeriv 2 i4PInt 0 / 2 = i4P2`, then
  `hasTruncLaurent_setEMasterI4_of_coeffs` with `iteratedDeriv_one_i4PInt_zero`. 400-800 lines. Risk: low.

Basis for the line counts: P1 (weight 3) used 5,459 lines of evaluator files plus the 2,205 new ones; the
P2 data counts are those of section 3; the analytic parts are judged from the existing Tangent* and Sector*
files. P2a and P2c can run in parallel. If P2c fails, use the photon-dressed kite, after checking that F is finite.
