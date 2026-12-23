# Set (e) bridges to the LR masters: pilot costs (packet P5, f3h)

Offline notes of the pilot. The scripts named below are not in the repository.


## What f3h needed

* One file, `QED/ThreeLoopE/SetEBridgeF3h.lean`, 143 lines: the theorem and its lemmas about
  40, the integrand-level check of the substitutions about 45, the rest docstrings and header.
* No new certificate, no new generated data. Coefficients = the certificate numerators over
  `f3hDen`, relabelled onto I16, I14, I10, I18.
* Build: the module takes 3-4 s. The first `lb build` of it, which also built the eight `f3h`
  certificate modules (2.5-8.3 s each), took 44 s wall, peak RSS 1.6 GB.
* Hypotheses: `IBPHolds`, `ZeroSectors`, `f3hSyms` (k2<->k3), `f3hCrossHold`, `q(d) != 0`,
  `CharZero K` (inherited from `f3h_reduction_of_den`; the f3j theorem does not need it).

## Other bridges

Identification of every master by `match.py` (Symanzik polynomials; offline, no Lean written).

| bridge | masters | corners onto LR masters | extra work | est. lines |
| --- | --- | --- | --- | --- |
| a | 10 | I18 I16 I15 I14 I10 I12 I7 I13 I3 I8 | none | ~130 |
| b | 7 | I16 I18 I14 I10 I12 I7 I15 | none | ~110 |
| d | 15 | I16 I18 I14 I10 I12 I7 I15 I17 I6 I9 I5 I4 I2 I13 I8 | none | ~160 |
| g | 7 | I17 I14 I18 I12 I6 I16 I15 | none | ~110 |
| i | 9 | I16 I14 I10 I18 I17 I12 I4 I13 (8 corners) | numerator master, below | ~200 |
| e, f | = b, d | transport by `f3eSigma`, `f3fSigma` | relabelled reduction exists | ~40 each |

Line estimates assume the det / line-map check of the f3h file is first moved to a shared
module parameterized by the two families (it is written for `f3h` there). Then a bridge is: the
table of substitutions, the hypothesis, the coefficient list, the theorem. The substitution
matrices for f3h were found by hand; for 47 more corners, write a search (A in GL3 with entries
in {-1,0,1}, shift b in {0,±2}) and let the Lean check confirm them. Not written, not tested.
`I11` and `I1` do not occur among the corner masters of a, b, d, g, i.
Each bridge also needs, in its statement, the symmetry hypotheses of its own reduction (a has 14
entries `f3aSyms` and 6 numerator relations `f3aRels`; b 5; d 21). The certificate modules of a
and d are much larger than f3h's (34532 and 77479 lines, inventory section 3); their build time
was not measured here.

### Bridge i: the numerator master `[1,-1,0,0,1,1,1,0,0]`

It is `∫ k2² / (D1 D5 D6 D7)` (banana sector, one massless and three massive lines), and it is
LR96's I11. IBP within f3i does not reduce it (`numi.py`; also not after adding the permutations
of the massive lines, `res.py`). No new certificate is needed:

    N_i = (8/3) I12 + (1/3) I18 - N_c            (permutations of the massive lines)
    N_c = (I18 + f3cX combination) / 2           (f3cSymNHolds + f3cX_reduction_of_den)

where `N_c` is f3c's numerator master `[-1,0,1,1,1,0,1,0,0]`. `numi_c.py` checks exactly that
this equals `(4/3) I12 - (2d-5)/(3(d-2)) I14 + I18/6` at five d. The bridge needs the first line
as further relabelling hypotheses (to be split into the elementary changes of variables, each
stated as an integrand identity; not done) and imports `SetEBridgeX`.

## Cross-check of the whole set (offline; `total.py`, `res2.py`)

Sum of parts with multiplicities a, 2b, c, 2d, g, h, i, j (e, f mirror b, d), compared with
`setECoeffIj × 512 (d-1)(d-2)` of `SetEMastersCoeffs{A,B}.lean`, on the f3c-corner basis:

* I1..I10, I13, I17 agree exactly (four values of d);
* I12 and I14 agree exactly once f3i's numerator master is counted as I11 (six values of d);
* I15, I16, I18 differ. All three factor off a tadpole, and the sum omits the 71 counterterm
  graphs, so a difference is expected; it is **not** verified that the counterterms supply it.

So 14 of the 17 coefficients are fixed by the ten certificates alone, with sign +1 for every
master in the corner basis. The signs `s_j` of `setECombination` are therefore the conversion
between corner values and LR's normalization (`J_j = s_j M_j` up to the common normalization);
lemma L7 has to state that.

## Not covered

* `f3hCrossHold` stays a hypothesis: there are no concrete integrals for the families yet (P7).
  `f3hToLRMaps_check` certifies the substitutions on the integrands, not the equality of values.

