# (HMμτ): independent refute-first audit of the numerical total with muon and tau

Audit of 2026-12-25 by one independent agent reader who had no part in the proof, with the task to refute the result. It is not a
refereed review by people. The statement was audited before it was frozen (D-72), in two rounds.

Audited commit: `6f140ee2` (branch `he6`). At that commit the frozen anchor is still a draft; its provider is proved. The sealed state differs from it in
the seal itself, one shorter proof (finding below), line breaks, unused variable names and documents.

| Theorem | Verdict |
| --- | --- |
| (HMμτ) `exists_isOrderSevenPauliLimit_muon_tau`: 1.181233 < C < 1.181235 at the measured mass ratios | PROVED |
| `lblLepton_bounds`: 0.5846 y² ≤ L(y) ≤ 0.6466 y² for 0 < y ≤ 1/200 | PROVED |
| `lblLepton_eq_lblMaster`: the light-by-light term is an explicit integral with twelve terms | PROVED |
| `targetRem`: bound of the remainder; `lblLead_eq`: leading constant 3/2 ζ(3) − 19/16 | PROVED |

- **Exact goal.** The provider closes the frozen statement copied verbatim. Twelve planted wrong versions are not accepted: ten are rejected, one more ended in a
  time-out and was then refuted in Lean, and for one (all contractions in place of the 1PI ones) a time-out is the only evidence.
- **Genuine proof.** A walk over the 225,276 constants that the theorem reaches, without use of stored axiom records, finds only `propext`, `Classical.choice` and
  `Quot.sound`, no `sorry` and no draft anchor. The kernel accepted the 5,959 theorems and 1,255 definitions of 120 modules again, and 115 files elaborate from source.
- **No junk values.** Proved in Lean: the integrands are integrable, the light-by-light term is an actual limit, both sides of the formula are positive, exactly one number
  satisfies the statement at concrete masses, and 1.18124 is refuted.
- **Numbers** by separate code from the Lean definitions: C = 1.181 234 016 818 at the central mass ratios; Passera (2007), eq. (22): 1.181 234 016 827(19). This is a comparison,
  not an input of the proof.
- **Direct check of the light-by-light term** from its definition, without the integral formula: a 12-dimensional Monte Carlo simulation. L(y)/y² with one
  standard deviation, and the expected value: 0.595 ± 0.036 (0.6154) at the muon mass ratio; 0.631 ± 0.022 (0.6138) at y = 0.02; 0.598 ± 0.006 (0.5957) at y = 0.1, two runs
  combined, the second added because the first was 1.5 standard deviations high; 0.374 ± 0.010 (0.3710) at y = 1, where a single sample dominates, so that this error is not reliable.
  Only the muon point lies in the proved range y ≤ 1/200, and there the check is good to 6 percent. Two planted errors are detected.
- **Margins.** The proved inputs place C in (1.18123316, 1.18123488); the slack to the frozen interval is 1.6 · 10⁻⁷ below and 1.2 · 10⁻⁷ above.
- **Finding, minor:** the proof of one private lemma (`productPoly_repeat_one`) was correct but very slow for a kernel that sees all definitions, as external checkers do. It was
  replaced by a shorter proof of the same statement, which the auditor checked (accepted in 7 ms). No blocking finding.

Not checked by the auditor: the full project build (done separately, no error); an external proof checker (done separately, see below); theorems that were already on `main`, except for a scan for axioms and `sorry`; most of the
`Lbl*` files were not read, only checked by the kernel and by the walk; whether the definitions are the right physics, which the statement audits examined.

## External proof checker (2026-12-25, after the audit)

Run by the coordinating agent session on commit `7bdc1711`, not by the auditor, with the tools of the audit of (HE₆) ([HE6-AUDIT.md](HE6-AUDIT.md)).

- **Result.** nanoda 0.4.19, which does not use the Lean kernel, accepts (HMμτ), (HM₆), (Mu₇) and (Mu₈) with everything they depend on: 162,572 theorems, axioms only `propext`,
  `Classical.choice` and `Quot.sound`.
- **How.** 18,543 theorems were checked now, in 12 slices: 5,439 new ones, and 13,104 whose export differs from the earlier one in the names of bound variables. The other 144,029 are identical to
  theorems that nanoda accepted in the audit of (HE₆). All 216,388 declarations common to both exports agree up to the names of bound variables. In a slice the theorems of the other slices stand
  as axioms; a separate program compared them with the export. Every theorem is covered exactly once.
- **Controls.** A wrong proof planted in `lblLepton_bounds` was rejected; the same slice without it was accepted. With one slice left out, the coverage count reports the gap.
- **Limits.** The result relies on the export tool and on the slicing and comparison programs. Whether the statements say the right thing is a matter for the statement audits, not for a proof checker.
