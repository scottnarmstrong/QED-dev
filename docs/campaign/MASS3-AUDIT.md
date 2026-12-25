# (HM₆), (Mu₇), (Mu₈) and the vacuum-polarization bounds: independent refute-first audit

Audit of 2026-12-25 by one independent agent reader who had no part in the proof, with the task to refute the result. It is not a
refereed review by people. The statements were audited before they were frozen (D-72), in two rounds.

Audited commit: `b6ec40ba` (branch `he6`). At that commit the frozen anchors are still drafts; their providers are proved.
The anchors of (HM₆), (Mu₇) and (Mu₈) were sealed afterwards (D-73).

| Theorem | Verdict |
| --- | --- |
| (HM₆) `exists_isOrderSevenPauliLimit_lepton`: the three-loop coefficient with any number of heavy leptons | PROVED |
| (Mu₇) `a2SixVac_one`, (Mu₈) `intervalIntegrable_a2SixVac_a3Six` | PROVED |
| `a2SixVac_muon`, `a2SixVac_tau`, `a3Six_muon_tau`: bounds at the muon and tau mass ratios | PROVED |
| (HMμτ) `exists_isOrderSevenPauliLimit_muon_tau` | not proved, out of scope; nothing above depends on it |

- **Exact goals.** The providers close the three frozen statements copied verbatim. Seven planted changes are rejected.
- **Genuine proof.** A walk over the 219,568 constants that the theorems reach, without use of stored axiom records, finds only `propext`,
  `Classical.choice` and `Quot.sound`, no `sorry` and no draft anchor. The kernel accepted the 798 theorems and 143 definitions of the new
  modules again, and all 47 new files elaborate from source. No sealed declaration is altered.
- **Not vacuous.** The hypotheses can be met for every number of heavy leptons, the renormalized counterterms, the vertex limits and the form
  factors exist as conclusions, and wrong constants are refuted.
- **Partition.** The sets (a) to (e) cover the diagrams once, also with heavy leptons: 36 + 2 + 12 = 50 diagrams for two heavy leptons. Chains with
  two different leptons count twice; the vacuum-polarization share of the level-one counterterms counts once between (c) and (e).
- **Light-by-light term.** One explicit function of the mass ratio, the same in both parts of (HM₆) and for every number of leptons. (HM₆) says
  nothing about its size.
- **Numbers** by separate code from the frozen definitions: a₂(muon) = −2.17684018·10⁻⁵, a₂(tau) = −1.16739148·10⁻⁷ for the
  vacuum-polarization part, a₃ = 1.9097·10⁻¹³; all within the proved bounds, which are weaker than these digits.
- **Finding, wording:** the comment of `a2SixVac_muon` claimed an error 100 times smaller than the theorem proves. Corrected after the audit.
  No blocking and no minor finding.

Not checked: the full project build (done separately at the same commit, no error); an external proof checker; theorems that were already on `main`,
except for a scan for axioms and `sorry`; the source papers; twelve helper files were kernel-checked but read only in part.
