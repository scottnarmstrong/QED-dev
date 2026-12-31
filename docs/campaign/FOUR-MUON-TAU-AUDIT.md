# Audit: muon and tau loops at four loops, groups I(a), I(b), II(a), II(c)

31 December 2026. The audit was made by an AI agent that had not written any of the proof. **Result: passed, with two remarks.**

## What is proved

[`QED.FourLoop.MuonTau.statements`](../../QED/FourLoop/MuonTau/Final.lean) proves thirteen statements without hypotheses.
For the measured mass ratios $m_e/m_\mu\in[0.00483633159,\,0.00483633181]$ and $m_e/m_\tau\in[0.000287566,\,0.000287604]$ they give intervals for the
contributions to $F_2(0)$ of all diagrams of these four groups with at least one muon or tau loop, one by one for muons, taus and both together.
With $\alpha^{-1}\in[137.035999156,\,137.035999198]$ the sum satisfies

$$-5.266460\times10^{-15}<\Delta a_e<-5.266450\times10^{-15}.$$

The groups I(c), I(d), II(b), III and IV(a) to IV(d) are not covered. By published estimates they contribute about $+3.2\times10^{-14}$.

## What was checked

- **Statements.** All thirteen agree with the approved texts, including the order of quantifiers and the endpoints of the intervals.
- **Meaning.** The statements are about the physical vertex with the renormalization conditions of the electron, muon and tau. The limits exist, are unique
  and are taken over non-empty ranges, so no statement is empty.
- **Axioms.** 35,120 declarations in 642 files use only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no `native_decide`, no raised limits.
- **Numbers.** The eleven integrals were computed again from their definitions with a separate program (140 and 160 digits). All lie inside the proved intervals,
  on a grid of the mass ratios that includes the ends of their ranges.

## Remarks

1. When the audit ran, the branch did not yet contain the latest commit of `main` (a faster table solver, no Lean file). It has been merged since.
2. **Comparison with the literature.** The sum agrees with the estimates of [Aoyama, Hayakawa, Kinoshita and Nio (2012)](https://arxiv.org/abs/1205.5368):
   the difference is $2.8\times10^{-19}$, 0.4 of their combined error. Single tau entries differ by up to 4.9 of their stated errors, and the proved interval for the sum, which is much
   narrower than their error, does not contain their central value. For group I(a) an independent calculation by
   [Kurz, Liu, Marquard and Steinhauser (2014)](https://arxiv.org/abs/1311.2471) agrees with our values to all published digits.

## After the audit

The five definitions and the thirteen statements are now [frozen](../../QED/Frozen/FourLoop/MuonTau), one per file ([D-107](DECISIONS.md#d-107-muon-and-tau-loops-in-four-groups-at-four-loops-merged-and-frozen)).
Lean prints them as at the time of the audit, apart from two internal marks that are named there.
