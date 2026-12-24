# Scheme comparison of set (e): drafts and the margin script for sharp damping

Do not merge. For the margin test of the sharp damping by the laptop session.

| file | content |
|---|---|
| `H3-v4.md` | **final** (accepted by the laptop session on 2026-12-24): the family statement with the forest lists |
| `m3/M3.md` | one integrable bound for the densities of j2 and y2, mixed UV and soft region included, with an exact certificate; not yet refereed. `m3/rays.json`: the rays for an independent test |
| `H3-v3.md` | reviewed; superseded by version 4 |
| `H3-v2.md` | reviewed; superseded by version 3 |
| `CTDR-v2.md` | **current**: the counterterm share equals `setEBridgeCt`, exact in d |
| `CTDR.md` | reviewed; superseded by version 2 |
| `ASSEMBLY-GAP-v4.md` | **current**: the gap note, row M1 completed, one form of (I'); section 5a not yet reviewed |
| `ASSEMBLY-GAP-v3.md` | reviewed; superseded by version 4 |
| `ASSEMBLY-GAP-v2.md` | reviewed; superseded by version 3 |
| `ASSEMBLY-GAP.md` | first version, reviewed; superseded by version 2 |
| `PROOF-SOFT-v5.md` | **current**: the soft-term proof with the marked-word rule and a new proof of Lemma P1; section 17 lists the changes; not yet reviewed |
| `PROOF-SOFT-v4.md` | reviewed; superseded by version 5 |
| `DR1-v2.md` | **current**: no pole at delta = 0 for d different from 4, now with the overall UV ray |
| `O12.md` | checks K1 and K3 on the two-loop graph f2a: both pass at two values of d |
| `DR1.md` | reviewed; superseded by version 2 |
| `PROOF-SOFT-v3.md` | reviewed; superseded by version 4 (its damping rule differed from D-70) |
| `H3.md` | first version of the family statement, superseded by `H3-v2.md` |
| `PROOF-SOFT-v2.md` | written proof that the soft terms cancel (E = 0), at fixed photon parameters, under (H1) to (H3) stated there. Two independent audits (2026-12-24): right for its densities, with repairs and gaps in the text; superseded by version 3. The files it cites are in `cited/` |
| `FIN.md` | numerical test of the predicted constant; so far only the prediction, written before any run |
| `ASSEMBLY.md` | the assembly of `hresM` and `hresD` in the shape of the Lean theorem: value of the constant, lower-loop functions with their own soft letters (section 3.2: j2), rule for nested soft terms and the common family statement (section 4). Not audited. Its script names refer to files that are not in the repository |
| `ROUTE-draft5.md` | written proof, draft 5, **current**: draft 4 with the repairs from a second audit (sections 6b, 10). Its script names refer to files that are not in the repository |
| `ROUTE-draft4.md` | written proof, draft 4: definitions (sections 1, 2), Proposition I (3a), margin table (5), the defect E and the true mass insertion (6a), cost of the pilots' damping (6b), gaps (7), answers to the audit (10) |
| `ROUTE-draft3.md` | draft 3, superseded, kept for reference |
| `ROUTE-B.md` | the infrared step and the deduction; list of all soft terms and of the missing inputs |
| `sharp_margins.py` | ray margins with sharp damping, on top of the engine of `origin/set-e-study-scripts` |

The core of sections 3a and 6a passed an independent audit, with repairs that are in draft 4. Section 6b and `ROUTE-B.md` are drafts.

**WARNING (2026-12-24, reported by the laptop session).** The scan engine that `sharp_margins.py` builds on (`eng3`, `forest.py` of
`origin/set-e-study-scripts`) can silently drop series terms when soft terms or the self-energy prefactor have negative order. The
margins obtained with it for f3b, f3e, f3g, f3i and f3j with soft terms do not count, including the margin table in section 5 of the
drafts and in `docs/campaign/SETE-MARGINS-D.md`. f3a, f3c, f3d, f3f and f3h are not affected.

**Running the script.** Build the study branch, set `STUDY_RESIDUAL` to its `residual` directory, then
`python sharp_margins.py FAMILY BOUND sharp 0/1 SECONDS`. `LAM=1` adds a photon mass; `FULLM=1` uses the sharp mass
instead of the on-shell row; `DIMD` is the dimension, but the power of U stays -2; `FOX` replaces the forest list.

**Limits of the runs so far.** The mass row was the study's lifted on-shell row or the sharp mass, never the true mass
insertion. f3h with soft terms was not run. All runs except one for f3j are at d = 4. The only control that fails as it
should has a photon mass; the runs with soft terms have no failing control yet.

**`sharp_margins.py` does not implement the true mass insertion.** Its choice `M` is the row M with weight M/2, its choice `N` is
N times the non-mass shape only, and that shape is the old one, 3x - 2, which is right only at d = 4. For the definition in
section 6a of draft 4, with c = (d-2)^2/(4(d-1)) and G the reduced graph in the parent lift:

- choice `M`: replace M/2 by Ins = M/2 + c G; block A keeps its on-shell exponential;
- choice `N`: N s_d - c f_d G with s_d = (d+2)x - 4; block A carries exp(-a) of its photon.

For f3j, G is f2b with the powers (1,1,3,3) on the lines 0, 1, 3, 4. In the nested term {P, A} the other photon of P carries
exp(-a) for both choices.

**f3h for Theorem R.** Data, certificate and checker are in `m3/f3h/`.
