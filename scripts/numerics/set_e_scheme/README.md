# Scheme comparison of set (e): drafts and the margin script for sharp damping

Do not merge. For the margin test of the sharp damping by the laptop session.

| file | content |
|---|---|
| `ROUTE-draft4.md` | written proof, draft 4, **current**: definitions (sections 1, 2), Proposition I (3a), margin table (5), the defect E and the true mass insertion (6a), cost of the pilots' damping (6b), gaps (7), answers to the audit (10) |
| `ROUTE-draft3.md` | draft 3, superseded, kept for reference |
| `ROUTE-B.md` | the infrared step and the deduction; list of all soft terms and of the missing inputs |
| `sharp_margins.py` | ray margins with sharp damping, on top of the engine of `origin/set-e-study-scripts` |

The core of sections 3a and 6a passed an independent audit, with repairs that are in draft 4. Section 6b and `ROUTE-B.md` are drafts.

**Running the script.** Build the study branch, set `STUDY_RESIDUAL` to its `residual` directory, then
`python sharp_margins.py FAMILY BOUND sharp 0/1 SECONDS`. `LAM=1` adds a photon mass; `FULLM=1` uses the sharp mass
instead of the on-shell row; `DIMD` is the dimension, but the power of U stays -2; `FOX` replaces the forest list.

**Limits of the runs so far.** The mass row was the study's lifted on-shell row or the sharp mass, never the true mass
insertion. f3h with soft terms was not run. All runs except one for f3j are at d = 4. The only control that fails as it
should has a photon mass; the runs with soft terms have no failing control yet.
