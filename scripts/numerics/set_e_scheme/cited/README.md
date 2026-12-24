# Files cited by PROOF-SOFT-v2.md and ASSEMBLY.md

Copies for reading, at the paths the two documents use (`plans/...`; `soft/...` and bare names of outputs are in `plans/schemeB/soft/`,
`work/asm/...` in `plans/scheme/work/asm/`). **The scripts do not run from here:** absolute path prefixes are cut, and some import helper
modules or read data files that are not included (`trace2b`, `lower`'s inputs, `tr`, `*.pkl`).

| folder | content |
|---|---|
| `plans/astra3/` | the first independent reader: CHAIN, ANALYSIS, LIMITS, TWOSOFT, SHARP, with check scripts and outputs |
| `plans/schemeB/` | `ROUTE.md` ("ROUTE-B") and the author's checks in `soft/` |
| `plans/scheme/` | `ROUTE.md` ("ROUTE-A"), `ASSEMBLY.md`, and the scripts for the lower-loop functions |

**Left out on purpose:** the reader's verdict on the first version of the proof (`plans/astra3/RESULT.md`), so that a second audit stays
independent; and the first version itself with its corrections. None of these files has the status of a proof in the repository.
