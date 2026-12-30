# Working in QED-dev

## Purpose and current scope

Read the [front page](README.md), the [development guide](docs/DEVELOPMENT.md),
the [project outline](docs/PROJECT-OUTLINE.md),
and [what a proof certifies](docs/WHAT-IS-PROVED.md) before starting work.
The priority is experimentally relevant QED computation: the electron's
magnetic anomaly, loop order by loop order. Develop reusable infrastructure in
service of that target.

The repository holds the Lean 4/Mathlib formalization (`QED/`, pinned toolchain
and Mathlib revision in `lean-toolchain` and `lake-manifest.json`), the frozen
statement anchors (`QED/Frozen/`, bound by `QED/Frozen/manifest.json`), the
derivation and campaign documents (`docs/`), and the HQ and guard tooling
(`scripts/`). One, two and three loops are complete, including the muon and tau
terms; at four loops the coefficient from all 891 diagrams is proved for the electron
alone. [STATUS.md](docs/campaign/STATUS.md) has the current
state; describe a result as proved only when its build, guard and axiom checks
pass and its audit is recorded.

## Mathematical integrity

- Use the relevant Lean architecture, workflow, and statement-audit skills.
- Choose and pin mathematical sources and conventions before fixing the
  source-facing declarations. Only actual exact Lean declarations can be
  reviewed, author-approved, and frozen; Markdown plans do not qualify.
- Inspect meaning-carrying definitions, bundled assumptions, and operator
  domains. Prove intermediate steps rather than adding them as assumptions.
- Keep formal coefficients, numerical enclosures, asymptotic bounds, and
  empirical comparisons distinct. Label retained external inputs explicitly.
- Source-facing definitions must already denote the intended objects. For
  characterization-defined objects, prove existence and uniqueness before
  defining the object from that result.
- Completed formal results require source/statement review, a reproducible
  build, and an axiom audit. Only standard Lean axioms are accepted.
- Any draft `sorry` anchors allowed by the freezing workflow are unproved and
  quarantined. Production proofs may not depend on them.
- Use Lean's module system for every regular `.lean` source. Audit dependency
  compatibility before pinning the toolchain and Mathlib.
- PhysLib is a design reference, not an imported dependency.

## HQ and evidence

Update `docs/campaign/progress.json`, then run `python3 scripts/update_hq.py`.
Do not edit the generated progress block directly. Run the script with
`--check` before committing. Mark a milestone done only with linked evidence;
formal milestones additionally require a Lean artifact and validation record.
The script checks consistency, not mathematical validity.

Keep campaign setup separate from proof completion. Record milestone scope
changes in the ledger history. Add build commands and validation details to the development guide
when a real Lean package exists.

`README.md` is written for readers from outside: results, precision, how to check
them. No decision numbers, internal labels or process notes there; those belong
in `docs/DEVELOPMENT.md` and `docs/campaign/`.

## Shared machine and repository hygiene

- This is lemma.farm, a shared machine. Explain expensive commands before
  running them and avoid unnecessary CPU, memory, and disk use.
- Prefer focused builds and existing dependency caches. Never run `lake clean`
  as routine maintenance or rebuild all of Mathlib unnecessarily.
- Do not modify other campaigns, their caches, or another session's work.
- Keep generated computational data separate from hand-written proofs and
  record its provenance and replay instructions.
- Do not install background updaters or schedule recurring work unless asked.
