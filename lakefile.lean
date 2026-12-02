import Lake

open Lake DSL

package «qed» where
  -- Shared Lake artifact cache of the landing pipeline (2026-12-02).
  enableArtifactCache := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0"

private def projectLeanOptions : Array LeanOption := #[
  ⟨`autoImplicit, false⟩,
  ⟨`relaxedAutoImplicit, false⟩,
  ⟨`linter.unusedVariables, true⟩,
  ⟨`linter.unusedSectionVars, true⟩,
  ⟨`linter.unusedSimpArgs, true⟩,
  ⟨`linter.unnecessarySimpa, true⟩,
  ⟨`linter.deprecated, true⟩
]

/-- The QED formalization library. Every module under `QED/` is built by
`lake build`, so no module can escape compilation by being unreachable from
the root `QED.lean`. -/
@[default_target]
lean_lib «QED» where
  globs := #[.andSubmodules `QED]
  leanOptions := projectLeanOptions

/-- The Comparator Challenge: a Mathlib-only statement of the headline theorem, with one
intentional `sorry` per theorem. -/
lean_lib «QEDChallenge» where
  roots := #[`QEDChallenge]
  leanOptions := projectLeanOptions

/-- The Comparator Solution: the Challenge theorems, proved by the library. -/
lean_lib «QEDSolution» where
  roots := #[`QEDSolution]
  leanOptions := projectLeanOptions

/-- The two-loop Comparator Challenge: a Mathlib-only statement of the two-loop headline theorem,
with one intentional `sorry` per theorem. -/
lean_lib «QEDChallengeTwoLoop» where
  roots := #[`QEDChallengeTwoLoop]
  leanOptions := projectLeanOptions

/-- The two-loop Comparator Solution: the two-loop Challenge theorems, proved by the library. -/
lean_lib «QEDSolutionTwoLoop» where
  roots := #[`QEDSolutionTwoLoop]
  leanOptions := projectLeanOptions
