# Group V work on the other 478 diagrams

This unfinished branch collects Lean work for sets 1, 2, 4, 5 and 6. The
branch has not been audited as a whole. **No numerical value or enclosure
for the contribution of the 478 diagrams is proved.**

The sources contain 249 packed trace runs (74, 74, 30, 54 and 17 by set)
and 553 counterterm factor-line value theorems. The stored joint target
has 2,034,934 labels across 17 hosts. Two host sums (4 and 6) have proof
scripts. The path library covers 857 functions (687 without a numerator,
153 of degree one and 17 of degree two), including the 283 selected
mass-shell entries. Its sources give limits, rates and endpoint bounds.
The 52 modules headed by `OtherFive.GroupV478` assemble the coefficient
bound from certificate hypotheses.

Fifteen host sums, the checked relation table linking the target to the
path basis, the path equations or their contracted substitute, the
certified numerical row and the final unconditional theorem are still
open. The relation loader and the target comparison lemmas are in the
library, with 140 packed relations for seven additional hosts. Five examples
are in
[the Lean drafts](../../research/group-v-478/lean-drafts/README.md).

The set 3 versions of `HostTarget.lean`, `TableSum.lean` and
`Link/SetThree.lean` stay at the base revision. `HostTargetSum` provides
the sum-over-hosts lemma used in the joint reduction. `Relations.LaurentFrom`
provides the variable starting order used by the wider tables. The new
loader uses `next_row_table`, `next_closing_table`, `next_closing_ties`
and `next_joined_tables`.

From the repository root, build the conditional theorem and its
function dependencies, the host sums and the loader checks with the
pinned toolchain.

```bash
lake build QED.FourLoop.GroupV.OtherFive.GroupV478 \
  QED.FourLoop.GroupV.OtherFive.Host4.Sum QED.FourLoop.GroupV.OtherFive.Host6.Sum \
  QED.FourLoop.GroupV.Relations.NextTableLoader \
  QED.FourLoop.GroupV.RemainingRows.NextRemainingRowsLoader \
  QED.FourLoop.GroupV.SetThree.HostRelations{05,09,11,13,14,15,16}
```

Use `lake build` to include every packed trace and factor module. On
the shared machine run one command at a time through `lb` with
`LB_MEM=14G` and `LB_THREADS=4`. These are build budgets. Peak memory on
this base has not been measured. The build and axiom check on this base are pending.
