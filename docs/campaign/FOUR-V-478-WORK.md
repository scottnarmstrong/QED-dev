# Group V work on the other 478 diagrams

This branch collects Lean work for sets 1, 2, 4, 5 and 6. The numerical
value and a certified enclosure for their contribution are still open.
Set 3 has a separate proof on main.

## What Lean proves

There are 249 packed trace runs and 553 counterterm factor-line value
theorems. On each of the 17 hosts the terms of the five sets add up to
the stored target. The theorem `OtherFive.isStoredSum` joins these
checks into one identity for `otherFiveTarget`, which has 2,034,934 labels.

The path library gives limits, rates and endpoint bounds for 857
functions, including the 283 selected mass-shell entries. The relation
library checks tables for orders −19 through 4, including changes of
momenta whose expansions have more than 1,000 terms. It also contains
140 packed relations for seven additional hosts.

## What remains open

The stored target still needs a checked Laurent reduction that identifies
its sum with a combination of the 283 selected functions. The path
equations, or a direct bound for the weighted derivative, still need
certificates. The numerical row must bound both parts of the path, join
them at one, and pay for the endpoint and rounding errors. These inputs
would supply the scalar error bound used by `OtherFive.GroupV478`.
Its separate premise about the set 3 rows is already proved.

The wider loader uses `next_row_table`, `next_closing_table`,
`next_closing_ties` and `next_joined_tables`.
There are five examples in
[the Lean drafts](../../research/group-v-478/lean-drafts/README.md).

## Build and axiom checks

From the repository root, use the pinned toolchain.

```bash
LEAN_NUM_THREADS=1 lake build QED.FourLoop.GroupV.OtherFive.HostSums \
  QED.FourLoop.GroupV.OtherFive.GroupV478 \
  QED.FourLoop.GroupV.Relations.NextTableLoader \
  QED.FourLoop.GroupV.RemainingRows.NextRemainingRowsLoader
```

The build on the merged set 3 base checked all 48 added Lean modules, the updated
relation library and its downstream proofs. The successful build stages used a
measured 0.93 processor hours and 0.56 hours of elapsed time. The peak
accounted build memory was 21.7 GiB with up to four files building at once.
The build reused compiled dependencies and modules completed in earlier attempts.
The wider loader accepted a certificate with a long move. The kernel rejected
two changed copies with an out-of-range row count and an out-of-range order.
The axiom audit covered 146 declarations, including the host sums, the endpoint
results and the conditional coefficient theorems. It found only `propext`,
`Classical.choice` and `Quot.sound`.

The earlier build of the work branch covered 854 added Lean modules.
It used a measured 4.66 processor hours and peaked at 17.0 GiB of
accounted build memory. Of those modules 449 came compiled from a shared
cache.

The programs that compute the stored numbers are in
[the program directory](../../research/group-v-478/programs/README.md).
Lean checks their certificate data. Their raw data files are outside
the repository.
