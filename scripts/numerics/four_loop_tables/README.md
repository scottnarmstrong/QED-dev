# Four-loop relation table solver

This program finds 13,848,398 rational Laurent-series multiplier rows for
the largest relation table of the [478-diagram reduction](../../../docs/campaign/FOUR-V-478.md).
Lean checks the stored relations and cancellations in its kernel. This speeds
up finding the table, with no speedup of the compilation in Lean.

## Method

- Write each sector's equations as target + incoming contributions + `(K+hH)y=0`, with `h=d-4`.
- Factor the constant part modulo the prime `2^61-1`, using the supplied pivot order.
- When a row vanishes at constant order, divide by `h` and continue elimination.
- Save the resulting triangular operations and the number of orders lost.
- Optionally use `certify` to verify the loss bounds by exact integer row identities.
- Propagate the required precision backwards through the sector dependencies.
- Sweep forwards, solving one digit at a time, using the original sparse linear terms.
- Divide the integer residual exactly by the prime to obtain the next carry.
- Pipeline these sweeps, with compressed digit files and restartable carries.
- Reconstruct fractions with shared denominators and continued fractions; substitute them into the equations.

## Build and run

On 64-bit little-endian Linux, install a C++17 compiler with OpenMP, GNU
Make, the zstd and GMP development libraries, and the `zstd` command.
From this directory:

```sh
make -j2
make example
```

The two-sector example checks independently calculated fractions in seconds,
then changes a zero multiplier to 1 and requires verification to fail.
For libraries in other locations, override `CPPFLAGS`, `LDFLAGS`, `ZSTD_LIBS` and `GMP_LIBS` on the make command line.

For the full table, download the two files from the
[inputs release](https://github.com/scottnarmstrong/QED-dev/releases/tag/four-loop-table-inputs-1)
(522 MiB compressed, 4.07 GiB unpacked):

```sh
base=https://github.com/scottnarmstrong/QED-dev/releases/download/four-loop-table-inputs-1
curl -fLO "$base/four-loop-table-inputs-1.tar.zst"
curl -fLO "$base/four-loop-table-inputs-1.tar.zst.sha256"
sha256sum -c four-loop-table-inputs-1.tar.zst.sha256 &&
  mkdir -p inputs && tar --zstd -xf four-loop-table-inputs-1.tar.zst -C inputs &&
  (cd inputs && sha256sum -c SHA256SUMS)

OMP_NUM_THREADS=12 ./certify full.settings
OMP_NUM_THREADS=12 ./lift full.settings 96 12
OMP_NUM_THREADS=12 ./recover full.settings 96 24 table-output/exact.txt
```

Settings give paths relative to the settings file, offset (minus the lowest
Laurent order), and row count. Inputs are binary sectors (signed little-endian
64-bit row counts and per-term label, constant, linear, owned flag), pivot
order, monomial shift `q`, and seven integer target coefficients per label.
`lift` takes the last digit and number of concurrent sweeps. Resume with the
same inputs and settings. Each digit stores 30 coefficients per row.
`recover` takes digit count and width (24 for the existing full exact table)
and publishes output after verification.

Text rows store kind, zero-based sector, positive hexadecimal denominator,
first Laurent order, and signed hexadecimal numerators. Omitted coefficients
are zero. The numeric table uses kind R throughout; an optional `certificate`
setting supplies the original R/M kinds from the reduction certificate.
Compare two exact tables with `./compare 19 24 13848398 computed.txt reference.txt`.
Use `--ignore-kind` if one is an untagged numeric table. The sector column is
only a label: the two tables may number the sectors differently, but each
sector of the first must have a single name in the second.

## Checks and resources

`recover` (or separately `./verify full.settings 24 table-output/exact.txt`)
substitutes every fraction, including zero multiplier rows, into every owned
equation, including redundant and zero equations, modulo both unused primes
`2^61-31` and `2^61-45`. It requires invertible denominators and checks
orders from minus the offset through width minus offset minus one. Terminal
labels are the reduction remainder; their nonzero count is reported. This
establishes the truncated equations over both finite fields. Finite-field
cancellation can hide rational errors, and division by `h` can leave the
highest orders underdetermined. Exact rational identity, uniqueness and
reconstruction bounds require further evidence.

Measured on a shared 64-core machine, with 12 digits in work at a time:

| Step | Clock time | Processor time |
|---|---|---|
| 96 digits (`lift`) | 15 minutes | 2.2 hours |
| Exact fractions (`recover`) | 2 minutes | 0.26 hours |
| Check of all equations at two primes | 7 minutes | 0.11 hours |

The older method solves the whole table again for each of 96 primes. One pass
takes 0.22 processor hours, so all of them take about 21 processor hours
(estimated from eight passes). Allow 64 GiB of memory and 100 GiB of free disk
for the full run; the largest measured use of memory was 45.3 GiB.

The full result was compared with the exact table that the older method had
given: all 332,361,552 coefficients in 13,848,398 rows are equal. The check of
the 14,572,633 equations found no mismatch at either prime.
