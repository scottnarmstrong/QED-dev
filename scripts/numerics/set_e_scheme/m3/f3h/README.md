# f3h: data and certificate for Theorem R

- `f3h.json`: key `S` is the data (scale 2, 9 terms, 18 polynomials (the Lean source lists 23), 14 atoms, 3,145 numerator monomials, integer coefficients of the
  powers of d); key `cert` is the certificate (85 rays, 872 maximal cones, tree with 2,839 leaves, relations and first corrections for
  the rays of order -1).
- `check.py`: the checker, integers and the standard library only. `python3 check.py f3h.json` takes about half a second and accepts.
- **Relation to Lean:** the numerators in Lean are computed there from the tables of `SetEF3hSharpDefs`. An export of the evaluated
  Lean data agrees with this file in every polynomial, exponent and numerator coefficient, after a renaming of the atoms (3,145
  monomials, none different). The export was compared by a program, not in Lean.
- **Relation to the density:** `(d - 2) * Data.dens d α = 2 * fhSharp d α`, not `Data.dens = 2 * fhSharp` as first written here: the
  tables leave out the factor d - 2. Found and checked exactly by the laptop session (`docs/campaign/SETE-IDENT-H.md` on
  `hd6-local`), d symbolic, all 9 classes. Not yet proved in Lean.
