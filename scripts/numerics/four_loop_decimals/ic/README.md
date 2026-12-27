# Generators of the generated files of group I(c)

These scripts write the generated Lean files of `QED/FourLoop/SetOneC/`: the divergence identity
(`BridgeFlux`), the first-order system (`NumSystem`), the relations between the integrands (`NumRel*`),
the systems in the variable of integration (`NumPath*`) and the approximate solutions with their finite
tests (`NumPanel*`).

```bash
python3 scripts/numerics/four_loop_decimals/ic/regenerate.py
```

The command runs the generators in a temporary directory, compares the result with the files in the
repository byte for byte, lists the files that agree and those that do not, and exits with a nonzero
status on a difference. It changes nothing in the repository. With `--keep` the temporary directory
stays. It takes about five minutes on one core and needs less than 8 GB of memory.

Python 3 with `python-flint`, `sympy`, `mpmath`, `numpy` and `scipy` is needed (tested with Python 3.14,
python-flint 0.9.0, sympy 1.14.0, mpmath 1.3.0, numpy 2.5.5, scipy 1.18.1). The weights in two of the
steps come from a numerical optimisation in floating point; with other versions of `numpy` or `scipy`
they may come out differently, and then the panel files differ although they may still be correct.

## Steps, in order

1. `sample_system`, `s_certificates`, `s_relations`, `l_relations`: the relations between the integrals,
   found modulo a large prime, reconstructed over the rationals and verified symbolically.
2. `bridge_certificate`, `bridge_identity_text`, `write_bridge_flux`: the vector field of `BridgeFlux`.
3. `write_system`, `write_relations_outer`, `write_relations_main`.
4. `gauged_system`, `origin_series`, `integer_systems`, `panel_weights`, `panel_solutions`: the systems on
   the panels and their solutions in high precision.
5. `write_path_data`, `write_path_identities`, `write_origin_panel`, `write_regular_panels`,
   `end_weights`, `write_end_panel`.

The other files here are modules used by these.

## Stored input

`bridge_support.json` lists the monomials in which the vector field of `BridgeFlux` is sought. It was
found by a randomised search with a time limit, which is not repeated here. The coefficients are computed
from it, and the identity is checked exactly.

## Changes made by hand after generation

Two files were edited after they had been generated; `hand_edits.json` holds these changes, and
`regenerate.py` applies them, and says so, before comparing.

* `NumSystem.lean`: the docstrings were rewritten to name the files in which the statements are proved.
* `BridgeFlux.lean`: an unused variable was renamed to `_d`, one docstring was shortened and some long lines
  were broken.

The order of the terms in the `NumRel*` files depends on the order in which the reconstructed coefficients
were first listed, which varied from run to run. `l_relations_order.json` records that order; the
coefficients themselves are computed, and the script stops if the sets of terms differ.

## Not covered

The other files of `QED/FourLoop/SetOneC/` were written by hand and have no generator.

Lean does not trust these scripts: every generated number is checked by the theorems that use it.
