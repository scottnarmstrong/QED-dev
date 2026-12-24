Complete fans (F) of Theorem R (he6-scheme-notes, m3/M3.md) and the margins on all rays. Report: docs/campaign/SETE-RAYS.md on hd6-local.
rays/<family>.txt: one ray per line, order of the lines in polys/*.json; alpha_i -> t^(v_i) alpha_i, t -> 0.
To run: compile ref.cpp to `ref`, copy the folder `sharp` (after its build.sh) to `work`. `./ref polys/j.txt 0 1 0 100 sig` prints the rays; `python3 marg.py j 4 scan` the margins; mode `ctrl` the controls.
Run every script from inside this folder. cmp2.py and m3polys.py read `m3/rays.json` and `m3/densities.txt` (copy the folder m3 of he6-scheme-notes here).
cones/<family>.txt: one maximal cone per line, as 0-based line numbers of its rays in rays/<family>.txt (`./ref polys/j.txt 0 1 0 100 sig rays/j.txt`). The cones are not simplicial in general.
polys/<family>.json: variables ("lines"), terms ("note"), polynomials with the names of the pieces they come from. For f3h the terms are the nine mode classes of sharp/hscan.py.
The files m3_* use the polynomials of m3/densities.txt; j22b differs from m3_j22b by one harmless polynomial (1 + a0).
