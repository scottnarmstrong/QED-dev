Exact proof that at/f3g.json is the Lean density: Data.dens d alpha = 4 * fgSharp d alpha, d symbolic. Report: docs/campaign/SETE-IDENT-G.md on hd6-local.
Run with QED_ROOT=<checkout with origin/he6 at 876a3bb or later> and python-flint: lnum.py (the Lean recursion, writes lnum.pkl), then ident.py (the proof), controls.py. cost*.py, pack.py: cost model for the kernel.
f3i: lnum_i.py, ident_i.py, controls_i.py; report docs/campaign/SETE-IDENT-I.md. Data sum = 2 * iSharp.
f3b: lnum_b.py, ident_b.py, controls_b.py; report docs/campaign/SETE-IDENT-B.md, with the comparison of the three families. Data sum = 4 * bSharp.
