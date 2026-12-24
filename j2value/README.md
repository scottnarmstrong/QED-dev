Direct value of j2 at d = 4 (report: docs/campaign/SETE-J2-VALUE.md on hd6-local).
Build: `./j2v_build.sh` (generated densities are included). Run: `./v_2at h eps map shift [box]` for f2a, `./w_2bt ...` for f2b (double-double is needed there).
j2 = (I(2at) + I(2bt)) / 8. Example: `./v_2at 0.5 1e-9 2 0` and `./w_2bt 0.35 1e-10 0 0`.
To regenerate the densities, run j2v_gen.py inside the `sharp` folder (it uses j2_letters.py and objs.py).
