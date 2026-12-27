# Origin of the closed system

**Not replayed.** These are the programs with which the matrices `C` and `D` of the closed system and the numerators of `B` (`System/DataC*`, `DataD*`, `DataB*`) were found. Only the paths were changed for this folder, and it has not been tested that they run after that. The solver ran for hours, and its samples and the other intermediate files are not stored. No script here gives the Lean files. Some choices in the programs were made by hand, after a look at earlier output.

**How the basis was chosen.** `basis/pick.py` goes through a list of integrals that converge at `d = 4`, sorted by the number of T-derivatives, the family, the number of lines and the sum of the powers, and keeps an integral if it is independent modulo a prime of those before it. The 50 functions span the derivatives of the vertex modulo its pole parts. They were then changed by linear transformations so that the poles of the matrix are simple and it has few entries, and five integrals were exchanged against derivatives of others (`closed/final.py`).

| Folder | Steps |
|---|---|
| `basis/` | `lap9.cpp` solves the relations from integration by parts modulo powers of the prime 32749, with `d - 4` a multiple of the prime (`q.sh`, `un.sh`). `canon.py`, `glue1.py`, `glue2.py`, `asm.py` join the families into one system. `facets.py`, `game.py`, `finite.py`, `finwant.py` list the convergent integrals. `lat.py`, `close2.py`, `pick.py` choose the 87 integrals. `build.py`, `orbit.py` give the system at sample points |
| `rational/` | `q6.sh`, `recon.py`, `rec6.py` reconstruct rational functions of `T` from the residues; `r3.py` does it for one row at the next order. `mkfam.py`, `addw.py`, `ct2sys.py`, `exp2.py`, `onered.py` do the same for the counterterms |
| `closed/` | `ratfun.py`, `massless.py`, `exact.py`, `numval.py`, `prodrows.py`, `masters.py` write the vertex and the derivatives in independent masters. `modp.py`, `basis1.py`, `recF.py` find the 50 functions. `blocks.py`, `gauge.py`, `b5c.py`, `b5e.py`, `fuchs.py`, `sparse.py`, `fin2.py`, `fin3.py`, `fin4.py`, `lift.py`, `fin5.py` choose the transformations. `verify.py`, `final.py`, `table.py` test the result and exchange the five integrals |

The step from residues to rational numbers is not proved, and the proof does not need it. `../solution/system.py` tests the identity `C' + C D = B C + R` again in exact arithmetic, and the kernel tests it in `System/Checks`.
