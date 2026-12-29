# Source index

[Step guide](README.md)

Sizes are bytes in this collection. For libraries the columns describe arguments and return values. For checks they include results printed on the console. Each folder retains the relative path below `plans/v`.

## 01  Diagrams, projection and factor polynomials

[Open folder](01-diagrams/) · 15 files · 120,835 bytes

The Atlas route table, orbit list, bare trace jobs and stage tables come from outside the collection. The independent counts check the family and sector choices.

### ideas/check-count

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [gen_fam.py](01-diagrams/ideas/check-count/gen_fam.py) | 2,451 | Atlas host words and routes | checked momentum families for 17 hosts |
| [mi.hpp](01-diagrams/ideas/check-count/mi.hpp) | 10,277 | family rows and a prime | field, polynomial and momentum-map operations |
| [sectors.cpp](01-diagrams/ideas/check-count/sectors.cpp) | 2,132 | families and external momentum | sector classes modulo line permutations |
| [ibp.cpp](01-diagrams/ideas/check-count/ibp.cpp) | 9,472 | classes, families and seed limits | counts and surviving integrals by sector |
| [full.cpp](01-diagrams/ideas/check-count/full.cpp) | 15,516 | sector classes and seed bounds | full reductions and rank of cross-sector relations |
| [make_list.py](01-diagrams/ideas/check-count/make_list.py) | 1,632 | class counts and family files | sectors.tsv with shell and general counts |

### ideas/check-count/ct

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [mirror.py](01-diagrams/ideas/check-count/ct/mirror.py) | 1,301 | proper pairings, orbit table and bare list | mirror.txt and coverage of 74 × 7 placements |
| [expansion.py](01-diagrams/ideas/check-count/ct/expansion.py) | 3,628 | mass-shift rule and product list | expansion tables and sign checks |
| [ctnum.cpp](01-diagrams/ideas/check-count/ct/ctnum.cpp) | 21,623 | vertex, bare traces and mirror pairs | independent projector and gamma-matrix checks |
| [ctall.cpp](01-diagrams/ideas/check-count/ct/ctall.cpp) | 21,270 | expansion, host families and product traces | fitted line assignments and product checks |

### fourloop/src

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [ctform.py](01-diagrams/fourloop/src/ctform.py) | 2,601 | order and grading rule | signed product monomials and comparisons with stages |
| [ct.py](01-diagrams/fourloop/src/ct.py) | 5,077 | host map, series and trace engine | ct.jobs, ct.tr, prod.tsv and one label file per product |
| [tr.cpp](01-diagrams/fourloop/src/tr.cpp) | 14,319 | host map and projected word jobs | polynomials in d by label for Pauli, charge and mass |
| [export.py](01-diagrams/fourloop/src/export.py) | 1,512 | bare.tr, weights and set map | D*.d files and six weighted sums |
| [matchk.cpp](01-diagrams/fourloop/src/matchk.cpp) | 8,024 | bare jobs, host map and D*.d | explicit gamma-matrix comparisons at integer dimensions |

## 02  Packed traces and factor runs

[Open folder](02-traces/) · 23 files · 143,487 bytes

The word and factor generators use the packed trace tree, the factor list and the independent traces. Keep the line order. The notes give 271 million lanes for the five sets of word runs and about 26.8 million for factor runs.

### traces/src

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [gen4.py](02-traces/traces/src/gen4.py) | 11,096 | words, host map, jobs and bare files | ordered line instructions and label targets |
| [gen5.py](02-traces/traces/src/gen5.py) | 10,158 | line instructions and weights | target polynomials used by the trace check |

### ideas/check-count/arr

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [arr.py](02-traces/ideas/check-count/arr/arr.py) | 8,192 | word and probe gap | rotated trace instructions |
| [arr2.py](02-traces/ideas/check-count/arr/arr2.py) | 3,858 | rotated word and direction | alternative order for the evaluation helper |
| [val.py](02-traces/ideas/check-count/arr/val.py) | 899 | target polynomial and evaluation point | value and normalization ratio |

### traces/pm/base

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [wedge.py](02-traces/traces/pm/base/wedge.py) | 5,464 | line instructions | blade operations with an open transfer index |
| [mach.py](02-traces/traces/pm/base/mach.py) | 8,087 | blade operations | packed registers and exact operation counts |
| [genf.py](02-traces/traces/pm/base/genf.py) | 13,181 | word, gap, starting index and direction | program, intermediate states and permutation hints |

### traces/pm

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [allcount.py](02-traces/traces/pm/allcount.py) | 2,023 | mirror orbits | chosen starts and lane counts in allcount.txt |
| [labcount2.py](02-traces/traces/pm/labcount2.py) | 1,460 | chosen starts and bare files | label counts and comparisons in labcount2.txt |
| [setofruns.py](02-traces/traces/pm/setofruns.py) | 2,600 | counts, jobs and set rules | set lists with run parameters |
| [labgen.py](02-traces/traces/pm/labgen.py) | 14,644 | two final trace registers and host | conversion instructions and bare-list comparison |
| [lab2.py](02-traces/traces/pm/lab2.py) | 6,884 | trace states and host labels | unweighted labels in half-label variables |
| [textgen4.py](02-traces/traces/pm/textgen4.py) | 20,526 | set list and selected words | packed Run modules and per-word metadata |
| [terms.py](02-traces/traces/pm/terms.py) | 3,213 | term definitions and run metadata | Terms modules for a set |
| [termsall.sh](02-traces/traces/pm/termsall.sh) | 379 | set list | groups of ten words passed to terms.py |
| [hostdata.py](02-traces/traces/pm/hostdata.py) | 4,096 | AllHosts module | HostData with photon and scalar-product tables |
| [facmap.py](02-traces/traces/pm/facmap.py) | 1,752 | factors.txt and ct.jobs | mapping of factor rows to trace jobs |
| [facparts.py](02-traces/traces/pm/facparts.py) | 628 | mapped factor rows and part size | facparts.lst |
| [facgen.py](02-traces/traces/pm/facgen.py) | 10,756 | factor lines, host data and ct.tr | packed runs and exact factor comparisons |
| [facfile.py](02-traces/traces/pm/facfile.py) | 9,046 | runs for a part and line numbers | Runs and Lines modules for factors |
| [facgenall.sh](02-traces/traces/pm/facgenall.sh) | 1,166 | part list and generator | checked factor modules with per-part logs |

### ideas/check-count/pm/whole/read2/factors

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [gen.py](02-traces/ideas/check-count/pm/whole/read2/factors/gen.py) | 3,379 | six set term lists and HostData | List.lean to enumerate factor lines |

## 03  Joint target and host sums

[Open folder](03-joint/) · 13 files · 86,282 bytes

The sources table, factor records, run metadata and target files are external inputs. The host writers also import `hostgen` and `readrun` from the separate `link` tree. The exact comparison found no differences across the 17 hosts. The Lean target writer reads the existing reduction input.

### joint478target

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [sources.py](03-joint/joint478target/sources.py) | 13,703 | source manifest, term lists, jobs and maps | checked terms, weights and input references for compare.py |
| [compare.py](03-joint/joint478target/compare.py) | 14,424 | terms, trace polynomials, products and solver inputs | exact comparisons, host counts, omissions and hashes |

### ideas/check-count/pm/whole/joint

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [terms.py](03-joint/ideas/check-count/pm/whole/joint/terms.py) | 2,908 | five term lists and factors.txt | joint word and product order by host |
| [runs.py](03-joint/ideas/check-count/pm/whole/joint/runs.py) | 2,846 | source list, factor parts and packed files | module, register and line names for each source |
| [sizes.py](03-joint/ideas/check-count/pm/whole/joint/sizes.py) | 787 | final registers of factor runs | records.json with counts per line |
| [blocks.py](03-joint/ideas/check-count/pm/whole/joint/blocks.py) | 5,913 | terms and record counts | groups sharing a long factor and Lean term identities |
| [hostgen2.py](03-joint/ideas/check-count/pm/whole/joint/hostgen2.py) | 1,945 | host sources and packing limit | split program with bounded sums |
| [hostfile.py](03-joint/ideas/check-count/pm/whole/joint/hostfile.py) | 26,347 | grouped sources, runs and target | Lean tables, notes, program and host sum |
| [needm.py](03-joint/ideas/check-count/pm/whole/joint/needm.py) | 2,028 | available group and run tables | minimum integral scale and common divisors |
| [rows.py](03-joint/ideas/check-count/pm/whole/joint/rows.py) | 3,958 | d12456.d and host zero rules | Target, Host modules and rows.tsv |
| [rowscheck.py](03-joint/ideas/check-count/pm/whole/joint/rowscheck.py) | 2,150 | packed targets, d12456.d and omission list | row and mark discrepancies |
| [tree.py](03-joint/ideas/check-count/pm/whole/joint/tree.py) | 4,195 | host numbers, groups, runs and rows | joint host modules in OtherFive |
| [wrong.py](03-joint/ideas/check-count/pm/whole/joint/wrong.py) | 5,078 | generated host modules | Lean controls with altered products and notes |

## 04  Relations on the mass shell

[Open folder](04-shell/) · 33 files · 178,948 bytes

The reductions need the original map, candidates, sector and point files. Use the blocked `qredm` reduction for the large list. The reported three-block run used 17–27 GB per block. `fromix.py` handles only the scalar and single-numerator forms.

### fourloop/src

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [mk.py](04-shell/fourloop/src/mk.py) | 1,306 | signed input files, candidate lists and line cutoff | grouped targets and retained candidates |
| [cat.py](04-shell/fourloop/src/cat.py) | 296 | target files and candidate lists | single numbered reduction input |
| [comb.py](04-shell/fourloop/src/comb.py) | 982 | product table and set numbers | weights for sums and omission controls |
| [cand.py](04-shell/fourloop/src/cand.py) | 9,617 | host map and sector limits | scalar and linear-numerator candidates |
| [cand2.py](04-shell/fourloop/src/cand2.py) | 6,752 | host map and dot bounds | candidates up to quadratic numerators |
| [prodc.py](04-shell/fourloop/src/prodc.py) | 3,004 | eleven-line sectors | convergent products and their index |
| [prodl.py](04-shell/fourloop/src/prodl.py) | 3,870 | lower sectors and extra dots | convergent labels and their index |
| [fromix.py](04-shell/fourloop/src/fromix.py) | 1,207 | scalar and linear labels in an index | input rows and number map |
| [rnd.py](04-shell/fourloop/src/rnd.py) | 635 | grouped input rows | random combination for relation search |
| [dep.cpp](04-shell/fourloop/src/dep.cpp) | 25,809 | map and seed limits | dependent rows to test across sectors |
| [joint.cpp](04-shell/fourloop/src/joint.cpp) | 20,269 | map, allowed integrals and target | used relations and sector statistics |
| [joint_ck.cpp](04-shell/fourloop/src/joint_ck.cpp) | 21,435 | same inputs and optional saved state | used relations and restart state |
| [hid.py](04-shell/fourloop/src/hid.py) | 793 | reduced dependent rows | independent directions and contributing sectors |
| [pick.py](04-shell/fourloop/src/pick.py) | 1,179 | second reduction of dependent rows | short spanning set in hid.U and hid.d |
| [rdbin.py](04-shell/fourloop/src/rdbin.py) | 481 | binary reduction result | decoded integral list and coordinates |
| [pnum.hpp](04-shell/fourloop/src/pnum.hpp) | 866 | residues | modular operations at 2⁶¹ − 1 |
| [qnum.hpp](04-shell/fourloop/src/qnum.hpp) | 4,872 | prime, precision and limbs | arithmetic with valuation and valid digits |
| [qred.cpp](04-shell/fourloop/src/qred.cpp) | 18,503 | map, used relations, labels and precision | binary coordinates in usual integrals |
| [qredm.cpp](04-shell/fourloop/src/qredm.cpp) | 28,163 | same inputs and optional block index | coordinates in blocks with sector storage released |
| [joinblk.py](04-shell/fourloop/src/joinblk.py) | 1,650 | coordinate blocks | single value file |
| [join2.py](04-shell/fourloop/src/join2.py) | 1,298 | two value files and target count | merged candidates with common targets checked |
| [merge.py](04-shell/fourloop/src/merge.py) | 1,172 | values and separately reduced relations | value file with cross-sector relations |
| [combine.py](04-shell/fourloop/src/combine.py) | 2,210 | value file and selected combinations | new targets as linear combinations |
| [latt.cpp](04-shell/fourloop/src/latt.cpp) | 8,307 | reduced labels and target combinations | module basis, target coordinates and pole tests |
| [order.py](04-shell/fourloop/src/order.py) | 389 | label indices | preference order by lines, powers and kind |
| [height.py](04-shell/fourloop/src/height.py) | 2,120 | solver digits | rational reconstruction and bit lengths |
| [rowheight.py](04-shell/fourloop/src/rowheight.py) | 1,367 | value file, prime and multiplier | denominator and row sizes per label |
| [greedy.py](04-shell/fourloop/src/greedy.py) | 1,254 | reduced images and preference order | first independent labels modulo h |
| [choose.py](04-shell/fourloop/src/choose.py) | 2,297 | images, sizes and shared labels | ordered basis choices |
| [listbas.py](04-shell/fourloop/src/listbas.py) | 2,403 | chosen IDs, indices and optional solver log | numbered basis, label file and keys |
| [solve.cpp](04-shell/fourloop/src/solve.cpp) | 3,062 | reduced values and selected basis | series coordinates of each target |

### fourloop

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [pass1.sh](04-shell/fourloop/pass1.sh) | 628 | target, map and search options | relation list and diagnostics |
| [pass2.sh](04-shell/fourloop/pass2.sh) | 752 | same inputs and checkpoint | resumable search and saved layers |

## 05  Selection and relations off the mass shell

[Open folder](05-path-list/) · 59 files · 244,352 bytes

The scripts refer to existing work files and compiled programs by their local names. The exchange in step 3 used 37,561 labels and 16.8 GB. Step 4c needs all six relations. The second reference needs `R.b31` and `Rh.b31`. Do not use the six unrepaired rows of `P.poly`.

### fourloop/off

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [env.sh](05-path-list/fourloop/off/env.sh) | 660 | environment and working folder | common mass, search parameters and command helpers |
| [step1.sh](05-path-list/fourloop/off/step1.sh) | 1,583 | sectors and host map | usual integrals, relation seeds and one-point hidden rows |
| [step2.sh](05-path-list/fourloop/off/step2.sh) | 907 | preferred functions and step 1 | candidate lists and used relations |
| [step3.sh](05-path-list/fourloop/off/step3.sh) | 979 | candidate lists and reductions | prime-power values, all.res and initial basis |
| [prep.py](05-path-list/fourloop/off/prep.py) | 1,585 | preferred shell list and host map | off-shell rows pref.d and index |
| [comb.py](05-path-list/fourloop/off/comb.py) | 760 | c0, z2 and c1 lists | nonduplicate extra labels in c2.d |
| [choose1.py](05-path-list/fourloop/off/choose1.py) | 1,898 | all.res and ordered indices | dependencies and preferred independent basis |
| [step4b.sh](05-path-list/fourloop/off/step4b.sh) | 1,113 | initial triangular list and extra function | derivative relations and values for step4c |
| [step4c.sh](05-path-list/fourloop/off/step4c.sh) | 411 | those values plus all six hidden relations | corrected d1.res coordinates |
| [step7.sh](05-path-list/fourloop/off/step7.sh) | 1,252 | changed functions and earlier coordinates | seven new functions and slopes in d7.res |
| [step8.sh](05-path-list/fourloop/off/step8.sh) | 1,453 | final list, seeds and derivatives | P.lab, P.rows and intermediate P.poly |
| [step9.sh](05-path-list/fourloop/off/step9.sh) | 646 | intermediate system and hidden seeds | corrected P2.poly |
| [step11.sh](05-path-list/fourloop/off/step11.sh) | 515 | P.U, exact hidx.d and reference rows | second-prime hidden coordinates Rh6.b31 |
| [step12.sh](05-path-list/fourloop/off/step12.sh) | 1,251 | reference values and Rh6.b31 | R.res and Aref2.npy |

### fourloop/off/src

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [hostmap.py](05-path-list/fourloop/off/src/hostmap.py) | 2,902 | 17-host map and Lean zero rules | sector and momentum-map checks |
| [mkmap.py](05-path-list/fourloop/off/src/mkmap.py) | 282 | hosts.map and mass | symbolic or specialized map |
| [simple.py](05-path-list/fourloop/off/src/simple.py) | 980 | sector list and power limits | simple labels for finding usual integrals |
| [mast.py](05-path-list/fourloop/off/src/mast.py) | 1,535 | reduction result and sector count | checked allowed-integral list |
| [cand.py](05-path-list/fourloop/off/src/cand.py) | 9,617 | host map and sectors | momentum and counting operations for offcand |
| [rnd.py](05-path-list/fourloop/off/src/rnd.py) | 635 | grouped input rows | random combination for relation search |
| [joint.cpp](05-path-list/fourloop/off/src/joint.cpp) | 20,269 | mass map, usual integrals and off-shell rows | used path relations |
| [dep.cpp](05-path-list/fourloop/off/src/dep.cpp) | 25,809 | mass map and seeds | candidate relations between path sectors |
| [qred.cpp](05-path-list/fourloop/off/src/qred.cpp) | 18,364 | mass map, rows and used relations | coordinates at specified mass and precision |
| [pnum.hpp](05-path-list/fourloop/off/src/pnum.hpp) | 866 | residues | modular operations at 2⁶¹ − 1 |
| [qnum.hpp](05-path-list/fourloop/off/src/qnum.hpp) | 4,178 | prime, precision and limbs | arithmetic with valuation and valid digits |
| [hid.py](05-path-list/fourloop/off/src/hid.py) | 793 | reduced dependent rows | independent directions and contributing sectors |
| [pick.py](05-path-list/fourloop/off/src/pick.py) | 1,179 | second reduction of dependent rows | short spanning set in hid.U and hid.d |
| [rdbin.py](05-path-list/fourloop/off/src/rdbin.py) | 481 | binary reduction result | decoded integral list and coordinates |
| [offcand.py](05-path-list/fourloop/off/src/offcand.py) | 6,500 | sectors and dot limits | convergent path labels, powers and index |
| [numbound.py](05-path-list/fourloop/off/src/numbound.py) | 5,906 | host map and index | parsed numerator vectors and bounds by label |
| [bounds.py](05-path-list/fourloop/off/src/bounds.py) | 6,179 | line families and powers | inequalities, circuits and linear-program margins |
| [q2.py](05-path-list/fourloop/off/src/q2.py) | 3,779 | imported family operations and sample values | lattice and series helpers for the bounds code |
| [lat.py](05-path-list/fourloop/off/src/lat.py) | 4,204 | samples and degree limits | local series and lattice operations |
| [latt.cpp](05-path-list/fourloop/off/src/latt.cpp) | 5,168 | initial reduced labels | starting basis for the off-shell exchange |
| [exch.cpp](05-path-list/fourloop/off/src/exch.cpp) | 6,246 | starting labels and value files | exchanged basis and coordinates modulo q |
| [tri.py](05-path-list/fourloop/off/src/tri.py) | 2,442 | all.res and label preferences | Btri list ordered by number of lines |
| [repl.py](05-path-list/fourloop/off/src/repl.py) | 3,102 | shell and path coordinates | possible replacements for shell entry 211 |
| [deriv.py](05-path-list/fourloop/off/src/deriv.py) | 788 | function index and host map | function and mass-derivative rows |
| [hidonly.py](05-path-list/fourloop/off/src/hidonly.py) | 510 | value file containing all dependencies | separate hidden-relation file |
| [tri2.py](05-path-list/fourloop/off/src/tri2.py) | 2,579 | coordinates and labels to avoid | revised triangular list |
| [bad.py](05-path-list/fourloop/off/src/bad.py) | 611 | growth estimates and shared labels | nondecaying IDs to avoid |
| [nosq2.py](05-path-list/fourloop/off/src/nosq2.py) | 1,591 | coordinates and label kinds | ranks and candidate sets for square removal |
| [nosq5.py](05-path-list/fourloop/off/src/nosq5.py) | 1,092 | revised list and coordinates | Btri4 with five squares exchanged |
| [tri5.py](05-path-list/fourloop/off/src/tri5.py) | 2,551 | Btri4 and all.res | possible last exchanges in repl5.pkl |
| [dercheck.py](05-path-list/fourloop/off/src/dercheck.py) | 2,066 | coordinates of labels with an extra dot | independently derived slopes and comparison |
| [exb.py](05-path-list/fourloop/off/src/exb.py) | 2,466 | available slopes and candidate exchanges | transformed coordinates and block calculations |
| [clos3.py](05-path-list/fourloop/off/src/clos3.py) | 3,540 | triangular basis and derivative coordinates | Atri, components and closure |
| [final5.py](05-path-list/fourloop/off/src/final5.py) | 2,526 | d1.res, d7.res and final exchanges | Bpath.ix, Apath.npy and closed_path.txt |
| [closset5.py](05-path-list/fourloop/off/src/closset5.py) | 1,239 | final matrix and shell solver output | closed subsets per set |
| [dump.cpp](05-path-list/fourloop/off/src/dump.cpp) | 21,327 | used relations, targets and mass | numbered system, labels and rows at that mass |
| [dumpc.cpp](05-path-list/fourloop/off/src/dumpc.cpp) | 23,038 | same relations and map | momentum changes at a specified mass |
| [polysys.cpp](05-path-list/fourloop/off/src/polysys.cpp) | 2,943 | system dumps at six masses | checked polynomial relations and rows |
| [hidrows.py](05-path-list/fourloop/off/src/hidrows.py) | 2,894 | hid.d and separate relation dumps | split labels and replacement polynomial rows |
| [hidcheck2.py](05-path-list/fourloop/off/src/hidcheck2.py) | 3,342 | repaired system and fresh point | rank and span checks of the six rows |
| [hidexact.py](05-path-list/fourloop/off/src/hidexact.py) | 1,027 | one-point hid.d | rational polynomial relations in hidx.d |
| [hidas.py](05-path-list/fourloop/off/src/hidas.py) | 1,927 | exact relation values and reference rows | checked six-row reference basis |
| [filt31.py](05-path-list/fourloop/off/src/filt31.py) | 566 | binary values and exclusion interval | filtered reference values |
| [grid.cpp](05-path-list/fourloop/off/src/grid.cpp) | 9,162 | polynomials, label map, cut and samples | modular label values or multipliers and index |
| [gridrow.cpp](05-path-list/fourloop/off/src/gridrow.cpp) | 10,138 | same grid inputs for chosen rows | reduced row entries and index by point |

## 06  Coefficients of the five-set sum

[Open folder](06-coefficients/) · 14 files · 91,353 bytes

The external `target` tree supplies `sched`, `serl2_22_37`, the map, the order and the reduction input. The 283 functions and 87 auxiliary rows are reduced separately from the target. `coefQ478.py` writes text. `check_weights.py` uses a separate provisional coefficient file.

### ideas/r2/n/o

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [opt.cpp](06-coefficients/ideas/r2/n/o/opt.cpp) | 35,318 | weighted targets, map and seed preferences | optimized relation list |
| [run.sh](06-coefficients/ideas/r2/n/o/run.sh) | 690 | map, counts, target and settings | named search result and statistics |
| [live_m.cpp](06-coefficients/ideas/r2/n/o/live_m.cpp) | 29,815 | target, map and selected relations | replayed rows and certificate including moves |
| [replayT.sh](06-coefficients/ideas/r2/n/o/replayT.sh) | 928 | search result and joint target | rows, certificate and elimination order |
| [polesT.sh](06-coefficients/ideas/r2/n/o/polesT.sh) | 1,160 | same inputs and target series | replay, elimination order and first-prime remainder |

### ideas/r2/n/o/c478

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [mkf.py](06-coefficients/ideas/r2/n/o/c478/mkf.py) | 2,694 | set1x.d, additional relations and map | f_all.d and scaled function series |
| [flist.sh](06-coefficients/ideas/r2/n/o/c478/flist.sh) | 574 | f_all.d and map | selected relations in F.out |
| [one.sh](06-coefficients/ideas/r2/n/o/c478/one.sh) | 644 | joint series, ordered rows and prime offset | target in 295 integrals |
| [fun.sh](06-coefficients/ideas/r2/n/o/c478/fun.sh) | 1,142 | function series, ordered rows and target remainder | separate remainders and modular coefficients |
| [comb478.cpp](06-coefficients/ideas/r2/n/o/c478/comb478.cpp) | 4,932 | remainders, IDs and prime offset | Laurent coefficients by smallest-order pivots |
| [coefQ478.py](06-coefficients/ideas/r2/n/o/c478/coefQ478.py) | 2,354 | modular coefficient files and two-prime comparison table | rational text and pickle at d = 4 |

### fourloop/inf

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [normcheck.py](06-coefficients/fourloop/inf/normcheck.py) | 1,313 | joint polynomial and six-set combinations | scale comparison by label |

### joint478

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [make_layout.py](06-coefficients/joint478/make_layout.py) | 6,004 | shell, path and closure indices | JointLayout module or equality check |
| [check_weights.py](06-coefficients/joint478/check_weights.py) | 3,785 | rational coefficients and selected IDs | rounded-weight tests in CheckWeights478.lean |

## 07  Partition and text of the relation certificate

[Open folder](07-relations/) · 19 files · 81,066 bytes

Build `tables.cpp` as `tables3` for `final.sh`. The cut needs binary rows and a certificate. The text stage also needs the exact list, family data, the format in `WEL` and external Lean host and loader modules. The comparison covers row counts and grouped hashes. Lean checks the actual relations.

### kernel/k2/cut

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [final.sh](07-relations/kernel/k2/cut/final.sh) | 1,593 | rows and certificate | file assignment, closing-table cuts and zero-label checks |
| [rows2e.cpp](07-relations/kernel/k2/cut/rows2e.cpp) | 3,758 | binary rows and certificate | per-sector label incidences and weights |
| [low.cpp](07-relations/kernel/k2/cut/low.cpp) | 1,742 | incidences | lowest-power label counts and sums |
| [part9.cpp](07-relations/kernel/k2/cut/part9.cpp) | 15,559 | incidences and file limits | preliminary partition keeping lowest powers together |
| [fix.cpp](07-relations/kernel/k2/cut/fix.cpp) | 3,758 | partition and weights | repaired partition with record and coefficient bounds |
| [tables.cpp](07-relations/kernel/k2/cut/tables.cpp) | 10,942 | partition and capacity | closing-table boundaries, file membership and per-file closing labels |
| [order.py](07-relations/kernel/k2/cut/order.py) | 809 | certificate and partition | file.bin in certificate order |
| [van.py](07-relations/kernel/k2/cut/van.py) | 2,448 | certificate, partition and sample rule | sampled rows and vanishing-label counts |
| [edges2.py](07-relations/kernel/k2/cut/edges2.py) | 4,824 | selected rows and relation maps | expanded exact sums for zero-label checks |
| [exacttest.py](07-relations/kernel/k2/cut/exacttest.py) | 1,095 | certificate, exact multipliers and sample point | consistency check at the sample |
| [split.py](07-relations/kernel/k2/cut/split.py) | 1,396 | certificate, exact multipliers and file.bin | one file of exact rows per part |
| [text.py](07-relations/kernel/k2/cut/text.py) | 5,712 | exact rows, format, cuts and closing labels | packed row_table text |
| [leanfile.py](07-relations/kernel/k2/cut/leanfile.py) | 2,488 | packed text, host modules and denominator | Lean row file with theorem |
| [closing.py](07-relations/kernel/k2/cut/closing.py) | 3,134 | cuts, file membership and module names | Closing modules and Joined.lean |
| [readback.py](07-relations/kernel/k2/cut/readback.py) | 4,782 | certificate, exact multipliers, file.bin and text | comparison of grouped counts and hashes after unpacking |
| [denom.py](07-relations/kernel/k2/cut/denom.py) | 1,295 | generated Rows modules | commonDenominator module and bit counts |
| [writeall.py](07-relations/kernel/k2/cut/writeall.py) | 2,436 | certificate, exact multipliers, partition and module names | Lean row and closing files, join and comparison log |

### kernel/k2/gen

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [lib11.py](07-relations/kernel/k2/gen/lib11.py) | 6,183 | map and certificate definitions | numbered relations and packed changes |

### kernel/k2/vs

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [chg.py](07-relations/kernel/k2/vs/chg.py) | 7,112 | momentum maps and host tables | exact changes of variables |

## 08  Labels, factors and bounds on the path

[Open folder](08-functions/) · 67 files · 395,764 bytes

The settings drive `relations.sh`, `hiddenfind.py`, `first.sh` and later `run_smallv.sh`. These need sector records, factor files and the two systems. The function generators need the host tables, bounds and square certificates. The common factor numbering uses 63 positions per sector. The 1,220 expanded rows have 1,706,406 labels. Testing poles after splitting 164 rows took 0.7 CPU hours.

### chain/path

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [pconf.py](08-functions/chain/path/pconf.py) | 1,515 | PATHSET and PATH_OUT | working directory and links to named inputs |
| [functions.py](08-functions/chain/path/functions.py) | 2,199 | closed systems, growth, matrix and index | FUNCTIONS.txt and FUNCTIONS-REST.txt |
| [rows.py](08-functions/chain/path/rows.py) | 4,191 | indexed functions, maps and relations | ROWS.txt, slope rows, n8 polynomials and moves |
| [relations.sh](08-functions/chain/path/relations.sh) | 2,863 | settings, targets and used relations | n7 tables, map samples, codes and full pivots |
| [need.py](08-functions/chain/path/need.py) | 1,531 | row labels, hidden list and full pivots | required labels and pivots below the cut |
| [hiddenfind.py](08-functions/chain/path/hiddenfind.py) | 3,007 | sampled relations and full pivots | hidden.txt and estimated rank |
| [own.cpp](08-functions/chain/path/own.cpp) | 5,264 | modular samples and known factors | degrees, exponents and unfactored entries |
| [first.sh](08-functions/chain/path/first.sh) | 1,018 | settings, prepared relations and factor records | function, row, plan and closure files |
| [plan.py](08-functions/chain/path/plan.py) | 4,768 | factor records, pivots and labels | recovery order and seeds in plan.pkl |
| [closure.py](08-functions/chain/path/closure.py) | 6,743 | recovery plan and chosen rows | FREE.txt and ROWLABELS.txt |
| [smallv.py](08-functions/chain/path/smallv.py) | 16,353 | exact T and D rows and primes | finite column change, limit products and checks in SMALL.pkl |
| [run_smallv.sh](08-functions/chain/path/run_smallv.sh) | 784 | settings and exact row inputs | staged smallv outputs and checks |

### fourloop/off/src

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [rawrows.py](08-functions/fourloop/off/src/rawrows.py) | 5,262 | host and change tables | exact relation and momentum-map coefficients |
| [codes.py](08-functions/fourloop/off/src/codes.py) | 1,994 | used relations and n7 polynomials | ordered seed codes in codes.txt |

### kernel/path-idea

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [peel.py](08-functions/kernel/path-idea/peel.py) | 3,699 | sector dependencies and costs | seed selection and recovery order |

### chain/factors

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [rowm.py](08-functions/chain/factors/rowm.py) | 2,769 | grid.cpp | rowm.cpp for sampling multiples and recording row labels |
| [den.cpp](08-functions/chain/factors/den.cpp) | 2,879 | paired sampling lines | denominator polynomials and degree records |
| [fac.py](08-functions/chain/factors/fac.py) | 1,660 | denominator records | modular factors and multiplicities in fac.pkl |
| [an.py](08-functions/chain/factors/an.py) | 8,561 | factors, row support and path tables | factor classes and incidence counts in an.pkl |
| [cls.py](08-functions/chain/factors/cls.py) | 2,363 | modular classes and samples | integer polynomials and class IDs |
| [pick.py](08-functions/chain/factors/pick.py) | 961 | factor classes and occurrences | representative labels, rows and extra points |
| [ver.py](08-functions/chain/factors/ver.py) | 3,658 | candidate polynomials and independent samples | verified or refitted cls2.pkl |
| [an2.py](08-functions/chain/factors/an2.py) | 7,512 | merged classes and row support | revised counts and joint sets in an2.pkl |
| [look.py](08-functions/chain/factors/look.py) | 1,116 | path order and row IDs | row type lookup and factor statistics |
| [col.py](08-functions/chain/factors/col.py) | 1,974 | sector and row incidences | shared slot assignments for compatible factors |
| [number.py](08-functions/chain/factors/number.py) | 4,609 | class polynomials, incidence lists and old numbering | NUMBERING.json for sectors and multiples |
| [numcheck.py](08-functions/chain/factors/numcheck.py) | 2,327 | numbering, counts and matrix denominators | consistency report |

### chain/functions

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [ends_search.py](08-functions/chain/functions/ends_search.py) | 14,604 | path list and host map | endpoint methods and rational certificates |
| [bounds_search.py](08-functions/chain/functions/bounds_search.py) | 9,854 | path list and family definitions | explicit bounds and certificates by ID |
| [set3_data.py](08-functions/chain/functions/set3_data.py) | 4,076 | existing set 3 certificates and index | reusable certificate records keyed by label |
| [join.py](08-functions/chain/functions/join.py) | 5,205 | endpoint and bound results plus known labels | merged function records and missing cases |
| [cover.py](08-functions/chain/functions/cover.py) | 2,649 | merged records and individual searches | theorem coverage per function |
| [mktemplates.py](08-functions/chain/functions/mktemplates.py) | 8,096 | set 3 Lean modules | parameterized templates for function tables |
| [squares_templates.py](08-functions/chain/functions/squares_templates.py) | 44,545 | function templates | branches for square numerators and split tables |
| [function_files.py](08-functions/chain/functions/function_files.py) | 44,018 | settings, label index, certificates and templates | Lean function and bound tables plus numeric bounds |

### set3/ends/bounds

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [gentab.py](08-functions/set3/ends/bounds/gentab.py) | 4,145 | set 3 certificates and generated labels | endpoint table rows used by set3_data |
| [genlab.py](08-functions/set3/ends/bounds/genlab.py) | 2,583 | family definitions and certificates | ranks, labels and numerator checks |

### chain/functions/templates

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [EndBoundPart.lean](08-functions/chain/functions/templates/EndBoundPart.lean) | 678 | function table parameters | source template for function_files.py |
| [EndBoundShift.lean](08-functions/chain/functions/templates/EndBoundShift.lean) | 3,939 | function table parameters | source template for function_files.py |
| [EndBoundTable.lean](08-functions/chain/functions/templates/EndBoundTable.lean) | 3,001 | function table parameters | source template for function_files.py |
| [EndBounds.lean](08-functions/chain/functions/templates/EndBounds.lean) | 6,588 | function table parameters | source template for function_files.py |
| [EndChanges.lean](08-functions/chain/functions/templates/EndChanges.lean) | 2,959 | function table parameters | source template for function_files.py |
| [EndChecks.lean](08-functions/chain/functions/templates/EndChecks.lean) | 24,286 | function table parameters | source template for function_files.py |
| [EndExplicit.lean](08-functions/chain/functions/templates/EndExplicit.lean) | 18,969 | function table parameters | source template for function_files.py |
| [EndExt.lean](08-functions/chain/functions/templates/EndExt.lean) | 8,375 | function table parameters | source template for function_files.py |
| [EndFunctions.lean](08-functions/chain/functions/templates/EndFunctions.lean) | 5,133 | function table parameters | source template for function_files.py |
| [EndHosts.lean](08-functions/chain/functions/templates/EndHosts.lean) | 5,725 | function table parameters | source template for function_files.py |
| [EndIdent.lean](08-functions/chain/functions/templates/EndIdent.lean) | 8,887 | function table parameters | source template for function_files.py |
| [EndIdentMany.lean](08-functions/chain/functions/templates/EndIdentMany.lean) | 6,741 | function table parameters | source template for function_files.py |
| [EndIdentRows.lean](08-functions/chain/functions/templates/EndIdentRows.lean) | 340 | function table parameters | source template for function_files.py |
| [EndLabelCheck.lean](08-functions/chain/functions/templates/EndLabelCheck.lean) | 1,279 | function table parameters | source template for function_files.py |
| [EndLimits.lean](08-functions/chain/functions/templates/EndLimits.lean) | 10,035 | function table parameters | source template for function_files.py |
| [EndLimitsMany.lean](08-functions/chain/functions/templates/EndLimitsMany.lean) | 9,412 | function table parameters | source template for function_files.py |
| [EndPart.lean](08-functions/chain/functions/templates/EndPart.lean) | 268 | function table parameters | source template for function_files.py |
| [EndRanks.lean](08-functions/chain/functions/templates/EndRanks.lean) | 2,585 | function table parameters | source template for function_files.py |
| [EndShiftFamilies.lean](08-functions/chain/functions/templates/EndShiftFamilies.lean) | 508 | function table parameters | source template for function_files.py |
| [EndShifts.lean](08-functions/chain/functions/templates/EndShifts.lean) | 1,155 | function table parameters | source template for function_files.py |
| [EndShiftsMany.lean](08-functions/chain/functions/templates/EndShiftsMany.lean) | 1,049 | function table parameters | source template for function_files.py |
| [EndSquareBound.lean](08-functions/chain/functions/templates/EndSquareBound.lean) | 627 | function table parameters | source template for function_files.py |
| [EndTableEdge.lean](08-functions/chain/functions/templates/EndTableEdge.lean) | 1,874 | function table parameters | source template for function_files.py |
| [EndTableFar.lean](08-functions/chain/functions/templates/EndTableFar.lean) | 2,465 | function table parameters | source template for function_files.py |
| [EndTableFarPart.lean](08-functions/chain/functions/templates/EndTableFarPart.lean) | 322 | function table parameters | source template for function_files.py |
| [EndTableShell.lean](08-functions/chain/functions/templates/EndTableShell.lean) | 1,508 | function table parameters | source template for function_files.py |
| [EndTableShellPart.lean](08-functions/chain/functions/templates/EndTableShellPart.lean) | 322 | function table parameters | source template for function_files.py |
| [EndTadpole.lean](08-functions/chain/functions/templates/EndTadpole.lean) | 8,072 | function table parameters | source template for function_files.py |
| [FunctionLabels.lean](08-functions/chain/functions/templates/FunctionLabels.lean) | 14,681 | function table parameters | source template for function_files.py |
| [Functions.lean](08-functions/chain/functions/templates/Functions.lean) | 2,626 | function table parameters | source template for function_files.py |

## 09  Rational path matrix and constant combinations

[Open folder](09-matrix/) · 11 files · 57,199 bytes

The reconstruction used 118 samples of the first prime, 60 each of two more and five of a fourth for checking. Compare with `Apath.npy` and `Aref2.npy`. `flatcrt.py` checks the identities over the rationals. The search gives no completeness guarantee.

### fourloop/off/src

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [matref.py](09-matrix/fourloop/off/src/matref.py) | 1,111 | rational matrix and both reference arrays | independent modular comparison including zeros |

### chain/path/mat

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [full.py](09-matrix/chain/path/mat/full.py) | 1,759 | polynomials, labels, row IDs and basis | ordered replay input with derivatives and dependencies |
| [replay.cpp](09-matrix/chain/path/mat/replay.cpp) | 13,999 | system and sample coordinates | elimination pattern, values and entry indices |
| [limit.cpp](09-matrix/chain/path/mat/limit.cpp) | 12,457 | samples at one mass and pole bound | sparse matrix at d = 4 and optional denominators |
| [matrun.py](09-matrix/chain/path/mat/matrun.py) | 4,649 | settings and prime-mass pairs | replay and limit outputs, checksums and timings |
| [facth.py](09-matrix/chain/path/mat/facth.py) | 4,712 | denominator samples at several masses | known factors in h and entry exponents |
| [rec2.py](09-matrix/chain/path/mat/rec2.py) | 6,286 | prime-mass matrices and check primes | rational M.pkl and zfactors.txt |
| [check.py](09-matrix/chain/path/mat/check.py) | 1,429 | many primes at one mass | reconstructed entries compared to reference array |
| [cmpref.py](09-matrix/chain/path/mat/cmpref.py) | 1,073 | rational matrix, mass and prime | entrywise comparison to a reference array |
| [flatt.py](09-matrix/chain/path/mat/flatt.py) | 6,865 | matrix, selected functions and degree limits | constant combinations at one prime |
| [flatcrt.py](09-matrix/chain/path/mat/flatcrt.py) | 2,859 | modular combinations and matrix | rational rows and exact differential identity checks |

## 10  Growth and tests against integrals

[Open folder](10-integrals/) · 13 files · 38,281 bytes

The sample lists depend on earlier pilot estimates. The main integral check used `M = -49/20` and gave a chi-squared statistic of 871 for 857 rows. It did not test the 27 functions outside the closed system.

### fourloop/inf

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [regions.py](10-integrals/fourloop/inf/regions.py) | 5,388 | path list and host map | growth and logarithm powers from momentum regions |
| [mkin.py](10-integrals/fourloop/inf/mkin.py) | 605 | indexed functions | Schwinger sampling input lines |
| [sch.cpp](10-integrals/fourloop/inf/sch.cpp) | 7,184 | integral specifications, sample count and seed | estimates at large negative z |
| [cmpmc.py](10-integrals/fourloop/inf/cmpmc.py) | 2,337 | region estimates and samples | comparison of fitted powers and logarithms |
| [half.py](10-integrals/fourloop/inf/half.py) | 1,233 | shorter-range samples | fits for difficult and half-integer cases |
| [mkgrow.py](10-integrals/fourloop/inf/mkgrow.py) | 2,532 | regional and numerical estimates | growth884.txt, growth857.txt and path857.ix |
| [sch2.cpp](10-integrals/fourloop/inf/sch2.cpp) | 8,010 | sampling input and evaluation points | integrals, mass derivatives and covariance |

### fourloop/inf/mt

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [jobs.py](10-integrals/fourloop/inf/mt/jobs.py) | 989 | pilot errors and 857 input lines | sample allocations and seeds per function |
| [an.py](10-integrals/fourloop/inf/mt/an.py) | 2,399 | samples, basis and rational matrix | residuals and marginal errors |
| [joint.py](10-integrals/fourloop/inf/mt/joint.py) | 1,930 | residuals and covariance | conditional deviations and joint chi-square |
| [final.py](10-integrals/fourloop/inf/mt/final.py) | 3,937 | main samples and joint test | ROWS.txt and significance counts |
| [control.py](10-integrals/fourloop/inf/mt/control.py) | 973 | main run and perturbed matrix | changes in the test statistic |
| [repan2.py](10-integrals/fourloop/inf/mt/repan2.py) | 764 | main and repeat samples | repeated and pooled deviations |

## 11  Numerical row

[Open folder](11-row/) · 41 files · 169,162 bytes

The settings file `chain/sets/all478.json` and working inputs `B1.ix`, `coefv.pkl` and `link123.txt` are external. Share the `num/src` helpers with `num478/src` while keeping the local `blk.py`. Use `first_steps` before `search_steps`. Rounding the legs uses external `rowleg` and `legtext` modules. The 468-function subsystem has 42,838 entries.

### chain/num478

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [start.sh](11-row/chain/num478/start.sh) | 988 | rational matrix and growth list | checked input order and first numerical steps |

### chain/num478/src

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [blk.py](11-row/chain/num478/src/blk.py) | 631 | selected matrix, denominators and growth | exact block entries and subsystems |

### chain/num

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [run.py](11-row/chain/num/run.py) | 2,140 | set file and step range | numerical outputs and timing records |
| [cfg.py](11-row/chain/num/cfg.py) | 1,024 | set file, index correspondence and coefficients | common settings and target weights |
| [frommat.py](11-row/chain/num/frommat.py) | 3,233 | rational matrix and selected row IDs | AQ.pkl and denominators in factors.json |
| [loc434.py](11-row/chain/num/loc434.py) | 1,064 | full system and endpoint | exact local solution data |
| [endpt.py](11-row/chain/num/endpt.py) | 2,990 | local solutions and evaluation radius | initial solution values near zero or one |
| [firstsys.py](11-row/chain/num/firstsys.py) | 4,043 | regular starting columns and dependencies | closed systems and starting index list |
| [hsys.py](11-row/chain/num/hsys.py) | 4,203 | subsystem and residue factors | transformed system and change history |
| [endsub.py](11-row/chain/num/endsub.py) | 3,573 | closed system and point | local values at zero or infinity |
| [carry45.py](11-row/chain/num/carry45.py) | 3,120 | regular solutions and positive path | transported starting columns near one |
| [carryneg.py](11-row/chain/num/carryneg.py) | 2,913 | closed-system values and negative path | transported columns towards negative infinity |
| [nphead.py](11-row/chain/num/nphead.py) | 2,789 | local series and pairings | leading coefficients and rational kernels |
| [zeroclass.py](11-row/chain/num/zeroclass.py) | 1,319 | subsystem and side of zero | adjoint solutions and regular class at zero |
| [pole1.py](11-row/chain/num/pole1.py) | 1,826 | zero classes and local pairings | constraints for a simple pole |
| [endclass99.py](11-row/chain/num/endclass99.py) | 2,955 | system, pole limits and target weights | exact shell or infinity classes |
| [nopole.py](11-row/chain/num/nopole.py) | 3,122 | one side of zero and subsystem | regular adjoint solutions and annihilated columns |
| [annheads.py](11-row/chain/num/annheads.py) | 745 | class and allowed pole order | annihilated solution heads |
| [endgen.py](11-row/chain/num/endgen.py) | 3,500 | local heads, radius and system | evaluated endpoint columns |
| [carryx.py](11-row/chain/num/carryx.py) | 3,068 | selected columns and route | transported endpoint conditions |
| [local.py](11-row/chain/num/local.py) | 7,807 | system and matching route | singular points and local columns for the search |
| [loops.py](11-row/chain/num/loops.py) | 3,777 | local columns and path with turns | continued values after each turn |
| [search.py](11-row/chain/num/search.py) | 8,661 | constants, classes, matching columns and preferences | row at both starts and decision log |
| [adj.py](11-row/chain/num/adj.py) | 3,531 | initial row and base points | adjoint row values for each leg |
| [tsys.py](11-row/chain/num/tsys.py) | 1,477 | transformed systems in z | systems and change records in t |
| [tscale.py](11-row/chain/num/tscale.py) | 3,046 | below-one system and local behavior | rescaled columns at zero |
| [sysF.py](11-row/chain/num/sysF.py) | 3,085 | original functions and closure | common system in t |
| [endrow.py](11-row/chain/num/endrow.py) | 16,977 | singular solutions and matching row | rounded singular leg and residual |
| [legt.py](11-row/chain/num/legt.py) | 4,360 | ordinary system, row, radius and degree | rounded ordinary leg and residual |
| [joint.py](11-row/chain/num/joint.py) | 7,196 | adjacent legs and truncation order | exact joint polynomials and weights at one |
| [pairs.py](11-row/chain/num/pairs.py) | 10,492 | singular leg and derivative order | derivative pairs and rational auxiliary rows |
| [ends.py](11-row/chain/num/ends.py) | 9,568 | derivative pairs and endpoint data | checked endpoint weights |
| [pairlist.py](11-row/chain/num/pairlist.py) | 438 | pairs or used rows at an end | plain list of function and derivative indices |
| [consttest.py](11-row/chain/num/consttest.py) | 4,056 | constant combinations and starting columns | numerical invariance checks |

### chain/num/src

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [carry.py](11-row/chain/num/src/carry.py) | 5,093 | block entries and endpoint conditions | regularity and transport operations |
| [locq.py](11-row/chain/num/src/locq.py) | 15,115 | rational differential system | local bases and exact series operations |
| [fxio.py](11-row/chain/num/src/fxio.py) | 331 | real or complex numbers and fixed-point bytes | conversions for the two C++ kernels |
| [fx.hpp](11-row/chain/num/src/fx.hpp) | 2,741 | fixed-point words | arithmetic and binary input operations |
| [frob.cpp](11-row/chain/num/src/frob.cpp) | 2,561 | local recurrence and starting coefficients | evaluated Frobenius series |
| [tay3.cpp](11-row/chain/num/src/tay3.cpp) | 4,018 | step matrix, columns and order | one complex Taylor step for the tay executable |

### value/src

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [ode.py](11-row/value/src/ode.py) | 5,586 | rational system and complex path | ball arithmetic and continuation helpers |

## 12  Lean files for the path and the row

[Open folder](12-lean/) · 41 files · 198,200 bytes

`chain/run.sh SETFILE OUT` expects a populated run directory and set-specific cuts, systems and leg parameters. The Lean files here and in step 08 are templates. Generate modules with the corresponding Python programs before using the Lean library.

### chain

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [run.sh](12-lean/chain/run.sh) | 1,479 | set file and raw numerical outputs | both rows and closing Lean files |
| [conf.py](12-lean/chain/conf.py) | 2,102 | ROWSET, ROWS_OUT and leg files | shared paths, sizes and endpoints |
| [lay.py](12-lean/chain/lay.py) | 3,227 | template and named values | filled and wrapped Lean text |
| [gen.py](12-lean/chain/gen.py) | 5,735 | system and derivative pairs | exact rows and differentiation steps |
| [steps.py](12-lean/chain/steps.py) | 5,249 | rows and split points | intermediate derivative data and checks |
| [change.py](12-lean/chain/change.py) | 3,694 | changes and both systems | blocks and test columns |
| [pathsystem.py](12-lean/chain/pathsystem.py) | 1,746 | common system in t | PathSystem module |
| [matrix.py](12-lean/chain/matrix.py) | 2,437 | stored matrices and change records | FunctionMatrix for both systems |
| [derive.py](12-lean/chain/derive.py) | 8,674 | intermediate steps and change blocks | derivative and change data with tests |
| [closing.py](12-lean/chain/closing.py) | 8,902 | generated tests | Derivatives, Change and RowChange modules |
| [rownum.py](12-lean/chain/rownum.py) | 6,013 | function bounds and numerical legs | Numbers, PathBounds and Bounds for each row |
| [legs.py](12-lean/chain/legs.py) | 9,989 | system and leg coefficients | System, Leg, Polynomials and Residual modules |
| [row.py](12-lean/chain/row.py) | 11,542 | leg data and cuts | Columns, Joints and Row modules |
| [ends.py](12-lean/chain/ends.py) | 14,079 | end weights, legs and systems | endpoint numbers, tests and limits |
| [closerows.py](12-lean/chain/closerows.py) | 4,140 | endpoint settings and row templates | FromZero, ToInfinity and Limit |
| [pathfiles.py](12-lean/chain/pathfiles.py) | 4,763 | ordered functions, bounds and systems | path equations, functions, tables and weights |
| [joint_files.py](12-lean/chain/joint_files.py) | 9,094 | joint polynomials and adjacent legs | JointAtOne files |
| [value_files.py](12-lean/chain/value_files.py) | 4,391 | weights, target and error bounds | weight, error-sum and value modules |

### chain/templates

| Source | Bytes | Reads or receives | Writes or returns |
|---|---:|---|---|
| [ErrorSum.lean](12-lean/chain/templates/ErrorSum.lean) | 4,300 | row and path parameters | source template for value_files.py |
| [FromZero.lean](12-lean/chain/templates/FromZero.lean) | 9,592 | row and path parameters | source template for closerows.py |
| [Joint.lean](12-lean/chain/templates/Joint.lean) | 2,663 | row and path parameters | source template for joint_files.py |
| [JointColumnsTest.lean](12-lean/chain/templates/JointColumnsTest.lean) | 3,658 | row and path parameters | source template for joint_files.py |
| [JointEquation.lean](12-lean/chain/templates/JointEquation.lean) | 5,638 | row and path parameters | source template for joint_files.py |
| [JointNumbers.lean](12-lean/chain/templates/JointNumbers.lean) | 2,906 | row and path parameters | source template for joint_files.py |
| [JointSide.lean](12-lean/chain/templates/JointSide.lean) | 2,499 | row and path parameters | source template for joint_files.py |
| [JointWeights.lean](12-lean/chain/templates/JointWeights.lean) | 4,086 | row and path parameters | source template for joint_files.py |
| [Limit.lean](12-lean/chain/templates/Limit.lean) | 644 | row and path parameters | source template for closerows.py |
| [LimitReal.lean](12-lean/chain/templates/LimitReal.lean) | 1,456 | row and path parameters | source template for closerows.py |
| [PathBoundTrees.lean](12-lean/chain/templates/PathBoundTrees.lean) | 4,334 | row and path parameters | source template for pathfiles.py |
| [PathBounds.lean](12-lean/chain/templates/PathBounds.lean) | 2,269 | row and path parameters | source template for pathfiles.py |
| [PathEnds.lean](12-lean/chain/templates/PathEnds.lean) | 5,390 | row and path parameters | source template for pathfiles.py |
| [PathEquations.lean](12-lean/chain/templates/PathEquations.lean) | 4,130 | row and path parameters | source template for pathfiles.py |
| [PathFunctions.lean](12-lean/chain/templates/PathFunctions.lean) | 4,734 | row and path parameters | source template for pathfiles.py |
| [PathSolution.lean](12-lean/chain/templates/PathSolution.lean) | 2,281 | row and path parameters | source template for pathfiles.py |
| [PathTables.lean](12-lean/chain/templates/PathTables.lean) | 5,649 | row and path parameters | source template for pathfiles.py |
| [RowWeights.lean](12-lean/chain/templates/RowWeights.lean) | 1,738 | row and path parameters | source template for pathfiles.py |
| [TargetWeights.lean](12-lean/chain/templates/TargetWeights.lean) | 2,802 | row and path parameters | source template for value_files.py |
| [ToInfinity.lean](12-lean/chain/templates/ToInfinity.lean) | 12,114 | row and path parameters | source template for closerows.py |
| [ValueBounds.lean](12-lean/chain/templates/ValueBounds.lean) | 4,540 | row and path parameters | source template for value_files.py |
| [ValueErrors.lean](12-lean/chain/templates/ValueErrors.lean) | 1,563 | row and path parameters | source template for value_files.py |
| [WeightsAtZero.lean](12-lean/chain/templates/WeightsAtZero.lean) | 1,958 | row and path parameters | source template for value_files.py |
