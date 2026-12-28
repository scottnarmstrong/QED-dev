/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.SystemRows0
public import QED.FourLoop.LoopA.SystemRows1
public import QED.FourLoop.LoopA.SystemRows2
public import QED.FourLoop.LoopA.SystemRows3
public import QED.FourLoop.LoopA.SystemRows4
public import QED.FourLoop.LoopA.SystemRows5
public import QED.FourLoop.LoopA.SystemRows6
public import QED.FourLoop.LoopA.Equations
public import QED.FourLoop.LoopA.ConstantFunctions

/-!
# The system of differential equations of the 57 functions

* `fn_eqn`: **the functions `fn T i` satisfy the equations `eqs`**, for every `T > 0`.
-/

public section

namespace QED.FourLoop.LoopA

open QED.FourLoop.Passage (evp)
open QED.FourLoop.Passage.Leg (eqLead eqCoef)
open QED.FourLoop.LoopA.Families

variable {T : ℝ}

private theorem eqn_0 (hT : 0 < T) : evp (eqLead eqs (0 : Fin 57)) T *
    deriv (fun T => fn T 0) T = ∑ j : Fin 57, evp (eqCoef eqs (0 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 0 System.d0_ok System.ready rfl rfl (label_seeds 0) (F := [4])
    (r := [0, 0, 2]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_1 (hT : 0 < T) : evp (eqLead eqs (1 : Fin 57)) T *
    deriv (fun T => fn T 1) T = ∑ j : Fin 57, evp (eqCoef eqs (1 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 1 System.d1_ok System.ready rfl rfl (label_seeds 1) (F := [])
    (r := [0, 0, 1]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_2 (hT : 0 < T) : evp (eqLead eqs (2 : Fin 57)) T *
    deriv (fun T => fn T 2) T = ∑ j : Fin 57, evp (eqCoef eqs (2 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 2 System.d2_ok System.ready rfl rfl (label_seeds 2) (F := [2, 4, 4, 4])
    (r := [0, 0, 0, 0, 2592]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_3 (hT : 0 < T) : evp (eqLead eqs (3 : Fin 57)) T *
    deriv (fun T => fn T 3) T = ∑ j : Fin 57, evp (eqCoef eqs (3 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 3 System.d3_ok System.ready rfl rfl (label_seeds 3) (F := [])
    (r := [1]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_4 (hT : 0 < T) : evp (eqLead eqs (4 : Fin 57)) T *
    deriv (fun T => fn T 4) T = ∑ j : Fin 57, evp (eqCoef eqs (4 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 4 System.d4_ok System.ready rfl rfl (label_seeds 4) (F := [1, 2, 2, 4, 4, 4])
    (r := [0, 0, 0, 0, 69120, 17280]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_5 (hT : 0 < T) : evp (eqLead eqs (5 : Fin 57)) T *
    deriv (fun T => fn T 5) T = ∑ j : Fin 57, evp (eqCoef eqs (5 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 5 System.d5_ok System.ready rfl rfl (label_seeds 5) (F := [2, 2, 4])
    (r := [0, 0, 0, 1536, 384]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_6 (hT : 0 < T) : evp (eqLead eqs (6 : Fin 57)) T *
    deriv (fun T => fn T 6) T = ∑ j : Fin 57, evp (eqCoef eqs (6 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 6 System.d6_ok System.ready rfl rfl (label_seeds 6) (F := [2, 4, 4])
    (r := [0, 0, 0, 4608, 9216]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_8 (hT : 0 < T) : evp (eqLead eqs (8 : Fin 57)) T *
    deriv (fun T => fn T 8) T = ∑ j : Fin 57, evp (eqCoef eqs (8 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 8 System.d8_ok System.ready rfl rfl (label_seeds 8) (F := [])
    (r := [1]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_9 (hT : 0 < T) : evp (eqLead eqs (9 : Fin 57)) T *
    deriv (fun T => fn T 9) T = ∑ j : Fin 57, evp (eqCoef eqs (9 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 9 System.d9_ok System.ready rfl rfl (label_seeds 9) (F := [1, 2, 4, 4, 4, 4])
    (r := [0, 0, 0, 0, 0, 1658880, 3732480, 829440]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_10 (hT : 0 < T) : evp (eqLead eqs (10 : Fin 57)) T *
    deriv (fun T => fn T 10) T = ∑ j : Fin 57, evp (eqCoef eqs (10 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 10 System.d10_ok System.ready rfl rfl (label_seeds 10) (F := [])
    (r := [1]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_11 (hT : 0 < T) : evp (eqLead eqs (11 : Fin 57)) T *
    deriv (fun T => fn T 11) T = ∑ j : Fin 57, evp (eqCoef eqs (11 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 11 System.d11_ok System.ready rfl rfl (label_seeds 11) (F := [1, 2, 2, 4, 4,
    4, 4])
    (r := [0, 0, 0, 0, 0, 110592, 0, 55296]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_13 (hT : 0 < T) : evp (eqLead eqs (13 : Fin 57)) T *
    deriv (fun T => fn T 13) T = ∑ j : Fin 57, evp (eqCoef eqs (13 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 13 System.d13_ok System.ready rfl rfl (label_seeds 13) (F := [])
    (r := [1]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_14 (hT : 0 < T) : evp (eqLead eqs (14 : Fin 57)) T *
    deriv (fun T => fn T 14) T = ∑ j : Fin 57, evp (eqCoef eqs (14 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 14 System.d14_ok System.ready rfl rfl (label_seeds 14) (F := [1, 2, 2, 4, 4,
    4, 4, 4, 4, 4])
    (r := [0, 0, 0, 0, 0, 0, 96768]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_15 (hT : 0 < T) : evp (eqLead eqs (15 : Fin 57)) T *
    deriv (fun T => fn T 15) T = ∑ j : Fin 57, evp (eqCoef eqs (15 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 15 System.d15_ok System.ready rfl rfl (label_seeds 15) (F := [2, 2, 2, 4, 4])
    (r := [0, 0, 0, 0, 1152, 2304]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_16 (hT : 0 < T) : evp (eqLead eqs (16 : Fin 57)) T *
    deriv (fun T => fn T 16) T = ∑ j : Fin 57, evp (eqCoef eqs (16 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 16 System.d16_ok System.ready rfl rfl (label_seeds 16) (F := [2, 2, 4, 4, 4,
    4])
    (r := [0, 0, 0, 0, 1728]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_17 (hT : 0 < T) : evp (eqLead eqs (17 : Fin 57)) T *
    deriv (fun T => fn T 17) T = ∑ j : Fin 57, evp (eqCoef eqs (17 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 17 System.d17_ok System.ready rfl rfl (label_seeds 17) (F := [2, 2, 4, 4, 4])
    (r := [0, 0, 0, 0, 0, 5184, 10368]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_18 (hT : 0 < T) : evp (eqLead eqs (18 : Fin 57)) T *
    deriv (fun T => fn T 18) T = ∑ j : Fin 57, evp (eqCoef eqs (18 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 18 System.d18_ok System.ready rfl rfl (label_seeds 18) (F := [2, 4])
    (r := [0, 0, 16]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_19 (hT : 0 < T) : evp (eqLead eqs (19 : Fin 57)) T *
    deriv (fun T => fn T 19) T = ∑ j : Fin 57, evp (eqCoef eqs (19 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 19 System.d19_ok System.ready rfl rfl (label_seeds 19) (F := [2, 2, 4, 4, 4])
    (r := [0, 0, 0, 0, 17280]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_20 (hT : 0 < T) : evp (eqLead eqs (20 : Fin 57)) T *
    deriv (fun T => fn T 20) T = ∑ j : Fin 57, evp (eqCoef eqs (20 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 20 System.d20_ok System.ready rfl rfl (label_seeds 20) (F := [1, 2, 2, 4, 4,
    4, 4, 4])
    (r := [0, 0, 0, 0, 0, 34560, 69120]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_22 (hT : 0 < T) : evp (eqLead eqs (22 : Fin 57)) T *
    deriv (fun T => fn T 22) T = ∑ j : Fin 57, evp (eqCoef eqs (22 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 22 System.d22_ok System.ready rfl rfl (label_seeds 22) (F := [1, 1, 2, 2, 2,
    4, 4, 4, 4, 4])
    (r := [0, 0, 0, 0, 0, 0, 0, 103680]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_23 (hT : 0 < T) : evp (eqLead eqs (23 : Fin 57)) T *
    deriv (fun T => fn T 23) T = ∑ j : Fin 57, evp (eqCoef eqs (23 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 23 System.d23_ok System.ready rfl rfl (label_seeds 23) (F := [2, 2, 2, 4, 4,
    4, 4, 4])
    (r := [0, 0, 0, 0, 0, 0, 1658880, 1244160, 207360]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_24 (hT : 0 < T) : evp (eqLead eqs (24 : Fin 57)) T *
    deriv (fun T => fn T 24) T = ∑ j : Fin 57, evp (eqCoef eqs (24 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 24 System.d24_ok System.ready rfl rfl (label_seeds 24) (F := [2, 4, 4])
    (r := [0, 0, 576]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_26 (hT : 0 < T) : evp (eqLead eqs (26 : Fin 57)) T *
    deriv (fun T => fn T 26) T = ∑ j : Fin 57, evp (eqCoef eqs (26 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 26 System.d26_ok System.ready rfl rfl (label_seeds 26) (F := [])
    (r := [1]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_27 (hT : 0 < T) : evp (eqLead eqs (27 : Fin 57)) T *
    deriv (fun T => fn T 27) T = ∑ j : Fin 57, evp (eqCoef eqs (27 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 27 System.d27_ok System.ready rfl rfl (label_seeds 27) (F := [1, 2, 2, 2, 4,
    4, 4, 4, 4])
    (r := [0, 0, 0, 0, 0, 138240, 34560]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_28 (hT : 0 < T) : evp (eqLead eqs (28 : Fin 57)) T *
    deriv (fun T => fn T 28) T = ∑ j : Fin 57, evp (eqCoef eqs (28 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 28 System.d28_ok System.ready rfl rfl (label_seeds 28) (F := [2, 4, 4, 4])
    (r := [0, 0, 0, 0, 192]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_29 (hT : 0 < T) : evp (eqLead eqs (29 : Fin 57)) T *
    deriv (fun T => fn T 29) T = ∑ j : Fin 57, evp (eqCoef eqs (29 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 29 System.d29_ok System.ready rfl rfl (label_seeds 29) (F := [2, 2, 4])
    (r := [0, 0, 288, 576]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_30 (hT : 0 < T) : evp (eqLead eqs (30 : Fin 57)) T *
    deriv (fun T => fn T 30) T = ∑ j : Fin 57, evp (eqCoef eqs (30 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 30 System.d30_ok System.ready rfl rfl (label_seeds 30) (F := [2, 4])
    (r := [0, 0, 0, 1152, 2304]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_31 (hT : 0 < T) : evp (eqLead eqs (31 : Fin 57)) T *
    deriv (fun T => fn T 31) T = ∑ j : Fin 57, evp (eqCoef eqs (31 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 31 System.d31_ok System.ready rfl rfl (label_seeds 31) (F := [1, 2, 2, 4, 4,
    4, 4, 4])
    (r := [0, 0, 0, 0, 0, 13824]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_32 (hT : 0 < T) : evp (eqLead eqs (32 : Fin 57)) T *
    deriv (fun T => fn T 32) T = ∑ j : Fin 57, evp (eqCoef eqs (32 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 32 System.d32_ok System.ready rfl rfl (label_seeds 32) (F := [])
    (r := [0, 0, 48]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_33 (hT : 0 < T) : evp (eqLead eqs (33 : Fin 57)) T *
    deriv (fun T => fn T 33) T = ∑ j : Fin 57, evp (eqCoef eqs (33 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 33 System.d33_ok System.ready rfl rfl (label_seeds 33) (F := [4, 4])
    (r := [0, 0, 0, 0, 96]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_34 (hT : 0 < T) : evp (eqLead eqs (34 : Fin 57)) T *
    deriv (fun T => fn T 34) T = ∑ j : Fin 57, evp (eqCoef eqs (34 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 34 System.d34_ok System.ready rfl rfl (label_seeds 34) (F := [4])
    (r := [0, 0, 6]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_35 (hT : 0 < T) : evp (eqLead eqs (35 : Fin 57)) T *
    deriv (fun T => fn T 35) T = ∑ j : Fin 57, evp (eqCoef eqs (35 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 35 System.d35_ok System.ready rfl rfl (label_seeds 35) (F := [4])
    (r := [0, 12]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_36 (hT : 0 < T) : evp (eqLead eqs (36 : Fin 57)) T *
    deriv (fun T => fn T 36) T = ∑ j : Fin 57, evp (eqCoef eqs (36 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 36 System.d36_ok System.ready rfl rfl (label_seeds 36) (F := [4, 4, 4, 4])
    (r := [0, 0, 24]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_38 (hT : 0 < T) : evp (eqLead eqs (38 : Fin 57)) T *
    deriv (fun T => fn T 38) T = ∑ j : Fin 57, evp (eqCoef eqs (38 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 38 System.d38_ok System.ready rfl rfl (label_seeds 38) (F := [2, 4, 4, 4])
    (r := [0, 0, 0, 0, 41472, 82944]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_40 (hT : 0 < T) : evp (eqLead eqs (40 : Fin 57)) T *
    deriv (fun T => fn T 40) T = ∑ j : Fin 57, evp (eqCoef eqs (40 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 40 System.d40_ok System.ready rfl rfl (label_seeds 40) (F := [4])
    (r := [0, 24]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_41 (hT : 0 < T) : evp (eqLead eqs (41 : Fin 57)) T *
    deriv (fun T => fn T 41) T = ∑ j : Fin 57, evp (eqCoef eqs (41 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 41 System.d41_ok System.ready rfl rfl (label_seeds 41) (F := [])
    (r := [0, 2]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_42 (hT : 0 < T) : evp (eqLead eqs (42 : Fin 57)) T *
    deriv (fun T => fn T 42) T = ∑ j : Fin 57, evp (eqCoef eqs (42 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 42 System.d42_ok System.ready rfl rfl (label_seeds 42) (F := [4])
    (r := [0, 0, 8]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_43 (hT : 0 < T) : evp (eqLead eqs (43 : Fin 57)) T *
    deriv (fun T => fn T 43) T = ∑ j : Fin 57, evp (eqCoef eqs (43 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 43 System.d43_ok System.ready rfl rfl (label_seeds 43) (F := [4, 4])
    (r := [0, 0, 64]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_44 (hT : 0 < T) : evp (eqLead eqs (44 : Fin 57)) T *
    deriv (fun T => fn T 44) T = ∑ j : Fin 57, evp (eqCoef eqs (44 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 44 System.d44_ok System.ready rfl rfl (label_seeds 44) (F := [2, 2, 4, 4])
    (r := [0, 0, 0, 16]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_47 (hT : 0 < T) : evp (eqLead eqs (47 : Fin 57)) T *
    deriv (fun T => fn T 47) T = ∑ j : Fin 57, evp (eqCoef eqs (47 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 47 System.d47_ok System.ready rfl rfl (label_seeds 47) (F := [4])
    (r := [0, 0, 12]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_49 (hT : 0 < T) : evp (eqLead eqs (49 : Fin 57)) T *
    deriv (fun T => fn T 49) T = ∑ j : Fin 57, evp (eqCoef eqs (49 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 49 System.d49_ok System.ready rfl rfl (label_seeds 49) (F := [4, 4, 4, 16])
    (r := [0, 0, 0, 0, 0, 288, 144]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_50 (hT : 0 < T) : evp (eqLead eqs (50 : Fin 57)) T *
    deriv (fun T => fn T 50) T = ∑ j : Fin 57, evp (eqCoef eqs (50 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 50 System.d50_ok System.ready rfl rfl (label_seeds 50) (F := [4, 4])
    (r := [0, 0, 4]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_51 (hT : 0 < T) : evp (eqLead eqs (51 : Fin 57)) T *
    deriv (fun T => fn T 51) T = ∑ j : Fin 57, evp (eqCoef eqs (51 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 51 System.d51_ok System.ready rfl rfl (label_seeds 51) (F := [4, 4])
    (r := [0, 0, 0, 2]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_52 (hT : 0 < T) : evp (eqLead eqs (52 : Fin 57)) T *
    deriv (fun T => fn T 52) T = ∑ j : Fin 57, evp (eqCoef eqs (52 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 52 System.d52_ok System.ready rfl rfl (label_seeds 52) (F := [])
    (r := [1]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_53 (hT : 0 < T) : evp (eqLead eqs (53 : Fin 57)) T *
    deriv (fun T => fn T 53) T = ∑ j : Fin 57, evp (eqCoef eqs (53 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 53 System.d53_ok System.ready rfl rfl (label_seeds 53) (F := [])
    (r := [1]) (by decide +kernel) (by decide +kernel) hT

private theorem eqn_55 (hT : 0 < T) : evp (eqLead eqs (55 : Fin 57)) T *
    deriv (fun T => fn T 55) T = ∑ j : Fin 57, evp (eqCoef eqs (55 : Fin 57) j) T * fn T j :=
  fn_eqn_of_cert eqs 55 System.d55_ok System.ready rfl rfl (label_seeds 55) (F := [4, 4])
    (r := [0, 0, 0, 8]) (by decide +kernel) (by decide +kernel) hT

/-- **The system of differential equations of the 57 functions.** -/
theorem fn_eqn (hT : 0 < T) (i : Fin 57) :
    evp (eqLead eqs i) T * deriv (fun T => fn T i) T =
      ∑ j : Fin 57, evp (eqCoef eqs i j) T * fn T j := by
  by_cases hi : i ∈ constants
  · exact fn_eqn_constants hi hT
  · fin_cases i
    · exact eqn_0 hT
    · exact eqn_1 hT
    · exact eqn_2 hT
    · exact eqn_3 hT
    · exact eqn_4 hT
    · exact eqn_5 hT
    · exact eqn_6 hT
    · exact absurd (by decide) hi
    · exact eqn_8 hT
    · exact eqn_9 hT
    · exact eqn_10 hT
    · exact eqn_11 hT
    · exact absurd (by decide) hi
    · exact eqn_13 hT
    · exact eqn_14 hT
    · exact eqn_15 hT
    · exact eqn_16 hT
    · exact eqn_17 hT
    · exact eqn_18 hT
    · exact eqn_19 hT
    · exact eqn_20 hT
    · exact absurd (by decide) hi
    · exact eqn_22 hT
    · exact eqn_23 hT
    · exact eqn_24 hT
    · exact absurd (by decide) hi
    · exact eqn_26 hT
    · exact eqn_27 hT
    · exact eqn_28 hT
    · exact eqn_29 hT
    · exact eqn_30 hT
    · exact eqn_31 hT
    · exact eqn_32 hT
    · exact eqn_33 hT
    · exact eqn_34 hT
    · exact eqn_35 hT
    · exact eqn_36 hT
    · exact absurd (by decide) hi
    · exact eqn_38 hT
    · exact absurd (by decide) hi
    · exact eqn_40 hT
    · exact eqn_41 hT
    · exact eqn_42 hT
    · exact eqn_43 hT
    · exact eqn_44 hT
    · exact absurd (by decide) hi
    · exact absurd (by decide) hi
    · exact eqn_47 hT
    · exact absurd (by decide) hi
    · exact eqn_49 hT
    · exact eqn_50 hT
    · exact eqn_51 hT
    · exact eqn_52 hT
    · exact eqn_53 hT
    · exact absurd (by decide) hi
    · exact eqn_55 hT
    · exact absurd (by decide) hi

end QED.FourLoop.LoopA

end
