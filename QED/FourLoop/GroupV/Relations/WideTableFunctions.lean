/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.WideLabels
public import QED.FourLoop.GroupV.Relations.TableFunctions
public import QED.FourLoop.GroupV.Relations.CompactRecords

/-!
# Rows of a segment, 1728 bits

The rows of one segment of a wide table, with the proofs that they cancel the coefficients they stand for.
The steps for the places of a label follow in the files `WideTableFunctionsOne.lean` and so on.
-/

@[expose] public section

set_option linter.style.longLine false

namespace QED.FourLoop.GroupV.Relations.Wide

noncomputable section

/-- the rows of a segment -/
structure HC (T : Tr) where
  h0 : Row T
  h1 : Row T
  h2 : Row T
  h3 : Row T
  h4 : Row T
  h5 : Row T
  h6 : Row T
  h7 : Row T
  h8 : Row T
  h9 : Row T
  h10 : Row T
  h11 : Row T
  h12 : Row T
  h13 : Row T
  h14 : Row T
  h15 : Row T
  h16 : Row T
  h17 : Row T
  h18 : Row T
  h19 : Row T
  h20 : Row T
  h21 : Row T
  h22 : Row T
  h23 : Row T
  h24 : Row T
  h25 : Row T
  h26 : Row T
  h27 : Row T
  h28 : Row T
  h29 : Row T
  h30 : Row T
  h31 : Row T
  c : Nat
  g : Nat
  w : Nat
  wt : segW T c g = w
/-- Certifies the relation multiplier at row index 0. -/
theorem okR0 (T : Tr) (C : CK T false) : OKR T C.q.v0 C.d.v.v0 := okR T C 0 (by decide)
/-- Certifies the closing multiplier at row index 0. -/
theorem okS0 (T : Tr) (C : CK T true) : OKR T C.q.v0 (neg4 C.d.v.v0) := okS T C 0 (by decide)
/-- Certifies the relation multiplier at row index 1. -/
theorem okR1 (T : Tr) (C : CK T false) : OKR T C.q.v1 C.d.v.v1 := okR T C 1 (by decide)
/-- Certifies the closing multiplier at row index 1. -/
theorem okS1 (T : Tr) (C : CK T true) : OKR T C.q.v1 (neg4 C.d.v.v1) := okS T C 1 (by decide)
/-- Certifies the relation multiplier at row index 2. -/
theorem okR2 (T : Tr) (C : CK T false) : OKR T C.q.v2 C.d.v.v2 := okR T C 2 (by decide)
/-- Certifies the closing multiplier at row index 2. -/
theorem okS2 (T : Tr) (C : CK T true) : OKR T C.q.v2 (neg4 C.d.v.v2) := okS T C 2 (by decide)
/-- Certifies the relation multiplier at row index 3. -/
theorem okR3 (T : Tr) (C : CK T false) : OKR T C.q.v3 C.d.v.v3 := okR T C 3 (by decide)
/-- Certifies the closing multiplier at row index 3. -/
theorem okS3 (T : Tr) (C : CK T true) : OKR T C.q.v3 (neg4 C.d.v.v3) := okS T C 3 (by decide)
/-- Certifies the relation multiplier at row index 4. -/
theorem okR4 (T : Tr) (C : CK T false) : OKR T C.q.v4 C.d.v.v4 := okR T C 4 (by decide)
/-- Certifies the closing multiplier at row index 4. -/
theorem okS4 (T : Tr) (C : CK T true) : OKR T C.q.v4 (neg4 C.d.v.v4) := okS T C 4 (by decide)
/-- Certifies the relation multiplier at row index 5. -/
theorem okR5 (T : Tr) (C : CK T false) : OKR T C.q.v5 C.d.v.v5 := okR T C 5 (by decide)
/-- Certifies the closing multiplier at row index 5. -/
theorem okS5 (T : Tr) (C : CK T true) : OKR T C.q.v5 (neg4 C.d.v.v5) := okS T C 5 (by decide)
/-- Certifies the relation multiplier at row index 6. -/
theorem okR6 (T : Tr) (C : CK T false) : OKR T C.q.v6 C.d.v.v6 := okR T C 6 (by decide)
/-- Certifies the closing multiplier at row index 6. -/
theorem okS6 (T : Tr) (C : CK T true) : OKR T C.q.v6 (neg4 C.d.v.v6) := okS T C 6 (by decide)
/-- Certifies the relation multiplier at row index 7. -/
theorem okR7 (T : Tr) (C : CK T false) : OKR T C.q.v7 C.d.v.v7 := okR T C 7 (by decide)
/-- Certifies the closing multiplier at row index 7. -/
theorem okS7 (T : Tr) (C : CK T true) : OKR T C.q.v7 (neg4 C.d.v.v7) := okS T C 7 (by decide)
/-- Certifies the relation multiplier at row index 8. -/
theorem okR8 (T : Tr) (C : CK T false) : OKR T C.q.v8 C.d.v.v8 := okR T C 8 (by decide)
/-- Certifies the closing multiplier at row index 8. -/
theorem okS8 (T : Tr) (C : CK T true) : OKR T C.q.v8 (neg4 C.d.v.v8) := okS T C 8 (by decide)
/-- Certifies the relation multiplier at row index 9. -/
theorem okR9 (T : Tr) (C : CK T false) : OKR T C.q.v9 C.d.v.v9 := okR T C 9 (by decide)
/-- Certifies the closing multiplier at row index 9. -/
theorem okS9 (T : Tr) (C : CK T true) : OKR T C.q.v9 (neg4 C.d.v.v9) := okS T C 9 (by decide)
/-- Certifies the relation multiplier at row index 10. -/
theorem okR10 (T : Tr) (C : CK T false) : OKR T C.q.v10 C.d.v.v10 := okR T C 10 (by decide)
/-- Certifies the closing multiplier at row index 10. -/
theorem okS10 (T : Tr) (C : CK T true) : OKR T C.q.v10 (neg4 C.d.v.v10) := okS T C 10 (by decide)
/-- Certifies the relation multiplier at row index 11. -/
theorem okR11 (T : Tr) (C : CK T false) : OKR T C.q.v11 C.d.v.v11 := okR T C 11 (by decide)
/-- Certifies the closing multiplier at row index 11. -/
theorem okS11 (T : Tr) (C : CK T true) : OKR T C.q.v11 (neg4 C.d.v.v11) := okS T C 11 (by decide)
/-- Certifies the relation multiplier at row index 12. -/
theorem okR12 (T : Tr) (C : CK T false) : OKR T C.q.v12 C.d.v.v12 := okR T C 12 (by decide)
/-- Certifies the closing multiplier at row index 12. -/
theorem okS12 (T : Tr) (C : CK T true) : OKR T C.q.v12 (neg4 C.d.v.v12) := okS T C 12 (by decide)
/-- Certifies the relation multiplier at row index 13. -/
theorem okR13 (T : Tr) (C : CK T false) : OKR T C.q.v13 C.d.v.v13 := okR T C 13 (by decide)
/-- Certifies the closing multiplier at row index 13. -/
theorem okS13 (T : Tr) (C : CK T true) : OKR T C.q.v13 (neg4 C.d.v.v13) := okS T C 13 (by decide)
/-- Certifies the relation multiplier at row index 14. -/
theorem okR14 (T : Tr) (C : CK T false) : OKR T C.q.v14 C.d.v.v14 := okR T C 14 (by decide)
/-- Certifies the closing multiplier at row index 14. -/
theorem okS14 (T : Tr) (C : CK T true) : OKR T C.q.v14 (neg4 C.d.v.v14) := okS T C 14 (by decide)
/-- Certifies the relation multiplier at row index 15. -/
theorem okR15 (T : Tr) (C : CK T false) : OKR T C.q.v15 C.d.v.v15 := okR T C 15 (by decide)
/-- Certifies the closing multiplier at row index 15. -/
theorem okS15 (T : Tr) (C : CK T true) : OKR T C.q.v15 (neg4 C.d.v.v15) := okS T C 15 (by decide)
/-- Certifies the relation multiplier at row index 16. -/
theorem okR16 (T : Tr) (C : CK T false) : OKR T C.q.v16 C.d.v.v16 := okR T C 16 (by decide)
/-- Certifies the closing multiplier at row index 16. -/
theorem okS16 (T : Tr) (C : CK T true) : OKR T C.q.v16 (neg4 C.d.v.v16) := okS T C 16 (by decide)
/-- Certifies the relation multiplier at row index 17. -/
theorem okR17 (T : Tr) (C : CK T false) : OKR T C.q.v17 C.d.v.v17 := okR T C 17 (by decide)
/-- Certifies the closing multiplier at row index 17. -/
theorem okS17 (T : Tr) (C : CK T true) : OKR T C.q.v17 (neg4 C.d.v.v17) := okS T C 17 (by decide)
/-- Certifies the relation multiplier at row index 18. -/
theorem okR18 (T : Tr) (C : CK T false) : OKR T C.q.v18 C.d.v.v18 := okR T C 18 (by decide)
/-- Certifies the closing multiplier at row index 18. -/
theorem okS18 (T : Tr) (C : CK T true) : OKR T C.q.v18 (neg4 C.d.v.v18) := okS T C 18 (by decide)
/-- Certifies the relation multiplier at row index 19. -/
theorem okR19 (T : Tr) (C : CK T false) : OKR T C.q.v19 C.d.v.v19 := okR T C 19 (by decide)
/-- Certifies the closing multiplier at row index 19. -/
theorem okS19 (T : Tr) (C : CK T true) : OKR T C.q.v19 (neg4 C.d.v.v19) := okS T C 19 (by decide)
/-- Certifies the relation multiplier at row index 20. -/
theorem okR20 (T : Tr) (C : CK T false) : OKR T C.q.v20 C.d.v.v20 := okR T C 20 (by decide)
/-- Certifies the closing multiplier at row index 20. -/
theorem okS20 (T : Tr) (C : CK T true) : OKR T C.q.v20 (neg4 C.d.v.v20) := okS T C 20 (by decide)
/-- Certifies the relation multiplier at row index 21. -/
theorem okR21 (T : Tr) (C : CK T false) : OKR T C.q.v21 C.d.v.v21 := okR T C 21 (by decide)
/-- Certifies the closing multiplier at row index 21. -/
theorem okS21 (T : Tr) (C : CK T true) : OKR T C.q.v21 (neg4 C.d.v.v21) := okS T C 21 (by decide)
/-- Certifies the relation multiplier at row index 22. -/
theorem okR22 (T : Tr) (C : CK T false) : OKR T C.q.v22 C.d.v.v22 := okR T C 22 (by decide)
/-- Certifies the closing multiplier at row index 22. -/
theorem okS22 (T : Tr) (C : CK T true) : OKR T C.q.v22 (neg4 C.d.v.v22) := okS T C 22 (by decide)
/-- Certifies the relation multiplier at row index 23. -/
theorem okR23 (T : Tr) (C : CK T false) : OKR T C.q.v23 C.d.v.v23 := okR T C 23 (by decide)
/-- Certifies the closing multiplier at row index 23. -/
theorem okS23 (T : Tr) (C : CK T true) : OKR T C.q.v23 (neg4 C.d.v.v23) := okS T C 23 (by decide)
/-- Certifies the relation multiplier at row index 24. -/
theorem okR24 (T : Tr) (C : CK T false) : OKR T C.q.v24 C.d.v.v24 := okR T C 24 (by decide)
/-- Certifies the closing multiplier at row index 24. -/
theorem okS24 (T : Tr) (C : CK T true) : OKR T C.q.v24 (neg4 C.d.v.v24) := okS T C 24 (by decide)
/-- Certifies the relation multiplier at row index 25. -/
theorem okR25 (T : Tr) (C : CK T false) : OKR T C.q.v25 C.d.v.v25 := okR T C 25 (by decide)
/-- Certifies the closing multiplier at row index 25. -/
theorem okS25 (T : Tr) (C : CK T true) : OKR T C.q.v25 (neg4 C.d.v.v25) := okS T C 25 (by decide)
/-- Certifies the relation multiplier at row index 26. -/
theorem okR26 (T : Tr) (C : CK T false) : OKR T C.q.v26 C.d.v.v26 := okR T C 26 (by decide)
/-- Certifies the closing multiplier at row index 26. -/
theorem okS26 (T : Tr) (C : CK T true) : OKR T C.q.v26 (neg4 C.d.v.v26) := okS T C 26 (by decide)
/-- Certifies the relation multiplier at row index 27. -/
theorem okR27 (T : Tr) (C : CK T false) : OKR T C.q.v27 C.d.v.v27 := okR T C 27 (by decide)
/-- Certifies the closing multiplier at row index 27. -/
theorem okS27 (T : Tr) (C : CK T true) : OKR T C.q.v27 (neg4 C.d.v.v27) := okS T C 27 (by decide)
/-- Certifies the relation multiplier at row index 28. -/
theorem okR28 (T : Tr) (C : CK T false) : OKR T C.q.v28 C.d.v.v28 := okR T C 28 (by decide)
/-- Certifies the closing multiplier at row index 28. -/
theorem okS28 (T : Tr) (C : CK T true) : OKR T C.q.v28 (neg4 C.d.v.v28) := okS T C 28 (by decide)
/-- Certifies the relation multiplier at row index 29. -/
theorem okR29 (T : Tr) (C : CK T false) : OKR T C.q.v29 C.d.v.v29 := okR T C 29 (by decide)
/-- Certifies the closing multiplier at row index 29. -/
theorem okS29 (T : Tr) (C : CK T true) : OKR T C.q.v29 (neg4 C.d.v.v29) := okS T C 29 (by decide)
/-- Certifies the relation multiplier at row index 30. -/
theorem okR30 (T : Tr) (C : CK T false) : OKR T C.q.v30 C.d.v.v30 := okR T C 30 (by decide)
/-- Certifies the closing multiplier at row index 30. -/
theorem okS30 (T : Tr) (C : CK T true) : OKR T C.q.v30 (neg4 C.d.v.v30) := okS T C 30 (by decide)
/-- Certifies the relation multiplier at row index 31. -/
theorem okR31 (T : Tr) (C : CK T false) : OKR T C.q.v31 C.d.v.v31 := okR T C 31 (by decide)
/-- Certifies the closing multiplier at row index 31. -/
theorem okS31 (T : Tr) (C : CK T true) : OKR T C.q.v31 (neg4 C.d.v.v31) := okS T C 31 (by decide)

end

end QED.FourLoop.GroupV.Relations.Wide
