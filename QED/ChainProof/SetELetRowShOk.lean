/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetRowShB
public import QED.ChainProof.SetELetRowShG
public import QED.ChainProof.SetELetterOk

/-!
# The sharp relations of f3b and f3g

`relSharpB`, `relSharpG`: two of the hypotheses of `letterAlg_closed`, from the certificates of the
sharp rows.
-/

public section

namespace QED.ChainProof.SetECrossMaj

/-- **The sharp row of f3b** is the part f2a of the form factor. -/
theorem relSharpB : RelSharpB := fun d a b => F3b.massVal_sharp d a b

/-- **The sharp row of f3g** is the part f2a of the form factor. -/
theorem relSharpG : RelSharpG := fun d a b => F3g.massVal_sharp d a b

end QED.ChainProof.SetECrossMaj
