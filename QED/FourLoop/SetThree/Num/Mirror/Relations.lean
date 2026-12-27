/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Labelled
public import QED.FourLoop.SetThree.Num.SectorSlope
public import QED.FourLoop.SetThree.Num.Mirror.A
public import QED.FourLoop.SetThree.Num.Mirror.C
public import QED.FourLoop.SetThree.Num.Mirror.G
public import QED.FourLoop.SetThree.Num.Mirror.H
public import QED.FourLoop.SetThree.Num.Mirror.I

/-!
# The five mirror images as relations between labels

A list of labels of `vertexComb` belongs to each of the 24 pairs of a graph and a massive photon.
For the pairs `f3a`, `f3c` with photon 2, `f3g` with photon 1 and `f3h`, `f3i` with photon 2 the
value of this list is that of the pair with the electron line reversed (`relations_mirror`).
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num

/-- The labels of the family `f` with the massive photon `p` minus those with the massive photon
`p'`. The labels and their coefficients are those of `bareComb`. -/
noncomputable def mirrorComb (f : Fin 10) (p p' : Fin 3) : Comb :=
  LabList.comb 1 (bareSec f + p) (bareLabs f p) ++
    LabList.comb (-1) (bareSec f + p') (bareLabs f p')

theorem mirrorComb_val {d T : ℝ} {f : Fin 10} {p p' : Fin 3}
    (h : bareVal d T f p = bareVal d T f p') : (mirrorComb f p p').val prob d T = 0 := by
  have h9 : ∀ (f : Fin 10) (p : Fin 3), (prob.sec (bareSec f + p)).N +
      (prob.sec (bareSec f + p)).M = 9 := by decide +kernel
  rw [mirrorComb, Comb.val_append, comb_val _ (h9 f p) (range_bareLabs f p),
    comb_val _ (h9 f p') (range_bareLabs f p'), ← bareVal_eq, ← bareVal_eq, h]
  ring

/-- The five pairs that are mirror images: family, massive photon, massive photon of the image. -/
def mirrors : List (Fin 10 × Fin 3 × Fin 3) :=
  [(0, 2, 0), (2, 2, 0), (6, 1, 0), (7, 2, 1), (8, 2, 1)]

/-- **Each of the five pairs has the value of its mirror image.** -/
theorem bareVal_mirrors {d T : ℝ} (hd : d ∈ Dims) (hT : 0 < T) :
    ∀ u ∈ mirrors, bareVal d T u.1 u.2.1 = bareVal d T u.1 u.2.2 := by
  have h0 : 0 < d := zero_lt_four.trans hd.1
  have hi := irr_of_dims hd
  simp only [mirrors, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨MirrorA.bareVal_mirror h0 hi hT, MirrorC.bareVal_mirror h0 hi hT,
    MirrorG.bareVal_mirror h0 hi hT, MirrorH.bareVal_mirror h0 hi hT,
    MirrorI.bareVal_mirror h0 hi hT⟩

/-- **The mirror images in the form `Relations`.** -/
theorem relations_mirror : Relations prob (mirrors.map fun u => mirrorComb u.1 u.2.1 u.2.2) := by
  intro E hE d hd T hT
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hE
  exact mirrorComb_val (bareVal_mirrors hd hT u hu)

end QED.FourLoop.SetThree.Num
