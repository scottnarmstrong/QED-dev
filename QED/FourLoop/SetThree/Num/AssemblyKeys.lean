/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.AssemblyParts
public import QED.FourLoop.SetThree.Num.System.Key

/-!
# The masters of the closed system in the assembly

The masters of the system are 84 multiples of single labels (`keyLab`) and seven combinations
(`special`). Their derivatives are combinations of labels (`masterSlope`, `hasDerivAt_masters`).
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num

open QED.FourLoop.SetThree.Num.System (key keyList special)

/-- The masters: a multiple of a label, or a number of `special`. -/
noncomputable def keyTab : List ((ℝ × ℕ) ⊕ Fin 7) := [
  .inl (8, 1745525249638), .inr 0, .inl (2, 1745525245543), .inr 1, .inr 2, .inr 4, .inr 5, .inr
  3, .inr 6, .inl (-2, 1814213072518), .inl (-2, 1814213138038), .inl (-2, 1814196295558), .inl
  (-1, 28058351206), .inl (-1, 96240961382), .inl (-1, 28058347111), .inl (-1, 28058281576),
  .inl (1, 28326782567), .inl (-1, 28042622566), .inl (-1, 96761050742), .inl (-1, 96240957302),
  .inl (-1, 28058285671), .inl (-1, 27521480551), .inl (-1, 96240953207), .inl (-1,
  27521476471), .inl (-1, 440342636152), .inl (-1, 27521410936), .inl (1, 96257734518), .inl (1,
  28326721127), .inl (1, 96257730423), .inl (1, 27521542007), .inl (1, 96240953223), .inl (1,
  440611071608), .inl (-1, 28042557031), .inl (-1, 27789850471), .inl (-1, 96509327207), .inl
  (-1, 27773134711), .inl (-1, 27521415031), .inl (-1, 96240891767), .inl (-1, 27773069176),
  .inl (1, 96762099318), .inl (1, 28310992487), .inl (1, 28059334247), .inl (1, 28043605607),
  .inl (1, 27806627687), .inl (1, 27789911927), .inl (1, 27538192247), .inl (1, 27521480567),
  .inl (1, 27521419127), .inl (-1, 96492550007), .inl (-1, 440091965302), .inl (-1,
  439839324022), .inl (-1, 439823595382), .inl (-1, 440359413367), .inl (-1, 440107755127), .inl
  (-1, 440091043447), .inl (-1, 440342640247), .inl (-1, 439839319927), .inl (-1, 439823591287),
  .inl (-1, 439822608247), .inl (-1, 440075188087), .inl (1, 440108742518), .inl (1,
  440093013878), .inl (-1, 440090916727), .inl (-1, 439822546807), .inl (1, 440107693943), .inl
  (1, 440091965303), .inl (1, 439839324023), .inl (1, 439823595383), .inl (1, 439822612343),
  .inl (1, 439822550903), .inl (1, 439822546808), .inl (1, 440090982263), .inl (-1,
  440107759479), .inl (-1, 440092030839), .inl (-1, 509078894198), .inl (-1, 508811507318), .inl
  (-1, 509062116983), .inl (-1, 508558796663), .inl (-1, 508543068023), .inl (-1, 508794664823),
  .inl (-1, 508542019463), .inl (-1, 508793616263), .inl (1, 508559845239), .inl (1,
  508810458999), .inl (-1, 508827236215), .inl (-1, 440107693944), .inl (-1, 96492550023), .inl
  (-1, 440090916728), .inl (1, 440090982264), .inl (-1, 509062116999), .inl (1, 508810459015)]

/-- The labels of the masters. -/
def keyLab : List (Option ℕ) := [
  some 1745525249638, none, some 1745525245543, none, none, none, none, none, none, some
  1814213072518, some 1814213138038, some 1814196295558, some 28058351206, some 96240961382,
  some 28058347111, some 28058281576, some 28326782567, some 28042622566, some 96761050742, some
  96240957302, some 28058285671, some 27521480551, some 96240953207, some 27521476471, some
  440342636152, some 27521410936, some 96257734518, some 28326721127, some 96257730423, some
  27521542007, some 96240953223, some 440611071608, some 28042557031, some 27789850471, some
  96509327207, some 27773134711, some 27521415031, some 96240891767, some 27773069176, some
  96762099318, some 28310992487, some 28059334247, some 28043605607, some 27806627687, some
  27789911927, some 27538192247, some 27521480567, some 27521419127, some 96492550007, some
  440091965302, some 439839324022, some 439823595382, some 440359413367, some 440107755127, some
  440091043447, some 440342640247, some 439839319927, some 439823591287, some 439822608247, some
  440075188087, some 440108742518, some 440093013878, some 440090916727, some 439822546807, some
  440107693943, some 440091965303, some 439839324023, some 439823595383, some 439822612343, some
  439822550903, some 439822546808, some 440090982263, some 440107759479, some 440092030839, some
  509078894198, some 508811507318, some 509062116983, some 508558796663, some 508543068023, some
  508794664823, some 508542019463, some 508793616263, some 508559845239, some 508810458999, some
  508827236215, some 440107693944, some 96492550023, some 440090916728, some 440090982264, some
  509062116999, some 508810459015]

/-- A master from its entry in `keyTab`. -/
noncomputable def keyOf : (ℝ × ℕ) ⊕ Fin 7 → Comb
  | .inl u => [(fun _ _ => u.1, u.2)]
  | .inr j => special j

theorem keyList_eq : keyList = keyTab.map keyOf := rfl

theorem keyLab_eq : keyLab = keyTab.map fun u => u.elim (fun v => some v.2) fun _ => none := rfl

theorem length_keyTab : keyTab.length = 91 := rfl

theorem key_eq (a : Fin 91) :
    key a = keyOf (keyTab[(a : ℕ)]'(a.2.trans_eq length_keyTab.symm)) := by
  rw [key, keyList_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (a.2.trans_eq length_keyTab.symm), Option.map_some, Option.getD_some]

/-- The number of the variable with the mass of the photon, in the sectors of the masters. -/
def massLine (κ : ℕ) : ℕ := if κ / 16 ^ 9 ∈ [1, 7, 26] then 1 else 0

theorem keyLab_ok : keyLab.all (fun u => u.all fun κ => slopeOk κ (massLine κ)) = true := by
  decide +kernel

theorem slopeOk_of_mem {u : ℝ × ℕ} (h : Sum.inl u ∈ keyTab) :
    slopeOk u.2 (massLine u.2) = true := by
  have h1 : some u.2 ∈ keyLab := by
    rw [keyLab_eq]
    exact List.mem_map.2 ⟨_, h, rfl⟩
  simpa using List.all_eq_true.1 keyLab_ok _ h1

/-- The terms of the combinations `special`, with the derivative of the coefficient, the power of
the massive line and the label with the raised power. -/
noncomputable def specialSlope : Fin 7 →
    List (((ℝ → ℝ → ℝ) × ℕ) × (ℝ → ℝ → ℝ) × ℤ × ℕ) := ![
  [((fun d T => 2 * T / (d - 4), 1745525237353), fun d _ => 2 * 1 / (d - 4), 3,
      1745525237354),
    ((fun d _ => -2 / (d - 4), 1745525249638), fun _ _ => 0, 0, 1745525249639)],
  [((fun d _ => -((1 + (d - 4)) * (4 + 3 * (d - 4)) * (2 + 3 * (d - 4))) / (8 * (1 + 2 * (d -
      4))), 1745475770230), fun _ _ => 0, 0, 1745475770231),
    ((fun d _ => -8 / (d - 4) ^ 2, 1745525249638), fun _ _ => 0, 0, 1745525249639)],
  [((fun d T => -(T * (1 + (d - 4)) * (4 + 3 * (d - 4)) * (2 + 3 * (d - 4))) / (32 * (1 + 2 *
      (d - 4)) * (d - 4)), 1745475757945), fun d _ => -(1 * (1 + (d - 4)) * (4 + 3 * (d - 4)) *
      (2 + 3 * (d - 4))) / (32 * (1 + 2 * (d - 4)) * (d - 4)), 3, 1745475757946),
    ((fun d _ => (1 + (d - 4)) * (4 + 3 * (d - 4)) * (2 + 3 * (d - 4)) / (32 * (1 + 2 * (d -
      4)) * (d - 4)), 1745475770230), fun _ _ => 0, 0, 1745475770231),
    ((fun d T => -2 * T / (d - 4) ^ 3, 1745525237353), fun d _ => -2 * 1 / (d - 4) ^ 3, 3,
      1745525237354),
    ((fun d _ => 2 / (d - 4) ^ 3, 1745525249638), fun _ _ => 0, 0, 1745525249639)],
  [((fun d _ => -((1 + (d - 4)) * (4 + 3 * (d - 4)) * (2 + 3 * (d - 4))) / (32 * (1 + 2 * (d
      - 4))), 1745475766135), fun _ _ => 0, 1, 1745475766136),
    ((fun d _ => -2 / (d - 4) ^ 2, 1745525245543), fun _ _ => 0, 1, 1745525245544)],
  [((fun d _ => -2 / (d - 4), 1745493726822), fun _ _ => 0, 0, 1745493726823),
    ((fun d _ => -((1 + (d - 4)) * (4 + 3 * (d - 4)) * (2 + 3 * (d - 4))) / (16 * (1 + 2 * (d
      - 4)) * (d - 4)), 1745475770230), fun _ _ => 0, 0, 1745475770231),
    ((fun d _ => -4 / (d - 4) ^ 3, 1745525249638), fun _ _ => 0, 0, 1745525249639)],
  [((fun d T => -T / (2 * (d - 4) ^ 2), 1745493714537), fun d _ => -1 / (2 * (d - 4) ^ 2), 3,
      1745493714538),
    ((fun d _ => 1 / (2 * (d - 4) ^ 2), 1745493726822), fun _ _ => 0, 0, 1745493726823),
    ((fun d T => -(T * (1 + (d - 4)) * (4 + 3 * (d - 4)) * (2 + 3 * (d - 4))) / (64 * (1 + 2 *
      (d - 4)) * (d - 4) ^ 2), 1745475757945), fun d _ => -(1 * (1 + (d - 4)) * (4 + 3 * (d -
      4)) * (2 + 3 * (d - 4))) / (64 * (1 + 2 * (d - 4)) * (d - 4) ^ 2), 3, 1745475757946),
    ((fun d _ => (1 + (d - 4)) * (4 + 3 * (d - 4)) * (2 + 3 * (d - 4)) / (64 * (1 + 2 * (d -
      4)) * (d - 4) ^ 2), 1745475770230), fun _ _ => 0, 0, 1745475770231),
    ((fun d T => -T / (d - 4) ^ 4, 1745525237353), fun d _ => -1 / (d - 4) ^ 4, 3,
      1745525237354),
    ((fun d _ => 1 / (d - 4) ^ 4, 1745525249638), fun _ _ => 0, 0, 1745525249639)],
  [((fun d _ => -1 / (2 * (d - 4)), 1745493722727), fun _ _ => 0, 1, 1745493722728),
    ((fun d _ => -((1 + (d - 4)) * (4 + 3 * (d - 4)) * (2 + 3 * (d - 4))) / (64 * (1 + 2 * (d
      - 4)) * (d - 4)), 1745475766135), fun _ _ => 0, 1, 1745475766136),
    ((fun d _ => -1 / (d - 4) ^ 3, 1745525245543), fun _ _ => 0, 1, 1745525245544)]]

theorem special_eq_slope (j : Fin 7) : special j = (specialSlope j).map Prod.fst := by
  fin_cases j <;> rfl

theorem hasDerivAt_lin {f : ℝ → ℝ} {c : ℝ} (h : ∀ T, f T = c * T) (T : ℝ) : HasDerivAt f c T := by
  rw [show f = fun T => c * T from funext h]
  simpa using (hasDerivAt_id T).const_mul c

theorem hasDerivAt_special (j : Fin 7) {d T : ℝ} (hd : d ∈ Dims) (hT : 0 < T) :
    HasDerivAt (fun t => (special j).val prob d t)
      ((slopeComb (specialSlope j)).val prob d T) T := by
  rw [special_eq_slope]
  refine hasDerivAt_comb fun u hu => ⟨?_, ?_⟩
  · fin_cases j <;> simp only [specialSlope, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.mem_cons, List.not_mem_nil,
      or_false] at hu <;> rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact hasDerivAt_const _ _
        | exact hasDerivAt_lin (fun T => by ring) _
  · have h : ∀ j, (specialSlope j).map (fun u => (u.1.2, u.2.2)) =
        ((specialSlope j).map (fun u => u.1.2)).map fun κ => (κ, (dgt κ 0 : ℤ) - 6, κ + 1) := by
      intro j
      fin_cases j <;> rfl
    have h' : ∀ j, ((specialSlope j).map fun u => u.1.2).all (fun κ => slopeOk κ 0) = true := by
      intro j
      fin_cases j <;> decide +kernel
    have h1 : (u.1.2, u.2.2) ∈ (specialSlope j).map (fun u => (u.1.2, u.2.2)) :=
      List.mem_map_of_mem hu
    rw [h j] at h1
    obtain ⟨κ, h2, h3⟩ := List.mem_map.1 h1
    have h4 := hasDerivAt_label (List.all_eq_true.1 (h' j) κ h2) hd hT
    have e1 : κ = u.1.2 := congrArg Prod.fst h3
    have e2 : ((dgt κ 0 : ℤ) - 6 : ℤ) = u.2.2.1 := congrArg (fun v => v.2.1) h3
    have e3 : κ + 1 = u.2.2.2 := congrArg (fun v => v.2.2) h3
    rw [← e1, ← e2, ← e3]
    exact h4

/-- The derivatives of the masters. -/
noncomputable def slopeOf : (ℝ × ℕ) ⊕ Fin 7 → Comb
  | .inl u => [(fun _ _ => -((dgt u.2 (massLine u.2) : ℤ) - 6 : ℤ) * u.1,
      u.2 + 16 ^ massLine u.2)]
  | .inr j => slopeComb (specialSlope j)

/-- The derivative of the master `a` as a combination of labels. -/
noncomputable def masterSlope (a : Fin 91) : Comb := slopeOf (keyTab.getD a (.inr 0))

/-- **The derivatives of the masters**, exactly. -/
theorem hasDerivAt_masters (a : Fin 91) {d T : ℝ} (hd : d ∈ Dims) (hT : 0 < T) :
    HasDerivAt (fun t => (key a).val prob d t) ((masterSlope a).val prob d T) T := by
  have hl : (a : ℕ) < keyTab.length := a.2.trans_eq length_keyTab.symm
  have hm := List.getElem_mem hl
  rw [key_eq, masterSlope, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl,
    Option.getD_some]
  generalize keyTab[(a : ℕ)] = u at hm ⊢
  rcases u with u | j
  · have h := (hasDerivAt_label (slopeOk_of_mem hm) hd hT).const_mul u.1
    simp only [keyOf, slopeOf, Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    refine h.congr_deriv ?_
    ring
  · exact hasDerivAt_special j hd hT

/-- The orders of the poles of the seven combinations. -/
noncomputable def specialOrders : List (Comb × ℕ) := (List.finRange 7).map fun j => (special j, 0)

/-- Each master is one of the seven combinations, or a multiple of a label of `keyLab`. -/
theorem key_cases (a : Fin 91) : (key a, 0) ∈ specialOrders ∨
    ∃ c κ, key a = [(fun _ _ => c, κ)] ∧ some κ ∈ keyLab := by
  have hm := List.getElem_mem (a.2.trans_eq length_keyTab.symm)
  rw [key_eq]
  generalize keyTab[(a : ℕ)] = u at hm ⊢
  rcases u with u | j
  · refine .inr ⟨u.1, u.2, rfl, ?_⟩
    rw [keyLab_eq]
    exact List.mem_map.2 ⟨_, hm, rfl⟩
  · exact .inl (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)

end QED.FourLoop.SetThree.Num

end
