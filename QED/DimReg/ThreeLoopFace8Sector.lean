/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Chk1
public import QED.DimReg.ThreeLoopFace8Chk2
public import QED.DimReg.ThreeLoopFace8Chk3
public import QED.DimReg.ThreeLoopFace8Chk4
public import QED.DimReg.ThreeLoopFace8Chk5
public import QED.DimReg.ThreeLoopFace8Chk6
public import QED.DimReg.ThreeLoopFace8Chk7
public import QED.DimReg.ThreeLoopFace8Chk8
public import QED.DimReg.ThreeLoopFace8Chk9
public import QED.DimReg.ThreeLoopFace8Chk10
public import QED.DimReg.ThreeLoopFace8Chk11
public import QED.DimReg.ThreeLoopFace8Chk12
public import QED.DimReg.ThreeLoopFace8Chk13
public import QED.DimReg.ThreeLoopFace8Chk14
public import QED.DimReg.ThreeLoopFace8Chk15
public import QED.DimReg.ThreeLoopFace8Chk16
public import QED.DimReg.ThreeLoopFace8Chk17
public import QED.DimReg.ThreeLoopFace8Chk18
public import QED.DimReg.ThreeLoopFace8Chk19
public import QED.DimReg.ThreeLoopFace8Chk20
public import QED.DimReg.ThreeLoopFace8Chk21
public import QED.DimReg.ThreeLoopFace8Chk22
public import QED.DimReg.ThreeLoopFace8Chk23
public import QED.DimReg.ThreeLoopFace8Chk24
public import QED.DimReg.ThreeLoopFace8Chk25
public import QED.DimReg.ThreeLoopFace8Chk26
public import QED.DimReg.ThreeLoopFace8Chk27
public import QED.DimReg.ThreeLoopFace8Chk28
public import QED.DimReg.ThreeLoopFace8Chk29
public import QED.DimReg.ThreeLoopFace8Chk30
public import QED.DimReg.ThreeLoopFace8Chk31
public import QED.DimReg.ThreeLoopFace8Chk32
public import QED.DimReg.ThreeLoopFace8Chk33
public import QED.DimReg.ThreeLoopFace8Chk34
public import QED.DimReg.ThreeLoopFace8Chk35
public import QED.DimReg.ThreeLoopFace8Chk36
public import QED.DimReg.ThreeLoopFace8Chk37
public import QED.DimReg.ThreeLoopFace8Chk38
public import QED.DimReg.ThreeLoopFace8Chk39
public import QED.DimReg.ThreeLoopFace8Chk40
public import QED.DimReg.ThreeLoopFace8Chk41
public import QED.DimReg.ThreeLoopFace8Chk42
public import QED.DimReg.ThreeLoopFace8Chk43
public import QED.DimReg.ThreeLoopFace8Chk44
public import QED.DimReg.ThreeLoopFace8Chk45
public import QED.DimReg.ThreeLoopFace8Chk46
public import QED.DimReg.ThreeLoopFace8Chk47
public import QED.DimReg.ThreeLoopFace8Chk48
public import QED.DimReg.ThreeLoopFace8Chk49
public import QED.DimReg.ThreeLoopFace8Chk50
public import QED.DimReg.ThreeLoopFace8Chk51
public import QED.DimReg.ThreeLoopFace8Chk52
public import QED.DimReg.ThreeLoopFace8Chk53
public import QED.DimReg.ThreeLoopFace8Chk54
public import QED.DimReg.ThreeLoopFace8Chk55
public import QED.DimReg.ThreeLoopFace8Chk56
public import QED.DimReg.ThreeLoopFace8Chk57
public import QED.DimReg.ThreeLoopFace8Chk58
public import QED.DimReg.ThreeLoopFace8Chk59
public import QED.DimReg.ThreeLoopFace8Chk60
public import QED.DimReg.ThreeLoopFace8Chk61
public import QED.DimReg.ThreeLoopFace8Chk62
public import QED.DimReg.ThreeLoopFace8Chk63
public import QED.DimReg.ThreeLoopFace8Chk64
public import QED.DimReg.ThreeLoopSector7
public import QED.DimReg.ThreeLoopPolyEval

/-!
# Certified sector data and the line family of the face polynomial `G₈`

The kernel checks of `QED.DimReg.ThreeLoopFace8Chk*` and the skeleton check
`QED.DimReg.ThreeLoop.face8Skel` give, on every box `T`, the sector check of the box polynomial
of `G₈ = G|_{x₈ = 0}` and the line condition along `(n + λw₈, d₀ + 2h₈λ)` on all leaves
(`box8_check`). As for the face `x₇ = x₈ = 0` (`QED/DimReg/ThreeLoopSector7.lean`) they
assemble into

* `S8 : LPSectorData 8`, the certified sector data of `G₈`;
* `F8 : LineFamily 8`, the Lee–Pomeransky family of `G₈` along the lines of direction
  `(w₈, h₈)`, with `Lp = 4`.
-/

@[expose] public section

namespace QED.DimReg.ThreeLoop

open QED.DimReg.Sector QED.DimReg.LineCont

/-! ### Assembling the pieces -/

private def face8VerifiedJobs :
    List {L : List (ℕ × List Bool) // L.all (fun x => chkJob8 x.1 x.2) = true} :=
  [⟨face8Jobs1, face8Chk1⟩, ⟨face8Jobs2, face8Chk2⟩, ⟨face8Jobs3, face8Chk3⟩, ⟨face8Jobs4,
    face8Chk4⟩, ⟨face8Jobs5, face8Chk5⟩, ⟨face8Jobs6, face8Chk6⟩, ⟨face8Jobs7, face8Chk7⟩,
    ⟨face8Jobs8, face8Chk8⟩, ⟨face8Jobs9, face8Chk9⟩, ⟨face8Jobs10, face8Chk10⟩, ⟨face8Jobs11,
    face8Chk11⟩, ⟨face8Jobs12, face8Chk12⟩, ⟨face8Jobs13, face8Chk13⟩, ⟨face8Jobs14,
    face8Chk14⟩, ⟨face8Jobs15, face8Chk15⟩, ⟨face8Jobs16, face8Chk16⟩] ++
  [⟨face8Jobs17, face8Chk17⟩, ⟨face8Jobs18, face8Chk18⟩, ⟨face8Jobs19, face8Chk19⟩,
    ⟨face8Jobs20, face8Chk20⟩, ⟨face8Jobs21, face8Chk21⟩, ⟨face8Jobs22, face8Chk22⟩,
    ⟨face8Jobs23, face8Chk23⟩, ⟨face8Jobs24, face8Chk24⟩, ⟨face8Jobs25, face8Chk25⟩,
    ⟨face8Jobs26, face8Chk26⟩, ⟨face8Jobs27, face8Chk27⟩, ⟨face8Jobs28, face8Chk28⟩,
    ⟨face8Jobs29, face8Chk29⟩, ⟨face8Jobs30, face8Chk30⟩, ⟨face8Jobs31, face8Chk31⟩,
    ⟨face8Jobs32, face8Chk32⟩] ++
  [⟨face8Jobs33, face8Chk33⟩, ⟨face8Jobs34, face8Chk34⟩, ⟨face8Jobs35, face8Chk35⟩,
    ⟨face8Jobs36, face8Chk36⟩, ⟨face8Jobs37, face8Chk37⟩, ⟨face8Jobs38, face8Chk38⟩,
    ⟨face8Jobs39, face8Chk39⟩, ⟨face8Jobs40, face8Chk40⟩, ⟨face8Jobs41, face8Chk41⟩,
    ⟨face8Jobs42, face8Chk42⟩, ⟨face8Jobs43, face8Chk43⟩, ⟨face8Jobs44, face8Chk44⟩,
    ⟨face8Jobs45, face8Chk45⟩, ⟨face8Jobs46, face8Chk46⟩, ⟨face8Jobs47, face8Chk47⟩,
    ⟨face8Jobs48, face8Chk48⟩] ++
  [⟨face8Jobs49, face8Chk49⟩, ⟨face8Jobs50, face8Chk50⟩, ⟨face8Jobs51, face8Chk51⟩,
    ⟨face8Jobs52, face8Chk52⟩, ⟨face8Jobs53, face8Chk53⟩, ⟨face8Jobs54, face8Chk54⟩,
    ⟨face8Jobs55, face8Chk55⟩, ⟨face8Jobs56, face8Chk56⟩, ⟨face8Jobs57, face8Chk57⟩,
    ⟨face8Jobs58, face8Chk58⟩, ⟨face8Jobs59, face8Chk59⟩, ⟨face8Jobs60, face8Chk60⟩,
    ⟨face8Jobs61, face8Chk61⟩, ⟨face8Jobs62, face8Chk62⟩, ⟨face8Jobs63, face8Chk63⟩,
    ⟨face8Jobs64, face8Chk64⟩] ++
  [⟨face8Jobs65, face8Chk65⟩, ⟨face8Jobs66, face8Chk66⟩, ⟨face8Jobs67, face8Chk67⟩,
    ⟨face8Jobs68, face8Chk68⟩, ⟨face8Jobs69, face8Chk69⟩, ⟨face8Jobs70, face8Chk70⟩,
    ⟨face8Jobs71, face8Chk71⟩, ⟨face8Jobs72, face8Chk72⟩, ⟨face8Jobs73, face8Chk73⟩,
    ⟨face8Jobs74, face8Chk74⟩, ⟨face8Jobs75, face8Chk75⟩, ⟨face8Jobs76, face8Chk76⟩,
    ⟨face8Jobs77, face8Chk77⟩, ⟨face8Jobs78, face8Chk78⟩, ⟨face8Jobs79, face8Chk79⟩,
    ⟨face8Jobs80, face8Chk80⟩] ++
  [⟨face8Jobs81, face8Chk81⟩, ⟨face8Jobs82, face8Chk82⟩, ⟨face8Jobs83, face8Chk83⟩,
    ⟨face8Jobs84, face8Chk84⟩, ⟨face8Jobs85, face8Chk85⟩, ⟨face8Jobs86, face8Chk86⟩,
    ⟨face8Jobs87, face8Chk87⟩, ⟨face8Jobs88, face8Chk88⟩, ⟨face8Jobs89, face8Chk89⟩,
    ⟨face8Jobs90, face8Chk90⟩, ⟨face8Jobs91, face8Chk91⟩, ⟨face8Jobs92, face8Chk92⟩,
    ⟨face8Jobs93, face8Chk93⟩, ⟨face8Jobs94, face8Chk94⟩, ⟨face8Jobs95, face8Chk95⟩,
    ⟨face8Jobs96, face8Chk96⟩] ++
  [⟨face8Jobs97, face8Chk97⟩, ⟨face8Jobs98, face8Chk98⟩, ⟨face8Jobs99, face8Chk99⟩,
    ⟨face8Jobs100, face8Chk100⟩, ⟨face8Jobs101, face8Chk101⟩, ⟨face8Jobs102, face8Chk102⟩,
    ⟨face8Jobs103, face8Chk103⟩, ⟨face8Jobs104, face8Chk104⟩, ⟨face8Jobs105, face8Chk105⟩,
    ⟨face8Jobs106, face8Chk106⟩, ⟨face8Jobs107, face8Chk107⟩, ⟨face8Jobs108, face8Chk108⟩,
    ⟨face8Jobs109, face8Chk109⟩, ⟨face8Jobs110, face8Chk110⟩, ⟨face8Jobs111, face8Chk111⟩,
    ⟨face8Jobs112, face8Chk112⟩] ++
  [⟨face8Jobs113, face8Chk113⟩, ⟨face8Jobs114, face8Chk114⟩, ⟨face8Jobs115, face8Chk115⟩,
    ⟨face8Jobs116, face8Chk116⟩, ⟨face8Jobs117, face8Chk117⟩, ⟨face8Jobs118, face8Chk118⟩,
    ⟨face8Jobs119, face8Chk119⟩, ⟨face8Jobs120, face8Chk120⟩, ⟨face8Jobs121, face8Chk121⟩,
    ⟨face8Jobs122, face8Chk122⟩, ⟨face8Jobs123, face8Chk123⟩, ⟨face8Jobs124, face8Chk124⟩,
    ⟨face8Jobs125, face8Chk125⟩, ⟨face8Jobs126, face8Chk126⟩, ⟨face8Jobs127, face8Chk127⟩,
    ⟨face8Jobs128, face8Chk128⟩] ++
  [⟨face8Jobs129, face8Chk129⟩, ⟨face8Jobs130, face8Chk130⟩, ⟨face8Jobs131, face8Chk131⟩,
    ⟨face8Jobs132, face8Chk132⟩, ⟨face8Jobs133, face8Chk133⟩, ⟨face8Jobs134, face8Chk134⟩,
    ⟨face8Jobs135, face8Chk135⟩, ⟨face8Jobs136, face8Chk136⟩, ⟨face8Jobs137, face8Chk137⟩,
    ⟨face8Jobs138, face8Chk138⟩, ⟨face8Jobs139, face8Chk139⟩, ⟨face8Jobs140, face8Chk140⟩,
    ⟨face8Jobs141, face8Chk141⟩, ⟨face8Jobs142, face8Chk142⟩, ⟨face8Jobs143, face8Chk143⟩,
    ⟨face8Jobs144, face8Chk144⟩] ++
  [⟨face8Jobs145, face8Chk145⟩, ⟨face8Jobs146, face8Chk146⟩, ⟨face8Jobs147, face8Chk147⟩,
    ⟨face8Jobs148, face8Chk148⟩, ⟨face8Jobs149, face8Chk149⟩, ⟨face8Jobs150, face8Chk150⟩,
    ⟨face8Jobs151, face8Chk151⟩, ⟨face8Jobs152, face8Chk152⟩, ⟨face8Jobs153, face8Chk153⟩,
    ⟨face8Jobs154, face8Chk154⟩, ⟨face8Jobs155, face8Chk155⟩, ⟨face8Jobs156, face8Chk156⟩,
    ⟨face8Jobs157, face8Chk157⟩, ⟨face8Jobs158, face8Chk158⟩, ⟨face8Jobs159, face8Chk159⟩,
    ⟨face8Jobs160, face8Chk160⟩] ++
  [⟨face8Jobs161, face8Chk161⟩, ⟨face8Jobs162, face8Chk162⟩, ⟨face8Jobs163, face8Chk163⟩,
    ⟨face8Jobs164, face8Chk164⟩, ⟨face8Jobs165, face8Chk165⟩, ⟨face8Jobs166, face8Chk166⟩,
    ⟨face8Jobs167, face8Chk167⟩, ⟨face8Jobs168, face8Chk168⟩, ⟨face8Jobs169, face8Chk169⟩,
    ⟨face8Jobs170, face8Chk170⟩, ⟨face8Jobs171, face8Chk171⟩, ⟨face8Jobs172, face8Chk172⟩,
    ⟨face8Jobs173, face8Chk173⟩, ⟨face8Jobs174, face8Chk174⟩, ⟨face8Jobs175, face8Chk175⟩,
    ⟨face8Jobs176, face8Chk176⟩] ++
  [⟨face8Jobs177, face8Chk177⟩, ⟨face8Jobs178, face8Chk178⟩, ⟨face8Jobs179, face8Chk179⟩,
    ⟨face8Jobs180, face8Chk180⟩, ⟨face8Jobs181, face8Chk181⟩, ⟨face8Jobs182, face8Chk182⟩,
    ⟨face8Jobs183, face8Chk183⟩, ⟨face8Jobs184, face8Chk184⟩, ⟨face8Jobs185, face8Chk185⟩,
    ⟨face8Jobs186, face8Chk186⟩, ⟨face8Jobs187, face8Chk187⟩, ⟨face8Jobs188, face8Chk188⟩,
    ⟨face8Jobs189, face8Chk189⟩, ⟨face8Jobs190, face8Chk190⟩, ⟨face8Jobs191, face8Chk191⟩,
    ⟨face8Jobs192, face8Chk192⟩]

private theorem face8VerifiedJobs_flatten :
    face8VerifiedJobs.flatMap Subtype.val = face8Jobs := by
  decide +kernel

theorem face8Jobs_ok : ∀ x ∈ face8Jobs, chkJob8 x.1 x.2 = true := by
  rw [← face8VerifiedJobs_flatten]
  intro x hx
  obtain ⟨L, _, hx⟩ := List.mem_flatMap.mp hx
  exact List.all_eq_true.mp L.property x hx

/-- **The pruned check passes on the box with index `b`**, for every `b < 256`. -/
theorem pchk3_treeB8 {b : ℕ} (hb : b < 256) :
    pchk3 h8 (treeB8 b) (rootQ8 b) (rootV8 b) = true := by
  have hs := face8Skel
  simp only [List.all_eq_true, List.mem_range] at hs
  refine pchk3_of_cut h8 (cutsOf8 b) _ [] _ _ (hs b hb) fun c hc => ?_
  simp only [List.nil_append, cutsOf8, List.mem_map, List.mem_filter, beq_iff_eq] at hc
  obtain ⟨⟨b', c'⟩, ⟨hx, hb'⟩, rfl⟩ := hc
  simp only at hb'
  subst hb'
  exact face8Jobs_ok _ hx

theorem w8_le : ∀ i : Fin 8, w8 i ≤ h8 * d8.getD i 0 := by decide

/-- **The sector check and the line check on every box.** -/
theorem box8_check (T : Finset (Fin 8)) :
    (⟨treeOf8 (flagsOf T), [boxPolyF T d8 g8]⟩ : SDCert 8).check = true ∧
      ∀ ps ∈ (treeOf8 (flagsOf T)).paths, ∀ k, formOk w8 h8
        (leafForm d8 (flagsOf T) ps (NPoly.minE ((boxPolyF T d8 g8).pull ps)) k) = true := by
  have hl : (flagsOf T).length = 8 := by simp [flagsOf]
  have hb : flagIdx (flagsOf T) < 256 := by
    have := flagIdx_lt (flagsOf T)
    rw [hl] at this
    simpa using this
  have hbits : bitsOf 8 (flagIdx (flagsOf T)) = flagsOf T := by
    have := bitsOf_flagIdx (flagsOf T)
    rwa [hl] at this
  have h := pchk3_treeB8 hb
  unfold rootQ8 rootV8 at h
  rw [hbits] at h
  have := check_of_pchk3 (fun i _ => w8_le i) (coef_boxPoly8_ne _) h
  rwa [boxPoly8_eq, flagSet_flagsOf] at this

/-! ### The instances -/

/-- **The certified sector data of `G₈`.** -/
def S8 : LPSectorData 8 where
  G := g8
  D := d8
  tree T := treeOf8 (flagsOf T)
  deg := deg_g8
  check T := (box8_check T).1

theorem S8_G : S8.G = g8 := by simp only [S8]

theorem S8_D : S8.D = d8 := by simp only [S8]

theorem S8_tree (T : Finset (Fin 8)) : S8.tree T = treeOf8 (flagsOf T) := by simp only [S8]

theorem S8_leafMin (T : Finset (Fin 8)) (ps : List (Fin 8 × Fin 8)) :
    S8.leafMin T ps = NPoly.minE ((boxPolyF T d8 g8).pull ps) := by
  simp only [LPSectorData.leafMin, S8]

/-- **The line condition on all leaves of `S8`.** -/
theorem line8 (T : Finset (Fin 8)) : ∀ ps ∈ (S8.tree T).paths, ∀ k,
    formOk w8 h8 (leafForm S8.D (flagsOf T) ps (S8.leafMin T ps) k) = true := by
  rw [S8_tree, S8_D]
  simp only [S8_leafMin]
  exact (box8_check T).2

/-- Dropping the zero terms does not change the value (eight variables). -/
theorem eval_nzTerms8 (P : ZPoly) (y : Fin 8 → ℝ) :
    ZPoly.eval (nzTerms P) y = ZPoly.eval P y := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    by_cases ht : t.2 = 0
    · simp [nzTerms, ht] at ih ⊢; exact ih
    · simp [nzTerms, ht] at ih ⊢; exact ih

/-- The monomials of `xᵢ ∂ᵢ G₈`. -/
def raise8 (i : Fin 8) : ZPoly :=
  nzTerms (ZPoly.mul [(unitExp i, 1)] (ZPoly.diff i (ZPoly.ofN g8)))

/-- The exponent check of `raise8`. -/
def raiseOk8 : Bool :=
  (List.finRange 8).all fun i => (raise8 i).all fun t =>
    Nat.ble 1 (t.1.getD i 0) && Nat.ble ((List.finRange 8).map fun j => t.1.getD j 0).sum 4

theorem raiseOk8_eq : raiseOk8 = true := by decide +kernel

theorem raise8_spec (i : Fin 8) : ∀ t ∈ ZPoly.toML (N := 8) (raise8 i),
    1 ≤ t.2 i ∧ ∑ j, t.2 j ≤ 4 := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
  have h := raiseOk8_eq
  simp only [raiseOk8, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h i s hs
  exact ⟨h1, by rw [← sum_map_finRange]; exact h2⟩

theorem g8_pos_term : 0 < (g8[0]'(by rw [length_g8]; omega)).2 := by decide +kernel

/-- The certified sector trees of `F8`. -/
noncomputable def F8Tree : TreeFamily 8 where
  S := S8
  w := w8
  one_le_w := by decide
  h := h8
  one_le_h := by decide
  Lp := 4
  G' b x := ZPoly.eval (ZPoly.diff b (ZPoly.ofN g8)) x
  pos _ hx := NPoly.eval_pos_of_mem (List.getElem_mem _) g8_pos_term hx
  deriv b x _ := by
    rw [S8_G]
    simpa only [ZPoly.eval_ofN] using ZPoly.hasDerivAt_eval_update (ZPoly.ofN g8) x b
  R i := ZPoly.toML (raise8 i)
  raise i x := by
    rw [ZPoly.polyEval_toML, raise8, eval_nzTerms8, ZPoly.eval_mul]
    simp [mono_unitExp]
  raise_spec := raise8_spec
  line := line8

/-- **The Lee–Pomeransky family of `G₈`** along the lines of direction `(w₈, h₈)`. -/
noncomputable def F8 : LineFamily 8 := F8Tree.toLineFamily

noncomputable instance : F8.Tree := ⟨F8Tree, rfl⟩

end QED.DimReg.ThreeLoop
