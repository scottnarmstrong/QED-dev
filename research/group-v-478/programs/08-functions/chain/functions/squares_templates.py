"""squares_templates.py: called at the end of mktemplates.py. Puts the branches `@@if squares@@` into the templates: a set with squared numerators (kind Q). Without squares the text stays as it is (set 3)."""
import os
O=os.path.dirname(os.path.abspath(__file__))+'/templates/'
def br(f,*rs):
    """each pair (old, new): whole lines; old stays in the branch without squares. old == '' with an anchor: (anchor, new, 'after')"""
    p=O+f+'.lean'; t=open(p,encoding='utf8').read()
    for r in rs:
        old,new=r[:2]; assert t.count(old)==1,(f,t.count(old),old[:80]); assert old.endswith('\n') and new.endswith('\n') or not new
        if len(r)==3 and r[2]=='after': t=t.replace(old,old+'@@if squares@@\n'+new+'@@fi@@\n')
        elif len(r)==3: t=t.replace(old,'@@if '+r[2]+'@@\n'+new+'@@else@@\n'+old+'@@fi@@\n')
        else: t=t.replace(old,'@@if squares@@\n'+new+'@@else@@\n'+old+'@@fi@@\n')
    open(p,'w',encoding='utf8').write(t)
br('EndIdent',('  (decide (m.D = 1) && (decide (digSum 14 (m.num 14 r.2.1) = 1) &&\n  ((List.range 14).all (fun a => bif Nat.blt a 11 then Nat.ble 1 (dgt r.2.1 a) else\n','  (decide (m.D = 1) && (Nat.ble (digSum 14 (m.num 14 r.2.1)) 2 &&\n  ((List.range 14).all (fun a => bif Nat.blt a 11 then Nat.ble 2 (dgt r.2.1 a) else\n'),
 ('  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h\n','  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h\n  replace h5 := Nat.le_of_ble_eq_true h5\n'),
 ('      rw [h5]\n      exact Nat.le_of_ble_eq_true this)\n','      exact h5.trans (Nat.le_of_ble_eq_true this))\n'),
 ('  rw [h4, h5, Nat.cast_one, one_pow, one_mul] at h10\n','  rw [h4, Nat.cast_one, one_pow, one_mul] at h10\n'))
FAMPROOF='''/-- The families satisfy the hypotheses of the theorems on the ends. -/
theorem fam_probAll (k : Fin @@NFAM@@) {κ : ℕ} (hκ : κ / 16 ^ 14 = k) :
    Fam 4 (hosts ++ endHosts) k 14 1 (rankTable (hostOf k)) κ := by
  refine ⟨shellAll k, b_probAll k, fun d z hd hz => ?_, ?_, hκ, rankTable_ok k⟩
  · rcases hz.lt_or_eq with hz | rfl
    · exact fineAll hd hz k
    · exact fineAll_one hd k
  · exact (by decide : ∀ k : Fin @@NFAM@@, (probAll.sec k).N + (probAll.sec k).M = 14) k
'''
t=open(O+'EndLimits.lean',encoding='utf8').read(); i=t.index('/-- The rows of the identities and the checked labels have the same labels. -/'); j=t.index('/-- A joint limit in `d` and `z` gives',i); LAB=t[i:j]
i=t.index('/-- The label of each row is one of the checked labels. -/'); j=t.index('/-- **The complex values of the',i); EX=t[i:j]
br('EndLimits',(LAB,FAMPROOF+'''
/-- The labels with a squared numerator, each with the data of its check. -/
def squareLabels : List ((ℕ × Lab) × Flat) := [
@@sqlabels@@]

/-- The check of one label with a squared numerator. -/
def squareLabelOk (l : (ℕ × Lab) × Flat) : Bool :=
  Nat.blt (l.1.1 / 16 ^ 14) @@NFAM@@ && Nat.blt 0 l.1.2.up && Nat.ble l.1.2.up l.1.2.den &&
    squareR (probAll.sec (l.1.1 / 16 ^ 14)) 4 (rankTable (hostOf (l.1.1 / 16 ^ 14))) l.1.1 l.1.2 l.2

/-- The first six labels with a squared numerator pass the check. In several theorems, so that the
kernel needs less memory. -/
private theorem squareLabels_ok₁ : (squareLabels.take 6).all squareLabelOk = true := by
  decide +kernel

/-- The next six labels pass the check. -/
private theorem squareLabels_ok₂ : ((squareLabels.drop 6).take 6).all squareLabelOk = true := by
  decide +kernel

/-- The other labels pass the check. -/
private theorem squareLabels_ok₃ : ((squareLabels.drop 6).drop 6).all squareLabelOk = true := by
  decide +kernel

/-- The labels with a squared numerator pass the check. -/
theorem squareLabels_ok : squareLabels.all squareLabelOk = true := by
  rw [← List.take_append_drop 6 squareLabels, ← List.take_append_drop 6 (squareLabels.drop 6),
    List.all_append, List.all_append, squareLabels_ok₁, squareLabels_ok₂, squareLabels_ok₃]
  rfl

/-- **The functions with a squared numerator have a limit** for `d → 4` and `z → z₀`, at each
`z₀ ≤ 1`. -/
theorem tendsto_squareLabel {l : (ℕ × Lab) × Flat} (hl : l ∈ squareLabels) {z₀ : ℝ} (hz : z₀ ≤ 1) :
    ∃ L : ℝ, Tendsto (fun q : ℝ × ℝ => probAll.packVal 14 q.1 q.2 l.1.1)
      (toFour ×ˢ 𝓝[Set.Iic 1] z₀) (𝓝 (L : ℂ)) := by
  have h := List.all_eq_true.1 squareLabels_ok l hl
  simp only [squareLabelOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨hk, h1⟩, h2⟩, h3⟩ := h
  obtain ⟨F, hF, -⟩ := exists_shell_rate_square 4 (hosts ++ endHosts) _ 14 1 _ _ l.1.2
    (fam_probAll ⟨_, hk⟩ rfl) (squareOk_of_squareR h3) h1 h2
  have h4 := hF (1 - z₀) (sub_nonneg.2 hz)
  rw [IsLim, sub_sub_cancel] at h4
  exact ⟨_, h4⟩

/-- The label of each row of the identities is one of the checked labels. -/
theorem endRows_labels : (endRows.all fun r => (numLabels.any fun l => Nat.beq l.1.1 r.2.1) ||
    squareLabels.any fun l => Nat.beq l.1.1 r.2.1) = true := by
  decide +kernel

'''),(EX,'''/-- The label of each row has a limit for `d → 4` and `z → z₀`, at each `z₀ ≤ 1`. -/
theorem tendsto_endRow {r : ℕ × ℕ × List (ℕ × ℕ × ℤ)} (hr : r ∈ endRows) {z₀ : ℝ} (hz : z₀ ≤ 1) :
    ∃ L : ℝ, Tendsto (fun q : ℝ × ℝ => probAll.packVal 14 q.1 q.2 r.2.1)
      (toFour ×ˢ 𝓝[Set.Iic 1] z₀) (𝓝 (L : ℂ)) := by
  have h := List.all_eq_true.1 endRows_labels r hr
  simp only [Bool.or_eq_true, List.any_eq_true, Nat.beq_eq] at h
  rcases h with ⟨l, hl, h1⟩ | ⟨l, hl, h1⟩
  · exact h1 ▸ tendsto_numLabel hl hz
  · exact h1 ▸ tendsto_squareLabel hl hz

'''),('  Exists.elim (exists_numLabel hr) fun _ h => h.2 ▸ tendsto_at hz (tendsto_numLabel h.1 hz)\n','  tendsto_at hz (tendsto_endRow hr hz)\n'))
t=open(O+'EndExt.lean',encoding='utf8').read(); i=t.index('/-- The digits of the numerators of the labels with a numerator are at most `6`. -/'); j=t.index('/-- **The identities of the functions with a numerator** are holomorphic',i)
br('EndExt',(t[i:j],'''/-- The labels of the identities belong to the families, and the digits of their numerators are at
most `6`. -/
theorem endRows_digits : (endRows.all fun r => Nat.blt (r.2.1 / 16 ^ 14) @@NFAM@@ &&
    (List.range 14).all fun a => Nat.blt a 11 || Nat.ble (dgt r.2.1 a) 6) = true := by
  decide +kernel

/-- **The labels with a numerator** are holomorphic near `d = 4`. -/
theorem ext_endLabel {r : ℕ × ℕ × List (ℕ × ℕ × ℤ)} (hr : r ∈ endRows) (hl : l ≤ toFour)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {z₀ : ℝ} (hz : z₀ < 1) :
    Ext l z₀ 0 fun x => probAll.packVal 14 x.1 x.2 r.2.1 := by
  have h0 := List.all_eq_true.1 endRows_digits r hr
  rw [Bool.and_eq_true, Nat.blt_eq] at h0
  refine ext_of_limit (belowAll ⟨_, h0.1⟩)
    ((by decide : ∀ k : Fin @@NFAM@@, (probAll.sec k).K = 14) ⟨_, h0.1⟩) rfl (fun a h1 h2 => ?_)
    (hl.trans toFour_le) hi (gt_mem_nhds hz) ?_
  · have h3 := List.all_eq_true.1 h0.2 a (List.mem_range.2 h1)
    rw [(by decide : ∀ k : Fin @@NFAM@@, (probAll.sec k).N = 11) ⟨_, h0.1⟩] at h2
    rw [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h3
    exact h3.resolve_left (by omega)
  · filter_upwards [gt_mem_nhds hz] with z hz
    obtain ⟨L, h⟩ := tendsto_at hz.le (tendsto_endRow hr hz.le)
    exact ⟨_, h.mono_left hl⟩

'''),('  obtain ⟨u, hu, h1⟩ := exists_numLabel hr\n  have h2 := ext_numLabel hu hl hi hz\n  rw [h1] at h2\n','  have h2 := ext_endLabel hr hl hi hz\n'))
t=open(O+'EndChecks.lean',encoding='utf8').read(); i=t.index('/-- **The behaviour on the mass shell** from the check of a row. -/'); j=t.index('/-- The check of a row for a function that does not converge on the mass shell. -/',i); SH=t[i:j]
sq=SH.replace('/-- **The behaviour on the mass shell** from the check of a row. -/','/-- **The behaviour on the mass shell** from the check of a row with a squared numerator. -/').replace('shellFn_of_row','shellFn_of_square').replace('shellRow','squareRow').replace('⟨⟨_, labOk_of_labR h3⟩,','⟨⟨_, .inr (squareOk_of_squareR h3)⟩,')
a=sq.index('  obtain ⟨F, hF'); b=sq.index('  have hp :'); sq=sq[:a]+'  obtain ⟨F, hF, ha, h0, hn⟩ := exists_shell_rate_square 4 (hosts ++ endHosts) _ 14 1 _ _ r.2.1 f\n    (squareOk_of_squareR h3) h1 (by omega)\n'+sq[b:]
br('EndChecks',(FAMPROOF+'\n',''),('  lab : ∃ e : Lab, labOk (fnSec i) 4 (fnRank i) (fnKey i) e = true\n','  lab : ∃ e : Lab, labOk (fnSec i) 4 (fnRank i) (fnKey i) e = true ∨\n    squareOk (fnSec i) 4 (fnRank i) (fnKey i) e = true\n'),
 (SH,SH.replace('⟨⟨_, labOk_of_labR h3⟩,','⟨⟨_, .inl (labOk_of_labR h3)⟩,')+'''/-- The check of a row for the mass shell, for a function with a squared numerator. -/
def squareRow (r : ℕ × Lab × Flat) : Bool :=
  Nat.blt r.1 @@NF@@ && Nat.blt 0 r.2.1.up && Nat.beq (4 * r.2.1.up) r.2.1.den &&
    squareR (fnSec r.1) 4 (fnRank r.1) (fnKey r.1) r.2.1 r.2.2

'''+sq),
 ('/-- A row at infinity for a numerator that contains the line `j`. -/\n','''/-- The check of a row at infinity with a squared numerator. -/
def farSquareRow (r : NumRow) : Bool :=
  farHead r.i r.den r.q &&
    farSquareR (fnSec r.i) 4 (fnRank r.i) (fnKey r.i) r.den r.q r.b r.cr r.cv r.cw r.e

/-- **The behaviour at infinity** from the check of a row with a squared numerator. -/
theorem farFn_of_square {r : NumRow} (h : farSquareRow r = true) (hl : HasLim r.i) :
    FarFn r.i := by
  simp only [farSquareRow, farHead, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi, h1⟩, h2⟩, h3⟩ := h
  exact farFn_of_far h1 h2 hl (far_rate_square 4 (hosts ++ endHosts) _ 14 1 _ _ _ _ _ _ _ _
    (fam_fn hi) (shellStripped ⟨_, fnKey_lt _ hi⟩) (farSquare_of_farSquareR h3))

/-- A row at infinity for a numerator that contains the line `j`. -/
'''))
NUMB=lambda name,ty,ck,th,doc,doc2:f'''/-- {doc} -/
def {name}Row (i : ℕ) (e : FastLab {ty}) : Bool :=
  Nat.blt i @@NF@@ && fnConv i && Nat.beq e.key (fnKey i) && noSquare i &&
    {ck} probAllShell 14 (e.key / 16 ^ 14) 1 1000 e

/-- {doc2} -/
theorem {name}_of_row {{i : ℕ}} (e : FastLab {ty}) (h : {name}Row i e = true) : NumBnd i e.B := by
  simp only [{name}Row, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨hi, h1⟩, h2⟩, h4⟩, h3⟩ := h
  have f := shellFn hi h1
  obtain ⟨l, hl⟩ := f.labOk_of_noSquare hi h4
  intro t ht
  have fam := fam_fn hi
  refine (abs_fnT_le_fnL i t).trans ?_
  refine {th} 4 (hosts ++ endHosts) (e.key / 16 ^ 14) 14 1 (fnRank i) l 1 1000 e ?_ ?_
    (by norm_num) (by norm_num) h3 (fnL i) ?_ t ht
  · rw [h2]
    exact fam
  · rw [h2]
    exact hl
  · rw [h2]
    exact f.lim

'''
t=open(O+'EndExplicit.lean',encoding='utf8').read(); g=lambda a,b:t[t.index(a):t.index(b,t.index(a))]
NN=g('/-- The label of the function has no numerator. -/','/-- The family of a function has fourteen variables. -/'); NB=g('/-- The check of a certificate for a function with a numerator. -/','/-! ### One form for all functions -/'); FB=g('/-- The bound of a function with a numerator in the common form. -/','/-- **The bound on a finite interval** `[1, T]`. -/')
br('EndExplicit',('def NumBnd (i B : ℕ) : Prop := ∀ t : ℝ, 0 ≤ t → |fnT i t| ≤ B * max 1 |1 - t|\n','''
/-- The bound for a function with a squared numerator. -/
def SquareBnd (i B : ℕ) : Prop := ∀ t : ℝ, 0 ≤ t → |fnT i t| ≤ B * max 1 |1 - t| ^ 2
''','after'),(NN,'''/-- The label of the function has no numerator. -/
def noNum (i : ℕ) : Bool := (List.range 14).all fun a => Nat.ble 6 (dgt (fnKey i) a)

/-- A label without a numerator has no squared numerator. -/
theorem noSquare_of_noNum {i : ℕ} (h : noNum i = true) : noSquare i = true := by
  simp only [noNum, noSquare, List.all_eq_true, Nat.ble_eq, Bool.not_eq_true'] at h ⊢
  exact fun a ha => Bool.eq_false_iff.2 fun h1 => by
    have := h a ha
    have := Nat.eq_of_beq_eq_true h1
    omega

'''),('/-- The check of a certificate `e` for the function `i`, in the family `k` of the list `secs\'`,\n','''/-- A label that passes the check for a squared numerator has the digit `4`. -/
theorem noSquare_of_squareOk {i : ℕ} (hi : i < @@NF@@) {R : ℕ} {e : Lab}
    (hl : squareOk (fnSec i) 4 R (fnKey i) e = true) : noSquare i = false := by
  rw [Bool.eq_false_iff]
  intro h
  cases hb : e.b with
  | none => simp [squareOk, hb] at hl
  | some b =>
    simp only [squareOk, squareLines, hb, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hl
    obtain ⟨⟨⟨⟨-, ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hl
    have h4 := h3 (b - (fnSec i).N) (by omega)
    rw [Nat.add_sub_cancel' h1] at h4
    have h5 := List.all_eq_true.1 h b (List.mem_range.2 (by rw [← fnSec_card hi]; exact h2))
    rw [h4] at h5
    simp at h5

/-- A label that passes the check for at most one numerator has no digit `4`. -/
theorem noSquare_of_labOk {i : ℕ} (hi : i < @@NF@@) {R : ℕ} {e : Lab}
    (hl : Ends.labOk (fnSec i) 4 R (fnKey i) e = true) : noSquare i = true := by
  simp only [noSquare, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  intro a ha
  refine Bool.eq_false_iff.2 fun h => ?_
  replace h := Nat.eq_of_beq_eq_true h
  by_cases hN : a < (fnSec i).N
  · have h1 := (checked_line hl ⟨a, hN⟩).1
    simp only [h] at h1
    omega
  have hM : a - (fnSec i).N < (fnSec i).M := by have := fnSec_card hi; omega
  have hs : (fnSec i).N + (a - (fnSec i).N) = a := Nat.add_sub_cancel' (not_lt.1 hN)
  simp only [Ends.labOk, Bool.and_eq_true] at hl
  have h2 := hl.1.2
  cases he : e.b with
  | none =>
    simp only [numOk, he, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq] at h2
    have h3 := h2.2 _ hM
    rw [hs, h] at h3
    omega
  | some b =>
    simp only [numOk, he, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq] at h2
    have h3 := h2.1.1.1.1.1.2 _ hM
    rw [hs, h] at h3
    cases h4 : Nat.beq a b <;> simp [h4] at h3

/-- The check of a function without a squared numerator is the one for at most one numerator. -/
theorem ShellFn.labOk_of_noSquare {i : ℕ} (f : ShellFn i) (hi : i < @@NF@@) (h : noSquare i = true) :
    ∃ e : Lab, Ends.labOk (fnSec i) 4 (fnRank i) (fnKey i) e = true := by
  obtain ⟨e, he | he⟩ := f.lab
  · exact ⟨e, he⟩
  · exact absurd h (by rw [noSquare_of_squareOk hi he]; decide)

/-- The check of a function with a squared numerator is the one for a squared numerator. -/
theorem ShellFn.squareOk_of_square {i : ℕ} (f : ShellFn i) (hi : i < @@NF@@)
    (h : noSquare i = false) :
    ∃ e : Lab, squareOk (fnSec i) 4 (fnRank i) (fnKey i) e = true := by
  obtain ⟨e, he | he⟩ := f.lab
  · exact absurd (noSquare_of_labOk hi he) (by rw [h]; decide)
  · exact ⟨e, he⟩

/-- The check of a certificate `e` for the function `i`, in the family `k` of the list `secs'`,
'''),('  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hi⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h\n  have f := shellFn hi h1\n  obtain ⟨l, hl⟩ := f.lab\n','  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hi⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h\n  have f := shellFn hi h1\n  obtain ⟨l, hl⟩ := f.labOk_of_noSquare hi (noSquare_of_noNum h2)\n'),
 (NB,NUMB('numBnd','NumOne','oneOkF','abs_le_shell','The check of a certificate for a function with a numerator.','**The bound of a function with a numerator** from a certificate.')+NUMB('oneBnd','PAlt','oneBoundOk','abs_le_one_of_pairings','The check of a certificate for a function with a numerator, by the pairings alone.','**The bound of a function with a numerator** from a certificate by the pairings alone.')+'''/-- The check of a certificate for a function with a squared numerator. -/
def squareBndRow (i : ℕ) (e : FastLab NumSquare) : Bool :=
  Nat.blt i @@NF@@ && fnConv i && Nat.beq e.key (fnKey i) && !noSquare i &&
    squareBoundOk probAllShell 14 (e.key / 16 ^ 14) 1 1000 e

/-- **The bound of a function with a squared numerator** from a certificate. -/
theorem squareBnd_of_row {i : ℕ} (e : FastLab NumSquare) (h : squareBndRow i e = true) :
    SquareBnd i e.B := by
  simp only [squareBndRow, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hi, h1⟩, h2⟩, h4⟩, h3⟩ := h
  have f := shellFn hi h1
  obtain ⟨l, hl⟩ := f.squareOk_of_square hi h4
  intro t ht
  have fam := fam_fn hi
  refine (abs_fnT_le_fnL i t).trans ?_
  refine abs_le_square 4 (hosts ++ endHosts) (e.key / 16 ^ 14) 14 1 (fnRank i) l 1 1000 e ?_ ?_
    (by norm_num) (by norm_num) h3 (fnL i) ?_ t ht
  · rw [h2]
    exact fam
  · rw [h2]
    exact hl
  · rw [h2]
    exact f.lim

/-- The check of a certificate for a function with a squared numerator without its regions, with the
numbers `vs` of the regions. -/
def squareBndFrame (i : ℕ) (e : FastLab NumSquare) (vs : List ℕ) : Bool :=
  Nat.blt i @@NF@@ && fnConv i && Nat.beq e.key (fnKey i) && !noSquare i &&
    squareFrameOk probAllShell 14 (e.key / 16 ^ 14) e vs

/-- The check of a region `r` of a certificate, with its number `v`. -/
def squareBndRegion (e : FastLab NumSquare) (r : FastReg NumSquare) (v : ℕ) : Bool :=
  squareRegionOk probAllShell (e.key / 16 ^ 14) 1 1000 e r v

/-- **The bound of a function with a squared numerator** from a certificate, region by region. -/
theorem squareBnd_of_regions {i : ℕ} (e : FastLab NumSquare) (vs : List ℕ)
    (h : squareBndFrame i e vs = true)
    (hr : List.Forall₂ (fun r v => squareBndRegion e r v = true) e.rs vs) : SquareBnd i e.B := by
  rw [squareBndFrame, Bool.and_eq_true] at h
  refine squareBnd_of_row e ?_
  rw [squareBndRow, Bool.and_eq_true]
  exact ⟨h.1, squareBoundOk_of_regions h.2 hr⟩

'''),('/-- The power of `t` in the bound for `t ≥ 1`: one for a function with a numerator. -/\ndef numPow (i : ℕ) : ℕ := bif noNum i then 0 else 1\n','/-- The power of `t` in the bound for `t ≥ 1`: one for a function with a numerator, two for a\nfunction with a squared numerator. -/\ndef numPow (i : ℕ) : ℕ := bif noNum i then 0 else bif noSquare i then 1 else 2\n'),
 (FB,FB.replace('theorem NumBnd.fnBnd (h : NumBnd i B) (hi : noNum i = false) : FnBnd i B where','theorem NumBnd.fnBnd (h : NumBnd i B) (hi : noNum i = false) (hs : noSquare i = true) :\n    FnBnd i B where').replace('rw [numPow, hi, Bool.cond_false, pow_one]','rw [numPow, hi, hs, Bool.cond_false, Bool.cond_true, pow_one]')+'''/-- The bound of a function with a squared numerator in the common form. -/
theorem SquareBnd.fnBnd (h : SquareBnd i B) (hs : noSquare i = false) : FnBnd i B where
  near t h0 h1 := by
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0.le h1)).trans
      ((h t h0.le).trans ?_)
    rw [max_eq_left (abs_le.2 ⟨by linarith, by linarith⟩), one_pow, mul_one]
  far t ht := by
    have hn : noNum i = false := by
      cases hn : noNum i with
      | false => rfl
      | true => rw [noSquare_of_noNum hn] at hs; exact absurd hs (by decide)
    rw [numPow, hn, hs, Bool.cond_false, Bool.cond_false]
    exact (h t (zero_le_one.trans ht)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
        (max_le ht (abs_le.2 ⟨by linarith, by linarith⟩)) 2) (Nat.cast_nonneg B))

'''))
br('EndBoundShift',('  Nat.beq (e.key / 16 ^ 14) k && Nat.blt i @@NF@@ && fnConv i && Nat.blt b 14 &&\n    Nat.beq (dgt (fnKey i) b) 5 && Nat.beq (fnSec i).N S.N && Nat.beq (S.N + S.M) 14 &&\n','  Nat.beq (e.key / 16 ^ 14) k && Nat.blt i @@NF@@ && fnConv i && Nat.blt b 14 &&\n    Nat.beq (dgt (fnKey i) b) 5 && Nat.beq (fnSec i).N S.N && Nat.beq (S.N + S.M) 14 && noSquare i &&\n'),
 ('  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, hi⟩, h1⟩, hb⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h\n  have f := shellFn hi h1\n  obtain ⟨l, hl⟩ := f.lab\n','  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, hi⟩, h1⟩, hb⟩, h2⟩, h3⟩, h4⟩, hs\'⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h\n  have f := shellFn hi h1\n  obtain ⟨l, hl⟩ := f.labOk_of_noSquare hi hs\'\n'))
#br('EndLimits',('/-- The labels with a numerator, each with the data of its check. -/\ndef numLabels : List ((ℕ × Lab) × Flat) := [\n@@labels@@]\n','@@labelparts@@\n/-- The labels with a numerator, each with the data of its check. -/\ndef numLabels : List ((ℕ × Lab) × Flat) :=\n@@labelnames@@\n','manylabels'))
br('EndLimits',('public import QED.FourLoop.Ends.PowerFast\n','public import QED.FourLoop.Ends.PowerFast\npublic import QED.FourLoop.Ends.SquareCheck\npublic import QED.FourLoop.Ends.SquareShell\n'))
br('EndChecks',('public import QED.FourLoop.Ends.Minors\n','public import QED.FourLoop.Ends.Minors\npublic import QED.FourLoop.Ends.SquareFar\n'))
br('EndExplicit',('public import QED.FourLoop.Ends.NumShell\n','public import QED.FourLoop.Ends.NumShell\npublic import QED.FourLoop.Ends.SquareExplicit\npublic import QED.FourLoop.Ends.SquareRegions\n'))
# the factor of the first numerator (2 v.w)^n: 1/2 or 1/4
br('EndFunctions',("open QED.FourLoop.SetThree.Num (toFour)\n","open QED.FourLoop.SetThree.Num (toFour)\nopen QED.Algebra.CompactCert (dgt)\n"),
 ('* `half`: the factor `1 / 2` of the families whose first numerator is `2 v ⬝ w`;\n','* `half`: the factor of the numerator, `1 / 2` for `2 v ⬝ w` and `1 / 4` for its square;\n'),
 ('/-- The factor of the function `j`: the first numerator of a further family is `2 v ⬝ w`. -/\nnoncomputable def half (j : ℕ) : ℝ := bif Nat.blt (fnKey j / 16 ^ 14) 17 then 1 else 1 / 2\n','/-- The label of the function has no squared numerator. -/\ndef noSquare (i : ℕ) : Bool := (List.range 14).all fun a => !Nat.beq (dgt (fnKey i) a) 4\n\n/-- The factor of the function `j`: the first numerator of a further family is `2 v ⬝ w`, so the\nfactor is `1 / 2` for a simple numerator and `1 / 4` for a squared one. -/\nnoncomputable def half (j : ℕ) : ℝ :=\n  bif Nat.blt (fnKey j / 16 ^ 14) 17 then 1 else bif noSquare j then 1 / 2 else 1 / 4\n'),
 ('  unfold half; cases Nat.blt (fnKey j / 16 ^ 14) 17 <;> norm_num\n','  unfold half; cases Nat.blt (fnKey j / 16 ^ 14) 17 <;> cases noSquare j <;> norm_num\n'))
br('EndExplicit',('  cases Nat.blt (fnKey i / 16 ^ 14) 17 <;> norm_num [abs_of_pos]\n','  cases Nat.blt (fnKey i / 16 ^ 14) 17 <;> cases noSquare i <;> norm_num [abs_of_pos]\n'))
br('FunctionLabels',('/-- The denominator of the function `j` in terms of the integrals of the hosts: `1` or `2`. -/\ndef hostDenominator (j : ℕ) : ℕ := bif isHostFunction j then 1 else 2\n\n','/-- The denominator of the function `j` in terms of the integrals of the hosts: `1`, or `2` with a\nnumerator, or `4` with a squared numerator. -/\ndef hostDenominator (j : ℕ) : ℕ :=\n  bif isHostFunction j then 1 else bif noSquare j then 2 else 4\n\n'),('/-- The denominator is positive. -/\ntheorem hostDenominator_pos (j : ℕ) : 0 < hostDenominator j :=\n    by unfold hostDenominator; cases isHostFunction j <;> decide\n\n','/-- The denominator is positive. -/\ntheorem hostDenominator_pos (j : ℕ) : 0 < hostDenominator j := by\n  unfold hostDenominator; cases isHostFunction j <;> cases noSquare j <;> decide\n\n'),('    have h2 : half j = 1 := by\n      change (bif isHostFunction j then (1 : ℝ) else 1 / 2) = 1\n      rw [h]; rfl\n','    have h2 : half j = 1 := by\n      change (bif isHostFunction j then (1 : ℝ) else bif noSquare j then 1 / 2 else 1 / 4) = 1\n      rw [h]; rfl\n'),('    have h3 : half j = 1 / 2 := by\n      change (bif isHostFunction j then (1 : ℝ) else 1 / 2) = 1 / 2\n      rw [h]; rfl\n    rw [hostTerms, hostDenominator, h, h3, ← h2, endRows_eq h1 hd h0 hz]\n    simp only [Bool.cond_false]\n    push_cast; ring\n\n','    cases hs : noSquare j with\n    | true =>\n      have h3 : half j = 1 / 2 := by\n        change (bif isHostFunction j then (1 : ℝ) else bif noSquare j then 1 / 2 else 1 / 4) = 1 / 2\n        rw [h, hs]; rfl\n      rw [hostTerms, hostDenominator, h, hs, h3, ← h2, endRows_eq h1 hd h0 hz]\n      simp only [Bool.cond_false, Bool.cond_true]\n      push_cast; ring\n    | false =>\n      have h3 : half j = 1 / 4 := by\n        change (bif isHostFunction j then (1 : ℝ) else bif noSquare j then 1 / 2 else 1 / 4) = 1 / 4\n        rw [h, hs]; rfl\n      rw [hostTerms, hostDenominator, h, hs, h3, ← h2, endRows_eq h1 hd h0 hz]\n      simp only [Bool.cond_false]\n      push_cast; ring\n\n'))
br('FunctionLabels',('Each of the @@NF@@ functions is an integral of a host, or half a sum of such integrals with powers of\n`z`.\n','Each of the @@NF@@ functions is an integral of a host, or a sum of such integrals with powers of `z`,\ntimes the factor `half`.\n'))
br('EndBoundPart',('public import @@NS@@.EndExplicit\n','@@moreimports@@\n','moreimports'))
# long lists in parts, a nested append to the right
br('Functions',('/-- The labels of the functions without numerators, each with its certificate. -/\ndef functions : List (ℕ × ℕ × List (ℕ × ℕ)) := [\n@@table@@]\n','@@tableparts@@\n/-- The labels of the functions without numerators, each with its certificate. -/\ndef functions : List (ℕ × ℕ × List (ℕ × ℕ)) :=\n@@tablenames@@\n','manyfunctions'))
br('EndFunctions',('/-- **The table of the @@NF@@ functions**: the packed label with 14 digits; whether it converges on the\n','@@tableparts@@\n/-- **The table of the @@NF@@ functions**: the packed label with 14 digits; whether it converges on the\n','manyfunctions'),
 ('def fnTab : List (ℕ × Bool × ℤ) := [\n@@table@@]\n','def fnTab : List (ℕ × Bool × ℤ) :=\n@@tablenames@@\n','manyfunctions'))
# the identities of a large set: the changes, the rows in several files, the theorem
t=open(O+'EndIdent.lean',encoding='utf8').read(); at=lambda s:(lambda i:i if t.count(s)==1 else 1/0)(t.find(s))
i0=at('/-- The unit matrix. -/'); iR=at('/-- **The identities of the @@WNUM@@ functions with a numerator.** -/'); iC=at('/-- The change for the label `κ`. -/'); iK=at('/-- The rows of the identities pass their check, for both signs. -/'); iG=at('/-- The changes of the loop momenta pass their check, for both signs. -/'); iS=at('/-- The list `same11` contains')
lic=t[:t.index('public import')]; op=t[at('@[expose] public section'):i0]; end=t[t.rindex('end @@NS@@'):]
open(O+'EndChanges.lean','w',encoding='utf8').write(lic+"""public import @@NS@@.EndHosts

/-!
# The functions with a numerator: the changes of the families

A product `2 v ⬝ w` of two momenta is an integer combination of the lines and numerators of a host,
of `1` and of `z`.

* `endChg s`: the combinations, written as changes of the families for the external square `s t`;
* `rowOk`: the check that a label of a further family is a combination of labels of its host. A row
  has the number of the function, its label, and the terms: a label of the host, the power of `z`,
  and the coefficient.
-/

"""+op+(lambda s:s[:s.index('/-- **The products as combinations')]+"""@@chgparts@@
/-- **The products as combinations of the forms of the hosts**, for the external square `s t`. -/
def endChg (s : ℤ) : List Chg :=
@@chgnames@@

""")(t[i0:iR])+t[iC:iG]+end)
open(O+'EndPart.lean','w',encoding='utf8').write(lic+"""@@imports@@
/-!
@@head@@-/

@[expose] public section

@@opens@@

namespace @@NS@@

@@tables@@"""+end)
h=t[t.index('/-!'):i0]; a='* `endChg s`: the combinations, written as changes of the families for the external square `s t`;\n'; b='A row has the number of the function, its\n  label, and the terms: a label of the host, the power of `z`, and the coefficient;\n'; assert h.count(a)==1 and h.count(b)==1
h=h.replace(a,'').replace('. '+b,', from the lists of the rows;\n')
open(O+'EndIdentMany.lean','w',encoding='utf8').write(lic+"@@imports@@import Mathlib.Tactic.LinearCombination\n\n"+h+"""/-- **The identities of the @@WNUM@@ functions with a numerator.** -/
def endRows : List (ℕ × ℕ × List (ℕ × ℕ × ℤ)) :=
@@rownames@@

/-- The changes of the loop momenta pass their check, for both signs. -/
theorem endChg_ok : ∀ s ∈ [(-1 : ℤ), 1], ∀ m ∈ endChg s,
    (probS s).chOk ((probS s).tab m.k') m = true := fun s hs => by
  simp only [endChg, List.forall_mem_append]
@@chgproofs@@

/-- The rows of the identities pass their check, for both signs. -/
theorem endRows_ok : ∀ s ∈ [(-1 : ℤ), 1], ∀ r ∈ endRows, rowOk s r = true := fun s hs => by
  simp only [endRows, List.forall_mem_append]
@@rowproofs@@

/-- The labels on the right side of a row belong to the hosts. -/
theorem endRows_host : ∀ r ∈ endRows, ∀ u ∈ r.2.2, u.1 / 16 ^ 14 < 17 := by
  simp only [endRows, List.forall_mem_append]
@@hostproofs@@

"""+t[iS:])
# the ranks of the seventeen hosts are proved once, in the files without a part name
p=O+'EndRanks.lean'; t=open(p,encoding='utf8').read()
def alt(a,b,new):
    global t; i=t.index(a); j=t.index(b,i); assert t.count(a)==1; t=t[:i]+'@@if sharedranks@@\n'+new+'@@else@@\n'+t[i:j]+'@@fi@@\n'+t[j:]
alt('public import QED.FourLoop.Ends.RankFast\n','public import QED.FourLoop.GroupV.Bases\n','public import QED.FourLoop.GroupV.EndRanks\n')
alt('import Mathlib.Tactic.FinCases\n','\n/-!','')
alt('`rankTable k` has four bits','\n* `rankTable_ok`','The table `rankTable k` of the ranks of all sets of lines of the host `k` is proved for all hosts in\n`QED.FourLoop.GroupV.EndRanks`. The further families have the lines of the host `hostOf k`.\n')
alt('@@tables@@/-- The ranks','/-- **The tables of ranks are right** for each family. -/','')
open(p,'w',encoding='utf8').write(t)
# the labels with a numerator of a large set: the check, the lists in several files, the limits
t=open(O+'EndLimits.lean',encoding='utf8').read(); at=lambda s:(lambda i:i if t.count(s)==1 else 1/0)(t.find(s))
iL=at('/-- The labels with a numerator, each with the data of its check. -/'); iD=at('/-- The check of one label. -/'); iN=at('/-- The labels with a numerator pass the fast check. -/'); iT=at('/-- **The limit of a label that passes the check**'); iH=at('/-!')
i1=t.index('public import'); i1=t.rindex('\n',0,i1)+1; i1=t.index('@@if squares@@') if t.index('@@if squares@@')<i1 else i1; sec=t[at('@[expose] public section'):iL]; end=t[t.rindex('end @@NS@@'):]
open(O+'EndLabelCheck.lean','w',encoding='utf8').write(lic+"""public import QED.FourLoop.Ends.PowerFast
public import @@NS@@.EndRanks

/-!
# The check of a label with a numerator for @@NAME@@

* `labelOk`: the finite check of a label that gives the convergence of its integral on the mass shell;
* `fastOk`: a faster check with more data, and `labelOk_of_fast`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.FourLoop.Ends

namespace @@NS@@

"""+t[iD:iN]+end)
im=t[i1:iH]; a='public import @@NS@@.EndRanks\n'; assert im.count(a)==1
open(O+'EndLimitsMany.lean','w',encoding='utf8').write(t[:i1]+im.replace(a,a+'@@imports@@')+t[iH:iL]+"""/-- The labels with a numerator, each with the data of its check. -/
def numLabels : List ((ℕ × Lab) × Flat) :=
@@labelnames@@

/-- The labels with a numerator pass the fast check. -/
theorem numLabels_ok : numLabels.all fastOk = true := by
  simp only [numLabels, List.all_append, Bool.and_eq_true]
@@labelproofs@@

"""+t[iT:])
# the shifted families of a large set: the families, the checks in several files
t=open(O+'EndShifts.lean',encoding='utf8').read(); iD=t.index('/-- The families with shifted loop momenta. -/'); iC=t.index('/-- The checks of the families. -/'); iS=t.index('/-- The families satisfy the conditions')
end=t[t.rindex('end @@NS@@'):]
open(O+'EndShiftFamilies.lean','w',encoding='utf8').write(lic+"""public import @@NS@@.EndHosts

/-!
# Families of @@NAME@@ with shifted loop momenta

`shiftSecs`: the families; their checks are in the files that follow.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert

namespace @@NS@@

"""+t[iD:iC]+end)
im=t[t.index('public import'):iD]; a='public import @@NS@@.EndHosts\n'; assert im.count(a)==1
open(O+'EndShiftsMany.lean','w',encoding='utf8').write(lic+im.replace(a,'@@imports@@')+"""/-- The checks of the families. -/
theorem shiftSecs_ok (k : Fin @@NSHIFT@@) :
    (⟨4, -1, 0, shiftSecs⟩ : Prob).shellOk k 0 1 [0, 1, 2, 3] = true := by
  fin_cases k
@@proofs@@

"""+t[iS:])
# a large set: the table of the functions also as one number, so that a lookup is one step; the labels in one pass
p=O+'EndFunctions.lean'; t=open(p,encoding='utf8').read()
def big(a,b,new,flag='manyfunctions'):
    global t; assert t.count(a)==1,a; i=t.index(a); j=t.index(b,i); t=t[:i]+'@@if '+flag+'@@\n'+new+'@@else@@\n'+t[i:j]+'@@fi@@\n'+t[j:]
big('/-- The key of the function `i`. -/\n','/-- The marks of the','/-- The same table as one number, for a fast lookup: 80 bits for each function, first the key with 64\nbits, then the mark, then the number `q + 2 ^ 14`. -/\ndef fnPacked : ℕ :=\n  @@packed@@\n\n/-- The 80 bits of the function `i`. -/\ndef fnEntry (i : ℕ) : ℕ := Nat.land (Nat.shiftRight fnPacked (80 * i)) 0xffffffffffffffffffff\n\n/-- The key of the function `i`. -/\ndef fnKey (i : ℕ) : ℕ := Nat.land (fnEntry i) 0xffffffffffffffff\n\n/-- The mark that the function `i` converges on the mass shell. -/\ndef fnConv (i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight (fnEntry i) 64) 1) 1\n\n/-- The number `q` of the rate `t ^ (-q / 16)` of the function `i` at infinity. -/\ndef fnRate (i : ℕ) : ℤ := Int.sub (Nat.shiftRight (fnEntry i) 65) 16384\n\n/-- **The number has the entries of the table.** -/\ntheorem fnTab_eq : fnTab = (List.range @@NF@@).map fun i => (fnKey i, fnConv i, fnRate i) := by\n  decide +kernel\n\n/-- The entry of a function is in the table. -/\ntheorem mem_fnTab {i : ℕ} (hi : i < @@NF@@) : (fnKey i, fnConv i, fnRate i) ∈ fnTab := by\n  rw [fnTab_eq]\n  exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩\n\n')
open(p,'w',encoding='utf8').write(t)
p=O+'FunctionLabels.lean'; t=open(p,encoding='utf8').read()
big('/-- Each function is an integral of a host or has a row in `endRows`. -/\n','/-- The function `j` is the sum over `hostTerms j`','/-- One pass over the table of the functions: the functions without a numerator are the entries of the\nlist `functions`, the others have the rows of `endRows`, both in the order of the table. -/\ndef sourcesOk : List (ℕ × Bool × ℤ) → List (ℕ × ℕ × List (ℕ × ℕ)) →\n    List (ℕ × ℕ × List (ℕ × ℕ × ℤ)) → Bool\n  | [], _, _ => true\n  | f :: F, P, R => bif Nat.blt (f.1 / 16 ^ 14) 17 then\n      (match P with\n        | [] => false\n        | p :: P => Nat.beq p.1 f.1 && sourcesOk F P R)\n    else\n      (match R with\n        | [] => false\n        | r :: R => Nat.beq r.2.1 f.1 && sourcesOk F P R)\n\n/-- After the pass each entry of the table has its place in one of the two lists. -/\ntheorem source_of_ok : ∀ {F : List (ℕ × Bool × ℤ)} {P : List (ℕ × ℕ × List (ℕ × ℕ))}\n    {R : List (ℕ × ℕ × List (ℕ × ℕ × ℤ))}, sourcesOk F P R = true → ∀ f ∈ F,\n    Nat.blt (f.1 / 16 ^ 14) 17 = true ∧ (∃ p ∈ P, p.1 = f.1) ∨\n      Nat.blt (f.1 / 16 ^ 14) 17 = false ∧ ∃ r ∈ R, r.2.1 = f.1\n  | [], _, _, _, f, hf => (List.not_mem_nil hf).elim\n  | g :: F, P, R, h, f, hf => by\n    cases hg : Nat.blt (g.1 / 16 ^ 14) 17 with\n    | true =>\n      match P, h with\n      | [], h => simp only [sourcesOk, hg, Bool.cond_true, Bool.false_eq_true] at h\n      | p :: P, h =>\n        simp only [sourcesOk, hg, Bool.cond_true, Bool.and_eq_true] at h\n        rcases List.mem_cons.1 hf with rfl | hf\n        · exact .inl ⟨hg, p, List.mem_cons_self, Nat.eq_of_beq_eq_true h.1⟩\n        · exact (source_of_ok h.2 f hf).imp_left fun h => ⟨h.1, h.2.imp fun _ h =>\n            ⟨List.mem_cons_of_mem _ h.1, h.2⟩⟩\n    | false =>\n      match R, h with\n      | [], h => simp only [sourcesOk, hg, Bool.cond_false, Bool.false_eq_true] at h\n      | r :: R, h =>\n        simp only [sourcesOk, hg, Bool.cond_false, Bool.and_eq_true] at h\n        rcases List.mem_cons.1 hf with rfl | hf\n        · exact .inr ⟨hg, r, List.mem_cons_self, Nat.eq_of_beq_eq_true h.1⟩\n        · exact (source_of_ok h.2 f hf).imp_right fun h => ⟨h.1, h.2.imp fun _ h =>\n            ⟨List.mem_cons_of_mem _ h.1, h.2⟩⟩\n\n/-- The table, the list `functions` and the rows `endRows` pass the comparison. -/\ntheorem sources_ok : sourcesOk fnTab functions endRows = true := by decide +kernel\n\n/-- Each function is in the list `functions` or has a row in `endRows`. -/\ntheorem exists_source {j : ℕ} (hj : j < @@NF@@) :\n    isHostFunction j = true ∧ (∃ p ∈ functions, p.1 = fnKey j) ∨\n      isHostFunction j = false ∧ ∃ r ∈ endRows, r.2.1 = fnKey j :=\n  source_of_ok sources_ok _ (mem_fnTab hj)\n\n/-- Each function is an integral of a host or has a row in `endRows`. -/\ntheorem numeratorRow_mem (j : ℕ) (hj : j < @@NF@@) : isHostFunction j = true ∨\n    numeratorRow j ∈ endRows ∧ (numeratorRow j).2.1 = fnKey j := by\n  refine (exists_source hj).imp And.left fun h => ?_\n  obtain ⟨r, hr, h1⟩ := h.2\n  have h2 : (endRows.find? fun r => Nat.beq r.2.1 (fnKey j)).isSome :=\n    List.find?_isSome.2 ⟨r, hr, by rw [h1, Nat.beq_refl]⟩\n  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h2\n  rw [numeratorRow, hx, Option.getD_some]\n  exact ⟨List.mem_of_find?_eq_some hx, Nat.eq_of_beq_eq_true\n    (List.find?_some (p := fun r : ℕ × ℕ × List (ℕ × ℕ × ℤ) => Nat.beq r.2.1 (fnKey j)) hx)⟩\n\n')
big('/-- All labels in the combinations pass the test `isSeedLabel`. -/\n','/-- All labels in the combinations are seeds of a host. -/','/-- The labels of the hosts in the table pass the test `isSeedLabel`. -/\ntheorem isSeedLabel_table : (fnTab.all fun f => !Nat.blt (f.1 / 16 ^ 14) 17 || isSeedLabel f.1) =\n    true := by decide +kernel\n\n/-- The labels on the right side of the rows pass the test `isSeedLabel`. -/\ntheorem isSeedLabel_rows : (endRows.all fun r => r.2.2.all fun u => isSeedLabel u.1) = true := by\n  decide +kernel\n\n/-- All labels in the combinations pass the test `isSeedLabel`. -/\ntheorem isSeedLabel_hostCombination (j : ℕ) (hj : j < @@NF@@) :\n    (hostCombination j).all (fun u => isSeedLabel u.1) = true := by\n  rw [hostCombination, List.all_map, hostTerms]\n  cases h : isHostFunction j with\n  | true =>\n    have h1 := List.all_eq_true.1 isSeedLabel_table _ (mem_fnTab hj)\n    rw [show Nat.blt (fnKey j / 16 ^ 14) 17 = true from h] at h1\n    rw [Bool.not_true, Bool.false_or] at h1\n    rw [Bool.cond_true, List.all_cons, List.all_nil, Bool.and_true]\n    exact h1\n  | false =>\n    have h1 := (numeratorRow_mem j hj).resolve_left (by rw [h]; exact Bool.false_ne_true)\n    exact List.all_eq_true.1 isSeedLabel_rows _ h1.1\n\n')
big('/-- The combinations pass the test `extTest`, each with its witness. -/\n','end QED.FourLoop.GroupV','/-- The combinations pass the test `extTest`, each with its witness. -/\ntheorem extTest_hostCombination (j : ℕ) (hj : j < @@NF@@) :\n    extTest (hostCombination j) (extensionWitness j) = true := by\n  rcases exists_source hj with ⟨h, p, hp, h1⟩ | ⟨h, r, hr, h1⟩\n  · have h2 : functions.findIdx (fun u => Nat.beq u.1 (fnKey j)) < functions.length :=\n      List.findIdx_lt_length_of_exists ⟨p, hp, by rw [h1, Nat.beq_refl]⟩\n    have h3 := Nat.eq_of_beq_eq_true\n      (List.findIdx_getElem (p := fun u : ℕ × ℕ × List (ℕ × ℕ) => Nat.beq u.1 (fnKey j)) (w := h2))\n    rw [length_functions] at h2\n    simp [extTest, hostCombination, hostTerms, extensionWitness, h, List.getD_eq_getElem?_getD, h2,\n      length_functions, h3]\n  · have h2 : endRows.findIdx (fun r => Nat.beq r.2.1 (fnKey j)) < endRows.length :=\n      List.findIdx_lt_length_of_exists ⟨r, hr, by rw [h1, Nat.beq_refl]⟩\n    have h3 : endRows.getD (endRows.findIdx fun r => Nat.beq r.2.1 (fnKey j)) (0, 0, []) =\n        numeratorRow j := by\n      rw [numeratorRow, List.getD_eq_getElem?_getD, List.find?_eq_getElem?_findIdx]\n    rw [show endRows.length = @@NROWS@@ by decide +kernel] at h2\n    rw [extensionWitness, h, Bool.cond_false, extTest, h3, Nat.blt_eq.mpr h2, Bool.true_and,\n      List.isPerm_iff]\n    refine List.Perm.of_eq ?_\n    rw [hostCombination, hostTerms, h, Bool.cond_false]\n    generalize (numeratorRow j).2.2 = l\n    induction l with\n    | nil => rfl\n    | cons u l ih => rw [List.map_cons, List.map_cons, ← ih]; rfl\n\n')
open(p,'w',encoding='utf8').write(t)
# the last steps of the tables of a large set: which functions have a row is checked in one pass (IndexCover.lean)
p=O+'EndTableShell.lean'; t=open(p,encoding='utf8').read()
big('@@tables@@/-- Each function that is marked as convergent on the mass shell has a row. -/\n','end @@NS@@','@@tables@@/-- The numbers of all functions with a row. -/\ndef shellIndices : List ℕ :=\n@@indices@@\n\n/-- Each function that is marked as convergent on the mass shell has a row. -/\ntheorem shellIndices_all : covered @@NF@@ fnConv shellIndices = true := by decide +kernel\n\n/-- Each function with a row has the limit. -/\ntheorem shellFn_of_mem : ∀ i ∈ shellIndices, ShellFn i := by\n  simp only [shellIndices, List.forall_mem_append, List.forall_mem_map]\n  exact ⟨\n@@proofs@@⟩\n\n/-- **The functions on the mass shell.** -/\ntheorem shellFn {i : ℕ} (hi : i < @@NF@@) (hc : fnConv i = true) : ShellFn i :=\n  shellFn_of_mem i (mem_of_covered shellIndices_all hi hc)\n\n')
open(p,'w',encoding='utf8').write(t)
p=O+'EndTableEdge.lean'; t=open(p,encoding='utf8').read()
big('/-- Each function without the mark `fnConv` has a row. -/\n','end @@NS@@','/-- Each function without the mark `fnConv` has a row. -/\ntheorem edgeRows_all : covered @@NF@@ (fun i => !fnConv i) (edgeRows.map Prod.fst) = true := by\n  decide +kernel\n\n/-- **The functions near the mass shell.** -/\ntheorem edgeFn {i : ℕ} (hi : i < @@NF@@) (hc : fnConv i = false) : EdgeFn i := by\n  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (mem_of_covered edgeRows_all hi (by rw [hc, Bool.not_false]))\n  exact edgeFn_of_row (List.all_eq_true.1 edgeRows_ok r hr)\n\n')
open(p,'w',encoding='utf8').write(t)
p=O+'EndTableFar.lean'; t=open(p,encoding='utf8').read()
big('/-- Each function has a row for infinity, or it is constant. -/\n','end @@NS@@','/-- The numbers of all functions with a row for infinity. -/\ndef farIndices : List ℕ :=\n@@indices@@\n\n/-- Each function has a row for infinity, or it is constant. -/\ntheorem farIndices_all : covered @@NF@@ (fun i => !fnCst i) farIndices = true := by decide +kernel\n\n/-- Each function with a row has its rate at infinity. -/\ntheorem farFn_of_mem : ∀ i ∈ farIndices, HasLim i → FarFn i := by\n  simp only [farIndices, List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton]\n  exact ⟨\n@@proofs@@⟩\n\n/-- **The functions at infinity.** -/\ntheorem farFn {i : ℕ} (hi : i < @@NF@@) (hc : fnCst i = false) (hl : HasLim i) : FarFn i :=\n  farFn_of_mem i (mem_of_covered farIndices_all hi (by rw [hc, Bool.not_false])) hl\n\n')
open(p,'w',encoding='utf8').write(t)
p=O+'EndBoundTable.lean'; t=open(p,encoding='utf8').read()
big('/-- **The bound of the function `i`**; `0` if there is none. -/\n','end @@NS@@','/-- The bounds of the rows as one number, with 64 bits for each function. -/\ndef boundPacked : ℕ :=\n  @@packed@@\n\n/-- **The bound of the function `i`**; `0` if there is none. -/\ndef fnBnd (i : ℕ) : ℕ := Nat.land (Nat.shiftRight boundPacked (64 * i)) 0xffffffffffffffff\n\n/-- The number has the bounds of the rows. -/\ntheorem bndRows_eq : (bndRows.all fun l => l.all fun r => Nat.beq r.2 (fnBnd r.1)) = true := by\n  decide +kernel\n\n/-- Every function with a bound has a row. -/\ntheorem bndRows_all : Ends.covered @@NF@@ (fun i => !Nat.beq (fnBnd i) 0)\n    (bndRows.flatMap fun l => l.map Prod.fst) = true := by\n  decide +kernel\n\n/-- **The bounds of the functions** for all `t > 0`. -/\ntheorem fnBnd_spec {i : ℕ} (hi : i < @@NF@@) (h : fnBnd i ≠ 0) : FnBnd i (fnBnd i) := by\n  have h0 : Nat.beq (fnBnd i) 0 = false :=\n    Bool.eq_false_iff.2 fun h0 => h (Nat.eq_of_beq_eq_true h0)\n  have h1 := Ends.mem_of_covered bndRows_all hi (congrArg not h0)\n  obtain ⟨l, hl, h2⟩ := List.mem_flatMap.1 h1\n  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h2\n  have h3 := List.all_eq_true.1 (List.all_eq_true.1 bndRows_eq l hl) r hr\n  exact Nat.eq_of_beq_eq_true h3 ▸ bndRows_ok l hl r hr\n\n')
open(p,'w',encoding='utf8').write(t)
p=O+'EndChecks.lean'; t=open(p,encoding='utf8').read(); a='public import QED.FourLoop.Ends.SquareFar\n'; assert t.count(a)==1
t=t.replace(a,a+'public import QED.FourLoop.Ends.IndexCover\n'); open(p,'w',encoding='utf8').write(t)
