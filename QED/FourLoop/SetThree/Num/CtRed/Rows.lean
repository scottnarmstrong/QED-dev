/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CtRed.OneLoop
public import QED.FourLoop.SetThree.Num.CtRed.Labels

/-!
# The derivatives of the masters

The labels which occur in the derivatives of the masters of the counterterms with respect to the
squared mass, by the masters. In `der40_...` and `der22_...` the numbers after the bar are the
powers of the two-loop factor.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.ThreeLoopE QED.ThreeLoopE.SetECert QED.Algebra.IBPCert
open QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num.CtRed

/-- A reduction of a label of one loop, times a label of two loops. -/
theorem rowOne {d t : ℝ} (h : Gen d t) {W D : ℕ} {S : T} {κ : ℕ} {q : List PolyXY} {V : CombL}
    {l : List (Stp probOne)}
    (hc : checkC W D S [(q, [(κ, fc 1)]), ([fc (-1)], V)] l = true)
    {n : List ℤ} {m : List ℤ} {y : LabList} {κ' : ℕ}
    (hy : (decide (V = keys 1 y) && labOk 2 y) = true)
    (hn : (decide (packLab 1 n = κ) && labOk 2 [(fc 1, n)]) = true)
    (hm : (decide (packLab 25 (glueLab pat25 n m) = κ') &&
      labOk 9 (prodLabs pat25 [(fc 1, n)] [(fc 1, m)])) = true)
    (hp : labOk 9 (prodLabs pat25 y [(fc 1, m)]) = true) :
    facs (d : ℂ) (t : ℂ) q * prob.value d t κ' =
      cmb (prob.value d t) (d : ℂ) (t : ℂ) (keys 25 (prodLabs pat25 y [(fc 1, m)])) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hy hn hm
  have h1 := checkC_sound (goodOne h) hc
  simp only [cmbs_cons, cmbs_nil, cmb_cons, cmb_nil, facs_cons, facs_nil, evL_fc, add_zero] at h1
  push_cast at h1
  have h2 : facs (d : ℂ) (t : ℂ) q * LabList.val probOne d t 1 [(fc 1, n)] =
      LabList.val probOne d t 1 y := by
    rw [val_keys (P := probOne) (k := 1) rfl (by decide) hn.2,
      val_keys (P := probOne) (k := 1) rfl (by decide) hy.2, ← hy.1]
    simp only [keys, List.map_cons, List.map_nil, cmb_cons, cmb_nil, evL_fc, hn.1]
    push_cast
    linear_combination h1
  have h3 := piece25 h (q₂ := []) (l₂ := [(fc 1, m)]) h2 (one_mul _) hp
  have h4 := val_mul25 (l₁ := [(fc 1, n)]) (l₂ := [(fc 1, m)]) h.irr h.posT
  rw [val_keys (P := prob) (k := 25) rfl (by decide) hm.2] at h4
  have h5 : keys 25 (prodLabs pat25 [(fc 1, n)] [(fc 1, m)]) =
      [(κ', mulL (fc 1) (fc 1))] := by
    rw [← hm.1]; rfl
  rw [h5, cmb_cons, cmb_nil, evL_mulL, evL_fc] at h4
  push_cast at h4
  rw [← h3, h4, List.append_nil]
  ring

/-- A massless one-loop label, times a reduction of a label of two loops. -/
theorem rowTwo {d t : ℝ} (h : Gen d t) {W D : ℕ} {S : T} {κ : ℕ} {q : List PolyXY} {V : CombL}
    {l : List (Stp probTwo)}
    (hc : checkC W D S [(q, [(κ, fc 1)]), ([fc (-1)], V)] l = true)
    {n : List ℤ} {m : List ℤ} {y : LabList} {κ' : ℕ}
    (hy : (decide (V = keys 1 y) && labOk 5 y) = true)
    (hn : (decide (packLab 1 n = κ) && labOk 5 [(fc 1, n)]) = true)
    (hm : (decide (packLab 26 (glueLab pat25 m n) = κ') &&
      labOk 9 (prodLabs pat25 [(fc 1, m)] [(fc 1, n)])) = true)
    (hp : labOk 9 (prodLabs pat25 [(fc 1, m)] y) = true) :
    facs (d : ℂ) (t : ℂ) q * prob.value d t κ' =
      cmb (prob.value d t) (d : ℂ) (t : ℂ) (keys 26 (prodLabs pat25 [(fc 1, m)] y)) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hy hn hm
  have h1 := checkC_sound (goodTwo h) hc
  simp only [cmbs_cons, cmbs_nil, cmb_cons, cmb_nil, facs_cons, facs_nil, evL_fc, add_zero] at h1
  push_cast at h1
  have h2 : facs (d : ℂ) (t : ℂ) q * LabList.val probTwo d t 1 [(fc 1, n)] =
      LabList.val probTwo d t 1 y := by
    rw [val_keys (P := probTwo) (k := 1) rfl (by decide) hn.2,
      val_keys (P := probTwo) (k := 1) rfl (by decide) hy.2, ← hy.1]
    simp only [keys, List.map_cons, List.map_nil, cmb_cons, cmb_nil, evL_fc, hn.1]
    push_cast
    linear_combination h1
  have h3 := piece26 h (q₁ := []) (l₁ := [(fc 1, m)]) (one_mul _) h2 hp
  have h4 := val_mul26 (l₁ := [(fc 1, m)]) (l₂ := [(fc 1, n)]) h.irr h.posT
  rw [val_keys (P := prob) (k := 26) rfl (by decide) hm.2] at h4
  have h5 : keys 26 (prodLabs pat25 [(fc 1, m)] [(fc 1, n)]) =
      [(κ', mulL (fc 1) (fc 1))] := by
    rw [← hm.1]; rfl
  rw [h5, cmb_cons, cmb_nil, evL_mulL, evL_fc] at h4
  push_cast at h4
  rw [← h3, h4, List.nil_append]
  ring

/-- A reduced combination, as labels. -/
def yM1J40 : LabList := [([(0, 0, -6), (1, 0, 1)], [3, 0])]

/-- A reduced combination, as labels. -/
def yM1J22 : LabList := [([(0, 1, 4)], [3, 0]), ([(0, 0, 24), (0, 1, -16), (1, 0, -14), (1, 1, 8),
  (2, 0, 2), (2, 1, -1)], [1, 2]), ([(0, 0, 12), (1, 0, -4)], [0, 3])]

/-- A reduced combination, as labels. -/
def yL1_30021 : LabList := [([(0, 2, 384), (0, 4, -512), (1, 2, -128), (1, 3, -256), (1, 4, 256),
  (2, 3, 64), (2, 4, -32)], [3, 0, 0, 3, 0]), ([(0, 2, -1920), (0, 3, 1920), (0, 4, -640), (1, 2,
  2464), (1, 3, -2464), (1, 4, 768), (2, 2, -1136), (2, 3, 1136), (2, 4, -328), (3, 2, 224), (3,
  3, -224), (3, 4, 60), (4, 2, -16), (4, 3, 16), (4, 4, -4)], [2, 0, 0, 2, 1]), ([(0, 2, -384),
  (0, 3, 384), (1, 2, 128), (1, 3, -64)], [3, 0, 0, 0, 3]), ([(0, 2, 384), (1, 2, -128)], [0, 0,
  0, 3, 3])]

/-- A reduced combination, as labels. -/
def yL1_20121 : LabList := [([(0, 1, 3072), (0, 2, 2560), (0, 3, -6464), (0, 4, 1408), (1, 1,
  -1024), (1, 2, -2560), (1, 3, 3648), (1, 4, -736), (2, 2, 512), (2, 3, -512), (2, 4, 96)], [3,
  0, 0, 3, 0]), ([(0, 0, -6144), (0, 1, -5120), (0, 2, 11904), (0, 3, -4608), (0, 4, 512), (1, 0,
  3584), (1, 1, 6400), (1, 2, -10016), (1, 3, 3584), (1, 4, -384), (2, 0, -512), (2, 1, -2304),
  (2, 2, 2784), (2, 3, -928), (2, 4, 96), (3, 1, 256), (3, 2, -256), (3, 3, 80), (3, 4, -8)], [1,
  0, 2, 3, 0]), ([(0, 0, -3072), (0, 1, 3584), (0, 2, -1216), (0, 3, 128), (1, 0, 1024), (1, 1,
  -1024), (1, 2, 320), (1, 3, -32)], [0, 0, 3, 3, 0]), ([(0, 2, -3072), (0, 3, 1536), (0, 4,
  -192), (1, 2, 4096), (1, 3, -2048), (1, 4, 256), (2, 2, -1984), (2, 3, 992), (2, 4, -124), (3,
  2, 416), (3, 3, -208), (3, 4, 26), (4, 2, -32), (4, 3, 16), (4, 4, -2)], [2, 0, 0, 2, 1]), ([(0,
  1, 36864), (0, 2, -61440), (0, 3, 31488), (0, 4, -4608), (1, 1, -52224), (1, 2, 84992), (1, 3,
  -42560), (1, 4, 6144), (2, 1, 29440), (2, 2, -46848), (2, 3, 22928), (2, 4, -3264), (3, 1,
  -8256), (3, 2, 12864), (3, 3, -6156), (3, 4, 864), (4, 1, 1152), (4, 2, -1760), (4, 3, 824), (4,
  4, -114), (5, 1, -64), (5, 2, 96), (5, 3, -44), (5, 4, 6)], [1, 0, 1, 2, 1]), ([(0, 1, 24576),
  (0, 2, -22528), (0, 3, 4096), (1, 1, -26624), (1, 2, 23040), (1, 3, -4096), (2, 1, 10752), (2,
  2, -8832), (2, 3, 1536), (3, 1, -1920), (3, 2, 1504), (3, 3, -256), (4, 1, 128), (4, 2, -96),
  (4, 3, 16)], [0, 0, 2, 2, 1]), ([(0, 1, -3072), (0, 2, 3584), (0, 3, -704), (1, 1, 1024), (1, 2,
  -1024), (1, 3, 192)], [3, 0, 0, 0, 3]), ([(0, 0, 6144), (0, 1, -7168), (0, 2, 2432), (0, 3,
  -256), (1, 0, -3584), (1, 1, 3840), (1, 2, -1248), (1, 3, 128), (2, 0, 512), (2, 1, -512), (2,
  2, 160), (2, 3, -16)], [1, 0, 2, 0, 3]), ([(0, 0, 3072), (0, 1, -3584), (0, 2, 1216), (0, 3,
  -128), (1, 0, -1024), (1, 1, 1024), (1, 2, -320), (1, 3, 32)], [0, 0, 3, 0, 3]), ([(0, 1,
  -6144), (0, 2, 7168), (0, 3, -1408), (1, 1, 3584), (1, 2, -3840), (1, 3, 736), (2, 1, -512), (2,
  2, 512), (2, 3, -96)], [0, 0, 0, 3, 3])]

/-- A row of the derivatives of the masters. -/
theorem der40_00303 {d t : ℝ} (h : Gen d t) : facs
  (d : ℂ) (t : ℂ) qM1J40 * prob.value d t 1745525237354 = cmb (prob.value d t) (d : ℂ) (t : ℂ)
  (keys 25 (prodLabs pat25 yM1J40 [(fc 1, [0, 0, 3, 0, 3])])) := rowOne h chkM1J40 (n := [4, 0])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A row of the derivatives of the masters. -/
theorem der40_11010 {d t : ℝ} (h : Gen d t) : facs
  (d : ℂ) (t : ℂ) qM1J40 * prob.value d t 1745475757946 = cmb (prob.value d t) (d : ℂ) (t : ℂ)
  (keys 25 (prodLabs pat25 yM1J40 [(fc 1, [1, 1, 0, 1, 0])])) := rowOne h chkM1J40 (n := [4, 0])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A row of the derivatives of the masters. -/
theorem der40_00221 {d t : ℝ} (h : Gen d t) : facs
  (d : ℂ) (t : ℂ) qM1J40 * prob.value d t 1745493714538 = cmb (prob.value d t) (d : ℂ) (t : ℂ)
  (keys 25 (prodLabs pat25 yM1J40 [(fc 1, [0, 0, 2, 2, 1])])) := rowOne h chkM1J40 (n := [4, 0])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A row of the derivatives of the masters. -/
theorem der22_00303 {d t : ℝ} (h : Gen d t) : facs
  (d : ℂ) (t : ℂ) qM1J22 * prob.value d t 1745525245544 = cmb (prob.value d t) (d : ℂ) (t : ℂ)
  (keys 25 (prodLabs pat25 yM1J22 [(fc 1, [0, 0, 3, 0, 3])])) := rowOne h chkM1J22 (n := [2, 2])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A row of the derivatives of the masters. -/
theorem der22_11010 {d t : ℝ} (h : Gen d t) : facs
  (d : ℂ) (t : ℂ) qM1J22 * prob.value d t 1745475766136 = cmb (prob.value d t) (d : ℂ) (t : ℂ)
  (keys 25 (prodLabs pat25 yM1J22 [(fc 1, [1, 1, 0, 1, 0])])) := rowOne h chkM1J22 (n := [2, 2])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A row of the derivatives of the masters. -/
theorem der22_00221 {d t : ℝ} (h : Gen d t) : facs
  (d : ℂ) (t : ℂ) qM1J22 * prob.value d t 1745493722728 = cmb (prob.value d t) (d : ℂ) (t : ℂ)
  (keys 25 (prodLabs pat25 yM1J22 [(fc 1, [0, 0, 2, 2, 1])])) := rowOne h chkM1J22 (n := [2, 2])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A row of the derivatives of the masters. -/
theorem der30021 {d t : ℝ} (h : Gen d t) : facs (d
  : ℂ) (t : ℂ) qL1_30021 * prob.value d t 1814213072534 = cmb (prob.value d t) (d : ℂ) (t : ℂ)
  (keys 26 (prodLabs pat25 [(fc 1, [0, 3])] yL1_30021)) := rowTwo h chkL1_30021 (n := [3, 0, 0, 2,
  1]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A row of the derivatives of the masters. -/
theorem der20121 {d t : ℝ} (h : Gen d t) : facs (d
  : ℂ) (t : ℂ) qL1_20121 * prob.value d t 1814213138054 = cmb (prob.value d t) (d : ℂ) (t : ℂ)
  (keys 26 (prodLabs pat25 [(fc 1, [0, 3])] yL1_20121)) := rowTwo h chkL1_20121 (n := [2, 0, 1, 2,
  1]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetThree.Num.CtRed
