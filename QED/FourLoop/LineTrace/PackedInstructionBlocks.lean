/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedInstructions

/-! # The instructions as linear maps

* `insS g i`: the meaning of the instruction `i` up to the grade `g`, a linear map on the sums of
  polynomials at keys;
* `block_insS`: **the kernel functions of the instructions find these maps**. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Blk NL DL Tab TL KN)

theorem grade_le' : ∀ c < 2048, PackedTest.grade c ≤ 11 := by decide +kernel

/-- Two tests that are true. -/
theorem cif_mk {a b : Bool} (ha : a = true) (hb : b = true) : PackedTest.cif a b false = true := by
  rw [ha]
  exact hb

attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.grade
    PackedTest.bd PackedTest.offs PackedTest.high

/-! ### The maps -/

/-- **The meaning of the instructions.** -/
noncomputable def insS : Act := fun g i => Finsupp.linearCombination ℤ[X] (insT g i)

/-! ### A part of the code in the lanes -/

/-- The jobs with `D` added. -/
def sh (D : ℕ) (j : Job) : Job := (j.1, j.2 + D)

theorem cjobs_sh {a D : ℕ} {b : Bool} {l : DL} (h : DLok a l) (J : List Job) :
    cjobs (a + D) b l (J.map (sh D)) = (cjobs a b l J).map (sh D) := by
  induction l generalizing J with
  | nil => rfl
  | up d tl ih =>
    rw [cjobs, cjobs, ← ih h.2, List.map_cons, sh, show a + D + d / 2 ^ PackedTest.V = a +
        d / 2 ^ PackedTest.V + D by omega]
  | dn d tl ih =>
    obtain ⟨⟨δ, rfl, hδ⟩, h⟩ := h
    have e : δ * 2 ^ PackedTest.V / 2 ^ PackedTest.V = δ := Nat.mul_div_cancel _ (by positivity)
    rw [cjobs, cjobs, ← ih h, List.map_cons, sh, e, show a + D - δ = a - δ + D by omega]

def TabLow : Tab → Prop
  | .nil => True
  | .cons bt _ _ tl => (∃ m < 11, bt = 1 <<< m) ∧ TabLow tl

/-- `L` are digits. -/
theorem low_same {c L : ℕ} (hL : L &&& 2047 = 0) (j : ℕ) (hj : j < 11) : (c + L).testBit j =
    c.testBit j := by
  have h1 : L % 2 ^ 11 = 0 := by rw [← Nat.and_two_pow_sub_one_eq_mod]; exact hL
  have h2 : (c + L) % 2 ^ 11 = c % 2 ^ 11 := by omega
  have h3 := congrArg (fun y => y.testBit j) h2
  simpa only [Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and] using h3

theorem sjobs_sh {a c D L : ℕ} (hL : L &&& 2047 = 0) {nw b : Bool} {t : Tab} (h : TabOk a c t)
    (ht : TabLow t)
    (J : List Job) : sjobs (a + D) (c + L) nw t b (J.map (sh D)) = (sjobs a c nw t b J).map
        (sh D) := by
  induction t generalizing J b with
  | nil => rfl
  | cons bt cut new tl ih =>
    obtain ⟨⟨m, hm, rfl⟩, ht⟩ := ht
    have e : (c + L) &&& 1 <<< m = c &&& 1 <<< m := by
      rw [Nat.one_shiftLeft, Nat.and_two_pow, Nat.and_two_pow, low_same hL m hm]
    rw [sjobs, sjobs, e]
    split_ifs with h0 hn
    · rw [cjobs_sh h.2.1, ih h.2.2 ht]
    · exact ih h.2.2 ht _
    · rw [cjobs_sh (h.1 h0), ih h.2.2 ht]

theorem mjobs_sh {g gr c L : ℕ} (hL : L &&& 2047 = 0) {one : Bool} {t : Tab}
    (h : TabOk (c * 2 ^ PackedTest.E) c t)
    (ht : TabLow t) : mjobs g gr (c + L) one t = (mjobs g gr c one t).map
        (sh (L * 2 ^ PackedTest.E)) := by
  have h1 := sjobs_sh (D := L * 2 ^ PackedTest.E) hL (nw := Nat.ble (gr + 1) g) (b := true) h ht []
  rw [List.map_nil, ← Nat.add_mul] at h1
  rw [mjobs, mjobs, h1]
  split_ifs
  · rw [List.map_cons, sh, ← Nat.add_mul]
  · rfl
  · rfl

theorem tabVp_low {v ls : NL} (hl : ∀ m ∈ nlist ls, m < 11) : TabLow (tabVp v ls) := by
  induction ls with
  | nil => trivial
  | cons m tl ih => exact ⟨⟨m, hl m List.mem_cons_self, rfl⟩, ih fun m hm =>
        hl m (List.mem_cons_of_mem _ hm)⟩
theorem tabOp_low {q : ℕ} {ls : NL} (hl : ∀ m ∈ nlist ls, m < 11) : TabLow (tabOp q ls) := by
  induction ls with
  | nil => trivial
  | cons m tl ih => exact ⟨⟨m, hl m List.mem_cons_self, rfl⟩, ih fun m hm =>
        hl m (List.mem_cons_of_mem _ hm)⟩
theorem tabT_low {t : ℕ} {ls : NL} (h : fineT ls t) : TabLow (tabT ls t) := by
  rw [fineT] at h
  rw [tabT]
  split_ifs at h ⊢
  · exact tabVp_low (fine_spec h).1.lt
  · exact tabOp_low (fine_spec h).1.lt

theorem land_add {c L m : ℕ} (h : c &&& L = 0) (hm : L &&& m = 0) : (c + L) &&& m = c &&& m := by
  rw [add_of_land h, Nat.and_or_distrib_right, hm, Nat.or_zero]

theorem land_low {c L m : ℕ} (h : c &&& L = 0) (hL : L &&& 2047 = 0) (hm : m < 2 ^ 11) : (c + L) &&&
    m = c &&& m := by
  refine land_add h ?_
  rw [← Nat.and_two_pow_sub_one_of_lt_two_pow hm, Nat.and_comm m, ← Nat.and_assoc]
  exact (congrArg (· &&& m) hL).trans (Nat.zero_and m)

theorem maskT_lt {ls : NL} {t : ℕ} (ht : (1 ≤ t ∧ t ≤ 5) ∨ (8 ≤ t ∧ t < 14)) (h : fineT ls t) :
    maskT ls t < 2 ^ 11 := by
  rw [fineT] at h
  rw [maskT]
  split_ifs at h ⊢
  · exact others_lt ls
  · rw [show t - 3 = 5 + (t - 8) by omega]
    exact mask_lt (fine_spec h).1 ((fine_spec h).2 _ List.mem_cons_self)

theorem dig_add {c L q : ℕ} (h : c &&& L = 0) (hm : L &&& PackedTest.dh q 15 = 0) : PackedTest.dig q
    (c + L) = PackedTest.dig q c := by
  have e (a : ℕ) : PackedTest.dig q a = (a &&& PackedTest.dh q 15) >>> (11 + 4 * q) := by
    change a >>> (11 + 4 * q) &&& 15 = (a &&& 15 <<< (11 + 4 * q)) >>> (11 + 4 * q)
    rw [Nat.shiftRight_and_distrib, Nat.shiftLeft_shiftRight]
  rw [e, e, land_add h hm]

theorem maskI_cls {q L : ℕ} (h : L &&& (2047 + PackedTest.dh q 15) = 0) : L &&& 2047 = 0 ∧ L &&&
    PackedTest.dh q 15 = 0 := by
  have e : 2047 + PackedTest.dh q 15 = 2047 ||| PackedTest.dh q 15 := by
    rw [dh_mul, Nat.add_comm, Nat.or_comm]
    exact Nat.two_pow_add_eq_or_of_lt (show 2047 < 2 ^ 11 by norm_num) _
  rw [e] at h
  exact and_or_zero h

/-- **The jobs of a full code**, from those of the head. -/
theorem jobs_sh {g c L : ℕ} {i : PackedTest.Ins} (hi : InsOk i) (hO : HeadOk c i) (h : c &&& L = 0)
    (hm : L &&& maskI i = 0) :
    
      jobs g (c + L) i = (jobs g c i).map (sh (L * 2 ^ PackedTest.E)) ∧ kfac (c + L) i = kfac c i ∧
          HeadOk (c + L) i := by
  have hg (h1 : L &&& 2047 = 0) : PackedTest.grade (c + L) = PackedTest.grade c := by
    rw [gradeP_mod, land_add h h1, ← gradeP_mod]
  cases i with
  | one => exact ⟨by rw [jobs, jobs, hg hm]; exact mjobs_sh hm (t := .nil) trivial trivial, rfl,
        trivial⟩
  | vec v ls =>
    have h1 := (fine_spec hO.1).1.lt
    exact ⟨by rw [jobs, jobs, hg hm]; exact mjobs_sh hm (tabVp_ok hi.1 h1) (tabVp_low h1), rfl,
      hO.1, (land_low h hm (others_lt ls)).trans hO.2⟩
  | opn q ls =>
    obtain ⟨h1, h2⟩ := fine_spec hO.1
    refine ⟨?_, rfl, hO.1, (land_low h hm (mask_lt h1 (h2 _ List.mem_cons_self))).trans hO.2⟩
    rw [jobs, jobs, hg hm]
    exact mjobs_sh hm (tabOp_ok hi (mask_free h1 (h2 _ List.mem_cons_self) hO.2).1 h1.lt)
        (tabOp_low h1.lt)
  | cls q ts ls =>
    obtain ⟨h1, h2⟩ := maskI_cls hm
    have hq : 5 + q < 11 := by have := hi.1; omega
    have hb := low_same (c := c) h1 (5 + q) hq
    refine ⟨?_, by rw [kfac, kfac, hb, hg h1], fun hb' => ?_⟩
    swap
    · rw [hb] at hb'
      rw [dig_add h h2]
      refine (hO hb').imp_right fun ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, a3.trans (Nat.le_add_right _ _),
          ?_⟩
      exact (land_low h h1 (maskT_lt (hi.2 _ a1) a2)).trans a4
    rw [jobs, jobs, hb, hg h1, dig_add h h2, land_add h h1]
    split_ifs with h3 h4 h5
    · rw [List.map_singleton, sh, ← Nat.add_mul, Nat.sub_add_comm
          (QED.FourLoop.LineTrace.two_pow_le h3)]
    · rfl
    · rfl
    · have hO := (hO (by simpa using h3)).resolve_left h5
      obtain ⟨a1, a2, a3, a4⟩ := hO
      rw [Nat.sub_add_comm a3]
      exact mjobs_sh h1 (tabT_ok (hi.2 _ a1) a2 a3 a4) (tabT_low a2)
  | mon mask val dn up =>
    have hm : L &&& mask = 0 := hm
    refine ⟨?_, rfl, hO.1, fun h' => (hO.2 (by rw [← land_add h hm]; exact h')).trans
        (Nat.le_add_right _ _)⟩
    rw [jobs, jobs, land_add h hm]
    split_ifs with h3
    · rw [List.map_singleton, sh, Nat.sub_add_comm (hO.2 h3), Nat.add_mul, Nat.add_right_comm]
    · rfl

/-! ### Blocks -/

/-- The two arrays of an instruction with their factors. -/
theorem arrs_spec {N n b R p r b0 D0 x c : ℕ} {i : PackedTest.Ins} (hp : p < 2 ^ 66)
    (hr : r < 2 ^ 66)
    (hF : (facs c p r i).1 < 2 ^ 66 ∧ (facs c p r i).2 < 2 ^ 66) (hn : n ≤ N)
        (hx : x < 2 ^ (PackedTest.w * n))
    (hb : b < 30) (hd : Dig (2 ^ b0) D0 x) (h : PackedTest.roomI b R p r b0 D0 i = true)
        (ht : TopOk N n x p r c i) :
    (∀ s, Dig (cap b R) 6 (arrs N n x (facs c p r i) s)) ∧
      ∀ s a, arr a (arrs N n x (facs c p r i) s) = (sgn s * (dif p r * kfac c i)) • arr a x := by
  have h0 (h : PackedTest.room b R p r b0 D0 1 = true) (hf : facs c p r i = (p, r)) (hk : kfac c i =
      1) :
      (∀ s, Dig (cap b R) 6 (arrs N n x (facs c p r i) s)) ∧
        ∀ s a, arr a (arrs N n x (facs c p r i) s) = (sgn s * (dif p r * kfac c i)) • arr a x := by
    rw [hf, hk, mul_one]
    exact two_arrays hp hr hn hx hb hd h
  cases i with
  | cls q ts ls =>
    have h : PackedTest.room b R p r b0 D0 7 = true := h
    by_cases hc : c.testBit (5 + q) = true
    · have hf : facs c p r (.cls q ts ls) =
          (p * PackedTest.dm + r * (PackedTest.grade c - 1), r * PackedTest.dm + p *
              (PackedTest.grade c - 1)) := by rw [facs, ite_eq_left hc]
      have hk : kfac c (.cls q ts ls) = X + C (4 - ((PackedTest.grade c - 1 : ℕ) : ℤ)) := by
        rw [kfac, ite_eq_left hc]
      have hh : PackedTest.grade c - 1 ≤ 10 := by
        have := grade_le' (c &&& 2047) (Nat.and_lt_two_pow (n := 11) c (by norm_num))
        rw [← gradeP_mod] at this
        omega
      have h' : PackedTest.room b R r p b0 D0 7 = true := by
        rw [← h, PackedTest.room, PackedTest.room, show Nat.add (PackedTest.norm r)
            (PackedTest.norm p) = Nat.add (PackedTest.norm p) (PackedTest.norm r) from Nat.add_comm
            _ _,
          show Nat.lor r p = Nat.lor p r from Nat.lor_comm _ _]
      rw [hf] at hF ⊢
      rw [hk]
      have ht := upto_spec hn hx (by omega) (ht hc)
      have ht' : Dig (2 ^ 29) (5 - PackedTest.deg (r ||| p)) x := by rw [Nat.or_comm]; exact ht
      have h1 := (scale_spec hF.1 hF.2 hn hx).own hx hb hh hd h ht
      have h2 := (scale_spec hF.2 hF.1 hn hx).own hx hb hh hd h' ht'
      refine ⟨fun s => ?_, fun s a => ?_⟩
      · cases s
        · exact h2.1
        · exact h1.1
      · cases s
        · refine (h2.2 a).trans ?_
          rw [dif_neg, sgn, ite_eq_right Bool.false_ne_true, neg_one_mul, neg_mul]
        · refine (h1.2 a).trans ?_
          rw [sgn, ite_eq_left rfl, one_mul]
    · exact h0 (room_weak h) (by rw [facs, ite_eq_right hc]) (by rw [kfac, ite_eq_right hc])
  | _ => exact h0 h rfl rfl

theorem jsum_sh (J : List Job) {D e k : ℕ} (h : e + D = k) : jsum (J.map (sh D)) e = jsum J k := by
  rw [jsum, jsum, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  change Finsupp.single (e + (j.2 + D)) (sgn j.1) = _
  rw [← h, Nat.add_left_comm, Nat.add_comm]
theorem jsum_smul (J : List Job) (l : ℕ) : pv l • jsum J (key l) =
    (J.map fun j => sgn j.1 • rec1 j.2 l).sum := by
  rw [jsum, List.smul_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [Function.comp_apply, rec1, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
      mul_comm]

/-- The map on a block. -/
theorem insS_block {N g c n x : ℕ} {i : PackedTest.Ins} (hi : InsOk i) (hO : HeadOk c i)
    (hr : PackedTest.ready N (maskI i) c n x = true)
    (hx : Fits c n x) (hN : x < 2 ^ (PackedTest.w * N)) :
    insS g i (arr (c * 2 ^ PackedTest.E) x) = kfac c i • ((jobs g c i).map fun j =>
        sgn j.1 • arr j.2 x).sum := by
  have hR : Ready (maskI i) N x := by
    refine (ready_spec (c := c) (maskI_lt hi) le_rfl ?_).2
    obtain ⟨-, h2⟩ := cif_true hr
    have h3 : Nat.beq (x >>> PackedTest.len N) 0 = true := by
      rw [Nat.beq_eq, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
      right; rw [show PackedTest.len N = N * PackedTest.w from rfl, mul_comm]; exact hN
    exact cif_mk h3 h2
  have key (l : ℕ) (hc : key l &&& (c * 2 ^ PackedTest.E) = 0) (hf : key l &&&
      (maskI i * 2 ^ PackedTest.E) = 0) :
      insS g i (rec1 (c * 2 ^ PackedTest.E) l) = kfac c i • ((jobs g c i).map fun j =>
          sgn j.1 • rec1 j.2 l).sum := by
    rw [and_shift, Nat.mul_eq_zero] at hc hf
    have hc := hc.resolve_right (by positivity)
    have hf := hf.resolve_right (by positivity)
    have e1 : (key l + c * 2 ^ PackedTest.E) / 2 ^ PackedTest.E = c + key l / 2 ^ PackedTest.E := by
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.add_comm]
    have e2 : (key l + c * 2 ^ PackedTest.E) % 2 ^ PackedTest.E = key l % 2 ^ PackedTest.E :=
        Nat.add_mul_mod_self_right _ _ _
    obtain ⟨h1, h2, h3⟩ := jobs_sh (g := g) hi hO (by rw [Nat.and_comm]; exact hc) hf
    have h4 := insT_jobs (Nat.mod_lt (key l) (by positivity : 0 < 2 ^ PackedTest.E)) (g := g) hi h3
    rw [← e1, ← e2, Nat.div_add_mod', e1, e2, h1, h2] at h4
    rw [rec1, insS, Finsupp.linearCombination_single, ← h4, smul_comm]
    congr 1
    rw [jsum_sh _ (Nat.mod_add_div' (key l) (2 ^ PackedTest.E)), jsum_smul]
  rw [arr, laneSum, map_sum, sum_congr rfl fun i _ => key _ (hx.head i) (hR.free i), ← smul_sum]
  congr 1
  induction jobs g c i with
  | nil => simp
  | cons j J ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sum_add_distrib, ih, ← smul_sum]; rfl

/-- **The kernel functions of the instructions find the maps `insS`.** -/
theorem block_insS : Block insS InsOk := by
  intro N g b R i p r b0 D0 k hi hp hr hb hroom h
  obtain ⟨f, h1, h2⟩ := insA_spec hi h
  refine ⟨f, h1, fun {c n x k'} h => ?_⟩
  obtain ⟨z, h3, H⟩ := h2 p r c n x k' hp hr h
  refine ⟨_, z, h3, fun hN hx => ?_⟩
  have h4 := H.rep hx.toFits hN
  have h5 : Lanes (arrs N n x (facs c p r i)) (jobs g c i) z := h4.sum
  rw [insS_block hi H.ok H.ready hx.toFits hx.inN]
  by_cases hJ : jobs g c i = []
  · rw [hJ] at h4 h5 ⊢
    have hz : z = 0 := by simpa using h4.lt
    subst hz
    refine ⟨h4.lt, fun i => ?_, ?_⟩
    · rw [lane, digit_zero, pv_zero]; exact bdd_zero _ _
    · rw [arr, laneSum_zero, List.map_nil, List.sum_nil, smul_zero, smul_zero]
  · have hn : n ≤ N := (Nat.le_mul_of_pos_right n (List.length_pos_iff.mpr hJ)).trans hN
    obtain ⟨h6, h7⟩ := arrs_spec (c := c) hp hr (H.facs hJ) hn hx.lt hb hx.dig hroom (H.top hJ)
    refine ⟨h4.lt, h5.dig h6, ?_⟩
    rw [h5.block h7, smul_smul]
    congr 2
    exact List.map_congr_left fun j _ => by rw [← arr_up]

end QED.FourLoop.LineTrace.PackedSound
