/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.IBPCertSectorSound
public import QED.Algebra.IBPCertLocal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Label-split IBP certificates with local hypotheses (layer L2)

`QED.Algebra.IBPCert.Sector.gcert_reduction` assumes the IBP relations for all index vectors
(`QED.Algebra.IBPCert.Family.IBPHolds`) and the vanishing on all scaleless sectors
(`QED.Algebra.IBPCert.Family.ZeroSectors`). For dimensionally regularized integrals each label
has its own exceptional set of `d`, so these global hypotheses are out of reach. As in
`QED.Algebra.IBPCert.ZCert.sound` (`QED/Algebra/IBPCertLocal.lean`), the checks of
`QED/Algebra/IBPCertSector.lean` are composed here under local hypotheses, with no new kernel
check:

* `QED.Algebra.IBPCert.Sector.seedList bs`: the seeds `(i, j, c)` of the blocks (`c` the packed
  index vector); the relation `(i, j)` is needed only at these seeds.
* `QED.Algebra.IBPCert.Sector.zeroLabs C P bs`: the packed labels of the groups that a seed
  assigns to no part and whose coefficient does not vanish identically (`freeLabs`). These are
  the only integrals the certificate treats as `0`; by the cover check each lies in a declared
  scaleless sector (`QED.Algebra.IBPCert.Sector.zeroLabs_sector`).

## Main statements

* `QED.Algebra.IBPCert.Sector.gcert_reduction_at`: if all checks pass, then for every family of
  values `I` satisfying the IBP relations at the seeds of `seedList bs` and vanishing at the
  labels of `zeroLabs C P bs`, at `d` with `q(d) ≠ 0`, `Σ tₗ(d) I(l) = Σ (nⱼ(d) / q(d)) I(Mⱼ)`.
* `QED.Algebra.IBPCert.Sector.seedList_lt`, `QED.Algebra.IBPCert.Sector.zeroLabs_sector`: the
  seeds have admissible indices and the zero labels lie in scaleless sectors, so the global
  hypotheses imply the local ones (`QED.Algebra.IBPCert.Sector.gcert_reduction_of_global`).
-/

@[expose] public section

namespace QED.Algebra.IBPCert.Sector

open QED.Algebra.IBPCert Finset

/-! ### The labels treated as vanishing -/

/-- The labels of the groups of a seed packed as `c` (assignment `a`) that belong to no part
`p < P` and whose coefficient `k0 + cd d` is not identically `0`. -/
noncomputable def freeLabs (C : Ctx) (P c : Nat) : List MTerm → Nat → List Nat :=
  List.rec (fun _ => []) fun g _ ih a =>
    bif (Nat.beq (Nat.mod a C.R) 0 || Nat.blt P (Nat.mod a C.R)) &&
        !(izero (g.k0 C.B C.o c) && izero g.cd) then
      Nat.sub (Nat.add c g.dl) C.off :: ih (Nat.div a C.R)
    else ih (Nat.div a C.R)

theorem freeLabs_cons (C : Ctx) (P c : ℕ) (g : MTerm) (gs : List MTerm) (a : ℕ) :
    freeLabs C P c (g :: gs) a =
      bif (Nat.beq (a % C.R) 0 || Nat.blt P (a % C.R)) &&
          !(izero (g.k0 C.B C.o c) && izero g.cd) then
        lab C c g :: freeLabs C P c gs (a / C.R)
      else freeLabs C P c gs (a / C.R) := rfl

theorem not_mem_freeLabs_nil (C : Ctx) (P c a l : ℕ) : l ∉ freeLabs C P c [] a := by
  change l ∉ ([] : List ℕ)
  simp

/-- **The cover of a seed, locally.** If `J` vanishes on the free labels, the groups assigned
to parts give the whole merged relation. -/
theorem gP_cover_at {K : Type*} [CommRing K] {C : Ctx} {P c : ℕ} (y : Poly) (d : K)
    (J : ℕ → K) : ∀ {gs : List MTerm} {a : ℕ}, (∀ l ∈ freeLabs C P c gs a, J l = 0) →
    ((gP C (fun d => decide (1 ≤ d ∧ d ≤ P)) c y gs a).map fun e => Poly.eval d e.2 * J e.1).sum =
      (gs.map fun g => Poly.eval d (Poly.mul y [g.k0 C.B C.o c, g.cd]) * J (lab C c g)).sum
  | [], _, _ => rfl
  | g :: gs, a, h => by
    rw [freeLabs_cons] at h
    by_cases hd : 1 ≤ a % C.R ∧ a % C.R ≤ P
    · have h1 : (Nat.beq (a % C.R) 0 || Nat.blt P (a % C.R)) = false := by
        rw [Bool.eq_false_iff]
        simp only [ne_eq, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq]
        omega
      rw [h1, Bool.false_and, Bool.cond_false] at h
      have hd' : decide (1 ≤ a % C.R ∧ a % C.R ≤ P) = true := decide_eq_true hd
      simp only [gP, hd', ↓reduceIte, List.map_cons, List.sum_cons, gP_cover_at y d J h]
    · have h1 : (Nat.beq (a % C.R) 0 || Nat.blt P (a % C.R)) = true := by
        simp only [Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq]; omega
      rw [h1, Bool.true_and] at h
      have hz : Poly.eval d (Poly.mul y [g.k0 C.B C.o c, g.cd]) * J (lab C c g) = 0 ∧
          ∀ l ∈ freeLabs C P c gs (a / C.R), J l = 0 := by
        cases hc : (izero (g.k0 C.B C.o c) && izero g.cd)
        · rw [hc, Bool.not_false, Bool.cond_true] at h
          exact ⟨by rw [h _ List.mem_cons_self, mul_zero],
            fun l hl => h l (List.mem_cons_of_mem _ hl)⟩
        · rw [hc, Bool.not_true, Bool.cond_false] at h
          rw [Bool.and_eq_true] at hc
          refine ⟨?_, h⟩
          rw [eq_zero_of_izero hc.1, eq_zero_of_izero hc.2]
          simp [Poly.eval_mul]
      simp only [gP, decide_eq_true_eq, hd, ↓reduceIte, List.map_cons, List.sum_cons, hz.1,
        zero_add]
      exact gP_cover_at y d J hz.2

/-- The cover check puts every free label in a listed scaleless sector. -/
theorem freeLabs_zeroLab {C : Ctx} {P mask : ℕ} {zs : List (List (ℕ × ℕ))} {c : ℕ} :
    ∀ {gs : List MTerm} {a : ℕ}, coverOk C P mask zs c gs a = true →
      ∀ l ∈ freeLabs C P c gs a, zeroLab C.B C.o zs l = true
  | [], a, _, l, hl => absurd hl (not_mem_freeLabs_nil C P c a l)
  | g :: gs, a, h, l, hl => by
    rw [coverOk_cons, Bool.and_eq_true] at h
    rw [freeLabs_cons] at hl
    have ih := freeLabs_zeroLab h.2
    cases hu : (Nat.beq (a % C.R) 0 || Nat.blt P (a % C.R))
    · rw [hu, Bool.false_and, Bool.cond_false] at hl
      exact ih l hl
    · cases hc : (izero (g.k0 C.B C.o c) && izero g.cd)
      · rw [hu, hc, Bool.true_and, Bool.not_false, Bool.cond_true] at hl
        rcases List.mem_cons.1 hl with rfl | hl
        · have h0 := h.1
          rw [hu, Bool.cond_true, hc, Bool.false_or] at h0
          exact h0
        · exact ih l hl
      · rw [hu, hc, Bool.true_and, Bool.not_true, Bool.cond_false] at hl
        exact ih l hl

/-! ### The relation of a seed, locally -/

theorem decodeVec_eq_toVec_digL (n B o c : ℕ) :
    decodeVec n B o c = toVec n (digL B o n c) := by
  funext a
  simp only [decodeVec, digit, toVec]
  rw [digL_getD B o n c a a.isLt]

/-- **The merged relation of a seed vanishes**, given the IBP relation at that seed only. -/
theorem seed_rel_at {F : Family} {C : Ctx} {Kmax Gmax : ℕ} (hmt : mtOk F C Kmax Gmax = true)
    {i j c : ℕ} (hi : i < F.nLoop) (hj : j < F.nMom) (hc : innerC C.B F.nProp c = true)
    {K : Type*} [CommRing K] (I : (Fin F.nProp → ℤ) → K → K) (d : K)
    (hI : F.IBPHoldsAt I d i j (decodeVec F.nProp C.B C.o c)) (y : Poly) :
    ((rGetL (rGetL C.mt i) j).map fun g => Poly.eval d (Poly.mul y [g.k0 C.B C.o c, g.cd]) *
      I (decodeVec F.nProp C.B C.o (lab C c g)) d).sum = 0 := by
  rw [decodeVec_eq_toVec_digL] at hI
  unfold Family.IBPHoldsAt at hI
  obtain ⟨-, hoff, -, hmg, hg⟩ := mtOk_spec hmt hi hj
  obtain ⟨hpk, hin⟩ := innerC_spec (o := C.o) hc
  set ν := digL C.B C.o F.nProp c
  have hνl : ν.length = F.nProp := digL_length _ _ _ _
  have e : ∀ g ∈ rGetL (rGetL C.mt i) j,
      Poly.eval d (Poly.mul y [g.k0 C.B C.o c, g.cd]) *
        I (decodeVec F.nProp C.B C.o (lab C c g)) d =
      Poly.eval d y * (g.coeff d (toVec F.nProp ν) *
        I (toVec F.nProp ν + toVec F.nProp g.sh) d) := by
    intro g hgm
    obtain ⟨h1, h2, h3, h4, -⟩ := hg g hgm
    obtain ⟨hp1, hp2⟩ := pack_shift (B := C.B) (o := C.o) (ν := ν) (s := g.sh)
      (by rw [hνl, h1]) hin h2
    have hlab : lab C c g = pack C.B C.o (Poly.add ν g.sh) := by
      simp only [lab]
      rw [h1] at hp1
      rw [hoff, h3, ← hpk]; omega
    rw [hνl] at hp2
    rw [hlab, decodeVec_pack hp2, toVec_polyAdd]
    have hk : (g.k0 C.B C.o c : K) + d * g.cd =
        g.coeff d (toVec F.nProp ν) := by
      have hmg' := hmg
      simp only [mergedOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmg'
      have hnu := hmg'.2 g hgm
      rw [k0_eq, MTerm.coeff]
      have : (g.nu.map fun t => t.2.2 * (((c / t.2.1 % C.B : ℕ) : ℤ) - C.o)) =
          g.nu.map fun t => t.2.2 * vecGet (toVec F.nProp ν) t.1 := by
        refine List.map_congr_left fun t ht => ?_
        rw [vecGet_toVec hνl, digL_getD _ _ _ _ _ (hnu t ht), h4 t ht]
      rw [this]; push_cast; ring
    simp only [Poly.eval_mul, Poly.eval_cons, Poly.eval_nil, mul_zero, add_zero, hk]
    ring
  rw [List.map_congr_left e, List.sum_map_mul_left,
    ← merged_sum hmg d (toVec F.nProp ν) (fun v => I v d), hI, mul_zero]

/-! ### Seeds and zero labels of a certificate -/

/-- The seeds `(i, j, c)` of the blocks, `c` the packed index vector. -/
def seedList (bs : List GBlock) : List (ℕ × ℕ × ℕ) :=
  bs.flatMap fun b => b.seeds.map fun s => (s.i, s.j, s.c)

/-- The packed labels the certificate treats as vanishing: the free labels of all seeds. -/
noncomputable def zeroLabs (C : Ctx) (P : ℕ) (bs : List GBlock) : List ℕ :=
  bs.flatMap fun b => b.seeds.flatMap fun s => freeLabs C P s.c (rGetL (rGetL C.mt s.i) s.j) s.a

theorem mem_seedList {bs : List GBlock} {b : GBlock} (hb : b ∈ bs) {s : GSeed}
    (hs : s ∈ b.seeds) : (s.i, s.j, s.c) ∈ seedList bs :=
  List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨s, hs, rfl⟩⟩

theorem mem_zeroLabs {C : Ctx} {P : ℕ} {bs : List GBlock} {b : GBlock} (hb : b ∈ bs)
    {s : GSeed} (hs : s ∈ b.seeds) {l : ℕ}
    (hl : l ∈ freeLabs C P s.c (rGetL (rGetL C.mt s.i) s.j) s.a) : l ∈ zeroLabs C P bs :=
  List.mem_flatMap.2 ⟨b, hb, List.mem_flatMap.2 ⟨s, hs, hl⟩⟩

/-- **The seeds of all parts sum to zero**, under the relations at the seeds and the vanishing
at the free labels. -/
theorem blockP_total_at {F : Family} {C : Ctx} {fac : List Poly} {qe Yb Kmax Gmax P : ℕ}
    {nf : List ℕ} {zs : List (List (ℕ × ℕ))} (hmt : mtOk F C Kmax Gmax = true)
    {K : Type*} [CommRing K] (I : (Fin F.nProp → ℤ) → K → K) (d : K) :
    ∀ bs : List GBlock, (∀ b ∈ bs, b.ok C F.nLoop F.nMom F.nProp P qe Yb nf zs = true) →
      (∀ b ∈ bs, ∀ s ∈ b.seeds, F.IBPHoldsAt I d s.i s.j (decodeVec F.nProp C.B C.o s.c)) →
      (∀ b ∈ bs, ∀ s ∈ b.seeds, ∀ l ∈ freeLabs C P s.c (rGetL (rGetL C.mt s.i) s.j) s.a,
        I (decodeVec F.nProp C.B C.o l) d = 0) →
      ∑ p ∈ range P, ((blockP C fac qe p bs).map fun e =>
        Poly.eval d e.2 * I (decodeVec F.nProp C.B C.o e.1) d).sum = 0
  | [], _, _, _ => by simp [blockP]
  | b :: bs, h, hI, hJ => by
    set f : ℕ × Poly → K := fun e => Poly.eval d e.2 * I (decodeVec F.nProp C.B C.o e.1) d
    have ih := blockP_total_at (fac := fac) hmt I d bs (fun b' hb' => h b' (by simp [hb']))
      (fun b' hb' => hI b' (by simp [hb'])) (fun b' hb' => hJ b' (by simp [hb']))
    have hs := GBlock.ok_spec (h b (by simp))
    have e : ∀ p ∈ range P, ((blockP C fac qe p (b :: bs)).map f).sum =
        (b.seeds.map fun s => ((seedP C fac qe p s).map f).sum).sum +
          ((blockP C fac qe p bs).map f).sum := by
      intro p hp
      have hp := Finset.mem_range.1 hp
      simp only [blockP, List.flatMap_cons, List.map_append, List.sum_append]
      congr 1
      cases hb : bitOf b.mask p
      · simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]
        symm
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
        obtain ⟨-, -, -, -, -, hc⟩ := GSeed.ok_spec (hs t ht)
        rw [seedP, gP_skip (y := t.mult fac qe) hp hb hc]; rfl
      · simp only [↓reduceIte, sum_flatMap']
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ih, add_zero]
    have key : ∀ l : List GSeed, (∀ s ∈ l, s.ok C F.nLoop F.nMom F.nProp P qe Yb nf zs b.mask
        = true) → (∀ s ∈ l, F.IBPHoldsAt I d s.i s.j (decodeVec F.nProp C.B C.o s.c)) →
        (∀ s ∈ l, ∀ l' ∈ freeLabs C P s.c (rGetL (rGetL C.mt s.i) s.j) s.a,
          I (decodeVec F.nProp C.B C.o l') d = 0) →
        ∑ p ∈ range P, (l.map fun s => ((seedP C fac qe p s).map f).sum).sum = 0 := by
      intro l hl hIl hJl
      induction l with
      | nil => simp
      | cons s l ihl =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib,
          ihl (fun t ht => hl t (by simp [ht])) (fun t ht => hIl t (by simp [ht]))
            (fun t ht => hJl t (by simp [ht])), add_zero]
        obtain ⟨hi, hj, hc, -, -, -⟩ := GSeed.ok_spec (hl s (by simp))
        simp only [seedP]
        rw [sum_gP_parts, gP_cover_at (s.mult fac qe) d _ (hJl s (by simp))]
        exact seed_rel_at hmt hi hj hc I d (hIl s (by simp)) _
    exact key b.seeds hs (hI b (by simp)) (hJ b (by simp))

/-! ### Soundness -/

/-- **Soundness of a label-split certificate with local hypotheses.** -/
theorem gcert_sound_at {F : Family} {C : Ctx} {fac : List Poly} {qe Yb Kmax Gmax P : ℕ}
    {nf : List ℕ} {zs : List (List (ℕ × ℕ))} {den : Poly} {T Ms : List (List ℤ × Poly)}
    {tl ml : List ℕ} {bs : List GBlock}
    (hmt : mtOk F C Kmax Gmax = true) (hf : facOk C fac qe nf = true)
    (hblk : ∀ b ∈ bs, b.ok C F.nLoop F.nMom F.nProp P qe Yb nf zs = true)
    (hcl : ∀ t ∈ T ++ Ms, inRange C.B C.o F.nProp t.1 = true)
    (htl : tl.length < P) (hml : ml.length < P)
    (hG : (bs.map fun b => b.seeds.length).sum * (Gmax * (Yb * Kmax)) +
      Poly.norm1 den * (T.map fun t => Poly.norm1 t.2).sum + (Ms.map fun t => Poly.norm1 t.2).sum
        < C.x0)
    (hpart : ∀ p < P, partOk C den (rGetL (chunks tl T) p) (rGetL (chunks ml Ms) p) bs p = true)
    {K : Type*} [Field K] (I : (Fin F.nProp → ℤ) → K → K) (d : K)
    (hI : ∀ s ∈ seedList bs, F.IBPHoldsAt I d s.1 s.2.1 (decodeVec F.nProp C.B C.o s.2.2))
    (hz : ∀ l ∈ zeroLabs C P bs, I (decodeVec F.nProp C.B C.o l) d = 0) :
    LinComb.eval (fun l => I (toVec F.nProp l) d) d
      (LinComb.smul den T ++ Ms.map fun m => (m.1, Poly.neg m.2)) = 0 := by
  have hbt := blockP_total_at (fac := fac) (P := P) hmt I d bs hblk
    (fun b hb s hs => hI (s.i, s.j, s.c) (mem_seedList hb hs))
    (fun b hb s hs l hl => hz l (mem_zeroLabs hb hs hl))
  clear hI hz
  set J : ℕ → K := fun l => I (decodeVec F.nProp C.B C.o l) d with hJdef
  have hnf : nf = fac.map Poly.norm1 := by
    simp only [facOk, Bool.and_eq_true, decide_eq_true_eq] at hf; exact hf.2
  have hdig : ∀ b ∈ bs, ∀ s ∈ b.seeds, digLe 24 qe s.e = true := fun b hb s hs =>
    (GSeed.ok_spec (GBlock.ok_spec (hblk b hb) s hs)).2.2.2.1
  -- every part vanishes over `K`
  set Tp : ℕ → List (ℕ × Poly) := fun p => tgtP C den (rGetL (chunks tl T) p) ++
    msP C (rGetL (chunks ml Ms) p) ++ blockP C fac qe p bs with hTp
  have hpk : ∀ p < P, ((Tp p).map fun e => Poly.eval d e.2 * J e.1).sum = 0 := by
    intro p hp
    refine kron_sum_eq_zero (fun _ => false) (C.x0 : ℤ) _ (Tp p) le_rfl ?_
      (fun W _ => part_sum hf hdig (hpart p hp) W) d J (fun _ h => absurd h (by simp))
    have h1 := tgtP_norm C den (rGetL (chunks tl T) p)
    have h2 := sum_chunk_le (fun t : List ℤ × Poly => Poly.norm1 t.2) tl T p
    have h3 := sum_chunk_le (fun t : List ℤ × Poly => Poly.norm1 t.2) ml Ms p
    have h4 := blockP_norm hmt hnf p bs hblk
    have h5 : ((msP C (rGetL (chunks ml Ms) p)).map fun e => Poly.norm1 e.2).sum =
        ((rGetL (chunks ml Ms) p).map fun t => Poly.norm1 t.2).sum := by
      simp [msP, Function.comp_def]
    have h6 := Nat.mul_le_mul_left (Poly.norm1 den) h2
    have hb : ((Tp p).map fun e => Poly.norm1 e.2).sum < C.x0 := by
      simp only [hTp, List.map_append, List.sum_append]
      omega
    exact_mod_cast hb
  have htot : ∑ p ∈ range P, ((Tp p).map fun e => Poly.eval d e.2 * J e.1).sum = 0 :=
    Finset.sum_eq_zero fun p hp => hpk p (Finset.mem_range.1 hp)
  simp only [hTp, List.map_append, List.sum_append, Finset.sum_add_distrib] at htot
  rw [hbt, add_zero] at htot
  have et := sum_chunks (fun e => Poly.eval d e.2 * J (pack C.B C.o e.1) *
    (-(Poly.eval d den))) tl T htl
  have em := sum_chunks (fun e => Poly.eval d e.2 * J (pack C.B C.o e.1)) ml Ms hml
  have et' : ∀ L : List (List ℤ × Poly), ((tgtP C den L).map fun e => Poly.eval d e.2 * J e.1).sum
      = (L.map fun e => Poly.eval d e.2 * J (pack C.B C.o e.1) * (-(Poly.eval d den))).sum := by
    intro L; simp only [tgtP, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    simp only [Function.comp_apply, Poly.eval_neg, Poly.eval_mul]; ring
  have em' : ∀ L : List (List ℤ × Poly), ((msP C L).map fun e => Poly.eval d e.2 * J e.1).sum
      = (L.map fun e => Poly.eval d e.2 * J (pack C.B C.o e.1)).sum := by
    intro L; simp only [msP, List.map_map]; rfl
  simp only [et', em', et, em] at htot
  rw [LinComb.eval_eq_sum, List.map_append, List.sum_append]
  have hT : (T.map fun e => Poly.eval d e.2 * J (pack C.B C.o e.1) * (-(Poly.eval d den))).sum =
      -(((LinComb.smul den T).map fun t => Poly.eval d t.2 * I (toVec F.nProp t.1) d).sum) := by
    rw [← sum_map_neg']
    simp only [LinComb.smul, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    simp only [Function.comp_apply, Poly.eval_mul, hJdef,
      decodeVec_pack (hcl e (List.mem_append_left _ he))]
    ring
  have hM : (Ms.map fun e => Poly.eval d e.2 * J (pack C.B C.o e.1)).sum =
      -(((Ms.map fun m => (m.1, Poly.neg m.2)).map
        fun t => Poly.eval d t.2 * I (toVec F.nProp t.1) d).sum) := by
    rw [← sum_map_neg']
    simp only [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    simp only [Function.comp_apply, Poly.eval_neg, hJdef,
      decodeVec_pack (hcl e (List.mem_append_right _ he))]
    ring
  rw [hT, hM] at htot
  linear_combination -htot

/-- **The reduction from a label-split certificate, with local hypotheses.** If all checks pass,
then for every family of values `I` satisfying the IBP relations at the seeds of `seedList bs`
and vanishing at the labels of `zeroLabs C P bs`, at `d` with `q(d) ≠ 0`,
`Σ tₗ(d) I(l) = Σ (nⱼ(d) / q(d)) I(Mⱼ)`. -/
theorem gcert_reduction_at {F : Family} {C : Ctx} {fac : List Poly} {qe Yb Kmax Gmax P : ℕ}
    {nf : List ℕ} {zs : List (List (ℕ × ℕ))} {den : Poly} {T Ms : List (List ℤ × Poly)}
    {tl ml : List ℕ} {bs : List GBlock}
    (hmt : mtOk F C Kmax Gmax = true) (hf : facOk C fac qe nf = true)
    (hblk : bs.all (GBlock.ok C F.nLoop F.nMom F.nProp P qe Yb nf zs) = true)
    (hcl : (T ++ Ms).all (fun t => inRange C.B C.o F.nProp t.1) = true)
    (htl : tl.length < P) (hml : ml.length < P)
    (hG : (bs.map fun b => b.seeds.length).sum * (Gmax * (Yb * Kmax)) +
      Poly.norm1 den * (T.map fun t => Poly.norm1 t.2).sum + (Ms.map fun t => Poly.norm1 t.2).sum
        < C.x0)
    (hpart : ∀ p < P, partOk C den (rGetL (chunks tl T) p) (rGetL (chunks ml Ms) p) bs p = true)
    {K : Type*} [Field K] (I : (Fin F.nProp → ℤ) → K → K) (d : K)
    (hI : ∀ s ∈ seedList bs, F.IBPHoldsAt I d s.1 s.2.1 (decodeVec F.nProp C.B C.o s.2.2))
    (hz : ∀ l ∈ zeroLabs C P bs, I (decodeVec F.nProp C.B C.o l) d = 0)
    (hq : Poly.eval d den ≠ 0) :
    (T.map fun t => Poly.eval d t.2 * I (toVec F.nProp t.1) d).sum =
      (Ms.map fun m => Poly.eval d m.2 / Poly.eval d den * I (toVec F.nProp m.1) d).sum := by
  rw [List.all_eq_true] at hblk hcl
  exact Step.reduction_combo (fun l => I (toVec F.nProp l) d) d den T Ms
    (gcert_sound_at hmt hf hblk hcl htl hml hG hpart I d hI hz) hq

/-! ### The local hypotheses from the global ones -/

/-- The seeds of checked blocks have admissible indices. -/
theorem seedList_lt {F : Family} {C : Ctx} {P qe Yb : ℕ} {nf : List ℕ}
    {zs : List (List (ℕ × ℕ))} {bs : List GBlock}
    (hblk : bs.all (GBlock.ok C F.nLoop F.nMom F.nProp P qe Yb nf zs) = true) :
    ∀ s ∈ seedList bs, s.1 < F.nLoop ∧ s.2.1 < F.nMom := by
  intro s hs
  rw [List.all_eq_true] at hblk
  obtain ⟨b, hb, hs⟩ := List.mem_flatMap.1 hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  obtain ⟨hi, hj, -⟩ := GSeed.ok_spec (GBlock.ok_spec (hblk b hb) t ht)
  exact ⟨hi, hj⟩

/-- **The zero labels lie in scaleless sectors.** For checked blocks, every label of
`zeroLabs C P bs` has `νₐ ≤ 0` on some declared scaleless sector of `F`. -/
theorem zeroLabs_sector {F : Family} {C : Ctx} {P qe Yb : ℕ} {nf : List ℕ}
    {zs : List (List (ℕ × ℕ))} {bs : List GBlock}
    (hzs : zs = F.zeroSectors.map fun S => S.map fun a => (a, C.B ^ a))
    (hblk : bs.all (GBlock.ok C F.nLoop F.nMom F.nProp P qe Yb nf zs) = true) :
    ∀ l ∈ zeroLabs C P bs, ∃ S ∈ F.zeroSectors,
      ∀ a ∈ S, vecGet (decodeVec F.nProp C.B C.o l) a ≤ 0 := by
  intro l hl
  rw [List.all_eq_true] at hblk
  obtain ⟨b, hb, hl⟩ := List.mem_flatMap.1 hl
  obtain ⟨s, hs, hl⟩ := List.mem_flatMap.1 hl
  obtain ⟨-, -, -, -, -, hc⟩ := GSeed.ok_spec (GBlock.ok_spec (hblk b hb) s hs)
  obtain ⟨S', hS', h'⟩ := zeroLab_spec (freeLabs_zeroLab hc l hl)
  rw [hzs] at hS'
  obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hS'
  refine ⟨S, hS, fun a ha => ?_⟩
  have := h' (a, C.B ^ a) (List.mem_map.2 ⟨a, ha, rfl⟩)
  simp only at this
  simp only [vecGet, decodeVec, digit]
  split_ifs <;> omega

/-- The global hypotheses give the local ones: `gcert_reduction_at` under `IBPHolds` and
`ZeroSectors` (the content of `QED.Algebra.IBPCert.Sector.gcert_reduction`). -/
theorem gcert_reduction_of_global {F : Family} {C : Ctx} {fac : List Poly}
    {qe Yb Kmax Gmax P : ℕ} {nf : List ℕ} {zs : List (List (ℕ × ℕ))} {den : Poly}
    {T Ms : List (List ℤ × Poly)} {tl ml : List ℕ} {bs : List GBlock}
    (hmt : mtOk F C Kmax Gmax = true) (hf : facOk C fac qe nf = true)
    (hzs : zs = F.zeroSectors.map fun S => S.map fun a => (a, C.B ^ a))
    (hblk : bs.all (GBlock.ok C F.nLoop F.nMom F.nProp P qe Yb nf zs) = true)
    (hcl : (T ++ Ms).all (fun t => inRange C.B C.o F.nProp t.1) = true)
    (htl : tl.length < P) (hml : ml.length < P)
    (hG : (bs.map fun b => b.seeds.length).sum * (Gmax * (Yb * Kmax)) +
      Poly.norm1 den * (T.map fun t => Poly.norm1 t.2).sum + (Ms.map fun t => Poly.norm1 t.2).sum
        < C.x0)
    (hpart : ∀ p < P, partOk C den (rGetL (chunks tl T) p) (rGetL (chunks ml Ms) p) bs p = true)
    {K : Type*} [Field K] (I : (Fin F.nProp → ℤ) → K → K) (d : K) (hI : F.IBPHolds I d)
    (hz : F.ZeroSectors I d) (hq : Poly.eval d den ≠ 0) :
    (T.map fun t => Poly.eval d t.2 * I (toVec F.nProp t.1) d).sum =
      (Ms.map fun m => Poly.eval d m.2 / Poly.eval d den * I (toVec F.nProp m.1) d).sum := by
  refine gcert_reduction_at hmt hf hblk hcl htl hml hG hpart I d (fun s hs => ?_)
    (fun l hl => ?_) hq
  · obtain ⟨hi, hj⟩ := seedList_lt hblk s hs
    exact hI.at hi hj _
  · obtain ⟨S, hS, h⟩ := zeroLabs_sector hzs hblk l hl
    exact hz S hS _ h

end QED.Algebra.IBPCert.Sector
