/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.RaiseFast

/-!
# The kernel check of one label

`labK` computes the key of a label, looks it up in the tables and compares the order of the pole
with a given number. `isBigO_label` puts all checks together: for each label that passes, the
integral with numerators is `O((d - 4)^(-p))`, uniformly in the parameters.
-/

@[expose] public section

open Filter Topology Asymptotics
open QED.Algebra.CompactCert (force)
open QED.DimReg.LineCont.FacetPole QED.DimReg.LineCont.JetBound

namespace QED.DimReg.LineCont.Pack

theorem all_filter {Es Es' : List (ℕ × ℕ)} (h : Es.filter (fun e => !Nat.beq e.1 0) = Es')
    {H HK s : ℕ} {tP tQ : Tab} (hQ : tQ.all (stepQk H HK s Es' tP tQ) = true) :
    tQ.all (stepQ H HK s Es tP tQ) = true := by
  have h1 : ∀ x v, stepQ H HK s Es tP tQ x v = stepQ H HK s Es' tP tQ x v := fun x v => by
    simp only [stepQ, ← h]
    congr 1
    clear h hQ
    induction Es with
    | nil => rfl
    | cons e Es ih =>
      rw [List.all_cons, ih, List.filter_cons]
      cases he : Nat.beq e.1 0 with
      | false => simp
      | true =>
        have := Nat.eq_of_beq_eq_true he
        simp [this]
  rw [funext fun x => funext fun v => h1 x v]
  exact allQ_of hQ

/-- The digit of a row: `q` and `p` are the negative and the positive entries, `w` the loss for
each unit of a numerator power, `t` the sum of these powers, `z` the label on the face, then `2`. -/
noncomputable def digK (t : ℕ) (z : List ℕ) (ρ : List ℕ × List ℕ × ℕ) : ℕ :=
  Prod.rec (fun p qw => Prod.rec (fun q w =>
    Nat.sub (Nat.add (Nat.add (nat_lit 1) (Nat.mul t w)) (dotK q z)) (dotK p z)) qw) ρ

/-- The rows in the form for `digK`. The row of the total degree gets the digit `0`. -/
def rowPairs (N Lp : ℕ) (U : List (List ℤ)) (V : List (List ℕ × List ℕ × ℕ)) : Bool :=
  decide (V.length = U.length) && (List.zip U V).all fun x =>
    decide (x.2.1.length ≤ N + 1 ∧ x.2.2.1.length ≤ N + 1) &&
    bif FacetFamily.isDeg N Lp x.1 then
      (x.2.2.2 == 0) && (x.2.2.1 == [] && x.2.1 == List.replicate N 0 ++ [1])
    else decide ((x.2.2.2 : ℤ) = lossW N x.1) && (List.range (N + 1)).all fun i =>
      decide (x.1.getD i 0 = (x.2.1.getD i 0 : ℤ) - (x.2.2.1.getD i 0 : ℤ))

/-- The digits of all rows, packed. -/
noncomputable def codeD (t : ℕ) (z : List ℕ) (V : List (List ℕ × List ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) (nat_lit 0)
    (fun ρ _ ih => Nat.add (digK t z ρ) (Nat.mul (nat_lit 16) ih)) V

/-- **The check of a label** `l`, given by the list of its entries. -/
noncomputable def labK (gl bs : List ℕ) (V : List (List ℕ × List ℕ × ℕ)) (s : ℕ) (tP tQ : Tab)
    (p : ℕ) (l : List ℤ) : Bool :=
  let z := gl.map fun c => (l.getD c 0).toNat
  let r := l.map fun x => (-x).toNat
  Bool.rec false (Bool.rec false (force (dotK bs r) fun t => Bool.rec false (Bool.rec false
      (force (codeK bs r) fun r' => force (codeD t (z ++ [nat_lit 2]) V) fun c =>
        Bool.rec (force (Nat.add (Nat.mul r' (Nat.pow (nat_lit 2) s)) c) (leAt tQ p))
          (leAt tP p c) (Nat.beq r' (nat_lit 0)))
      (allK (fun ρ => Nat.ble (digK t (z ++ [nat_lit 2]) ρ) (nat_lit 7)) V))
      (Nat.ble t (nat_lit 7)))
    (allK (fun x => Nat.ble (nat_lit 1) x) z)) (Nat.beq l.length bs.length)

theorem codeD_eq (t : ℕ) (z : List ℕ) (V : List (List ℕ × List ℕ × ℕ)) :
    codeD t z V = enc (V.map (digK t z)) := by
  induction V with
  | nil => rfl
  | cons ρ V ih => rw [List.map_cons, enc, ← ih]; rfl

variable {N K : ℕ}

theorem digK_eq {Lp : ℕ} {U : List (List ℤ)} {V : List (List ℕ × List ℕ × ℕ)}
    (hV : rowPairs N Lp U V = true) {z : List ℕ} (hz : z.length = N) (m : Fin N → ℤ)
    (hm : ∀ i : Fin N, m i = (z.getD i 0 : ℕ)) (r : Fin K → ℕ) :
    V.map (digK (∑ c, r c) (z ++ [2])) = digs N Lp U r (full U (lossW N) r m 0) := by
  simp only [rowPairs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hV
  obtain ⟨hl, hV⟩ := hV
  refine List.ext_getElem (by simp [digs, full, hl]) fun k h1 h2 => ?_
  have hkV : k < V.length := by simpa using h1
  have hkU : k < U.length := hl ▸ hkV
  have h := hV (U[k], V[k]) (by
    rw [← List.getElem_zip (h := by simp [hkV, hkU])]
    exact List.getElem_mem _)
  simp only [digs, full, List.getElem_map, List.getElem_zipWith]
  generalize U[k] = u at h ⊢
  generalize V[k] = ρ at h ⊢
  obtain ⟨p, q, w⟩ := ρ
  dsimp only at h
  obtain ⟨⟨hp, hq⟩, h⟩ := h
  change 1 + (∑ c, r c) * w + dotK q (z ++ [2]) - dotK p (z ++ [2]) = _
  have hzi : ∀ i < N, (z ++ [2]).getD i 0 = z.getD i 0 := fun i hi =>
    List.getD_append _ _ _ _ (by omega)
  have hzN : (z ++ [2]).getD N 0 = 2 := by
    rw [List.getD_append_right _ _ _ _ (by omega)]; simp [hz]
  rw [dotK_eq p _ (N + 1) hp, dotK_eq q _ (N + 1) hq]
  cases hD : FacetFamily.isDeg N Lp u with
  | true =>
    simp only [hD, Bool.cond_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have h3 : (List.replicate N 0 ++ [1]).getD N 0 = 1 := by
      rw [List.getD_append_right _ _ _ _ (by simp)]; simp
    simp only [Finset.sum_range_succ, h3, hzN, dig, hD, Bool.cond_true, List.getD_nil, zero_mul,
      Finset.sum_const_zero]
    omega
  | false =>
    simp only [hD, Bool.cond_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at h
    obtain ⟨hw, hu⟩ := h
    have hs : slack4 N u m 0 = ((∑ i ∈ Finset.range (N + 1), p.getD i 0 * (z ++ [2]).getD i 0 : ℕ)
        : ℤ) - (∑ i ∈ Finset.range (N + 1), q.getD i 0 * (z ++ [2]).getD i 0 : ℕ) := by
      push_cast
      rw [← Finset.sum_sub_distrib, Finset.sum_range_succ, hzN, slack4,
        Finset.sum_range, hu N (by omega)]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [hzi i i.2, hu i (by omega), hm i]
        ring
      · push_cast; ring
    simp only [dig, hD, Bool.cond_false]
    rw [hs, ← hw]
    have : ((∑ c, r c : ℕ) : ℤ) * (w : ℤ) = ((∑ c, r c) * w : ℕ) := by push_cast; ring
    rw [this]
    omega

/-- **Soundness of the check of a label.** -/
theorem labK_sound {Lp : ℕ} {U : List (List ℤ)} {V : List (List ℕ × List ℕ × ℕ)}
    (hV : rowPairs N Lp U V = true) {g : Fin N → Fin K} {gl bs : List ℕ}
    (hg : gl = List.ofFn fun i => (g i : ℕ))
    (hbs : bs = (List.range K).map fun c => bif gl.contains c then 0 else 1)
    {tP tQ : Tab} {p : ℕ} {l : List ℤ} {n : Fin K → ℤ} (hn : ∀ c, n c = l.getD c 0)
    (h : labK gl bs V (4 * U.length) tP tQ p l = true) :
    (∀ i, 1 ≤ n (g i)) ∧ ∃ q ≤ p, tabQ Lp U g tP tQ (JetParams.negPart n)
      (full U (lossW N) (JetParams.negPart n) (fun i => n (g i)) 0) = some q := by
  classical
  simp only [labK, force_eq', allK_eq, leAt_eq, codeD_eq] at h
  set z := gl.map fun c => (l.getD c 0).toNat with hz
  set r := l.map fun x => (-x).toNat with hr
  cases c1 : Nat.beq l.length bs.length with
  | false => simp [c1] at h
  | true =>
  cases c2 : z.all fun x => Nat.ble 1 x with
  | false => simp [c1, c2] at h
  | true =>
  cases c3 : Nat.ble (dotK bs r) 7 with
  | false => simp [c1, c2, c3] at h
  | true =>
  cases c4 : V.all fun ρ => Nat.ble (digK (dotK bs r) (z ++ [2]) ρ) 7 with
  | false => simp [c1, c2, c3, c4] at h
  | true =>
  simp only [c1, c2, c3, c4] at h
  have hlK : l.length = K := by
    have := Nat.eq_of_beq_eq_true c1
    simpa [hbs] using this
  have hzl : z.length = N := by simp [hz, hg]
  have hzi : ∀ i : Fin N, z.getD i 0 = (n (g i)).toNat := fun i => by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [hz, hg, List.getElem_map, List.getElem_ofFn, hn]
  have hpos : ∀ i, 1 ≤ n (g i) := fun i => by
    have h1 := List.all_eq_true.1 c2 _ (List.getElem_mem (l := z) (n := i) (by omega))
    rw [Nat.ble_eq, ← List.getD_eq_getElem _ 0, hzi i] at h1
    omega
  have hoff : List.zipWith (· * ·) bs r = List.ofFn (JetParams.negPart n) := by
    refine List.ext_getElem (by simp [hbs, hr, hlK]) fun c h1 h2 => ?_
    have hcK : c < K := by simpa using h2
    have hcl : c < l.length := by omega
    have hnc : n ⟨c, hcK⟩ = l[c] := by rw [hn, List.getD_eq_getElem _ _ hcl]
    simp only [hbs, hr, List.getElem_zipWith, List.getElem_map, List.getElem_range,
      List.getElem_ofFn, JetParams.negPart, hnc]
    cases hc : gl.contains c with
    | false => simp
    | true =>
      rw [List.contains_iff_mem, hg, List.mem_ofFn] at hc
      obtain ⟨i, hi⟩ := hc
      have h3 := hpos i
      rw [show g i = ⟨c, hcK⟩ from Fin.ext hi, hnc] at h3
      simp only [Bool.cond_true, zero_mul]
      omega
  have hsum : dotK bs r = ∑ c, JetParams.negPart n c := by
    rw [dotK_eq_sum, hoff, List.sum_ofFn]
  have hdig := digK_eq (K := K) hV hzl (fun i => n (g i))
    (fun i => by rw [hzi i]; have := hpos i; omega) (JetParams.negPart n)
  rw [codeK_eq, hoff, hsum, hdig] at h
  rw [hsum] at c3 c4
  rw [Nat.ble_eq] at c3
  refine ⟨hpos, ?_⟩
  have hcond : (full U (lossW N) (JetParams.negPart n) (fun i => n (g i)) 0).length = U.length ∧
      (∀ i, JetParams.negPart n (g i) = 0) ∧ (∀ c, JetParams.negPart n c < 8) ∧
      ∀ d ∈ digs N Lp U (JetParams.negPart n)
        (full U (lossW N) (JetParams.negPart n) (fun i => n (g i)) 0), d < 8 := by
    refine ⟨by simp [full], fun i => ?_, fun c => ?_, fun d hd => ?_⟩
    · have := hpos i
      simp only [JetParams.negPart]
      omega
    · have := Finset.single_le_sum (f := JetParams.negPart n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c)
      omega
    · rw [← hdig] at hd
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hd
      have := List.all_eq_true.1 c4 ρ hρ
      rw [Nat.ble_eq] at this
      omega
  have hget : (getQ (4 * U.length) tP tQ (enc (List.ofFn (JetParams.negPart n)))
      (enc (digs N Lp U (JetParams.negPart n)
        (full U (lossW N) (JetParams.negPart n) (fun i => n (g i)) 0)))).elim false
      (fun w => Nat.ble (w % 8) p) = true := by
    rw [getQ, ← h]
    change (bif Nat.beq _ 0 then _ else _ : Option ℕ).elim _ _ = _
    cases Nat.beq (enc (List.ofFn (JetParams.negPart n))) 0 <;> rfl
  rw [tabQ, ite_eq_left hcond]
  cases hq : getQ (4 * U.length) tP tQ (enc (List.ofFn (JetParams.negPart n)))
      (enc (digs N Lp U (JetParams.negPart n)
        (full U (lossW N) (JetParams.negPart n) (fun i => n (g i)) 0))) with
  | none => rw [hq] at hget; simp at hget
  | some w =>
    rw [hq, Option.elim_some, Nat.ble_eq] at hget
    exact ⟨w % 8, hget, rfl⟩

/-- **The bound for the poles from the kernel checks.** The hypotheses `rowsOk`, `expsOk` and the
two checks of the tables belong to a sector, `labK` to a label. -/
theorem isBigO_label {X : Type*} {L : Filter X} {F : FacetFamily N}
    {A : WeightFamily.Params F L} (J : JetParams A K) {gl bs As : List ℕ} {nz : ℕ}
    {Es : List (ℕ × ℕ)} {V : List (List ℕ × List ℕ × ℕ)} {tP tQ : Tab}
    (hg : gl = List.ofFn fun i => (J.g i : ℕ))
    (hbs : bs = (List.range K).map fun c => bif gl.contains c then 0 else 1)
    (hR : rowsOk N F.Lp F.U (F.G.map Prod.fst) nz As = true)
    (hE : expsOk N F.Lp K F.U gl J.E Es = true)
    (hP : tP.all (stepP (rep 8 F.U.length) nz As tP) = true)
    (hQ : tQ.all (stepQ (rep 8 F.U.length) (rep 8 K) (4 * F.U.length) Es tP tQ) = true)
    (hV : rowPairs N F.Lp F.U V = true) {p : ℕ} {l : List ℤ} {n : Fin K → ℤ}
    (hn : ∀ c, n c = l.getD c 0) (h : labK gl bs V (4 * F.U.length) tP tQ p l = true) :
    J.jetJ n =O[L] fun x => ((A.y x - 4)⁻¹) ^ p := by
  obtain ⟨hpos, q, hq, h1⟩ := labK_sound hV hg hbs hn h
  have h2 := J.isBigO_jetJ (table_ok hR hP) (numTable_ok hg hE hQ) (lossOk_of hg hE) hpos h1
  refine h2.trans (isBigO_mono A.tendsto ?_ hq)
  filter_upwards [A.irr] with x hx h4
  exact hx 4 (by simpa using h4)

/-- **The bound for the poles from the fast checks.** All hypotheses with `= true`, and the
equations, are finite computations on the data of one sector; `h` is the check of one label. -/
theorem isBigO_of_checks {X : Type*} {L : Filter X} {F : FacetFamily N}
    {A : WeightFamily.Params F L} (J : JetParams A K) {gl bs As : List ℕ} {nz : ℕ}
    {Af : List (List ℕ)} {Es Et : List (ℕ × ℕ)} {V : List (List ℕ × List ℕ × ℕ)} {tP tQ : Tab}
    {C : Cols} {H HK s mk : ℕ} (hg : gl = List.ofFn fun i => (J.g i : ℕ))
    (hbs : bs = (List.range K).map fun c => bif gl.contains c then 0 else 1)
    (hA : F.G.map Prod.fst = Af) (hH : rep 8 F.U.length = H) (hHK : rep 8 K = HK)
    (hs : 4 * F.U.length = s) (hmk : mask F.U.length = mk) (hC : C.ok N F.Lp F.U = true)
    (hR : facesK N C.P C.M C.p C.m mk Af As = true)
    (hn : ((List.range F.U.length).all fun k =>
      !((nz >>> k) % 2 == 1) || decide ((F.U.getD k []).getD N 0 ≠ 0)) = true)
    (hE : expsK K C.P C.M C.p C.m mk gl bs J.E Es = true)
    (hf : Es.filter (fun e => !Nat.beq e.1 0) = Et)
    (hP : tP.all (stepPk H nz As tP) = true) (hQ : tQ.all (stepQk H HK s Et tP tQ) = true)
    (hV : rowPairs N F.Lp F.U V = true) {p : ℕ} {l : List ℤ} {n : Fin K → ℤ}
    (hl : ∀ c, n c = l.getD c 0) (h : labK gl bs V s tP tQ p l = true) :
    J.jetJ n =O[L] fun x => ((A.y x - 4)⁻¹) ^ p := by
  subst hA hH hHK hs hmk
  exact isBigO_label J hg hbs (rowsOk_of hC hR hn) (expsOk_of hC (by rw [hg]; simp) hbs hE)
    (allP_of hP) (all_filter hf hQ) hV hl h

end QED.DimReg.LineCont.Pack
