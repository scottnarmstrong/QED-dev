/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleNum
public import QED.DimReg.PoleLabel

/-!
# Classes of faces with common tables of pole orders

`PoleClass L N A E' R` says that there are a facet family with the exponents `A` and tables of
orders for the total power of the numerators, and that the check `R p l` of the powers `l` finds an
order at most `p`. The last entry of `l` is minus the total power of the numerators.
`poleClass_of_checks` proves it from the packed checks. `Prob.isBigO_value_of_class` gives the
bound for each label of each sector whose positive powers belong to a face of the class
(`Tab.memberOk`, `labelOk`).
-/

@[expose] public section

open QED.DimReg.LineCont QED.DimReg.Sector Filter Topology Asymptotics
open QED.DimReg.LineCont.FacetPole QED.DimReg.LineCont.JetBound QED.DimReg.LineCont.Pack
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt idx)

namespace QED.DimReg.GaussCert

/-- **A class of faces**: `A` are the exponents on the face, `E'` contains the exponents with the
powers of the numerators added, and `R p l` is the check that the label `l` has the order `p`. -/
def PoleClass (L N : ℕ) (A E' : List (List ℕ)) (R : ℕ → List ℤ → Bool) : Prop :=
  ∃ (F : FacetFamily N) (T₁ : List ℤ → Option (ℕ × ℕ))
    (Q : (Fin (N + 1) → ℕ) → List ℤ → Option ℕ) (w : List ℤ → ℤ),
    F.Lp = L + 1 ∧ (∀ t ∈ F.G, t.2 = 1) ∧ F.G.map Prod.fst = A ∧ A.Nodup ∧
    (∀ v p k, T₁ v = some (p, k) →
      stepOk N F.U (FacetFamily.isDeg N F.Lp) (F.G.map Prod.fst) T₁ v p k = true) ∧
    (∀ r v p, Q r v = some p → numOk F.U w (Fin.castSucc : Fin N → _) E' T₁ Q r v p) ∧
    LossOk F.U w (Fin.castSucc : Fin N → _) E' ∧
    ∀ p l, R p l = true → (∀ i < N, 1 ≤ l.getD i 0) ∧ ∃ q ≤ p,
      Q (JetParams.negPart fun c : Fin (N + 1) => l.getD c 0)
        (full F.U w (JetParams.negPart fun c : Fin (N + 1) => l.getD c 0)
          (fun i : Fin N => l.getD i 0) 0) = some q

/-- **A class from the packed checks.** All hypotheses are finite computations on the data. -/
theorem poleClass_of_checks {L N : ℕ} (F : FacetFamily N) {A E' : List (List ℕ)}
    {gl bs As : List ℕ} {nz : ℕ} {Es Et : List (ℕ × ℕ)} {V : List (List ℕ × List ℕ × ℕ)}
    {tP tQ : LineCont.Pack.Tab} {C : Cols} {H HK s mk : ℕ} (hL : F.Lp = L + 1)
    (h1 : F.G = A.map fun a => (a, 1)) (hA : A.Nodup) (hg : gl = List.range N)
    (hbs : bs = (List.range (N + 1)).map fun c => bif gl.contains c then 0 else 1)
    (hH : rep 8 F.U.length = H) (hHK : rep 8 (N + 1) = HK)
    (hs : 4 * F.U.length = s) (hmk : mask F.U.length = mk) (hC : C.ok N F.Lp F.U = true)
    (hR : facesK N C.P C.M C.p C.m mk A As = true)
    (hn : ((List.range F.U.length).all fun k =>
      !((nz >>> k) % 2 == 1) || decide ((F.U.getD k []).getD N 0 ≠ 0)) = true)
    (hE : expsK (N + 1) C.P C.M C.p C.m mk gl bs E' Es = true)
    (hf : Es.filter (fun e => !Nat.beq e.1 0) = Et)
    (hP : tP.all (stepPk H nz As tP) = true) (hQ : tQ.all (stepQk H HK s Et tP tQ) = true)
    (hV : rowPairs N F.Lp F.U V = true) :
    PoleClass L N A E' fun p l => labK gl bs V s tP tQ p l := by
  subst hH hHK hs hmk
  have hA' : F.G.map Prod.fst = A := by rw [h1, List.map_map]; simp [Function.comp_def]
  have hg' : gl = List.ofFn fun i : Fin N => ((Fin.castSucc i : Fin (N + 1)) : ℕ) := by
    rw [hg]
    refine List.ext_getElem (by simp) fun i _ _ => by simp
  have hR' := rowsOk_of hC hR hn
  have hE' := expsOk_of hC (by rw [hg']; simp) hbs hE
  refine ⟨F, tabP N F.Lp F.U tP, tabQ F.Lp F.U Fin.castSucc tP tQ, lossW N, hL, fun t ht => ?_,
    hA', hA, hA'.symm ▸ table_ok hR' (allP_of hP), numTable_ok hg' hE' (all_filter hf hQ),
    lossOk_of hg' hE', fun p l h => ?_⟩
  · rw [h1] at ht
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 ht
    rfl
  · obtain ⟨h2, h3⟩ := labK_sound (n := fun c : Fin (N + 1) => l.getD c 0) hV hg' hbs
      (fun _ => rfl) h
    exact ⟨fun i hi => h2 ⟨i, hi⟩, h3⟩

/-- The check of a face of a sector as a member of a class. -/
def Tab.memberOk (τ : Tab) (P : Prob) (k N : ℕ) (A E' : List (List ℕ)) (gl : List ℕ) : Bool :=
  let K := (P.sec k).N + (P.sec k).M
  let B := faceD K gl τ.all
  decide (gl.length = N) && (decide gl.Nodup && (gl.all fun c => decide (c < (P.sec k).N))) &&
  (Nat.beq A.length B.length && A.all fun a => B.any fun b => b.1 == a) &&
  (B.all fun t => decide (0 ≤ t.2.1) && (decide (0 ≤ t.2.2) && decide (1 ≤ t.2.1 + t.2.2))) &&
  (τ.U.any fun p => (offL K gl p.1).all (· == 0)) &&
  τ.all.all fun t => E'.contains (gl.map (fun c => t.1.getD c 0) ++ [(offL K gl t.1).sum])

variable {P : Prob} {k N : ℕ} {τ : Tab} {A E' : List (List ℕ)} {gl : List ℕ}

theorem Tab.member_of_ok (hA : A.Nodup) (h : τ.memberOk P k N A E' gl = true) :
    τ.Member P k N A E' gl := by
  simp only [memberOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.contains_iff_mem, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, h6⟩, p, hp, h7⟩, h8⟩ := h
  refine ⟨h1, h2, h3, ?_, h6, ⟨p, hp, by simpa using h7⟩, h8⟩
  refine (List.subperm_of_subset hA fun a ha => ?_).perm_of_length_le (by
    rw [List.length_map]; exact h4.ge)
  obtain ⟨b, hb, rfl⟩ := h5 a ha
  exact List.mem_map_of_mem hb

/-- The powers of a packed label on the face `gl`, and minus the total power of the numerators. -/
def faceLabel (K : ℕ) (gl : List ℕ) (κ : ℕ) : List ℤ :=
  gl.map (fun c => (dgt κ c : ℤ) - 6) ++
    [-((((List.range K).map fun c => 6 - dgt κ c).sum : ℕ) : ℤ)]

/-- **The check of a packed label**: its sector is `k`, its powers off the face are at most `0`,
and its order in the class is at most `p`. -/
def labelOk (P : Prob) (k : ℕ) (gl : List ℕ) (R : ℕ → List ℤ → Bool) (κ p : ℕ) : Bool :=
  Nat.beq (κ / 16 ^ 9) k &&
    ((List.range ((P.sec k).N + (P.sec k).M)).all fun c => gl.contains c || Nat.ble (dgt κ c) 6) &&
    R p (faceLabel ((P.sec k).N + (P.sec k).M) gl κ)

/-- **The order of the pole of a label**, with numerators and with powers at most `0` on some of
the lines, locally uniformly in the parameter. -/
theorem Prob.isBigO_value_of_member {R : ℕ → List ℤ → Bool} (hc : PoleClass P.L N A E' R)
    (hF : ∀ d t : ℝ, Irr d → 0 < t → P.Fine d t k) (hτ : τ.fullOk P k = true)
    (hm' : τ.Member P k N A E' gl) {κ p : ℕ} (h : labelOk P k gl R κ p = true)
    {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (fun x : ℝ × ℝ => P.value x.1 x.2 κ) =O[l ×ˢ 𝓝 t₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p := by
  obtain ⟨F, T₁, Q, w, h1, h2, rfl, hA, h3, h4, h5, h6⟩ := hc
  simp only [labelOk, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, List.contains_iff_mem, Nat.ble_eq] at h
  obtain ⟨⟨hκ, h7⟩, h8⟩ := h
  obtain ⟨h9, q, hq, h10⟩ := h6 _ _ h8
  set K := (P.sec k).N + (P.sec k).M with hK
  set m : Fin (N + 1) → ℤ := fun c => (faceLabel K gl κ).getD c 0 with hmdef
  have e1 : ∀ i < N, (faceLabel K gl κ).getD i 0 = (dgt κ (gl.getD i 0) : ℤ) - 6 := by
    intro i hi'
    have h11 : i < gl.length := by rw [hm'.length]; exact hi'
    rw [faceLabel, List.getD_append _ _ _ _ (by simpa using h11),
      List.getD_eq_getElem _ _ (by simpa using h11), List.getElem_map,
      List.getD_eq_getElem _ _ h11]
  have hd := P.isBigO_val hF hτ h1 h2 hA h3 h4 h5 hm' (n := idx K κ) (m := m) (fun b hb => ?_)
    (fun b hb => ?_) (fun i b hb => ?_) ?_ h10 hl hi ht₀
  · have h12 : (fun x : ℝ × ℝ => P.value x.1 x.2 κ) = fun x => P.val x.1 x.2 k (idx K κ) :=
      funext fun x => P.value_eq hκ
    rw [h12]
    refine hd.trans (isBigO_mono (y := fun x : ℝ × ℝ => (x.1 : ℂ)) ?_ ?_ hq)
    · have h13 := (Complex.continuous_ofReal.tendsto 4).comp
        ((tendsto_fst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (l ×ˢ 𝓝 t₀) l).mono_right hl)
      rwa [Complex.ofReal_ofNat] at h13
    · filter_upwards [tendsto_fst.eventually hi] with x hx h13
      exact hx 4 (by simpa using h13)
  · obtain ⟨i, hi', hb'⟩ := List.getElem_of_mem hb
    have h11 : i < N := hm'.length ▸ hi'
    have h12 := h9 i h11
    rw [e1 i h11, List.getD_eq_getElem _ _ hi', hb'] at h12
    exact h12
  · have h12 := (h7 b b.2).resolve_left hb
    change (dgt κ b : ℤ) - 6 ≤ 0
    omega
  · change (faceLabel K gl κ).getD i 0 = _
    rw [e1 i i.2, ← hb]
    rfl
  · change (faceLabel K gl κ).getD (Fin.last N : ℕ) 0 = _
    rw [faceLabel, List.getD_append_right _ _ _ _ (by simp [hm'.length])]
    simp only [Fin.val_last, List.length_map, hm'.length, Nat.sub_self, List.getD_cons_zero,
      neg_inj, Nat.cast_inj]
    rw [← List.sum_ofFn]
    refine congrArg List.sum (List.ext_getElem (by simp [hK]) fun i h11 h12 => ?_)
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, JetParams.negPart]
    change 6 - dgt κ i = (-((dgt κ i : ℤ) - 6)).toNat
    omega

/-- The same bound from the check `Tab.memberOk`. -/
theorem Prob.isBigO_value_of_class {R : ℕ → List ℤ → Bool} (hc : PoleClass P.L N A E' R)
    (hF : ∀ d t : ℝ, Irr d → 0 < t → P.Fine d t k) (hτ : τ.fullOk P k = true)
    (hm : τ.memberOk P k N A E' gl = true) {κ p : ℕ} (h : labelOk P k gl R κ p = true)
    {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (fun x : ℝ × ℝ => P.value x.1 x.2 κ) =O[l ×ˢ 𝓝 t₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p := by
  obtain ⟨F, _, _, _, -, -, h1, hA, -⟩ := id hc
  exact P.isBigO_value_of_member hc hF hτ (Tab.member_of_ok hA hm) h hl hi ht₀

end QED.DimReg.GaussCert
end
