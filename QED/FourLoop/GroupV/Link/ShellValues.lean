/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtChargeSplit
public import QED.FourLoop.GroupV.Link.SideOrders

/-!
# The self-energy and the charge on the shell
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.SetEFixed (VertexFun)
open QED.ChainProof.SetESplit (IsChargeZero IsShellZero)
open QED.Dirac (gamma slash)
open QED.ThreeLoopD.SetDTrace (sdRestSpinSum)
open QED.TwoLoop.PauliZero (restMomentum dot_restMomentum)
open Filter Topology Set MeasureTheory

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The non-tree rows in catalogue order, retaining the key and decoration. -/
private def loopRows (vertex : Bool) (n : ℕ) : List (PlacedWord × Contacts) :=
  (List.range' 1 n).flatMap fun l =>
    (representatives vertex l).toList.flatMap fun u =>
      (contactsOfOrder u.sites.length (n - l)).map (Prod.mk u)

/-- The book lists the tree code followed by the codes of the non-tree rows. -/
private theorem book_eq (vertex : Bool) (n : ℕ) :
    codeList vertex n =
      treeCode vertex n :: (loopRows vertex n).map (fun ur => wordCode ur.1 ur.2) := by
  simp only [codeList, loopRows, List.map_flatMap, List.map_map,
    List.range'_eq_map_range, List.flatMap_map, Nat.one_add]
  rfl

/-- Every listed key and decoration satisfies the row membership condition. -/
private theorem loopRows_member {q : Projection} {n : ℕ} {ur : PlacedWord × Contacts}
    (h : ur ∈ loopRows (isVertex q) n) : IsEntry q n ur.1 ur.2 := by
  unfold loopRows at h
  obtain ⟨l, hl, h⟩ := List.mem_flatMap.mp h
  obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  have hk : u ∈ representatives (isVertex q) l := Finset.mem_toList.mp hu
  have ho : u.photonCount = l := (Finset.mem_filter.mp hk).2.1
  obtain ⟨hl₁, hl₂⟩ := List.mem_range'_1.mp hl
  subst l
  change IsEntry q n u r
  exact ⟨hl₁, by omega, hk, hr⟩

/-- Summing over a concatenated list gives the sum of its component sums. -/
private theorem sum_flatMap {A B : Type} (as : List A) (f : A → List B) (g : B → ℂ) :
    ((as.flatMap f).map g).sum = (as.map (fun a => ((f a).map g).sum)).sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        ih]

/-- Summing the scaled readings over the non-tree list gives the scaled loop term. -/
private theorem loopRows_sum (P : Params) (D : Ct) (q : Projection) (z : ℝ) (n : ℕ) :
    ((loopRows (isVertex q) n).map (fun ur => unitFactor P q n * entryValue P D q z ur.1 ur.2)).sum
        =
      unitFactor P q n * loopSum P D q z n := by
  rw [List.sum_map_mul_left]
  congr 1
  simp only [loopRows, loopSum, sum_flatMap, List.map_map, Function.comp_def, Finset.sum_map_toList]
  rw [← List.sum_toFinset (l := List.range' 1 n) _ List.nodup_range', List.toFinset_range'_1_1]

/-- Lift a permutation of codes to a permutation of entries ordered by the book. -/
private theorem match_book {v n : ℕ} {vertex : Bool} {entries : List (CatalogueEntry v)}
    (h : (entries.map CatalogueEntry.code).Perm (codeList vertex n)) :
    ∃ e es, (e :: es).Perm entries ∧ e.code = treeCode vertex n ∧
      List.Forall₂ (fun s (ur : PlacedWord × Contacts) => s.code =
          wordCode ur.1 ur.2) es (loopRows vertex n) := by
  have hp : Relation.Comp (fun cs ss => cs = ss.map CatalogueEntry.code) List.Perm
      (codeList vertex n) entries := by
    rw [List.eq_map_comp_perm]
    exact h.symm
  obtain ⟨ordered, hcode, hperm⟩ := hp
  rw [book_eq] at hcode
  cases ordered with
  | nil => simp at hcode
  | cons e es =>
    have hc := List.cons.inj hcode.symm
    refine ⟨e, es, hperm, hc.1, ?_⟩
    rw [← List.forall₂_map_right_iff, ← List.forall₂_map_left_iff, List.forall₂_eq_eq_eq]
    exact hc.2

/-- Entrywise limits for paired lists give the limit of their sums. -/
private theorem tendsto_paired_sum {A B : Type} {R : A → B → Prop}
    {f : A → ℝ → ℂ} {g : B → ℂ} {as : List A} {bs : List B}
    (hp : List.Forall₂ R as bs)
    (hl : ∀ a ∈ as, ∀ b ∈ bs, R a b → Tendsto (f a) (𝓝[>] 0) (𝓝 (g b))) :
    Tendsto (fun ε => (as.map (fun a => f a ε)).sum) (𝓝[>] 0) (𝓝 (bs.map g).sum) := by
  induction hp with
  | nil => simpa only [List.map_nil, List.sum_nil] using tendsto_const_nhds
  | @cons a b as bs hab _ ih =>
    have hhead := hl a List.mem_cons_self b List.mem_cons_self hab
    have htail := ih fun s hs t ht hst =>
      hl s (List.mem_cons_of_mem a hs) t (List.mem_cons_of_mem b ht) hst
    simpa only [List.map_cons, List.sum_cons] using hhead.add htail

/-- The matched tree and loop readings determine the limit of the catalogue sum. -/
private theorem catalogue_limit {v : ℕ} (P : Params) (D : Ct) (q : Projection) (z : ℝ) (n : ℕ)
    {entries : List (CatalogueEntry v)} {readEntry : CatalogueEntry v → ℝ → ℂ}
    (hcodes : (entries.map CatalogueEntry.code).Perm (codeList (isVertex q) n))
    (htree : ∀ e ∈ entries, e.code = treeCode (isVertex q) n →
      Tendsto (readEntry e) (𝓝[>] 0) (𝓝 (unitFactor P q n * treeValue D q z n)))
    (hloop : ∀ u r, IsEntry q n u r → ∀ e ∈ entries, e.code = wordCode u r →
      Tendsto (readEntry e) (𝓝[>] 0) (𝓝 (unitFactor P q n * entryValue P D q z u r))) :
    Tendsto (fun ε => (entries.map (fun e => readEntry e ε)).sum) (𝓝[>] 0)
      (𝓝 (unitFactor P q n * orderSum P D q z n)) := by
  obtain ⟨e, es, hperm, hcode, hpair⟩ := match_book hcodes
  have htreeLimit := htree e (hperm.subset List.mem_cons_self) hcode
  let reading (ur : PlacedWord × Contacts) := unitFactor P q n * entryValue P D q z ur.1 ur.2
  have hloopLimit := tendsto_paired_sum (f := readEntry) (g := reading) hpair
    (fun s hs ur hur hc =>
      hloop ur.1 ur.2 (loopRows_member hur) s (hperm.subset (List.mem_cons_of_mem e hs)) hc)
  rw [show ((loopRows (isVertex q) n).map reading).sum = unitFactor P q n * loopSum P D q z n
    from loopRows_sum P D q z n] at hloopLimit
  have hsum : Tendsto (fun ε => ((e :: es).map (fun s => readEntry s ε)).sum) (𝓝[>] 0)
      (𝓝 (unitFactor P q n * orderSum P D q z n)) := by
    simpa only [List.map_cons, List.sum_cons, orderSum, mul_add] using htreeLimit.add hloopLimit
  exact hsum.congr' (eventually_nhdsWithin_of_forall fun ε _ =>
    (hperm.map (fun s => readEntry s ε)).sum_eq)

/-- A matched self-energy entry has the scaled loop reading as its right-hand limit. -/
private theorem self_loop_limit (hF05 : PhysicalValueEq) (hF06 : EntrySelfEnergyEqIntegral) (hF08 :
    IntegralRotate) (hF10 : TendstoIntegralRotatedIntegrand)
    {P : Params} {D : Ct} (hp : Physical P) {n : ℕ} (hn : IsOrderFor .self n)
    {z : ℝ} (hz : IsNearShell P .self z) {u : PlacedWord} {r : Contacts} (hm : IsEntry .self n u r)
    {e : CatalogueEntry 0} (he : e ∈ selfEnergyCatalogue n) (hc : e.code = wordCode u r) :
    Tendsto (entrySelfEnergy P D e z) (𝓝[>] 0) (𝓝 (unitFactor P .self n * entryValue P D .self z u
        r)) := by
  have hq : Projection.self ≠ .pauli := by decide
  rw [← (hF05 P D hp .self n hn z hz u r hm).2]
  refine (hF10 P D hp .self n hn hq u r hm z hz).congr' (eventually_nhdsWithin_of_forall ?_)
  intro ε hε
  obtain ⟨hi, heq⟩ := hF06 P D hp n hn u r hm e he hc z hz ε hε
  exact (heq.trans (hF08 P D hp .self n hn hq u r hm z hz ε hε hi).2).symm

/-- The self-energy near the shell has the limit `ε → 0⁺` given by the sum over all entries,
through order `h`; from the statements it depends on. -/
theorem tendsto_openSelfEnergy_of : SelfEnergyCodes → OpenSelfEnergyEqSum → PhysicalValueEq →
    EntrySelfEnergyEqIntegral → IntegralRotate → TendstoIntegralRotatedIntegrand → EntryTreeCode →
        TendstoOpenSelfEnergy 3 := by
  intro hR01 hR05 hF05 hF06 hF08 hF10 hF12 P D hp n hn hn' z hz
  have hrange : IsOrderFor .self n := ⟨hn, hn'⟩
  have hsum := catalogue_limit P D .self z n (readEntry := fun e => entrySelfEnergy P D e z)
    (hR01 n hn hn')
    (fun e he hc => tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε hε =>
      ((hF12 P D hp).1 n hrange e he hc z hz ε hε).symm))
    (fun _ _ hm _ he hc => self_loop_limit hF05 hF06 hF08 hF10 hp hrange hz hm he hc)
  exact hsum.congr' (eventually_nhdsWithin_of_forall fun ε hε =>
    (hR05 P D hp n hn hn' z ε hε).symm)

/-- Temporal projection commutes with finite sums of vertex functions. -/
private theorem temporal_sum (m ε : ℝ) (ys : List (ℝ → VertexFun)) :
    chargeTrace m ys.sum ε = (ys.map (fun y => chargeTrace m y ε)).sum := by
  induction ys with
  | nil => simp [chargeTrace]
  | cons y ys ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons, ← ih]
    simp only [chargeTrace, Pi.add_apply, Matrix.mul_add, Matrix.trace_add, add_div]

/-- The charge of the vertex at rest has the limit `ε → 0⁺` given by the sum over all entries,
through order `h`; from the statements it depends on. -/
theorem tendsto_openVertex_of : VertexCodes → OpenVertexEqSum → IsChargeOfEntry → EntryTreeCode →
    TendstoOpenVertex 3 := by
  intro hR02 hR06 hEntry hF12 P D hp n hn hn'
  have hn₄ : n ≤ 4 := by omega
  have hsum := catalogue_limit P D .charge 1 n
    (readEntry := fun e => chargeTrace P.m (entryVertex P D e))
    (hR02 n hn hn₄)
    (fun e he hc => tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε hε =>
      (((hF12 P D hp).2 n hn hn₄ e he hc).1 ε hε).symm))
    (hEntry P D hp n hn hn')
  rw [hR06 P D hp n hn hn₄]
  refine hsum.congr fun ε => ?_
  rw [temporal_sum, List.map_map]
  rfl

/-- The rest spin sum annihilates the on-shell combination of self-energy form factors. -/
private theorem selfTrace_on_shell (m : ℝ) (a b : ℂ)
    (hab : a * ((-m : ℝ) : ℂ) + b * (m : ℂ) = 0) :
    restTrace (a • slash (restMomentum m) + (b * (m : ℂ)) •
      (1 : Matrix (Fin 4) (Fin 4) ℂ)) = 0 := by
  have hgamma : sdRestSpinSum * gamma 0 = sdRestSpinSum := by
    simp [sdRestSpinSum, Matrix.add_mul, QED.Dirac.gamma_zero_mul_gamma_zero, add_comm]
  have hslash : slash (restMomentum m) = ((-m : ℝ) : ℂ) • gamma 0 := by
    rw [QED.ChainProof.SetCRegDisp.slash_restMomentum, Complex.ofReal_neg, neg_smul]
  have hmul : sdRestSpinSum * (a • slash (restMomentum m) + (b * (m : ℂ)) •
      (1 : Matrix (Fin 4) (Fin 4) ℂ)) = 0 := by
    simp only [hslash, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hgamma, smul_smul,
      ← add_smul, hab, zero_smul]
  simp [restTrace, hmul]

/-- At rest, the projected limit follows from the entrywise on-shell matrix limit. -/
private theorem self_family_zero (P : Params) (D : Ct) (n : ℕ) (hp : Physical P)
    (hs : IsShellZero P.m fun ε p => Graded.selfEnergySelPart {P with ε} (flavors P) D
      (fun C _ => IsOnePI C ∧ IsOpenSelfEnergy C) electron n p) :
    Tendsto (openSelfEnergy P D n 1) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r, hr, A, B, hlim, hvalue, _⟩ := hs
  have hregion : -(P.m + r)^2 < Minkowski.dot (restMomentum P.m) (restMomentum P.m) := by
    rw [dot_restMomentum]
    nlinarith [mul_pos hp.hm hr, sq_nonneg r]
  let L : Matrix (Fin 4) (Fin 4) ℂ :=
    A (-P.m^2) • slash (restMomentum P.m) +
      (B (-P.m^2) * (P.m : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  have hrest : Tendsto (fun ε : ℝ => Graded.selfEnergySelPart {P with ε} (flavors P) D
      (fun C _ => IsOnePI C ∧ IsOpenSelfEnergy C) electron n (restMomentum P.m))
      (𝓝[>] 0) (𝓝 L) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have h := hlim (restMomentum P.m) hregion i j
    rw [dot_restMomentum] at h
    exact h
  have htrace : restTrace L = 0 := selfTrace_on_shell P.m _ _ hvalue
  have hcont : Continuous restTrace :=
    (continuous_const.matrix_mul continuous_id).matrix_trace.div_const _
  unfold openSelfEnergy
  rw [mul_one, ← htrace]
  exact (hcont.continuousAt : ContinuousAt restTrace L).tendsto.comp hrest

/-- Charge normalization gives a zero limit for the temporal reading at rest. -/
private theorem charge_family_zero (P : Params) (D : Ct) (n : ℕ) (hp : Physical P)
    (hs : IsChargeZero P.m (fun ε p μ => openVertex P D n ε p p μ)) :
    Tendsto (chargeTrace P.m (openVertex P D n)) (𝓝[>] 0) (𝓝 0) := by
  have h := QED.ChainProof.SetECtProj.chP_tendsto_of_isChargeZero hp.hm hs
  have hdiv := h.div_const (4 : ℂ)
  rw [zero_div] at hdiv
  refine hdiv.congr fun ε => ?_
  simp only [chargeTrace, QED.ChainProof.SetECtNumLink.chP, sdRestSpinSum]

/-- The physical mass and coupling make the row normalization nonzero. -/
private theorem scale_ne_zero {P : Params} (hp : Physical P) (q : Projection) (n : ℕ) :
    unitFactor P q n ≠ 0 := by
  have hm : (P.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.hm.ne'
  have he : (P.e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.he
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hx : loopFactor P ≠ 0 :=
    div_ne_zero (pow_ne_zero _ he) (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ))
  unfold unitFactor
  split <;> simp [hm, he, hx]

/-- The conditions on the counterterms say that the sums over all entries vanish, through order
`h`; from the statements it depends on. -/
theorem orderSum_eq_zero_of : ∀ h, IsShellOrder h → SelfEnergyAtShell h → TendstoOpenVertex h →
    OrderSumEqZero h := by
  intro h hb hSelf hCharge P D hp hJets n hn hn'
  have hs :
      Graded.IsOnShellSelAt P (flavors P) D (fun C _ => IsOnePI C ∧ IsOpenSelfEnergy C)
        (flavors P).openLine n ∧
      Graded.IsChargeNormalizedSelAt P (flavors P) D
        (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) (flavors P).openLine n := by
    rcases hb with rfl | rfl
    · have htwo : IsOnShellTwo P D := by simpa [ShellConditions] using hJets
      exact htwo n hn hn'
    · have hthree : IsOpenLineOnShell P D := by simpa [ShellConditions] using hJets
      exact hthree n hn hn'
  have hself := tendsto_nhds_unique (hSelf P D hp n hn hn') (self_family_zero P D n hp hs.1)
  have hcharge := tendsto_nhds_unique (hCharge P D hp n hn hn') (charge_family_zero P D n hp hs.2)
  exact ⟨(mul_eq_zero.mp hself).resolve_left (scale_ne_zero hp .self n),
    (mul_eq_zero.mp hcharge).resolve_left (scale_ne_zero hp .charge n)⟩

end

end QED.FourLoop.GroupV.Link
