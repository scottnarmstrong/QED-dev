module

public import QED.FourLoop.MuonTau.ReduceIIa.BlockFubini
public import QED.FourLoop.MuonTau.ReduceIIa.RawLaw

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Complex
open QED.WickModel (Params)
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.Graded (contractionValue leptonRep)
open QED.OrderNine (Ct lower Approaches At flavors)
open QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)
open QED.ChainPilot QED.ChainPilot.Marked QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single
open QED.ChainPilot.Dispersion.Continuation (Expansion link inside)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (subQ)
open QED.ChainPilot.Mixed (Ends)
open QED.PowerCounting (Vec zeta Space CVec)
open QED.ChainPilot.Marked.Coil.Panel.Ports
open QED.ChainProof.RepsIntBB
open QED.ChainProof.SetALinkV
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QFT.Fold.Extension (height)

namespace QED.FourLoop.MuonTau

variable {n N : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
variable {p' p : Momentum}

/-- Every host in a routed list comes from a representative of that list. -/
theorem routed_mem {es : List (Entry N)} {hs : List Host} (h : List.Forall₂ Routed es hs)
    {B : Host} (hB : B ∈ hs) : ∃ e ∈ es, Routed e B := by
  induction h with
  | nil => simp at hB
  | cons a _ ih =>
    rcases List.mem_cons.mp hB with rfl | hB
    · exact ⟨_, List.mem_cons_self, a⟩
    · obtain ⟨e,he,hr⟩ := ih hB
      exact ⟨e,List.mem_cons_of_mem _ he,hr⟩

theorem row_iia {e : Entry N} (he : e ∈ (only roster .IIa).rows N) :
    FourLoop.IsSetIIa e.row.rep e.row.grad := by
  obtain ⟨hr,hj⟩ := List.mem_filter.mp he
  exact (FourLoop.labelled N e hr).1.mpr (of_decide_eq_true hj)

/-- The limits from each routed representative sum to the complete marked
family. -/
theorem block_list (hp : Physical P H) (hd : Lower P H D)
    (E : Option (Fin n) → Ct) (hE : ∀ i, lower (blockParamsIIa P H i) (E i))
    {es : List (Entry N)} {hs : List Host} (h : List.Forall₂ Routed es hs)
    (he : ∀ e ∈ es, FourLoop.IsSetIIa e.row.rep e.row.grad) (hh : ∀ B ∈ hs, B ∈ hostsIIa N)
    (hb : band P p' p) (t : Ends) :
    Tendsto (fun ε => (es.map fun e => (e.sign : ℂ) * contractionValue {P with ε} (leptonFlavors P H) D
      e.row.rep e.row.grad (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2)).sum) (𝓝[>] 0)
      (𝓝 ((hs.map fun B => zeta ^ B.s * ∫ x,
        placed P (E none) B p' p t (blockDevice P H E) x).sum)) := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    simp only [List.map_cons,List.sum_cons]
    refine (block_transfer hp hd E hE a (hh _ List.mem_cons_self) (he _ List.mem_cons_self) hb t).2.add ?_
    exact ih (fun e he' => he e (List.mem_cons_of_mem _ he'))
      (fun B hB => hh B (List.mem_cons_of_mem _ hB))

/-- The raw vertex is the sum of the integrated complete insertions, in the
original outer electron host. -/
theorem block_assembled (hp : Physical P H) (hd : Lower P H D)
    (E : Option (Fin n) → Ct) (hE : ∀ i, lower (blockParamsIIa P H i) (E i)) (hb : band P p' p) :
    (∀ N, ∀ B ∈ hostsIIa N, ∀ t, Integrable (placed P (E none) B p' p t (blockDevice P H E))) ∧
      Approaches (rawIIa P H D p' p) (substituted (blockDevice P H E) hostsIIa P (E none) p' p) := by
  have hrows (N : ℕ) : List.Forall₂ Routed ((only roster .IIa).rows N) (hostsIIa N) := routedIIa N
  constructor
  · intro N B hB t
    obtain ⟨e,he,hr⟩ := routed_mem (hrows N) hB
    exact (block_transfer hp hd E hE hr hB (row_iia he) hb t).1
  · intro μ i j
    simp only [rawIIa_rows, substituted, Matrix.of_apply]
    exact Tendsto.const_mul _ (tendsto_finsetSum _ fun N _ =>
      block_list hp hd E hE (hrows N) (fun e he => row_iia he) (fun _ h => h) hb (i,j,μ))

/-- The high polarization device is the sum of the full second-order block
polarizations, each with its own subtraction. -/
theorem high_blocks (E : Option (Fin n) → Ct) (k : CVec) (a : Mixed.Duo) :
    high (blockDevice P H E) k a = ∑ j, Tube.Second.second (blockParamsIIa P H j) (E j) 0 k a := by
  unfold high blockDevice Tube.Second.second
  exact Finset.sum_comm

/-- The sum of the block devices is analytic in the common strip. -/
theorem blocks_analytic (hp : Physical P H) (E : Option (Fin n) → Ct)
    (hE : ∀ j, lower (blockParamsIIa P H j) (E j)) (u : Space) (a : Mixed.Duo) :
    AnalyticOnNhd ℂ (fun z => high (blockDevice P H E) (mk z u) a)
      (Tube.strip (Tube.Second.threshold P)) := by
  simp only [high_blocks]
  intro z hz
  refine Finset.analyticAt_fun_sum _ (fun j _ => ?_)
  have hz' : z ∈ Tube.strip (Tube.Second.threshold (blockParamsIIa P H j)) :=
    (show |Tube.transverse z| < Tube.Second.threshold P / 2 from hz).trans_le
      (div_le_div_of_nonneg_right (block_threshold hp j) (by norm_num))
  exact (Tube.Second.boundary (block_physical hp j) (hE j) u a).1 z hz'

/-- The transverse tensor built from the scalar expansion is analytic there as well. -/
theorem link_analytic (hp : Physical P H) {f : ℂ → ℂ}
    (hf : Expansion (Tube.Second.threshold P) 1 f) (u : Space) (a : Mixed.Duo) :
    AnalyticOnNhd ℂ (fun z => link f (mk z u) a) (Tube.strip (Tube.Second.threshold P)) := by
  have ht := Tube.Second.threshold_pos hp.electronPhysicalIIa.toRegulated
  intro z hz
  have hd : AnalyticAt ℂ (fun z => dotC (mk z u) (mk z u)) z := by
    simp only [dotC_mk]
    exact (analyticAt_id.pow _).neg.add analyticAt_const
  exact (analyticAt_const.mul
    ((hf.holomorphic ht _ (inside ht hz u)).comp (f := fun z => dotC (mk z u) (mk z u)) hd)).mul
      (Photon.tensor_analytic a u z)

/-- The real section of the common strip lies in the scalar expansion domain. -/
theorem axis_invariant (hp : Physical P H) (b : ℝ)
    (hb : |b| < Tube.Second.threshold P / 2) (u : Space) :
    -(Tube.Second.threshold P ^ 2) < Minkowski.dot (PowerCounting.pack b u) (PowerCounting.pack b u) := by
  have hi := inside (Tube.Second.threshold_pos hp.electronPhysicalIIa.toRegulated) (Tube.on_real hb) u
  rw [← cv_cons, dotC_cv] at hi
  change -(Tube.Second.threshold P ^ 2) < height _ at hi
  simpa only [height, ofReal_re, ofReal_im, mul_zero, sub_zero, PowerCounting.pack] using hi

/-- The real-section tensor of a block reads its own subtracted polarization. -/
theorem block_axis_piece (hp : Physical P H) (E : Option (Fin n) → Ct)
    (hE : ∀ j, lower (blockParamsIIa P H j) (E j)) (j : Option (Fin n))
    (b : ℝ) (hb : |b| < Tube.Second.threshold P / 2) (u : Space) (a : Mixed.Duo) :
    Tube.Second.second (blockParamsIIa P H j) (E j) 0 (mk b u) a =
      I * subQ (flavors (blockParamsIIa P H j)) leptonRep P.e P.mγ P.Λ
        (Minkowski.dot (PowerCounting.pack b u) (PowerCounting.pack b u)) * Tube.tensor (mk b u) a := by
  have hb' := hb.trans_le (div_le_div_of_nonneg_right (block_threshold hp j) (by norm_num : (0:ℝ) ≤ 2))
  rw [(Tube.Second.boundary (block_physical hp j) (hE j) u a).2 b hb']
  have hs := (neg_le_neg (pow_le_pow_left₀ (Tube.Second.threshold_pos hp.electronPhysicalIIa.toRegulated).le
    (block_threshold hp j) 2)).trans_lt (axis_invariant hp b hb u)
  rw [form_pair_region (block_physical hp j)
    (Dispersion.Continuation.above (block_physical hp j).toRegulated hs)]
  cases j <;> rfl

/-- On the real section the sum of the complete tensors is the tensor of the
subtracted class sum. -/
theorem block_axis (hp : Physical P H) (E : Option (Fin n) → Ct)
    (hE : ∀ j, lower (blockParamsIIa P H j) (E j)) {f : ℂ → ℂ}
    (hmatch : ∀ s : ℝ, -(Tube.Second.threshold P ^ 2) < s →
      f s = subQ (leptonFlavors P H) leptonRep P.e P.mγ P.Λ s)
    (b : ℝ) (hb : |b| < Tube.Second.threshold P / 2) (u : Space) (a : Mixed.Duo) :
    high (blockDevice P H E) (mk b u) a = link f (mk b u) a := by
  let s := Minkowski.dot (PowerCounting.pack b u) (PowerCounting.pack b u)
  have hs := axis_invariant hp b hb u
  have hsmall := Dispersion.Continuation.above hp.electronPhysicalIIa.toRegulated hs
  calc
    high (blockDevice P H E) (mk b u) a = ∑ j, I * subQ (flavors (blockParamsIIa P H j)) leptonRep P.e P.mγ P.Λ s *
          Tube.tensor (mk b u) a :=
      (high_blocks E (mk b u) a).trans (Finset.sum_congr rfl fun j _ => block_axis_piece hp E hE j b hb u a)
    _ = I * (∑ j, subQ (flavors (blockParamsIIa P H j)) leptonRep P.e P.mγ P.Λ s) * Tube.tensor (mk b u) a := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ = link f (mk b u) a := by
      rw [← subQ_blocks hp hsmall, ← hmatch s hs, link, ← cv_cons, dotC_cv]
      rfl

/-- On the common strip the summed block device is the transverse tensor of the
analytic form factor of the full theory. -/
theorem block_link (hp : Physical P H) (E : Option (Fin n) → Ct)
    (hE : ∀ j, lower (blockParamsIIa P H j) (E j)) {f : ℂ → ℂ}
    (hf : Expansion (Tube.Second.threshold P) 1 f)
    (hmatch : ∀ s : ℝ, -(Tube.Second.threshold P ^ 2) < s →
      f s = subQ (leptonFlavors P H) leptonRep P.e P.mγ P.Λ s)
    {ζ : ℂ} (hz : ζ ∈ Tube.strip (Tube.Second.threshold P)) (u : Space) (a : Mixed.Duo) :
    high (blockDevice P H E) (mk ζ u) a = link f (mk ζ u) a :=
  Tube.Second.along hp.electronPhysicalIIa.toRegulated (blocks_analytic hp E hE u a)
    (link_analytic hp hf u a) (fun b hb => block_axis hp E hE hmatch b hb u a) hz

/-- The real analytic insertion replaces the block device in every checked
outer placement. -/
theorem block_plug (hp : Physical P H) (E : Option (Fin n) → Ct)
    (hE : ∀ j, lower (blockParamsIIa P H j) (E j)) {f : ℂ → ℂ}
    (hf : Expansion (Tube.Second.threshold P) 1 f)
    (hmatch : ∀ s : ℝ, -(Tube.Second.threshold P ^ 2) < s →
      f s = subQ (leptonFlavors P H) leptonRep P.e P.mγ P.Λ s)
    (p' p : Momentum) (t : Ends) (i : Fin 17) :
    body P (E none) p' p t (shapesIIa i) (high (blockDevice P H E)) =
      body P (E none) p' p t (shapesIIa i) (link f) := by
  funext x
  refine Finset.sum_congr rfl fun d _ => congrArg (_ * ·) (Finset.prod_congr rfl fun r _ => ?_)
  obtain ⟨j,hj⟩ := Tube.Second.entrances i r
  obtain ⟨z,u,hz,hu⟩ := Tube.Second.photon_strip hp.electronPhysicalIIa.toRegulated (x j)
  rw [Photon.feed_eq P p' p x r hj,hu]
  exact block_link hp E hE hf hmatch hz u _

/-- The raw prescribed vertex is the marked analytic operator near rest. -/
theorem raw_marked_limit (hp : Physical P H) (hd : Lower P H D)
    (E : Option (Fin n) → Ct) (hE : ∀ i, lower (blockParamsIIa P H i) (E i))
    {f : ℂ → ℂ} (hf : Expansion (Tube.Second.threshold P) 1 f)
    (hmatch : ∀ s : ℝ, -(Tube.Second.threshold P ^ 2) < s →
      f s = subQ (leptonFlavors P H) leptonRep P.e P.mγ P.Λ s) (hb : band P p' p) :
    Approaches (rawIIa P H D p' p) (Single.total P (E none) f p' p) := by
  obtain ⟨hi,hv⟩ := block_assembled hp hd E hE hb
  have hint := checkedIIa.integrable hi
  have he : substituted (blockDevice P H E) hostsIIa P (E none) p' p =
      assembledBody shapesIIa P (E none) p' p (high (blockDevice P H E)) := by
    rw [checkedIIa.exact]
    funext μ
    ext i l
    simp only [sorted, assembledBody, Matrix.of_apply]
    refine congrArg ((1 / I) * ·) (Finset.sum_congr rfl fun k _ => ?_)
    rw [← (high_gives (blockDevice P H E)).body_eq, integral_finsetSum _ (fun a _ => hint (i,l,μ) k a),
      Finset.mul_sum]
    rfl
  rw [he] at hv
  have hplug : assembledBody shapesIIa P (E none) p' p (high (blockDevice P H E)) =
      assembledBody shapesIIa P (E none) p' p (link f) := by
    unfold assembledBody
    simp only [block_plug hp E hE hf hmatch]
  rw [hplug, total_eq hp.electronPhysicalIIa.toRegulated] at hv
  exact hv

/-- Actual raw II(a) transfer estimate for the general flavour theory. -/
theorem marked_reading (hp : Physical P H) (hd : Lower P H D) {E : Ct} (hE : lower P E)
    {f : ℂ → ℂ} (hf : Expansion (Tube.Second.threshold P) 1 f)
    (hmatch : ∀ s : ℝ, -(Tube.Second.threshold P ^ 2) < s →
      f s = subQ (leptonFlavors P H) leptonRep P.e P.mγ P.Λ s) {η : ℝ} (hη : 0 < η) :
    At (fun _ _ => rawIIa P H D) (Soft.reading P (response P E f)) η P E := by
  classical
  let E' : Option (Fin n) → Ct := fun i => if i = none then E else
    ((block_physical hp i).toRegulated.lower_exists).choose
  have hE' (i : Option (Fin n)) : lower (blockParamsIIa P H i) (E' i) := by
    cases i with
    | none => simpa [E', blockParamsIIa] using hE
    | some i => simp only [E', Option.some_ne_none, ite_false]; exact ((block_physical hp _).toRegulated.lower_exists).choose_spec
  have h0 : E' none = E := by simp [E']
  apply (raw_law hp hd E).at_reading hp.electronPhysicalIIa.toRegulated _ hη
  refine Soft.near (limit hp.electronPhysicalIIa.toRegulated E (of_expansion hp.electronPhysicalIIa.toRegulated hf)) ?_
  filter_upwards [Unity.nearby hp.electronPhysicalIIa.toRegulated] with u hu
  simpa only [h0, Soft.relation] using raw_marked_limit hp hd E' hE' hf hmatch hu.1

end QED.FourLoop.MuonTau

end
end
