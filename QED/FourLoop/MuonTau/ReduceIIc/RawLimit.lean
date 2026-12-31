module

public import QED.FourLoop.MuonTau.ReduceIIc.OuterRead
public import QED.FourLoop.SetTwo.SpectraOrder

/-! The raw selection reduces to the seventeen outer panels with the full transverse insertion. -/

@[expose] public section

noncomputable section

open QED.WickModel (Params IsOnePI)
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.Graded QED.OrderNine
open QED.FourLoop.MuonTau
open QED.ChainPilot.Marked QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Mixed (Ends)
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
open Complex Filter Topology MeasureTheory

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n} {E : Ct}
variable {p' p : Vec}

/-- All counterterm entries read by a raw II(c) graph are below the installed share. -/
theorem raw_blocked (hd : Lower P H D) {N : ℕ} {e : Entry N}
    (h : e ∈ (only roster .IIc).rows N) :
    LeptonFamilies.Blocked (leptonFlavors P H) D e.row.grad leptonRep e.row.rep := by
  have hh := List.mem_filter.mp h
  have hc : IsSetIIc e.row.rep e.row.grad := (labelled N e hh.1).2.1.mpr (of_decide_eq_true hh.2)
  intro φ _ t ht
  have hl : level e.row.grad t.1 = e.row.grad ⟨t.1, ht⟩ := by simp [level, ht]
  rw [hl]
  have hs := Family.support (G := .IIc) ⟨e.irreducible, .inl hc⟩ e.degree ⟨t.1, ht⟩
  refine hd.1 _ _ (hs.resolve_right ?_)
  rintro ⟨_, hin, _⟩
  exact hc.not_openLineOnly hin.1

/-- The signed graph at its fixed-regulator limit, with the common open core. -/
theorem rowPlaced (hp : Physical P H) (hd : Lower P H D) (he : lower P E)
    (hb : band P p' p) {N : ℕ} {e : Entry N} (hem : e ∈ (only roster .IIc).rows N)
    {B : Host} (hr : Routed e B) (ht : Tidy B) (hf : Tube.First B) (t : Ends) :
    Integrable (placed P E B p' p t (deviceRead hp)) ∧
    Tendsto (fun ε => (e.sign : ℂ) * Graded.contractionValue {P with ε} (leptonFlavors P H) D
      e.row.rep e.row.grad (fun _ => p') (fun _ => p) (fun _ => p' - p)
      (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2)) (𝓝[>] 0)
      (𝓝 (zeta ^ B.s * ∫ x, placed P E B p' p t (deviceRead hp) x)) := by
  have hm := GradedProof.RPi4.le_leptonFlavors_mass P H hp.electron.first hp.electron.second hp.heavy
    (fun i => (hp.pairs i).first) (fun i => (hp.pairs i).second)
  have hg := graphRead hr (ht.fits hp.electronPhysical.toRegulated hb) hp.electronPhysical.toRegulated
    hm rfl hp.blocks (raw_blocked hd hem) t
  obtain ⟨X,hv,_⟩ := hr
  obtain ⟨hi, hval⟩ := readPlaced hp hd he hv.split hv.count ht hf t hg.1
  exact ⟨hi, hval ▸ hg.2⟩

/-- The finite vertex sum converges to the common outer panels before spectral folding. -/
theorem rawDevice (hp : Physical P H) (hd : Lower P H D) (he : lower P E)
    (hb : band P p' p) :
    (∀ N, ∀ B ∈ hostsIIc N, ∀ t, Integrable (placed P E B p' p t (deviceRead hp))) ∧
    Approaches (fun ε => familyVertex {P with ε} (leptonFlavors P H) D
      (fun C g => IsOnePI C ∧ IsSetIIc C g) 9 p' p) (substituted (deviceRead hp) hostsIIc P E p' p) := by
  have ht (N : ℕ) (B : Host) (hm : B ∈ hostsIIc N) : Tidy B :=
    of_decide_eq_true (List.all_eq_true.mp (tidyIIc N) B hm)
  have hf (N : ℕ) (B : Host) (hm : B ∈ hostsIIc N) : Tube.First B :=
    of_decide_eq_true (List.all_eq_true.mp (Tube.checkIIc N) B hm)
  have pairs (N : ℕ) (es : List (Entry N)) (bs : List Host)
      (hs : List.Forall₂ Routed es bs) (hem : ∀ e ∈ es, e ∈ (only roster .IIc).rows N)
      (hbm : ∀ B ∈ bs, B ∈ hostsIIc N) (t : Ends) :
      (∀ B ∈ bs, Integrable (placed P E B p' p t (deviceRead hp))) ∧
      Tendsto (fun ε => (es.map fun e => (e.sign : ℂ) * Graded.contractionValue {P with ε}
        (leptonFlavors P H) D e.row.rep e.row.grad (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2)).sum) (𝓝[>] 0)
        (𝓝 ((bs.map fun B => zeta ^ B.s * ∫ x, placed P E B p' p t (deviceRead hp) x).sum)) := by
    induction hs with
    | nil => exact ⟨fun _ h => (List.not_mem_nil h).elim, tendsto_const_nhds⟩
    | @cons e B es bs hr hs ih =>
      have hB := hbm B (List.mem_cons_self ..)
      have hh := rowPlaced hp hd he hb (hem e (List.mem_cons_self ..)) hr (ht N B hB) (hf N B hB) t
      obtain ⟨hi, hv⟩ := ih (fun e hm => hem e (List.mem_cons_of_mem _ hm))
        (fun B hm => hbm B (List.mem_cons_of_mem _ hm))
      refine ⟨fun B hm => ?_, ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact hh.1
        · exact hi B hm
      · simpa only [List.map_cons, List.sum_cons] using hh.2.add hv
  have hh (N : ℕ) (t : Ends) := pairs N _ _ (routedIIc N) (fun e h => h) (fun B h => h) t
  refine ⟨fun N B hm t => (hh N t).1 B hm, ?_⟩
  intro μ i j
  simp only [substituted, Matrix.of_apply]
  have hlim := Tendsto.const_mul (1 / I) (tendsto_finsetSum (Finset.range 10) fun N _ => (hh N (i,j,μ)).2)
  exact hlim.congr fun ε => (chainRows {P with ε} (leptonFlavors P H) D p' p (i,j,μ)).symm

/-- The collected panel tensor is exactly the complete twice-inserted photon line. -/
theorem rawPanels (hp : Physical P H) (hd : Lower P H D) (he : lower P E) (hb : band P p' p) :
    (∀ t i, Integrable (Panel.body P E p' p t (shapesIIc i) (chainVP P H))) ∧
    Approaches (fun ε => familyVertex {P with ε} (leptonFlavors P H) D
      (fun C g => IsOnePI C ∧ IsSetIIc C g) 9 p' p) (assembledBody shapesIIc P E p' p (chainVP P H)) := by
  obtain ⟨hi, hlim⟩ := rawDevice hp hd he hb
  have hint := checkedIIc.integrable hi
  have hbody (t : Ends) (i : Fin 17) :
      Panel.body P E p' p t (shapesIIc i) (Panel.low (deviceRead hp)) =
        Panel.body P E p' p t (shapesIIc i) (chainVP P H) := by
    funext x
    refine Finset.sum_congr rfl fun d _ => congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_)
    obtain ⟨l, hl⟩ := Photon.fed_c i j
    rw [Photon.feed_eq P p' p x j hl]
    exact deviceRead_low hp (x l) (d.2 j)
  constructor
  · intro t i
    rw [← hbody, ← (low_gives (deviceRead hp)).body_eq]
    exact integrable_finsetSum _ (fun a _ => hint t i a)
  · have he' : sorted shapesIIc both P E p' p (deviceRead hp) =
        assembledBody shapesIIc P E p' p (chainVP P H) := by
      funext μ
      ext i j
      simp only [sorted, assembledBody, Matrix.of_apply]
      refine congrArg ((1/I) * ·) (Finset.sum_congr rfl fun k _ => ?_)
      rw [← hbody, ← (low_gives (deviceRead hp)).body_eq,
        integral_finsetSum _ (fun a _ => hint (i,j,μ) k a), Finset.mul_sum]
      rfl
    rwa [checkedIIc.exact, he'] at hlim

end QED.FourLoop.MuonTau

end

end
