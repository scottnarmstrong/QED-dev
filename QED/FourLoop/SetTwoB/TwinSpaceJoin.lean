/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceTable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The spectral form of the regulated value of all six graphs
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.TwoLoop.UnitLGraphReduce QED.TwoLoop.UnitSCReduce QED.TwoLoop.UnitXGraph
open QED.ChainProof.SetCRegDisp QED.ChainProof.SetCUnitM
open QED.TwoLoop.UnitVPLink (photonD)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.Integration.Feynman (simplexPoint simplexSet)
namespace QED.ChainPilot.Twin.Space
noncomputable section
variable {s t a x b y : ℝ}

theorem photon_gap (ha : 0 ≤ a) (hx : 0 ≤ x) : photonD (√a) (√x) = gap a x := by
  funext s
  rw [photonD, sq_sqrt ha, sq_sqrt hx, gap]

theorem wide_pos (p : Fin 4 → ℝ) (h : ∀ i, 0 < p i) :
    0 < wide p 0 ∧ 0 < wide p 1 ∧ 0 ≤ wide p 2 ∧ 0 < wide p 3 ∧ 0 < wide p 4 :=
  ⟨h 0, h 1, le_rfl, h 2, h 3⟩

theorem full_pos (p : Fin 5 → ℝ) (h : ∀ i, 0 < p i) :
    0 < p 0 ∧ 0 < p 1 ∧ 0 ≤ p 2 ∧ 0 < p 3 ∧ 0 < p 4 :=
  ⟨h 0, h 1, (h 2).le, h 3, h 4⟩

theorem four_transfers (h : Steps) (ha : 4 ≤ a) (hx : a ≤ x) (hb : 4 ≤ b) (hy : b ≤ y)
    {G : List Term} (hG : G ⊆ ladderTerms ++ selfTerms) : Transfers wide G a x b y where
  param T hT := (h.param a x b y ha hx hb hy).1 T (List.mem_append_left _ (hG hT))
  momentum T hT := h.momentum a x b y ha hx hb hy T
    (List.mem_append_left _ (List.mem_append_left _ (hG hT)))
  exchange T hT := (h.exchange a x b y ha hx hb hy).1 T (hG hT)

theorem five_transfers (h : Steps) (ha : 4 ≤ a) (hx : a ≤ x) (hb : 4 ≤ b) (hy : b ≤ y)
    {G : List Term} (hG : G ⊆ cornerTerms ++ crossTerms) :
    Transfers (fun p : Fin 5 → ℝ => p) G a x b y where
  param T hT := (h.param a x b y ha hx hb hy).2 T (hG hT)
  momentum T hT := h.momentum a x b y ha hx hb hy T (by
    rw [List.append_assoc]
    exact List.mem_append_right _ (hG hT))
  exchange T hT := (h.exchange a x b y ha hx hb hy).2 T (hG hT)

theorem ladder_graph (h : Steps) (ha : 4 ≤ a) (hx : a ≤ x) (hb : 4 ≤ b) (hy : b ≤ y) :
    IntegrableOn (layer ladderTerms a x b y) quadrant ∧
      (∫ u in simplexSet 3, Frame.ladder true b y (gap a x) (simplexPoint u) =
        (∫ z in quadrant, layer ladderTerms a x b y z) / 4) ∧
      ∫ u in simplexSet 3, Frame.ladder false a x (gap b y) (simplexPoint u) =
        (∫ z in quadrant, layer ladderTerms a x b y z) / 4 := by
  have ht := four_transfers h ha hx hb hy (List.subset_append_left ladderTerms selfTerms)
  have hc (p : Fin 4 → ℝ) (hp : ∀ i, 0 < p i) :
      4 * (coreL p * exp (-Frame.eL p) * pairDrop a x b y (wide p)) =
        symbol ladderTerms (wide p) * exp (-energy (wide p)) * pairDrop a x b y (wide p) := by
    rw [← (h.traceL p hp).2, ← (h.traceL p hp).1]
    ring
  have hg (H : (Fin 4 → ℝ) → ℝ) (hH) := graph (n := 3) (H := H) h.moments h.radial h.polar
    (G := ladderTerms) (by decide) wide_pos hc hH (lift_int ht) rfl ht (by norm_num)
  have h₁ := hg _ fun w hw =>
    h.rayL true a x b y w (by linarith) (by linarith) (by linarith) (by linarith) hw
  have h₂ := hg _ fun w hw =>
    h.rayL false b y a x w (by linarith) (by linarith) (by linarith) (by linarith) hw
  exact ⟨h₁.1, h₁.2, h₂.2⟩

theorem self_graph (h : Steps) (ha : 4 ≤ a) (hx : a ≤ x) (hb : 4 ≤ b) (hy : b ≤ y) :
    IntegrableOn (layer selfTerms a x b y) quadrant ∧
      (∫ u in simplexSet 3, Frame.self true b y (gap a x) (simplexPoint u) =
        (∫ z in quadrant, layer selfTerms a x b y z) / 4) ∧
      ∫ u in simplexSet 3, Frame.self false a x (gap b y) (simplexPoint u) =
        (∫ z in quadrant, layer selfTerms a x b y z) / 4 := by
  have ht := four_transfers h ha hx hb hy (List.subset_append_right ladderTerms selfTerms)
  have hi : IntegrableOn (fun p => lift selfRaw (wide p) * pairDrop a x b y (wide p))
      (orthant 4) := by
    simp only [lift_mul]
    exact (terms_integral selfRaw _ fun T hT => (h.param a x b y ha hx hb hy).1 T
      (List.mem_append_right _ hT)).1
  have hc (p : Fin 4 → ℝ) (hp : ∀ i, 0 < p i) :
      4 * (coreS p * exp (-selfE p) * pairDrop a x b y (wide p)) =
        symbol selfRaw (wide p) * exp (-energy (wide p)) * pairDrop a x b y (wide p) := by
    rw [← (h.traceS p hp).2, ← (h.traceS p hp).1]
    ring
  have hg (H : (Fin 4 → ℝ) → ℝ) (hH) := graph (n := 3) (H := H) h.moments h.radial h.polar
    (G := selfTerms) (by decide) wide_pos hc hH hi (h.parts a x b y ha hx hb hy) ht (by norm_num)
  have h₁ := hg _ fun w hw =>
    h.rayS true a x b y w (by linarith) (by linarith) (by linarith) (by linarith) hw
  have h₂ := hg _ fun w hw =>
    h.rayS false b y a x w (by linarith) (by linarith) (by linarith) (by linarith) hw
  exact ⟨h₁.1, h₁.2, h₂.2⟩

theorem corner_graph (h : Steps) (ha : 4 ≤ a) (hx : a ≤ x) (hb : 4 ≤ b) (hy : b ≤ y) :
    IntegrableOn (layer cornerTerms a x b y) quadrant ∧
      (∫ u in simplexSet 4, Frame.corner true b y (gap a x) (simplexPoint u) =
        (∫ z in quadrant, layer cornerTerms a x b y z) / 4) ∧
      ∫ u in simplexSet 4, Frame.corner false a x (gap b y) (simplexPoint u) =
        (∫ z in quadrant, layer cornerTerms a x b y z) / 4 := by
  have ht := five_transfers h ha hx hb hy (List.subset_append_left cornerTerms crossTerms)
  have hc (p : Fin 5 → ℝ) (hp : ∀ i, 0 < p i) :
      4 * (coreC p * exp (-gCE (p 0) (p 1) (p 2) (p 3) (p 4)) * pairDrop a x b y p) =
        symbol cornerTerms p * exp (-energy p) * pairDrop a x b y p := by
    rw [← (h.traceC p hp).2, ← (h.traceC p hp).1]
    ring
  have hg (H : (Fin 5 → ℝ) → ℝ) (hH) := graph (n := 4) (H := H) h.moments h.radial h.polar
    (G := cornerTerms) (by decide) full_pos hc hH (lift_int ht) rfl ht (by norm_num)
  have h₁ := hg _ fun w hw =>
    h.rayC true a x b y w (by linarith) (by linarith) (by linarith) (by linarith) hw
  have h₂ := hg _ fun w hw =>
    h.rayC false b y a x w (by linarith) (by linarith) (by linarith) (by linarith) hw
  exact ⟨h₁.1, h₁.2, h₂.2⟩

theorem cross_graph (h : Steps) (ha : 4 ≤ a) (hx : a ≤ x) (hb : 4 ≤ b) (hy : b ≤ y) :
    IntegrableOn (layer crossTerms a x b y) quadrant ∧
      ∫ u in simplexSet 4, (Cubic.crossAt (gap b y) a (simplexPoint u) -
        Cubic.crossAt (gap b y) x (simplexPoint u)) =
        (∫ z in quadrant, layer crossTerms a x b y z) / 4 := by
  have ht := five_transfers h ha hx hb hy (List.subset_append_right cornerTerms crossTerms)
  have hc (p : Fin 5 → ℝ) (hp : ∀ i, 0 < p i) :
      4 * (coreX p * exp (-gXE (p 0) (p 1) (p 2) (p 3) (p 4)) * pairDrop a x b y p) =
        symbol crossTerms p * exp (-energy p) * pairDrop a x b y p := by
    rw [← (h.traceX p hp).2, ← (h.traceX p hp).1]
    ring
  exact graph (n := 4) (H := fun z => Cubic.crossAt (gap b y) a z - Cubic.crossAt (gap b y) x z)
    h.moments h.radial h.polar (G := crossTerms) (by decide) full_pos hc
    (fun z hz => h.rayX b y a x z (by linarith) (by linarith) (by linarith) (by linarith) hz)
    (lift_int ht) rfl ht (by norm_num)

theorem integral_four {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h k : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (hk : Integrable k μ) :
    Integrable (fun z => f z + g z + h z + k z) μ ∧ ∫ z, f z + g z + h z + k z ∂μ =
      (∫ z, f z ∂μ) + (∫ z, g z ∂μ) + (∫ z, h z ∂μ) + ∫ z, k z ∂μ := by
  have h₁ : Integrable (fun z => f z + g z) μ := hf.add hg
  have h₂ : Integrable (fun z => f z + g z + h z) μ := h₁.add hh
  exact ⟨h₂.add hk, by rw [integral_add h₂ hk, integral_add h₁ hh, integral_add hf hg]⟩

/-! ### All open graphs -/

theorem off_diagonal : ∀ᵐ z : ℝ × ℝ ∂volume.restrict quadrant, 0 < z.1 ∧ 0 < z.2 ∧ z.1 ≠ z.2 := by
  have hd : ∀ᵐ z : ℝ × ℝ, z.1 ≠ z.2 := by
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr (.of_forall fun u => ?_)
    refine (measure_mono_null (t := {u}) (fun v hv => ?_) (measure_singleton u))
    simpa [eq_comm] using hv
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi),
    ae_restrict_of_ae hd] with z hz hn
  exact ⟨hz.1, hz.2, hn⟩

/-- The open part of the regulated value. -/
theorem open_value (h : Steps) (ha : 4 ≤ a) (hx : a ≤ x) (hb : 4 ≤ b) (hy : b ≤ y) :
    IntegrableOn (fun z : ℝ × ℝ => z.1 * z.2 * openDensity z.1 z.2 *
      (gap a x z.1 * gap b y z.2)) quadrant ∧
    Ward.Host.bareValue (√b) (√y) (gap a x) = (∫ z in quadrant,
      z.1 * z.2 * openDensity z.1 z.2 * (gap a x z.1 * gap b y z.2)) / 4 := by
  obtain ⟨l₀, l₁, -⟩ := ladder_graph h ha hx hb hy
  obtain ⟨l₂, -, l₃⟩ := ladder_graph h hb hy ha hx
  obtain ⟨s₀, s₁, -⟩ := self_graph h ha hx hb hy
  obtain ⟨s₂, -, s₃⟩ := self_graph h hb hy ha hx
  obtain ⟨c₀, c₁, -⟩ := corner_graph h ha hx hb hy
  obtain ⟨c₂, -, c₃⟩ := corner_graph h hb hy ha hx
  obtain ⟨x₂, x₃⟩ := cross_graph h hb hy ha hx
  rw [quadrant_swap] at l₃ s₃ c₃ x₃
  have l₄ := quadrant_swap_int l₂
  have s₄ := quadrant_swap_int s₂
  have c₄ := quadrant_swap_int c₂
  have x₄ := quadrant_swap_int x₂
  have hc : IntegrableOn (fun z => layer cornerTerms a x b y z +
    layer cornerTerms b y a x z.swap) quadrant := c₀.add c₄
  have hl : IntegrableOn (fun z => layer ladderTerms a x b y z +
    layer ladderTerms b y a x z.swap) quadrant := l₀.add l₄
  have hs : IntegrableOn (fun z => layer selfTerms a x b y z +
    layer selfTerms b y a x z.swap) quadrant := s₀.add s₄
  have ec : ∫ z in quadrant, (layer cornerTerms a x b y z + layer cornerTerms b y a x z.swap) =
    _ := integral_add c₀ c₄
  have el : ∫ z in quadrant, (layer ladderTerms a x b y z + layer ladderTerms b y a x z.swap) =
    _ := integral_add l₀ l₄
  have es : ∫ z in quadrant, (layer selfTerms a x b y z + layer selfTerms b y a x z.swap) =
    _ := integral_add s₀ s₄
  obtain ⟨hi, ei⟩ := integral_four (x₄.const_mul 2) (hc.const_mul 2) hl (hs.const_mul 2)
  have he : ∀ᵐ z ∂volume.restrict quadrant,
      2 * layer crossTerms b y a x z.swap +
        2 * (layer cornerTerms a x b y z + layer cornerTerms b y a x z.swap) +
        (layer ladderTerms a x b y z + layer ladderTerms b y a x z.swap) +
        2 * (layer selfTerms a x b y z + layer selfTerms b y a x z.swap) =
      z.1 * z.2 * openDensity z.1 z.2 * (gap a x z.1 * gap b y z.2) := by
    filter_upwards [off_diagonal] with z hz
    rw [← levels h hz.1 hz.2.1 hz.2.2]
    simp only [layer, Prod.fst_swap, Prod.snd_swap]
    ring
  refine ⟨hi.congr he, ?_⟩
  rw [← integral_congr_ae he]
  have hb' : (√b) ^ 2 = b := sq_sqrt (by linarith)
  have hy' : (√y) ^ 2 = y := sq_sqrt (by linarith)
  have hv : Ward.Host.bareValue (√b) (√y) (gap a x) =
      (∫ u in simplexSet 3, Frame.ladder true b y (gap a x) (simplexPoint u)) +
        (∫ u in simplexSet 3, Frame.ladder false b y (gap a x) (simplexPoint u)) +
        2 * ((∫ u in simplexSet 4, Frame.corner true b y (gap a x) (simplexPoint u)) +
          (∫ u in simplexSet 4, Frame.corner false b y (gap a x) (simplexPoint u)) +
          (∫ u in simplexSet 3, Frame.self true b y (gap a x) (simplexPoint u)) +
          ∫ u in simplexSet 3, Frame.self false b y (gap a x) (simplexPoint u)) +
        2 * ∫ u in simplexSet 4, (Cubic.crossAt (gap a x) b (simplexPoint u) -
          Cubic.crossAt (gap a x) y (simplexPoint u)) := by
    simp only [Ward.Host.bareValue, Frame.openTerms, Frame.onSimplex, cross, hb', hy']
  rw [hv, l₁, l₃, c₁, c₃, s₁, s₃, x₃, ei, integral_const_mul, integral_const_mul,
    integral_const_mul, ec, el, es]
  ring

/-! ### The local terms -/

theorem product_value {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun z : ℝ × ℝ => f z.1 * g z.2) quadrant ∧
      ∫ z in quadrant, f z.1 * g z.2 = (∫ s in Ioi (0 : ℝ), f s) * ∫ t in Ioi (0 : ℝ), g t := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact ⟨hf.mul_prod hg, integral_prod_mul f g⟩

/-- The local part of the regulated value. -/
theorem local_value (h : LocalReadings) (ha : 0 < a) (hx : a ≤ x) (hb : 0 < b) (hy : b ≤ y) :
    IntegrableOn (fun z : ℝ × ℝ => z.1 * z.2 * local₂ z.1 z.2 *
      (gap a x z.1 * gap b y z.2)) quadrant ∧
    Share.correction (gap a x) (gap b y) = -(∫ z in quadrant,
      z.1 * z.2 * local₂ z.1 z.2 * (gap a x z.1 * gap b y z.2)) / 16 := by
  obtain ⟨f₀, f₁⟩ := h.charge a x ha hx
  obtain ⟨n₀, n₁⟩ := h.mass a x ha hx
  obtain ⟨m₀, m₁⟩ := h.shell a x ha hx
  obtain ⟨x₀, x₁⟩ := h.slope a x ha hx
  obtain ⟨f₂, f₃⟩ := h.charge b y hb hy
  obtain ⟨n₂, n₃⟩ := h.mass b y hb hy
  obtain ⟨m₂, m₃⟩ := h.shell b y hb hy
  obtain ⟨x₂, x₃⟩ := h.slope b y hb hy
  obtain ⟨p₀, p₁⟩ := product_value f₀ x₂
  obtain ⟨q₀, q₁⟩ := product_value x₀ f₂
  obtain ⟨u₀, u₁⟩ := product_value n₀ m₂
  obtain ⟨v₀, v₁⟩ := product_value m₀ n₂
  have he (z : ℝ × ℝ) : z.1 * z.2 * local₂ z.1 z.2 * (gap a x z.1 * gap b y z.2) =
      z.1 * locF z.1 * gap a x z.1 * (z.2 * locX z.2 * gap b y z.2) +
        z.1 * locX z.1 * gap a x z.1 * (z.2 * locF z.2 * gap b y z.2) +
        z.1 * locN z.1 * gap a x z.1 * (z.2 * locM z.2 * gap b y z.2) +
        z.1 * locM z.1 * gap a x z.1 * (z.2 * locN z.2 * gap b y z.2) := by
    rw [local₂]
    ring
  simp only [he]
  obtain ⟨hi, ei⟩ := integral_four p₀ q₀ u₀ v₀
  refine ⟨hi, ?_⟩
  rw [ei, p₁, q₁, u₁, v₁, Share.correction, Share.credit, Share.credit, f₁, n₁, m₁, x₁,
    f₃, n₃, m₃, x₃]
  ring

/-- **The regulated value of all six graphs with the local terms** as an absolutely convergent
integral of the spectral density over the two photon squares. -/
theorem box_spectral (h : Steps) (ha : 4 ≤ a) (hx : a ≤ x) (hb : 4 ≤ b) (hy : b ≤ y) :
    IntegrableOn (fun z : ℝ × ℝ => rho z.1 z.2 * (gap a x z.1 * gap b y z.2)) quadrant ∧
      Line.box a b x y =
        (∫ z in quadrant, rho z.1 z.2 * (gap a x z.1 * gap b y z.2)) / 4 := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  obtain ⟨o₀, o₁⟩ := open_value h ha hx hb hy
  obtain ⟨l₀, l₁⟩ := local_value h.locals ha' hx hb' hy
  have he (z : ℝ × ℝ) : rho z.1 z.2 * (gap a x z.1 * gap b y z.2) =
      z.1 * z.2 * openDensity z.1 z.2 * (gap a x z.1 * gap b y z.2) -
        z.1 * z.2 * local₂ z.1 z.2 * (gap a x z.1 * gap b y z.2) / 4 := by
    rw [rho]
    ring
  simp only [he]
  refine ⟨o₀.sub (l₀.div_const 4), ?_⟩
  rw [integral_sub o₀ (l₀.div_const 4), integral_div]
  rw [Line.box, Line.pair_atom ha' hx' hb' hy', Line.diff, photon_gap ha'.le hx'.le,
    Share.locus, photon_gap hb'.le hy'.le, o₁, l₁]
  ring
end
end QED.ChainPilot.Twin.Space
end
