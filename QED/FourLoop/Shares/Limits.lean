/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.FamilyRows
public import QED.FourLoop.Shares.Existence
public import QED.FourLoop.Shares.Straight
public import QED.FourLoop.Roster.SourceTrees

/-!
# The four families as nine contour integrals each

Below the mass shell the prescription limit of each of the four families, at vanishing level two, is
the sum over its nine hosts of the contour integrals `atZero` on the unshifted contour.
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.FourLoop.Shares
open QED.ChainPilot QED.ChainPilot.Marked QED.ChainPilot.Marked.Coil
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine QED.OrderNine.Campaign.Source
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
open QED.Numerical.Level (cleared)
noncomputable section

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {H : Host} {P : Params} {D : Ct} {p' p : Momentum}
variable {b : Times H.l}

theorem line_room {C : Contraction 1 0 κ} {X : Line.Data C H} {gr : Graded.Grading κ}
    (hs : Coil.Fits P H p p b) (h : Line.Valid X gr) : Room P (h.mom p p (base b)) := by
  rintro (i|j)
  · obtain ⟨a,rfl⟩ := h.electrons.surjective i
    rw [h.mom_e]
    exact hs.electrons a
  obtain ⟨a,rfl⟩ := h.photons.surjective j
  rw [h.mom_g]
  split
  · rw [Pi.neg_apply,abs_neg]
    exact hs.photons a
  exact hs.photons a

theorem self_graph {e : Entry 1 0 6 N} (h : SelfServed e H) (ht : Tidy H) (hp : Regulated P)
    (hb : |p 0| < P.m) (hd : lower P D) (t : Ends) :
    Integrable (Coil.full P D H p p t ∘ point 0) ∧
    Tendsto (fun ε => (fermionSign e.rep:ℂ) * Graded.contractionValue {P with ε} (flavors P) D e.rep
      e.grad ![p] ![p] ![] (fun _ => t.1) (fun _ => t.2.1) ![]) (𝓝[>] 0)
      (𝓝 (atZero P D H p p t 0)) := by
  obtain ⟨X,hv,hw,hc,hi⟩ := h
  have hs := Straight.fits ht hp (p':=p) (p:=p) ⟨hb,hb⟩
  have he (ε : ℝ) (x : PowerCounting.Loops H.l) := hv.integrand hw {P with ε} D p t x
  exact custom hp (.of_one e.irreducible (by decide))
    (ninth hd e.irreducible (by decide) (by rw [e.degree]; decide) _) hv.loops
    ((fun _ => t.1,fun _ => t.2.1,![]) : Pins 1 0)
    hi.unit (hv.mom p p) (hv.conserved hc p)
    (r:=Line.offset X p p) (hv.map p p) (line_room hs hv) he (full_test hs hp D t)

theorem vertex_graph {e : Entry 1 1 7 N} (h : VertexServed e H) (ht : Tidy H) (hp : Regulated P)
    (hb : Straight.Below P p' p) (hd : lower P D) (t : Ends) :
    Integrable (Coil.full P D H p' p t ∘ point 0) ∧
    Tendsto (fun ε => (fermionSign e.rep:ℂ) * Graded.contractionValue {P with ε} (flavors P) D e.rep
      e.grad (fun _ => p') (fun _ => p) (fun _ => p'-p) (fun _ => t.1) (fun _ => t.2.1)
        (fun _ => t.2.2)) (𝓝[>] 0) (𝓝 (atZero P D H p' p t 0)) := by
  obtain ⟨X,hv,hw,hc,hi⟩ := h
  have hs := Straight.fits ht hp hb
  have he (ε : ℝ) (x : PowerCounting.Loops H.l) := hv.integrand hw {P with ε} D p' p t x
  exact custom hp (.of_one e.irreducible (by decide))
    (ninth hd e.irreducible (by decide) (by rw [e.degree]; decide) _) hv.loops (tags t)
    hi.unit (hv.mom p' p) (hv.conserved hc p' p)
    (r:=offset X p' p) (hv.map p' p) (hs.on_graph hv) he (full_test hs hp D t)

/-! ### Lists of rows and hosts -/

/-- The hosts of the rows with `N` vertices. -/
def SelfList (l : List (Entry 1 0 6 N)) (hs : List Host) :=
  List.Forall₂ (fun e H => SelfServed e H ∧ Tidy H) l hs
def VertexList (l : List (Entry 1 1 7 N)) (hs : List Host) :=
  List.Forall₂ (fun e H => VertexServed e H ∧ Tidy H) l hs

theorem SelfList.tendsto {l : List (Entry 1 0 6 N)} {hs : List Host} (h : SelfList l hs)
    (hp : Regulated P) (hb : |p 0| < P.m) (hd : lower P D) (t : Ends) :
    Tendsto (fun ε => (l.map fun e => (fermionSign e.rep:ℂ) *
      Graded.contractionValue {P with ε} (flavors P) D e.rep e.grad ![p] ![p] ![]
        (fun _ => t.1) (fun _ => t.2.1) ![]).sum) (𝓝[>] 0)
      (𝓝 ((hs.map fun H => atZero P D H p p t 0).sum)) := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (self_graph h.1 h.2 hp hb hd t).2.add ih

theorem VertexList.tendsto {l : List (Entry 1 1 7 N)} {hs : List Host} (h : VertexList l hs)
    (hp : Regulated P) (hb : Straight.Below P p' p) (hd : lower P D) (t : Ends) :
    Tendsto (fun ε => (l.map fun e => (fermionSign e.rep:ℂ) *
      Graded.contractionValue {P with ε} (flavors P) D e.rep e.grad (fun _ => p') (fun _ => p)
        (fun _ => p'-p) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2)).sum) (𝓝[>] 0)
      (𝓝 ((hs.map fun H => atZero P D H p' p t 0).sum)) := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (vertex_graph h.1 h.2 hp hb hd t).2.add ih

section Families

variable {G₀ : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 0 κ → Prop}
  {T₀ : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 0 κ → Prop}
  [∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, DecidablePred (T₀ (N:=N) (κ:=κ))]
  {G₁ : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Prop}
  {T₁ : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Prop}
  [∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, DecidablePred (T₁ (N:=N) (κ:=κ))]

theorem self_family
    (ht : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 0 κ), (G₀ C ∨ N = 1) ↔ T₀ C)
    (hr : ∀ {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction 1 0 κ), G₀ C → G₀ (relabelK π hκ C))
    (hosts : ℕ → List Host) (h1 : chosen Sigma.table T₀ 1 = [itemS073]) (hz : hosts 1 = [])
    (hl : ∀ N ∈ Finset.range 7, N ≠ 1 → SelfList (chosen Sigma.table T₀ N) (hosts N))
    (hp : Regulated P) (hd : lower P D) (hb : |p 0| < P.m)
    (hq : -(P.m+collar P)^2 < Minkowski.dot p p) (t : Ends) :
    selfAt P (cleared D 2) (withTree G₀) p t.1 t.2.1 = (1/I) *
      ∑ N ∈ Finset.range 7, ((hosts N).map fun H => atZero P (cleared D 2) H p p t 0).sum := by
  have hd' := clear_lower hd
  have hs := self_tendsto hp hd' (withTree_proper G₀).irreducible hq t.1 t.2.1
  refine tendsto_nhds_unique hs ?_
  have hsel : (withTree G₀ : Selection 1 0) = fun {N _} C _ => IsOnePI C ∧ T₀ C := by
    funext N κ C g
    exact propext (and_congr_right fun _ => ht C)
  have hinv : ∀ {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction 1 0 κ), T₀ C → T₀ (relabelK π hκ C) :=
    fun π hκ C hC => (ht _).mp (((ht C).mpr hC).imp (hr π hκ C) id)
  have he (ε : ℝ) : selfEnergySelPart {P with ε} (flavors P) (cleared D 2) (withTree G₀)
      electron 3 p t.1 t.2.1 = (1/I) * ∑ N ∈ Finset.range 7, ((chosen Sigma.table T₀ N).map
        fun e => (fermionSign e.rep:ℂ) * Graded.contractionValue {P with ε} (flavors P)
          (cleared D 2) e.rep e.grad ![p] ![p] ![] (fun _ => t.1) (fun _ => t.2.1) ![]).sum := by
    rw [hsel]
    refine congrArg ((1/I) * ·) ?_
    have hc := chosen_formula Sigma.table T₀ Sigma.complete hinv {P with ε} (flavors P)
      (cleared D 2) ![p] ![p] ![] (by simp) ![t.1] ![t.2.1] ![]
    have e1 : (![t.1] : Fin 1 → Id) = fun _ => t.1 := by ext i; fin_cases i; rfl
    have e2 : (![t.2.1] : Fin 1 → Id) = fun _ => t.2.1 := by ext i; fin_cases i; rfl
    rw [e1,e2] at hc
    refine Eq.trans ?_ hc
    rw [← e1,← e2]
    rfl
  simp only [he]
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun N hN => ?_)
  by_cases hn : N = 1
  · subst hn
    rw [h1,hz]
    have ha (ε : ℝ) : Graded.contractionValue {P with ε} (flavors P) (cleared D 2)
        itemS073.rep itemS073.grad ![p] ![p] ![] (fun _ => t.1) (fun _ => t.2.1) ![] = 0 :=
      at_cleared {P with ε} (flavors P) D itemS073.rep itemS073.grad ⟨0,by decide⟩ _ _ _ _ _ _
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ha,mul_zero,add_zero]
    exact tendsto_const_nhds
  · exact (hl N hN hn).tendsto hp hb hd' t

theorem vertex_family
    (ht : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ), (G₁ C ∨ N = 1) ↔ T₁ C)
    (hr : ∀ {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction 1 1 κ), G₁ C → G₁ (relabelK π hκ C))
    (hosts : ℕ → List Host) (h1 : chosen Gamma.table T₁ 1 = [itemG251]) (hz : hosts 1 = [])
    (hl : ∀ N ∈ Finset.range 8, N ≠ 1 → VertexList (chosen Gamma.table T₁ N) (hosts N))
    (hp : Regulated P) (hd : lower P D) (hb : |p 0| < P.m)
    (hq : Network.VertexRegion P p p) (t : Ends) :
    vertexAt P (cleared D 2) (withTree G₁) p t.2.2 t.1 t.2.1 = (1/I) *
      ∑ N ∈ Finset.range 8, ((hosts N).map fun H => atZero P (cleared D 2) H p p t 0).sum := by
  have hd' := clear_lower hd
  have hs := Network.family hp hd' (withTree G₁) (K:=7) (by decide)
    (fun C g _ h => (withTree_proper G₁).irreducible C g h) hq t.2.2 t.1 t.2.1
  refine tendsto_nhds_unique hs ?_
  have hsel : (withTree G₁ : Selection 1 1) = fun {N _} C _ => IsOnePI C ∧ T₁ C := by
    funext N κ C g
    exact propext (and_congr_right fun _ => ht C)
  have hinv : ∀ {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction 1 1 κ), T₁ C → T₁ (relabelK π hκ C) :=
    fun π hκ C hC => (ht _).mp (((ht C).mpr hC).imp (hr π hκ C) id)
  have he (ε : ℝ) : familyVertex {P with ε} (flavors P) (cleared D 2) (withTree G₁)
      7 p p t.2.2 t.1 t.2.1 = (1/I) * ∑ N ∈ Finset.range 8, ((chosen Gamma.table T₁ N).map
        fun e => (fermionSign e.rep:ℂ) * Graded.contractionValue {P with ε} (flavors P)
          (cleared D 2) e.rep e.grad (fun _ => p) (fun _ => p) (fun _ => p-p)
            (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2)).sum := by
    rw [hsel]
    exact congrArg ((1/I) * ·) (chosen_formula Gamma.table T₁ Gamma.complete hinv {P with ε}
      (flavors P) (cleared D 2) _ _ _ (by simp) _ _ _)
  refine Tendsto.congr (fun ε => (he ε).symm) ?_
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun N hN => ?_)
  by_cases hn : N = 1
  · subst hn
    rw [h1,hz]
    have ha (ε : ℝ) : Graded.contractionValue {P with ε} (flavors P) (cleared D 2)
        itemG251.rep itemG251.grad (fun _ => p) (fun _ => p) (fun _ => p-p)
          (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) = 0 :=
      at_cleared {P with ε} (flavors P) D itemG251.rep itemG251.grad ⟨0,by decide⟩ _ _ _ _ _ _
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ha,mul_zero,add_zero]
    exact tendsto_const_nhds
  · exact (hl N hN hn).tendsto hp ⟨hb,hb⟩ hd' t

end Families

end
end QED.FourLoop.Shares
end
