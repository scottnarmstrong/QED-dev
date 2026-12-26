/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedEntry

/-!
# Map each signed, ordered family list into the marked integral formula
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

open OrderNine.Campaign QED.TwoLoop Complex QED.Dirac

def Pack (j : Job) (es : List (Entry N)) (hs : List Host) : Prop :=
  List.Forall₂ Routed (es.filter (fun r => decide (r.job = j))) hs

private theorem concat {es es' : List (Entry N)} {hs hs' : List Host}
    (p : List.Forall₂ Routed es hs) (q : List.Forall₂ Routed es' hs') :
    List.Forall₂ Routed (es ++ es') (hs ++ hs') := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h ih

theorem Pack.append {j : Job} {es es' : List (Entry N)} {hs hs' : List Host}
    (p : Pack j es hs) (q : Pack j es' hs') : Pack j (es ++ es') (hs ++ hs') := by
  unfold Pack
  rw [List.filter_append]
  exact concat p q

noncomputable def term (P : Params) (D : Ct) (p' p : Momentum) (t : Ends) (H : Host) :=
  jointEnergyFirstIntegral H.l (raw P D H p' p t)

theorem values {es : List (Entry N)} {hs : List Host} (h : List.Forall₂ Routed es hs)
    (P : Params) (D : Ct) (p' p : Momentum) (t : Ends) :
    (es.map fun e => (e.sign:ℂ) * Graded.contractionValue P (flavors P) D e.row.rep e.row.grad
        (fun _ => p') (fun _ => p) (fun _ => p'-p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2)) =
      hs.map (term P D p' p t) := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons,List.map_cons,ih,a.value P D p' p t]; rfl

noncomputable def family (f : ℕ → List Host) : Amplitude :=
  fun P D p' p ε μ => Matrix.of fun α β => (1/I) *
    ∑ N ∈ Finset.range 10, ((f N).map (term {P with ε} D p' p (α,β,μ))).sum

theorem selected_eq {j : Job} {T : Roster} {f : ℕ → List Host}
    (hj : j ≠ .unassigned) (hv : j ≠ .V) (h : ∀ n, Pack j (T.rows n) (f n)) :
    Campaign.raw (lookup T) j = family f := by
  rw [by_rows T hj hv]
  funext P D p' p ε μ
  ext α β
  simp only [signed,family, Matrix.of_apply]
  apply congrArg ((1/I) * ·)
  refine Finset.sum_congr rfl fun n _ => ?_
  exact congrArg List.sum (values (h n) {P with ε} D p' p (α,β,μ))

end QED.ChainPilot.Marked
end
