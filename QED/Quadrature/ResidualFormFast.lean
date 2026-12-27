/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.ResidualFast
public import QED.Quadrature.ResidualForm

/-!
# The fast test of a bilinear form in the exact functions

`formAll` with the row sums of the shifted polynomials computed from one large number for each row,
as in the fast test of the growth constant. `formAll_of_quick` returns to the test `formAll`.
-/

@[expose] public section
namespace QED.Quadrature.Residual

noncomputable section

/-- `formSum` with the fast row sums. -/
def formQuick (W u n N' : ℕ) (A H : ℤ) (m : ℕ) (B w B' w' : List ℕ) (G : List (List (List ℤ))) :
    ℕ → ℕ :=
  Nat.rec 0 fun i ih => Nat.add ih
    (quickRow W u n A H m (G.getD i []) (comb N' (B.getD i 0) (w.getD i 0) B' w'))

/-- The test on one piece with the fast row sums. -/
def quickPiece (W u N N' : ℕ) (A H : ℤ) (m δ x y : ℕ) (B w B' w' : List ℕ) (d : List ℤ)
    (G : List (List (List ℤ))) : Bool :=
  and (and (Int.ble' 0 A) (Nat.ble (Nat.add A.natAbs H.natAbs) m))
    (and (Nat.ble δ (lead (shift A H m d))) (Nat.ble
      (Nat.mul y (formQuick W u d.length N' A H m B w B' w' G N))
        (Nat.mul x (lead (shift A H m d)))))

/-- The sizes of all rows. -/
def formOk (W u n N N' m : ℕ) (B w B' w' : List ℕ) (G : List (List (List ℤ))) : Bool :=
  (List.range N).all fun i =>
    rowOk W u n m (G.getD i []) (comb N' (B.getD i 0) (w.getD i 0) B' w')

/-- **The fast form of `formAll`**, with digits of width `W` for coefficients below `2 ^ u`. -/
def quickForm (W u N N' : ℕ) (A H : ℤ) (m δ x y s : ℕ) (B w B' w' : List ℕ) (d : List ℤ)
    (G : List (List (List ℤ))) : Bool :=
  and (and (and (Nat.ble (Nat.add u 1) W) (Nat.ble 1 m)) (and (Int.ble' 0 H) (Nat.ble 1 d.length)))
    (and (formOk W u d.length N N' m B w B' w' G) ((List.range s).all fun k =>
      quickPiece W u N N' (Int.add A (Int.mul H (Int.ofNat (Nat.add (Nat.mul 2 k) 1)))) H m δ x y
        B w B' w' d G))

theorem rowOk_get {W u n N N' m : ℕ} {B w B' w' : List ℕ} {G : List (List (List ℤ))}
    (h : formOk W u n N N' m B w B' w' G = true) {i : ℕ} (hi : i < N) :
    rowOk W u n m (G.getD i []) (comb N' (B.getD i 0) (w.getD i 0) B' w') = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem formQuick_eq {W u n N' : ℕ} {A H : ℤ} {m : ℕ} {B w B' w' : List ℕ}
    {G : List (List (List ℤ))} (hn : 0 < n) (hu : u + 1 ≤ W) (hm : 0 < m) (hA : 0 ≤ A)
    (hH : 0 ≤ H) (h : A.natAbs + H.natAbs ≤ m) : ∀ {N : ℕ},
    (∀ i < N, rowOk W u n m (G.getD i []) (comb N' (B.getD i 0) (w.getD i 0) B' w') = true) →
      formQuick W u n N' A H m B w B' w' G N = formSum n N' A H m B w B' w' G N
  | 0, _ => rfl
  | N + 1, hr => by
    have e1 : formQuick W u n N' A H m B w B' w' G (N + 1) =
        formQuick W u n N' A H m B w B' w' G N + quickRow W u n A H m (G.getD N [])
          (comb N' (B.getD N 0) (w.getD N 0) B' w') := rfl
    have e2 : formSum n N' A H m B w B' w' G (N + 1) = formSum n N' A H m B w B' w' G N +
        rowSum n A H m (G.getD N []) (comb N' (B.getD N 0) (w.getD N 0) B' w') := rfl
    rw [e1, e2, formQuick_eq hn hu hm hA hH h fun i hi => hr i (by omega),
      quickRow_eq hn hu hm hA hH h (hr N (by omega))]

/-- **The fast test implies `formAll`.** -/
theorem formAll_of_quick {W u N N' : ℕ} {A H : ℤ} {m δ x y s : ℕ} {B w B' w' : List ℕ}
    {d : List ℤ} {G : List (List (List ℤ))}
    (h : quickForm W u N N' A H m δ x y s B w B' w' d G = true) :
    formAll N N' A H m δ x y s B w B' w' d G = true := by
  rw [quickForm, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨⟨⟨hu, hm⟩, hH, hn⟩, hG, hs⟩ := h
  replace hu : u + 1 ≤ W := Nat.le_of_ble_eq_true hu
  replace hm : 0 < m := Nat.le_of_ble_eq_true hm
  replace hn : 0 < d.length := Nat.le_of_ble_eq_true hn
  replace hH : 0 ≤ H := by simpa using hH
  rw [formAll, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  refine ⟨fun i hi => ?_, fun k hk => ?_⟩
  · have h1 := rowOk_get hG (List.mem_range.mp hi)
    rw [rowOk, Bool.and_eq_true] at h1
    exact h1.1
  · have h2 := List.all_eq_true.mp hs k hk
    rw [quickPiece, Bool.and_eq_true, Bool.and_eq_true] at h2
    obtain ⟨⟨h3, h4⟩, h5⟩ := h2
    rw [formQuick_eq hn hu hm (by simpa using h3) hH (Nat.le_of_ble_eq_true h4)
      fun i hi => rowOk_get hG hi] at h5
    exact h5

end
end QED.Quadrature.Residual
end
