/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceKernel

/-!
# One pass of the trace program for a sum of words

Words that have the same letters at the sites which are still to come share their state. So the
program works with a list of pairs: the letters that are still to come, and a state (`Col`).

The letters are a number `r` with a digit in base `16` for each site: `0` if the site has been
passed, `1`, `3`, `5` for the vectors `k1`, `k3`, `pv`, `8 + i` for an index with the name `i < 2`
whose two sites are both to come, and `6 + i` if one of them has been passed.

The trace is a list of steps (`Steps`), so that the start of the cyclic word, the place of the inner
photon and the lines with insertions are data. An insertion in a line with the momentum `q` uses
`N γ_u N = X γ_u + 2 q_u N` for `N = m - q` and `X = q ^ 2 + m ^ 2`. So a line with all insertions
has the factor `X ^ 2`.

* `subst`, `mark`: the product with a component `q_u`;
* `letter`, `comp`: the letter at a site, as a matrix or as the component of a vector;
* `lineC`: a line with all insertions;
* `run`: a list of steps; `checkRun`: the comparison with a list of coefficients.
-/

@[expose] public section

namespace QED.FourLoop.TraceKernel

noncomputable section

/-- Pairs of remaining letters and a state. -/
inductive Col | nil | cons (r : Nat) (a : El) (t : Col)

/-- Four of them: nothing inserted, `u`, `ρ`, both. -/
inductive Quad | mk (s0 s1 s2 s3 : Col)

/-- `f c`; the kernel computes `c` first. -/
def forceC {α : Type} (c : Col) : (Col → α) → α :=
  Col.rec (motive := fun _ => (Col → α) → α) (fun f => f .nil)
    (fun r a _ ih f => force r fun r => forceE a fun a => ih fun t => f (.cons r a t)) c

variable (ad : Nat → Nat → Nat) (sc : Nat → Nat → Nat → ((Nat → Nat) → Pol) → Pol)
  (dm : Nat → Nat → Nat → Nat)

/-- The sum of two lists with increasing `r`. -/
def mergeC (a : Col) : Col → Col :=
  Col.rec (motive := fun _ => Col → Col) (fun q => q)
    (fun s p t ih q => Col.rec (motive := fun _ => Col) (.cons s p t)
      (fun s' p' t' ih' => cif Nat.ble s s' then cif Nat.beq s s' then
          .cons s (mergeE ad p p') (ih t')
        else .cons s p (ih (.cons s' p' t')) else .cons s' p' ih') q) a

/-- A map on all states; empty states are left out. -/
def mapC (f : El → El) (a : Col) : Col := Col.rec (motive := fun _ => Col) .nil (fun r a _ ih =>
  forceE (f a) fun b => El.rec (motive := fun _ => Col) (step ih) (fun _ _ _ _ => .cons r b ih) b) a

/-- The product with a polynomial. -/
def timesE (d : Dot) (a : El) : El := El.rec (motive := fun _ => El) .nil (fun c p _ ih =>
  .cons c (out ad sc d p) ih) a

/-! ### Components of a vector -/

/-- The product with `(-1) ^ n * v_μ` for the vector `v` and a new open index `μ`, whose digit is at
`o`. -/
def mark (w n o : Nat) (a : El) : El := sum5 ad fun i => force (wt w i) fun x =>
  cif Nat.beq x (nat_lit 0) then .nil else force (Nat.shiftLeft (Nat.succ i) o) fun y =>
    El.rec (motive := fun _ => El) .nil (fun c p _ ih => force (Nat.add c y) fun c =>
      .cons c (one sc (Nat.land (Nat.add n (Nat.shiftRight x (nat_lit 1))) (nat_lit 1)) p) ih) a

/-- The product with `v_μ`, summed over the open index `q`. -/
def subst (q : Nat) (v : Vec) (a : El) : El := Vec.rec (motive := fun _ => El) (fun w d =>
  force (Nat.add (nat_lit 7) (Nat.mul (nat_lit 3) q)) fun o =>
  force (Nat.add (nat_lit 5) q) fun j =>
  forceE (tagA o (nat_lit 0) a) fun b =>
  mergeE ad (sum5 ad fun i => timesE ad sc (d i) (tagA o (Nat.succ i) a))
    (mergeE ad
      (mark ad sc w (nat_lit 0) (Nat.sub (nat_lit 17) o)
        (El.rec (motive := fun _ => El) .nil (fun c p _ ih =>
          cif Nat.beq (bit c (nat_lit 13)) (nat_lit 1) then .cons (Nat.sub c (nat_lit 8192)) p ih
          else step ih) b))
      (forceE (opE j (nat_lit 1) (nat_lit 7) (nat_lit 0) (nat_lit 0) (two j) (one sc) b) fun b =>
        sum5 ad fun i => force (wt w i) fun x => cif Nat.beq x (nat_lit 0) then .nil else
          opE i (nat_lit 0) (nat_lit 7) (Nat.shiftRight x (nat_lit 1)) (two i) (nat_lit 0)
            (one sc) b))) v

/-! ### Letters -/

/-- The digit at the site `s`. -/
def digit (r s : Nat) : Nat := Nat.land (Nat.shiftRight r (Nat.mul (nat_lit 4) s)) (nat_lit 15)

/-- The remaining letters after the site `s`, whose digit is `z`. If `z = 8 + i`, the other site
with this digit gets `6 + i`. -/
def pass (r s z : Nat) : Nat :=
  force (Nat.sub r (Nat.shiftLeft z (Nat.mul (nat_lit 4) s))) fun r =>
  cif Nat.ble (nat_lit 8) z then
    Nat.rec (motive := fun _ => Nat) r (fun t ih => cif Nat.beq (digit r t) z then
      Nat.sub r (Nat.shiftLeft (nat_lit 2) (Nat.mul (nat_lit 4) t)) else ih) (nat_lit 5)
  else r

/-- `f` of the list `t` with one more pair. Only the new state is computed again. -/
def insertC {α : Type} (r : Nat) (b : El) (t : Col) : (Col → α) → α :=
  Col.rec (motive := fun _ => (Col → α) → α) (fun f => f (.cons r b .nil))
    (fun s p t ih f => cif Nat.ble r s then cif Nat.beq r s then
        forceE (mergeE ad b p) fun p => f (.cons r p t)
      else f (.cons r b (.cons s p t)) else ih fun t => f (.cons s p t)) t

/-- The sum over all pairs of `f z a`, where `z` is the letter at the site `s`. -/
def each (s : Nat) (f : Nat → El → El) (a : Col) : Col := Col.rec (motive := fun _ => Col → Col)
  (fun t => t)
  (fun r a _ ih t => force (digit r s) fun z => force (pass r s z) fun r => forceE (f z a) fun b =>
    El.rec (motive := fun _ => Col) (step (ih t)) (fun _ _ _ _ =>
      insertC ad r b t fun t => step (ih t)) b) a .nil

variable (basis : Nat → Vec) (k1 k3 pv : Vec)

/-- The matrix of the letter at the site `s` from the right, in grades up to `g`. -/
def letter (g s : Nat) : Col → Col := each ad s fun z a =>
  cif Nat.ble z (nat_lit 1) then rmv ad sc g (nat_lit 0) k1 a else
  cif Nat.ble z (nat_lit 3) then rmv ad sc g (nat_lit 0) k3 a else
  cif Nat.ble z (nat_lit 5) then rmv ad sc g (nat_lit 0) pv a else
  cif Nat.ble z (nat_lit 7) then rclose ad sc dm basis g (Nat.sub z (nat_lit 6)) a else
    rgam ad sc g (Nat.sub z (nat_lit 8)) a

/-- The component `q_μ` of a vector `q` in place of the matrix `γ_μ`. The scalar products of `q`
with `k1`, `k3`, `pv` are `d 1`, `d 3`, `d 5`. -/
def comp (q : Vec) (d : Nat → Dot) (s : Nat) : Col → Col := each ad s fun z a =>
  cif Nat.ble z (nat_lit 5) then timesE ad sc (d z) a else
  cif Nat.ble z (nat_lit 7) then subst ad sc (Nat.sub z (nat_lit 6)) q a else
    Vec.rec (motive := fun _ => El) (fun w _ => mark ad sc w (nat_lit 0)
      (Nat.add (nat_lit 7) (Nat.mul (nat_lit 3) (Nat.sub z (nat_lit 8)))) a) q

/-! ### Lines -/

variable (mk mh : Nat) (lineV : Nat → Vec) (lineD : Nat → Nat → Dot) (kx sx : Nat → Nat)

/-- The product with `m - q` for the momentum `q` of the line `i`. -/
def prop (g i : Nat) : Col → Col := mapC fun a =>
  mergeE ad (El.rec (motive := fun _ => El) .nil (fun c p _ ih => .cons c (smul sc
    (nat_lit 0) mk (nat_lit 1) mh p) ih) (cutG g a)) (rmv ad sc g (nat_lit 1) (lineV i) a)

/-- The product with `(-1) ^ n * 2 ^ a * (X / 2) ^ e` for the line `i`; the key and the power are
those of `X / 2`. -/
def times (n a e i : Nat) : Col → Col := mapC fun x => El.rec (motive := fun _ => El) .nil
  (fun b p _ ih => .cons b (smul sc n (Nat.mul e (kx i)) (nat_lit 1)
    (Nat.add (Nat.mul e (sx i)) a) p) ih) x

/-- The sum of three. -/
def add3 (a b c : Col) : Col := mergeC ad a (mergeC ad b c)

/-- A map on all four. -/
def mapQ (h : Nat → Col → Col) (s : Quad) (f : Quad → Bool) : Bool :=
  Quad.rec (motive := fun _ => Bool) (fun s0 s1 s2 s3 =>
  forceC (h (nat_lit 2) s0) fun a0 => forceC (h (nat_lit 1) s1) fun a1 =>
  forceC (h (nat_lit 1) s2) fun a2 => forceC (h (nat_lit 0) s3) fun a3 => f (.mk a0 a1 a2 a3)) s

/-- **A line with all insertions** of the sites `3` (`u`) and `4` (`ρ`), with a minus sign if `ρ`
comes before `u`. `g` is the number of factors that follow. If it is zero, only the state with both
insertions is computed. -/
def lineC (i g : Nat) (s : Quad) (f : Quad → Bool) : Bool :=
  let lt := letter ad sc dm basis k1 k3 pv
  let cp := comp ad sc (lineV i) (lineD i)
  let pr := prop ad sc mk mh lineV
  let tm := times sc kx sx
  let ct : Nat → Col → Col := fun g => mapC (cutG g)
  let c0 := nat_lit 0
  let c1 := nat_lit 1
  let c2 := nat_lit 2
  Quad.rec (motive := fun _ => Bool) (fun s0 s1 s2 s3 =>
  forceC (pr (Nat.succ g) i s1) fun b1 => forceC (pr (Nat.succ g) i s2) fun b2 =>
  forceC (lt (Nat.add g (nat_lit 3)) (nat_lit 3) s0) fun g1 =>
  forceC (lt (Nat.add g (nat_lit 3)) (nat_lit 4) s0) fun g2 =>
  forceC (mergeC ad (lt (Nat.succ g) (nat_lit 4) g1)
    (tm c1 c0 c0 i (lt (Nat.succ g) (nat_lit 3) g2))) fun d =>
  forceC (add3 ad (pr g i s3) (lt g (nat_lit 4) s1) (tm c1 c0 c0 i (lt g (nat_lit 3) s2)))
    fun h =>
  forceC (add3 ad (mergeC ad (tm c0 c1 c0 i (cp (nat_lit 4) (ct g b1)))
      (tm c1 c1 c0 i (cp (nat_lit 3) (ct g b2))))
    (tm c0 c1 c0 i (cp (nat_lit 3) (ct g g2)))
    (tm c1 c1 c0 i (cp (nat_lit 4) (ct g g1)))) fun e =>
  forceC (add3 ad (tm c0 c1 c1 i h) (pr g i d) e) fun t3 =>
  cif Nat.beq g c0 then f (.mk .nil .nil .nil t3) else
  forceC (pr (Nat.add g c2) i s0) fun a0 => forceC (ct (Nat.succ g) a0) fun a =>
  forceC (mergeC ad (tm c0 c1 c1 i (mergeC ad b1 (ct (Nat.succ g) g1)))
    (tm c0 c1 c0 i (cp (nat_lit 3) a))) fun t1 =>
  forceC (mergeC ad (tm c0 c1 c1 i (mergeC ad b2 (ct (Nat.succ g) g2)))
    (tm c0 c1 c0 i (cp (nat_lit 4) a))) fun t2 =>
  forceC (tm c0 c1 c1 i a0) fun t0 => f (.mk t0 t1 t2 t3)) s

/-! ### Lists of steps -/

/-- A list of steps: a line with all insertions; a line without insertions; the letter at a site;
the inner photon around all factors so far; the sign of an odd number of insertions; the factor
`X ^ 2` of a line. -/
inductive Steps
  | done
  | line (i : Nat) (t : Steps)
  | prop (i : Nat) (t : Steps)
  | site (q : Nat) (t : Steps)
  | photon (t : Steps)
  | flip (t : Steps)
  | square (i : Nat) (t : Steps)

/-- The number of the factors in a list of steps. -/
def Steps.factors (l : Steps) : Nat := Steps.rec (motive := fun _ => Nat) (nat_lit 0)
  (fun _ _ n => Nat.succ n) (fun _ _ n => Nat.succ n) (fun _ _ n => Nat.succ n) (fun _ n => n)
  (fun _ n => n) (fun _ _ n => n) l

/-- `f` of the coefficient at the end, where no letter and no factor is left. -/
def lastC (s : Quad) (f : Pol → Bool) : Bool := Quad.rec (motive := fun _ => Bool) (fun _ _ _ a =>
  Col.rec (motive := fun _ => Bool) (f .nil) (fun r a t _ => cif Nat.beq r (nat_lit 0) then
    Col.rec (motive := fun _ => Bool) (last a f) (fun _ _ _ _ => false) t else false) a) s

/-- **A list of steps.** -/
def run (l : Steps) : Quad → (Pol → Bool) → Bool :=
  let tm := times sc kx sx
  Steps.rec (motive := fun _ => Quad → (Pol → Bool) → Bool) (fun s f => lastC s f)
    (fun i t ih s f => force (Steps.factors t) fun g =>
      lineC ad sc dm basis k1 k3 pv mk mh lineV lineD kx sx i g s fun s => ih s f)
    (fun i t ih s f => force (Steps.factors t) fun g =>
      mapQ (fun n => prop ad sc mk mh lineV (Nat.add g n) i) s fun s => ih s f)
    (fun q t ih s f => force (Steps.factors t) fun g =>
      mapQ (fun n => letter ad sc dm basis k1 k3 pv (Nat.add g n) q) s fun s => ih s f)
    (fun _ ih s f => mapQ (fun _ => mapC (sig dm)) s fun s => ih s f)
    (fun _ ih s f => mapQ (fun n a => cif Nat.beq n (nat_lit 1) then
      tm (nat_lit 1) (nat_lit 0) (nat_lit 0) (nat_lit 0) a else a) s fun s => ih s f)
    (fun i _ ih s f => mapQ (fun _ => tm (nat_lit 0) (nat_lit 2) (nat_lit 2) i) s fun s => ih s f) l

/-- **The check of a sum of traces**: the list of steps gives the sum of the lists. -/
def checkRun (M b u : Nat) (r : Read) (n : Nat) (loop : (Pol → Bool) → Bool) (l : Tabs) : Bool :=
  loop fun p => forceP p fun p =>
    sumTabs (readTab M b u r) (adM M) n l fun q l => cif l.none then same p q else false

end

end QED.FourLoop.TraceKernel

end
