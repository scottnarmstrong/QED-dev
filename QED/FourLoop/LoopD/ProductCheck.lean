/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.ProductModel

/-!
# Group IV(d): the certificates of all products

A product consists of one of five closed loops and one of 208 open lines. The powers of
`k₀, k₁, k₂` of each open line are bounded by one of 20 triples in `worst`. For each of these
triples, each closed loop and each choice of small and large momenta one of 148 lists of weighted
bases is a certificate. Both facts are computations in the kernel.

* `nOf`, `mOf`, `pOf`: the momentum of a factor of a word;
* `rawD`: the powers of one outer momentum in a word and a list of lines;
* `codes_ok`, `cover_ok`: the certificates; `lines_ok`, `boxes_ok`: the words;
* `exists_certificate`: **each choice for each product has a certificate**.
-/

@[expose] public section

open QED.DimReg QED.DimReg.FormalTrace
open QED.FourLoop.LoopC (Mom Term ix sl el Size Certificate Raw)

namespace QED.FourLoop.LoopD

/-! ### The powers of a product -/

/-- Number of the propagators of the momenta `k j` and `p + k j`. -/
def nOf (j : Fin 3) : Factor Mom → ℕ
  | .prop v => if v = k j ∨ v = LoopC.ext + k j then 1 else 0
  | .site _ => 0

/-- Number of the vectors `k j`. -/
def mOf (j : Fin 3) : Factor Mom → ℕ
  | .site (.vec v) => if v = k j then 1 else 0
  | _ => 0

/-- Number of the propagators of a momentum of the closed loop. -/
def pOf (F : Fin 3) (i : Fin 4) : Factor Mom → ℕ
  | .prop v => if v = rowU F (7 + i) then 1 else 0
  | .site _ => 0

/-- The sum over the factors of a word. -/
def cnt (f : Factor Mom → ℕ) (w : List (Factor Mom)) : ℕ := (w.map f).sum

theorem cnt_append (f : Factor Mom → ℕ) (v w : List (Factor Mom)) :
    cnt f (v ++ w) = cnt f v + cnt f w := by simp [cnt]

/-- The photon with the momentum `k j`; `14` is not the number of a line. -/
def photonNo : Fin 3 → ℕ := ![0, 14, 3]

/-- The powers of the momentum `k j`. -/
def rawD (w : List (Factor Mom)) (den : List ℕ) (j : Fin 3) : Raw where
  P := den.count (photonNo j)
  E := den.count (4 + j.val)
  W := den.count (11 + j.val)
  n := cnt (nOf j) w
  m := cnt (mOf j) w

/-- The powers for small and for large momenta. -/
def powersR (R : Raw) : Powers := ⟨R.s, R.a, R.u⟩

/-- The powers of the five outer momenta of a product. -/
def powersQ (τ : List (Factor Mom) × Term) : Fin 5 → Powers :=
  Fin.append (fun j => powersR (rawD (τ.1 ++ τ.2.word) τ.2.den j))
    fun i : Fin 2 => ⟨2 * τ.2.den.count (1 + i.val), 0, 2 * τ.2.den.count (1 + i.val)⟩

/-- The powers of the four lines of the closed loop. -/
def loopPow (den : List ℕ) (i : Fin 4) : ℕ := den.count (7 + i.val)

/-! ### The words -/

/-- The factors that occur in the open lines. -/
def lineFactor : Factor Mom → Bool
  | .site (.vec v) => decide (v = LoopC.ext ∨ ∃ j, v = k j)
  | .site (.idx q) => decide (q < 6)
  | .prop v => decide (v = LoopC.ext ∨ ∃ j, v = k j ∨ v = LoopC.ext + k j)

/-- The factors that occur in the closed loops. -/
def loopFactor (F : Fin 3) : Factor Mom → Bool
  | .site (.vec v) => decide (∃ j, v = k j)
  | .site (.idx q) => decide (q < 4)
  | .prop v => decide (∃ i : Fin 4, v = rowU F (7 + i))

/-- The powers of `k₀, k₁, k₂` that bound the powers of all open lines. -/
def worst : List (Fin 3 → Powers) := [
  ![⟨0, 2, 3⟩, ⟨0, 1, 1⟩, ⟨0, 2, 3⟩], ![⟨0, 2, 3⟩, ⟨0, 2, 2⟩, ⟨1, 1, 2⟩],
  ![⟨0, 3, 4⟩, ⟨0, 1, 1⟩, ⟨1, 1, 2⟩], ![⟨1, 0, 2⟩, ⟨0, 0, 1⟩, ⟨1, 1, 4⟩],
  ![⟨1, 0, 2⟩, ⟨0, 0, 1⟩, ⟨1, 2, 5⟩], ![⟨1, 0, 2⟩, ⟨0, 0, 2⟩, ⟨1, 0, 3⟩],
  ![⟨1, 0, 2⟩, ⟨0, 1, 3⟩, ⟨1, 2, 5⟩], ![⟨1, 0, 3⟩, ⟨0, 0, 1⟩, ⟨1, 0, 3⟩],
  ![⟨1, 0, 3⟩, ⟨0, 0, 2⟩, ⟨1, 0, 2⟩], ![⟨1, 1, 2⟩, ⟨0, 1, 1⟩, ⟨0, 3, 4⟩],
  ![⟨1, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 2, 3⟩], ![⟨1, 1, 2⟩, ⟨0, 3, 3⟩, ⟨1, 1, 2⟩],
  ![⟨1, 1, 4⟩, ⟨0, 0, 1⟩, ⟨1, 0, 2⟩], ![⟨1, 1, 4⟩, ⟨0, 0, 1⟩, ⟨1, 1, 4⟩],
  ![⟨1, 1, 4⟩, ⟨0, 0, 1⟩, ⟨1, 2, 5⟩], ![⟨1, 1, 4⟩, ⟨0, 1, 3⟩, ⟨1, 2, 5⟩],
  ![⟨1, 2, 5⟩, ⟨0, 0, 1⟩, ⟨1, 0, 2⟩], ![⟨1, 2, 5⟩, ⟨0, 0, 1⟩, ⟨1, 1, 4⟩],
  ![⟨1, 2, 5⟩, ⟨0, 1, 3⟩, ⟨1, 0, 2⟩], ![⟨1, 2, 5⟩, ⟨0, 1, 3⟩, ⟨1, 1, 4⟩]]

/-- The open line together with the photons and the two vectors in the closed loop. -/
def rawLine (b : Term) (j : Fin 3) : Raw :=
  rawD (sl (k 0) :: sl (k 2) :: b.word) ([0, 1, 2, 3] ++ b.den) j

/-- The conditions on an open line. -/
def lineOk (b : Term) : Bool :=
  b.word.all lineFactor && b.den.all (fun n => decide (4 ≤ n ∧ n < 7 ∨ 11 ≤ n ∧ n < 14)) &&
    (List.range 4).all (fun q => decide (countF q b.word = 1)) &&
      [4, 5].all (fun q => decide (countF q b.word = 0 ∨ countF q b.word = 2)) &&
        worst.any fun W => decide (∀ j, (powersR (rawLine b j)).Below (W j))

theorem lines_ok : (oneTerms ++ twoTerms).all lineOk = true := by decide +kernel

/-- The conditions on a closed loop. -/
def boxOk (F : Fin 3) (a : Term) : Bool :=
  a.word.all (loopFactor F) && a.den.all (fun n => decide (7 ≤ n ∧ n < 11)) &&
    (List.range 4).all (fun q => decide (countF q a.word = 1)) &&
      decide ((∀ j, cnt (nOf j) a.word = 0 ∧ cnt (mOf j) a.word = ![1, 0, 1] j) ∧
        (∀ i, cnt (pOf F i) a.word = a.den.count (7 + i.val)) ∧ 1 ≤ a.den.count 7)

theorem boxes_ok : ∀ F, (boxes F).all (boxOk F) = true := by decide +kernel

/-! ### The certificates

A certificate is a number with six digits in the base `16` for each base: two for the weight and
four for the lines. The second number has the exponents as digits in the base `32`. -/

/-- The certificates of the order `0`. -/
def codesA : List (ℕ × ℕ) := [
  (0x40125030127080128020246, 0x818882045f1), (0x80128020347031235041236, 0x8110624bdea),
  (0x80128040145030147020246, 0x818889029f1), (0x40345010347041346082348, 0x8090918a085),
  (0x80128040346031345022347, 0x8110694a96c), (0x30236040237080248020345, 0x820c4a4bc11),
  (0x40235030236080248021237, 0x810c884c44f), (0x10146080238040245040247, 0x82048944031),
  (0x10127080238040245040246, 0x80908844431),
  (0x80248020345010467031346011347023457, 0x8210914208b),
  (0x40127040145080148012346, 0x82048d09610), (0x10126070128040145040147010168, 0x82088802231),
  (0x80128041235031237021346, 0x8188824be28), (0x10125040127020246081238021456, 0x82106443de7),
  (0x30237010345060348020358041236013457, 0x82108889c8c),
  (0x80148020236041345031347, 0x81888f489ea), (0x60148020168020346041235031237, 0x81908849dea),
  (0x80248040345030347021346, 0x8188914a04f), (0x40235040237050348030368011346, 0x8210868a030),
  (0x20146030237042345082348, 0x81888e7bc45), (0x70238010457041236032345022347, 0x71908684088),
  (0x10145030246040247011256082348, 0x82105044048),
  (0x70238010368031345021346031347012567, 0x82108882108),
  (0x80148032345032346022347014567, 0x81909142108), (0x40126040127071348022345, 0x7210494a9e8),
  (0x20145010146040147081238022456, 0x820c89429e7), (0x40125040246080348011237, 0x80908c4a4b0),
  (0x80128040235040236012347, 0x8090814c510), (0x80148040236040347011235, 0x82102c49530),
  (0x10127040146010178070238040345, 0x8110885a0d1), (0x40147080248040345010346, 0x8204912a091),
  (0x10128020145020245040246070378011237, 0x84108842090),
  (0x30127040235020346010378060468011238, 0x82208842090),
  (0x30238050248031237011456022347032567, 0x84108844088),
  (0x60246020248031235011568012368042378, 0x82208844088),
  (0x40235080248031237021346, 0x81888a4bcac), (0x40126040127010145082348, 0x82102944129),
  (0x10145040247041236082348, 0x82102d640a5), (0x80128021346032345022347022467, 0x8210693bd48),
  (0x80128010347031345041346012345, 0x8090894a5e9), (0x40146010347081238041345, 0x8090896a205),
  (0x70148010346041235041237011368, 0x82088852208),
  (0x10126040145030147081348012467, 0x82089040a08),
  (0x30126030127020145011267061348021358, 0x82108841e28),
  (0x20125020126030278050348032347022567, 0x8410884308c),
  (0x20125020127050238030468032346024567, 0x8220884308c),
  (0x50147070238021456011467012357015678, 0x8410884210c),
  (0x30146020246010257030368030457051238, 0x8220884210c),
  (0x30128020148030178052347032356012456, 0x84108843108),
  (0x50128030578011256011346011347062346, 0x82208843108),
  (0x60147020247051238011256033568, 0x84108842188),
  (0x60148010235010457061236012347025678, 0x82208842188)]

/-- The certificates of the order `1`. -/
def codesB : List (ℕ × ℕ) := [
  (0x80125080128010346, 0x8005010c211), (0x80128020346071235, 0x8008e24bdea),
  (0x80125070148020246, 0x700909029f1), (0x30235030238020348041347022345033568, 0x820d088a088),
  (0x80345011346082348, 0x8005118a028), (0x80245031348011467033468023478, 0x81911142088),
  (0x80125050348021348022347, 0x7101094a94d), (0x80238080245011346, 0x8005094c030),
  (0x80238080245011236, 0x8005084c430), (0x80235080248010467, 0x80850944011),
  (0x10126080235080248, 0x80050844431), (0x70128080145021346, 0x70090a11e2f),
  (0x80125040148040178011346, 0x8205050a230), (0x80125081238011346, 0x8005014c228),
  (0x80125081238011467, 0x80850144228), (0x80145020237071348, 0x71010f489ea),
  (0x80125020378011347061348, 0x8181074a1ea), (0x80345080348011267, 0x80851080430),
  (0x80248080345011467, 0x80851142030), (0x20128020158050245030347040368012357, 0x82110842090),
  (0x70248021346082345, 0x70091153c47), (0x70238011267011678082345, 0x8109087c047),
  (0x80248011467082345, 0x80851144028), (0x20235020245030258010345041267052348, 0x82110844088),
  (0x70145081238022347, 0x8100e9529e7), (0x80125071348022467, 0x7109093a9e8),
  (0x20238050245030348020358041267012358, 0x8211084308c),
  (0x50148060235010678031467022358, 0x8211084210c), (0x80125080348012346, 0x8005094a510),
  (0x80125070348021237, 0x7101074a94f), (0x80145080348012346, 0x80051148510),
  (0x70148080235011346011678, 0x8089084a12f), (0x10178070238010267080345, 0x8105087a031),
  (0x20145030238030245051238011267034567, 0x82110843108), (0x80248010346081235, 0x8005094c109),
  (0x10146080248081235, 0x80050944129), (0x80125011346082348, 0x8005094c128),
  (0x80245081238011467, 0x80850944128), (0x70125010235010246081348, 0x8005094a5e9),
  (0x80148011236081345, 0x80051048628), (0x70148010368081235011467, 0x8089084a208),
  (0x80148011267081345, 0x80851040628), (0x70128010267081345011678, 0x81090842208),
  (0x50148030678061235011467022345, 0x82110842188)]

/-- The certificates of the order `2`. -/
def codesC : List (ℕ × ℕ) := [
  (0x40125080126040127011348, 0x1220810c230), (0x80126020348041235031237, 0x21a0824bdea),
  (0x80126030145040148022347, 0x412069129ef), (0x40345010347041348082346, 0x40a0918a085),
  (0x80126030348021345042347, 0x3220494b14b), (0x80236040245030248020347, 0x31208953c11),
  (0x40237030238080246021235, 0x3220484c44f), (0x40125080246040248012347, 0x40a08d0c490),
  (0x40125080236040247010248, 0x12208544491),
  (0x60246020248040347031345011468013456, 0x3220914208c),
  (0x40145080146030148022347, 0x312091109ef), (0x80126010145040148020357021347, 0x422067221ef),
  (0x80126031237041238022345, 0x41a0424c5e8), (0x80126041235011278021347022348, 0x31a08443de8),
  (0x70236010347040348021345021357012346, 0x41a0888a08c),
  (0x80126020348031345041347, 0x2220694a1ea), (0x40125040127010348010368071346, 0x2220884a1ea),
  (0x80236010345030347040348011357, 0x4220488a030), (0x40238010347042345082346, 0x40a08d8c005),
  (0x70236010458021235042347032348, 0x421c6884048),
  (0x40245040247011238011468072346, 0x22209044048),
  (0x30235020346030348051236031347015678, 0x42208882108),
  (0x80246031345021347031348014578, 0x41a09142108), (0x40148081236031347022345, 0x41a0496a9e4),
  (0x40145030148010247081236012478, 0x412089429e8), (0x40128040247080346011235, 0x42202c4a4b0),
  (0x40125080236040348011237, 0x40a0846b4b0), (0x80126040347040348011345, 0x4220294a130),
  (0x40125040128070346011347011367, 0x4120884a14f), (0x10128040345080346040347, 0x12209080431),
  (0x10148080246040345040347, 0x12209142031),
  (0x30157050238020246030346030468011257, 0x82208842090),
  (0x40158020237050246030347020367012367, 0x44208842090),
  (0x20238050246010348041257022348032368, 0x82208844088),
  (0x20237060247031256011346012345042368, 0x44208844088),
  (0x40235080246041237011348, 0x1220894c0ac), (0x80126040247040248011345, 0x4220290c130),
  (0x10147041235082346042348, 0x40a08d840a1), (0x80246041235021238021347012478, 0x31a08b43d08),
  (0x40125030128010237010247081346, 0x3120894a5e9), (0x40147010238041345081346, 0x12209068605),
  (0x30125040127010158011238081346, 0x2220884a228),
  (0x70146010248041345041347012468, 0x222091409e8),
  (0x30125030127020128081346011578, 0x32208842228),
  (0x20157050238020246030468021257032346, 0x8220884308c),
  (0x20236010237030245060267041348013457, 0x4420884308c),
  (0x50148010157060236021236034578, 0x8220884210c),
  (0x70127050346011236023458014568015678, 0x4420884210c),
  (0x20148060248051236011257033567, 0x82208843108),
  (0x10158010167060246061237023458015678, 0x44208843108),
  (0x50128030578011257061346022346, 0x82208842188),
  (0x50147010158020236061236034578, 0x44208842188)]

/-- The certificates. -/
def codes : Fin 3 → List (ℕ × ℕ) := ![codesA, codesB, codesC]

/-- A certificate from its number, with at most `f` bases. -/
def decodeQ : ℕ → ℕ → Certificate
  | 0, _ => []
  | f + 1, n => if n.beq 0 then [] else
      (n / 65536 % 256, ![Fin.ofNat 9 (n / 4096 % 16), Fin.ofNat 9 (n / 256 % 16),
        Fin.ofNat 9 (n / 16 % 16), Fin.ofNat 9 (n % 16)]) :: decodeQ f (n / 16777216)

/-- The exponent of the momentum `h` from the second number. -/
def digitQ (n h : ℕ) : ℕ := n / 32 ^ h % 32

/-- **Each number gives a certificate** with the given exponents. -/
theorem codes_ok : ∀ F, (codes F).all (fun c => validOn (rowQ F) (decodeQ 8 c.1) &&
    decide (∀ h : Fin 9, (decodeQ 8 c.1).expo h = digitQ c.2 h)) = true := by decide +kernel

/-- The conditions on the digits of `n`. -/
def okDigits : List Size → ℕ → Bool
  | [], _ => true
  | z :: l, n => z.ok (n % 32) && okDigits l (n / 32)

theorem okDigits_spec : ∀ {l : List Size} {n : ℕ}, okDigits l n = true →
    ∀ (i : ℕ) (hi : i < l.length), l[i].ok (digitQ n i) = true
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | z :: l, n, h, i, hi => by
    rw [okDigits, Bool.and_eq_true_iff] at h
    match i, hi with
    | 0, _ => simpa [digitQ] using h.1
    | i + 1, hi =>
      have h1 := okDigits_spec h.2 i (by simpa using hi)
      rw [digitQ, Nat.div_div_eq_div_mul, ← pow_succ'] at h1
      exact h1

/-- The powers of the five outer momenta for a triple of `worst`. -/
def worstQ (W : Fin 3 → Powers) : Fin 5 → Powers :=
  Fin.append W fun _ : Fin 2 => ⟨2, 0, 2⟩

/-- The nine factors as a list. -/
def sizesW (W : Fin 3 → Powers) (p : Fin 4 → ℕ) (a b c d e : Bool) : List Size :=
  [(W 0).size a, (W 1).size b, (W 2).size c, Powers.size ⟨2, 0, 2⟩ d, Powers.size ⟨2, 0, 2⟩ e,
    .large (p 0), .large (p 1), .large (p 2), .large (p 3)]

theorem sizesW_get (W : Fin 3 → Powers) (p : Fin 4 → ℕ) (b : Fin 5 → Bool) (i : Fin 9) :
    sizeQ (worstQ W) p b i = (sizesW W p (b 0) (b 1) (b 2) (b 3) (b 4))[i.val]'i.2 := by
  fin_cases i <;> rfl

/-- All choices of small and large momenta have a certificate. -/
def covered (L : List (ℕ × ℕ)) (W : Fin 3 → Powers) (p : Fin 4 → ℕ) : Bool :=
  let B := [true, false]
  B.all fun a => B.all fun b => B.all fun c => B.all fun d => B.all fun e =>
    L.any fun z => okDigits (sizesW W p a b c d e) z.2

theorem cover_ok : ∀ F, (boxes F).all (fun a => worst.all fun W =>
    covered (codes F) W (loopPow a.den)) = true := by decide +kernel

/-! ### All products -/

/-- The products: a closed loop and an open line with one or two insertions. -/
def IsProduct (F : Fin 3) (τ : List (Factor Mom) × Term) : Prop :=
  τ ∈ full F oneTerms ++ full F twoTerms

/-- A product is a closed loop and an open line. -/
theorem IsProduct.exists {F : Fin 3} {τ : List (Factor Mom) × Term} (h : IsProduct F τ) :
    ∃ a ∈ boxes F, ∃ b ∈ oneTerms ++ twoTerms,
      τ = (a.word, ⟨a.coef * b.coef, b.word, [0, 1, 2, 3] ++ a.den ++ b.den⟩) := by
  simp only [IsProduct, full, List.mem_append, List.mem_flatMap, List.mem_map] at h
  rcases h with ⟨a, ha, b, hb, e⟩ | ⟨a, ha, b, hb, e⟩
  · exact ⟨a, ha, b, List.mem_append_left _ hb, e.symm⟩
  · exact ⟨a, ha, b, List.mem_append_right _ hb, e.symm⟩

/-- **The words and the powers of a product.** -/
structure ProductFacts (F : Fin 3) (τ : List (Factor Mom) × Term) : Prop where
  word : ∀ z ∈ τ.1 ++ τ.2.word, lineFactor z = true ∨ loopFactor F z = true
  den : ∀ n ∈ τ.2.den, n < 14
  index : ∀ q, countF q τ.1 ≤ 1 ∧
    (countF q τ.1 + countF q τ.2.word = 0 ∨ countF q τ.1 + countF q τ.2.word = 2)
  loop : ∀ i, cnt (pOf F i) (τ.1 ++ τ.2.word) = loopPow τ.2.den i
  one_le : 1 ≤ loopPow τ.2.den 0
  difference : ∀ i : Fin 2, τ.2.den.count (1 + i.val) = 1
  decay : ∀ j, 1 ≤ (rawD (τ.1 ++ τ.2.word) τ.2.den j).u
  certificate : ∀ b : Fin 5 → Bool, ∃ c : Certificate, validOn (rowQ F) c = true ∧
    ∀ i, (sizeQ (powersQ τ) (loopPow τ.2.den) b i).ok (c.expo i) = true

theorem countF_eq_zero {q : ℕ} (hq : 6 ≤ q) {w : List (Factor Mom)}
    (h : ∀ z ∈ w, lineFactor z = true) : countF q w = 0 := by
  refine List.countP_eq_zero.2 fun z hz => ?_
  have h1 := h z hz
  rcases z with (v | r) | v <;> simp_all [lineFactor]
  omega

theorem countF_eq_zero' {F : Fin 3} {q : ℕ} (hq : 4 ≤ q) {w : List (Factor Mom)}
    (h : ∀ z ∈ w, loopFactor F z = true) : countF q w = 0 := by
  refine List.countP_eq_zero.2 fun z hz => ?_
  have h1 := h z hz
  rcases z with (v | r) | v <;> simp_all [loopFactor]
  omega

theorem pOf_lineFactor {F : Fin 3} {i : Fin 4} {z : Factor Mom} (h : lineFactor z = true) :
    pOf F i z = 0 := by
  rcases z with z | v
  · rfl
  · have key : ∀ (F : Fin 3) (i : Fin 4), rowU F (7 + i) ≠ LoopC.ext ∧
        ∀ j, rowU F (7 + i) ≠ k j ∧ rowU F (7 + i) ≠ LoopC.ext + k j := by decide
    refine ite_eq_right fun e => ?_
    simp only [lineFactor, decide_eq_true_eq] at h
    rcases h with h | ⟨j, h | h⟩
    · exact (key F i).1 (e ▸ h)
    · exact ((key F i).2 j).1 (e ▸ h)
    · exact ((key F i).2 j).2 (e ▸ h)

theorem worst_pos : ∀ W ∈ worst, ∀ j, 1 ≤ (W j).u := by decide +kernel

/-- **All products of the group.** -/
theorem IsProduct.facts {F : Fin 3} {τ : List (Factor Mom) × Term} (h : IsProduct F τ) :
    ProductFacts F τ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h.exists
  have hA := List.all_eq_true.1 (boxes_ok F) a ha
  have hB := List.all_eq_true.1 lines_ok b hb
  simp only [boxOk, lineOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_range] at hA hB
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4, a5, a6⟩ := hA
  obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, W, hW, b5⟩ := hB
  have ca (n : ℕ) (hn : n < 7 ∨ 11 ≤ n) : a.den.count n = 0 :=
    List.count_eq_zero.2 fun h => by have := a2 n h; omega
  have cb (n : ℕ) (hn : n < 4 ∨ (7 ≤ n ∧ n < 11) ∨ 14 ≤ n) : b.den.count n = 0 :=
    List.count_eq_zero.2 fun h => by have := b2 n h; omega
  have c0 (n : ℕ) (hn : 4 ≤ n) : [0, 1, 2, 3].count n = 0 :=
    List.count_eq_zero.2 fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
  have hraw (j : Fin 3) : rawD (a.word ++ b.word) ([0, 1, 2, 3] ++ a.den ++ b.den) j =
      rawLine b j := by
    have e1 (n : ℕ) (hn : n < 7 ∨ 11 ≤ n) : ([0, 1, 2, 3] ++ a.den ++ b.den).count n =
        ([0, 1, 2, 3] ++ b.den).count n := by
      simp only [List.count_append, ca n hn, add_zero]
    have e2 : cnt (nOf j) (a.word ++ b.word) = cnt (nOf j) (sl (k 0) :: sl (k 2) :: b.word) := by
      rw [cnt_append, (a4 j).1]
      simp [cnt, nOf, sl]
    have e3 : cnt (mOf j) (a.word ++ b.word) = cnt (mOf j) (sl (k 0) :: sl (k 2) :: b.word) := by
      have e : ∀ j : Fin 3, mOf j (sl (k 0)) + mOf j (sl (k 2)) = ![1, 0, 1] j := by decide
      rw [cnt_append, (a4 j).2, ← e j]
      simp [cnt, add_assoc]
    simp only [rawLine, rawD, e2, e3]
    rw [e1 _ (by fin_cases j <;> simp [photonNo]), e1 _ (by omega), e1 _ (by omega)]
  have hloop (i : Fin 4) : loopPow ([0, 1, 2, 3] ++ a.den ++ b.den) i = loopPow a.den i := by
    simp only [loopPow, List.count_append, c0 _ (show 4 ≤ 7 + i.val by omega),
      cb _ (show _ ∨ (7 ≤ 7 + i.val ∧ 7 + i.val < 11) ∨ _ by omega), zero_add, add_zero]
  have hdiff (i : Fin 2) : ([0, 1, 2, 3] ++ a.den ++ b.den).count (1 + i.val) = 1 := by
    rw [List.count_append, List.count_append, ca _ (by omega), cb _ (by omega)]
    fin_cases i <;> rfl
  refine ⟨fun z hz => ?_, fun n hn => ?_, fun q => ?_, fun i => ?_, ?_, hdiff, fun j => ?_,
    fun c => ?_⟩
  · exact (List.mem_append.1 hz).elim (fun h => .inr (a1 z h)) fun h => .inl (b1 z h)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with (hn | hn) | hn
    · omega
    · have := a2 n hn; omega
    · have := b2 n hn; omega
  · change countF q a.word ≤ 1 ∧ (countF q a.word + countF q b.word = 0 ∨
      countF q a.word + countF q b.word = 2)
    rcases Nat.lt_or_ge q 4 with hq | hq
    · have h1 := a3 q hq
      have h2 := b3 q hq
      omega
    · rw [countF_eq_zero' hq a1]
      rcases Nat.lt_or_ge q 6 with hq' | hq'
      · have h2 := b4 q (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        omega
      · rw [countF_eq_zero hq' b1]
        omega
  · change cnt (pOf F i) (a.word ++ b.word) = loopPow ([0, 1, 2, 3] ++ a.den ++ b.den) i
    have e : cnt (pOf F i) b.word = 0 := List.sum_eq_zero fun x hx => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      exact pOf_lineFactor (b1 z hz)
    rw [hloop, cnt_append, e, add_zero, a5 i, loopPow]
  · exact (hloop 0).symm ▸ a6
  · change 1 ≤ (rawD (a.word ++ b.word) ([0, 1, 2, 3] ++ a.den ++ b.den) j).u
    rw [hraw]
    exact (worst_pos W hW j).trans (b5 j).2.2
  · have h1 := List.all_eq_true.1 (List.all_eq_true.1 (cover_ok F) a ha) W hW
    simp only [covered, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h1
    have h2 : ((codes F).any fun z => okDigits
        (sizesW W (loopPow a.den) (c 0) (c 1) (c 2) (c 3) (c 4)) z.2) = true := by
      cases c 0 <;> cases c 1 <;> cases c 2 <;> cases c 3 <;> cases c 4 <;> simp only [h1]
    obtain ⟨z, hz, h3⟩ := List.any_eq_true.1 h2
    have h4 := Bool.and_eq_true_iff.1 (List.all_eq_true.1 (codes_ok F) z hz)
    refine ⟨_, h4.1, fun i => ?_⟩
    have h5 := okDigits_spec h3 i.val i.2
    rw [← sizesW_get W (loopPow a.den) c i, ← of_decide_eq_true h4.2 i] at h5
    have h6 : loopPow ([0, 1, 2, 3] ++ a.den ++ b.den) = loopPow a.den := funext hloop
    have h7 : ∀ l : Fin 5, (powersQ (a.word, ⟨a.coef * b.coef, b.word,
        [0, 1, 2, 3] ++ a.den ++ b.den⟩) l).Below (worstQ W l) := by
      intro l
      refine Fin.addCases (m := 3) (n := 2) (fun j => ?_) (fun i => ?_) l
      · simp only [powersQ, worstQ, Fin.append_left, hraw]
        exact b5 j
      · simp only [powersQ, worstQ, Fin.append_right, hdiff]
        decide
    change (sizeQ _ (loopPow ([0, 1, 2, 3] ++ a.den ++ b.den)) c i).ok _ = true
    rw [h6]
    revert h5
    refine Fin.addCases (m := 5) (n := 4) (fun l => ?_) (fun m => ?_) i
    · simp only [sizeQ, Fin.append_left]
      exact (h7 l).ok
    · simp only [sizeQ, Fin.append_right]
      exact id

end QED.FourLoop.LoopD

end
