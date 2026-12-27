/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel8Int
public import QED.FourLoop.SetTwoB.TwinPanel9Int
public import QED.FourLoop.SetTwoB.TwinPanel10Int
public import QED.FourLoop.SetTwoB.TwinPanel11Int
public import QED.FourLoop.SetTwoB.TwinPanel12Int
public import QED.FourLoop.SetTwoB.TwinPanel13Int
public import QED.FourLoop.SetTwoB.TwinSpaceRound
import Mathlib.Tactic.NormNum

/-!
# The system in `u`: from `1 / 3` to `63 / 64`

The regular panels are joined. The errors of the functions are the weights of the panels times
`E / 2 ^ 460`, at the start `2 ^ (-375)`, and the integral is a multiple of `2 ^ (-240)`. The
  numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual (Code nil)

namespace QED.ChainPilot.Twin.Space.Path.High

open Value

/-- The panel 8. -/
theorem step8 : Passage (place 64 3 16 256 (((-5 : ℤ) : ℚ) / ((9 : ℕ) : ℚ)))
    (place 64 3 16 256 (((1 : ℤ)) : ℚ))
    (fun i => valueAt 376 372 (Panel8.sol.getD i nil) (((-5 : ℤ) : ℚ) / ((9 : ℕ) : ℚ)))
    (fun i => (Panel8.wt.getD i 0 : ℚ))
    ((2 ^ 25 : ℕ) / 2 ^ 400)
    (fun i => valueAt 376 372 (Panel8.sol.getD i nil) (((1 : ℤ)) : ℚ))
    (fun i => (Panel8.wt.getD i 0 : ℚ))
    ((0x31e9beb75b5340be00000000000 : ℕ) / 2 ^ 460)
    ((7879563346720171889952066961287461497264688249244253266104506152295148 : ℤ) / 2 ^ 240)
    ((0x76be63443d5c4871ba6c8024ad93eff790cb01dd05df4a13c5972e3 : ℕ) / 2 ^ 460) :=
  (Panel8.passage (ε := (0x2dc110b711dc1cae425ddccb52d8ee116dffad38559cdb : ℕ) / 2 ^ 460)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).round (by decide +kernel)

/-- The panel 9. -/
theorem step9 : Passage (place 160 1 16 256 (((-1 : ℤ)) : ℚ))
    (place 160 1 16 256 (((1 : ℤ)) : ℚ))
    (fun i => valueAt 379 372 (Panel9.sol.getD i nil) (((-1 : ℤ)) : ℚ))
    (fun i => (Panel9.wt.getD i 0 : ℚ))
    ((0x31e9beb75b5340be00000000000 : ℕ) / 2 ^ 460)
    (fun i => valueAt 379 372 (Panel9.sol.getD i nil) (((1 : ℤ)) : ℚ))
    (fun i => (Panel9.wt.getD i 0 : ℚ))
    ((0x2f60e01684409d65a200000000000 : ℕ) / 2 ^ 460)
    ((408221648811121298557536874954392343581788457471408862900364404087607 : ℤ) / 2 ^ 240)
    ((0x357570c004b99dd6573d2807b1c17bd32067136a8f0b647bea5ff20 : ℕ) / 2 ^ 460) :=
  (Panel9.passage (ε := (0x59d979bfc764d6c8850b114efa2067136a8f0b647bea5ff1f : ℕ) / 2 ^ 460)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).round (by decide +kernel)

/-- The panel 10. -/
theorem step10 : Passage (place 192 1 16 256 (((-1 : ℤ)) : ℚ))
    (place 192 1 16 256 (((1 : ℤ)) : ℚ))
    (fun i => valueAt 384 372 (Panel10.sol.getD i nil) (((-1 : ℤ)) : ℚ))
    (fun i => (Panel10.wt.getD i 0 : ℚ))
    ((0x2f60e01684409d65a200000000000 : ℕ) / 2 ^ 460)
    (fun i => valueAt 384 372 (Panel10.sol.getD i nil) (((1 : ℤ)) : ℚ))
    (fun i => (Panel10.wt.getD i 0 : ℚ))
    ((0x8010f0e834f61cbdd998cc00000000000 : ℕ) / 2 ^ 460)
    ((80834726100296014391705121687484194566161008078327567922648041972102 : ℤ) / 2 ^ 240)
    ((0x2a9d768929e10f34f6fbe7abd552419ce8a1f7e190d5222c6c743e5f : ℕ) / 2 ^ 460) :=
  (Panel10.passage (ε := (0x2463360f153ae3016479df731cd1a86fb6a1f7e190d5222c6c743e5e : ℕ) / 2 ^ 460)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).round (by decide +kernel)

/-- The panel 11. -/
theorem step11 : Passage (place 448 1 16 512 (((-1 : ℤ)) : ℚ))
    (place 448 1 16 512 (((1 : ℤ)) : ℚ))
    (fun i => valueAt 390 372 (Panel11.sol.getD i nil) (((-1 : ℤ)) : ℚ))
    (fun i => (Panel11.wt.getD i 0 : ℚ))
    ((0x8010f0e834f61cbdd998cc00000000000 : ℕ) / 2 ^ 460)
    (fun i => valueAt 390 372 (Panel11.sol.getD i nil) (((1 : ℤ)) : ℚ))
    (fun i => (Panel11.wt.getD i 0 : ℚ))
    ((0x15a2b4adefac8466e35ab526cb000000000000 : ℕ) / 2 ^ 460)
    ((5482608381130732874666565068518825276368180223557818204856563989102 : ℤ) / 2 ^ 240)
    ((0xab8968aefd2431b2687f9e5742419b00bfacc851f3d648dc3bf351df2c0425 : ℕ) / 2 ^ 460) :=
  (Panel11.passage (ε := (0xab8968a9cc9887230ae3ef6e2eb7d5512bd234d7f3d648dc3bf351df2c0424 : ℕ) / 2
    ^ 460)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).round (by decide +kernel)

/-- The panel 12. -/
theorem step12 : Passage (place 960 1 16 1024 (((-1 : ℤ)) : ℚ))
    (place 960 1 16 1024 (((1 : ℤ)) : ℚ))
    (fun i => valueAt 395 372 (Panel12.sol.getD i nil) (((-1 : ℤ)) : ℚ))
    (fun i => (Panel12.wt.getD i 0 : ℚ))
    ((0x15a2b4adefac8466e35ab526cdfffffffece01 : ℕ) / 2 ^ 460)
    (fun i => valueAt 395 372 (Panel12.sol.getD i nil) (((1 : ℤ)) : ℚ))
    (fun i => (Panel12.wt.getD i 0 : ℚ))
    ((0xaf722ca9ed69f6a1c7d925e60349f137f64ea209f1 : ℕ) / 2 ^ 460)
    ((483603593532850642995841650303265559764196706697398646710550325088 : ℤ) / 2 ^ 240)
    ((0x55ae907bf19b44acb6d64f9428464d725d90926657dbdf27d9a9d59f2bcd1aa824fd3 : ℕ) / 2 ^ 460) :=
  (Panel12.passage (ε := (0x55ae907bf19b44a3b3048e4379ed2aa04718d7decfef3667d9a9d59f2bcd1aa824fd2 :
    ℕ) / 2 ^ 460)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).round (by decide +kernel)

/-- The panel 13. -/
theorem step13 : Passage (place 1984 1 16 2048 (((-1 : ℤ)) : ℚ))
    (place 1984 1 16 2048 (((1 : ℤ)) : ℚ))
    (fun i => valueAt 401 372 (Panel13.sol.getD i nil) (((-1 : ℤ)) : ℚ))
    (fun i => (Panel13.wt.getD i 0 : ℚ))
    ((0xaf722ca9ed69f6a1c7d925e60349f437f64ea0d7f2 : ℕ) / 2 ^ 460)
    (fun i => valueAt 401 372 (Panel13.sol.getD i nil) (((1 : ℤ)) : ℚ))
    (fun i => (Panel13.wt.getD i 0 : ℚ))
    ((0x58eb79a81635262d27d3bb96f2b3af8ac114231bbc1d0d2 : ℕ) / 2 ^ 460)
    ((49982508686726054811029231921879390273975577269906741384747005331 : ℤ) / 2 ^ 240)
    ((0x2e7018653f26faf3c5b71ceff41a81d2179734601c3be128c10da529732552dbbafb5fdc6118 : ℕ) / 2 ^
      460) :=
  (Panel13.passage (ε :=
    (0x2e7018653f26faf3c5b71aa3c641891e9e5b998447769821d8996f29732552dbbafb5fdc6117 : ℕ) / 2 ^ 460)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).round (by decide +kernel)

theorem join9 : joinTest 376 379 372 460 (1) (-1)
    0x31e9beb75b5340be00000000000
    0x31e9beb75b5340be00000000000
    Panel8.sol Panel9.sol Panel8.wt Panel9.wt = true := by decide +kernel

theorem join10 : joinTest 379 384 372 460 (1) (-1)
    0x2f60e01684409d65a200000000000
    0x2f60e01684409d65a200000000000
    Panel9.sol Panel10.sol Panel9.wt Panel10.wt = true := by decide +kernel

theorem join11 : joinTest 384 390 372 460 (1) (-1)
    0x8010f0e834f61cbdd998cc00000000000
    0x8010f0e834f61cbdd998cc00000000000
    Panel10.sol Panel11.sol Panel10.wt Panel11.wt = true := by decide +kernel

theorem join12 : joinTest 390 395 372 460 (1) (-1)
    0x15a2b4adefac8466e35ab526cb000000000000
    0x15a2b4adefac8466e35ab526cdfffffffece01
    Panel11.sol Panel12.sol Panel11.wt Panel12.wt = true := by decide +kernel

theorem join13 : joinTest 395 401 372 460 (1) (-1)
    0xaf722ca9ed69f6a1c7d925e60349f137f64ea209f1
    0xaf722ca9ed69f6a1c7d925e60349f437f64ea0d7f2
    Panel12.sol Panel13.sol Panel12.wt Panel13.wt = true := by decide +kernel

/-- **From `1 / 3` to `63 / 64`.** -/
theorem passage : Passage (1 / 3) (63 / 64)
    (fun i => valueAt 376 372 (Panel8.sol.getD i nil) (((-5 : ℤ) : ℚ) / ((9 : ℕ) : ℚ)))
    (fun i => (Panel8.wt.getD i 0 : ℚ))
    ((2 ^ 25 : ℕ) / 2 ^ 400)
    (fun i => valueAt 401 372 (Panel13.sol.getD i nil) (((1 : ℤ)) : ℚ))
    (fun i => (Panel13.wt.getD i 0 : ℚ))
    ((0x58eb79a81635262d27d3bb96f2b3af8ac114231bbc1d0d2 : ℕ) / 2 ^ 460)
    ((8374635916114939512473782393880082005639044067301514820520470459674378 : ℤ) / 2 ^ 240)
    ((0x2e70186a9a10035e68d44c19397a9b7f8933dadeb90ea39583ed7d4ffd41932e383450fe6572 : ℕ) / 2 ^
      460) := by
  have h9 := step8.join step9 join9 (by norm_num [place]) (by norm_num [place])
  have h10 := h9.join step10 join10 (by norm_num [place]) (by norm_num [place])
  have h11 := h10.join step11 join11 (by norm_num [place]) (by norm_num [place])
  have h12 := h11.join step12 join12 (by norm_num [place]) (by norm_num [place])
  have h13 := h12.join step13 join13 (by norm_num [place]) (by norm_num [place])
  have h := h13.round (J' :=
    (8374635916114939512473782393880082005639044067301514820520470459674378 : ℤ) / 2 ^ 240)
    (ε' := (0x2e70186a9a10035e68d44c19397a9b7f8933dadeb90ea39583ed7d4ffd41932e383450fe6572 : ℕ) / 2
      ^ 460) (by decide +kernel)
  rwa [show (place 64 3 16 256 (((-5 : ℤ) : ℚ) / ((9 : ℕ) : ℚ))) = 1 / 3 by norm_num [place],
    show (place 1984 1 16 2048 (((1 : ℤ)) : ℚ)) = 63 / 64 by norm_num [place]] at h

end QED.ChainPilot.Twin.Space.Path.High

end
