/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel8Int
public import QED.FourLoop.SetTwoB.TwinPanel7Int
public import QED.FourLoop.SetTwoB.TwinPanel6Int
public import QED.FourLoop.SetTwoB.TwinPanel5Int
public import QED.FourLoop.SetTwoB.TwinPanel4Int
public import QED.FourLoop.SetTwoB.TwinPanel3Int
public import QED.FourLoop.SetTwoB.TwinPanel2Int
public import QED.FourLoop.SetTwoB.TwinPanel1Int
public import QED.FourLoop.SetTwoB.TwinPanel0Int
public import QED.FourLoop.SetTwoB.TwinSpaceRound
import Mathlib.Tactic.NormNum

/-!
# The system in `u`: from `1 / 3` to `1 / 1024`

The regular panels are joined. The errors of the functions are the weights of the panels times
`E / 2 ^ 460`, at the start `2 ^ (-375)`, and the integral is a multiple of `2 ^ (-240)`. The
  numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual (Code nil)

namespace QED.ChainPilot.Twin.Space.Path.Low

open Value

/-- The panel 8. -/
theorem step8 : Passage (place 64 3 16 256 (((-5 : ℤ) : ℚ) / ((9 : ℕ) : ℚ)))
    (place 64 3 16 256 (((-1 : ℤ)) : ℚ))
    (fun i => valueAt 376 372 (Panel8.sol.getD i nil) (((-5 : ℤ) : ℚ) / ((9 : ℕ) : ℚ)))
    (fun i => (Panel8.wt.getD i 0 : ℚ))
    ((2 ^ 25 : ℕ) / 2 ^ 400)
    (fun i => valueAt 376 372 (Panel8.sol.getD i nil) (((-1 : ℤ)) : ℚ))
    (fun i => (Panel8.wt.getD i 0 : ℚ))
    ((0x31e9beb75b5340be00000000000 : ℕ) / 2 ^ 460)
    ((-8001328481686357429302721703277920086524187474902037988330513144519441 : ℤ) / 2 ^ 240)
    ((0x75933fe1557db57e73c722c3fed874f7c5dd481fce65418e78256cb : ℕ) / 2 ^ 460) :=
  (Panel8.passage (ε := (0xd12970fbbf5bf0d3788883a17abb1bbd6490ceb862cd1 : ℕ) / 2 ^ 460)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).round (by decide +kernel)

/-- The panel 7. -/
theorem step7 : Passage (place 32 1 16 256 (((1 : ℤ)) : ℚ))
    (place 32 1 16 256 (((-1 : ℤ)) : ℚ))
    (fun i => valueAt 377 372 (Panel7.sol.getD i nil) (((1 : ℤ)) : ℚ))
    (fun i => (Panel7.wt.getD i 0 : ℚ))
    ((0x31e9beb75b5340be00000000000 : ℕ) / 2 ^ 460)
    (fun i => valueAt 377 372 (Panel7.sol.getD i nil) (((-1 : ℤ)) : ℚ))
    (fun i => (Panel7.wt.getD i 0 : ℚ))
    ((0x8e22a052771013298000000000000 : ℕ) / 2 ^ 460)
    ((-28395987155106199226275931855526591627327270421005161930475522459226978 : ℤ) / 2 ^ 240)
    ((0x501daef8127d47a71e4b9cdd9c7645d844dc2e3946114f9831ee522 : ℕ) / 2 ^ 460) :=
  (Panel7.passage (ε := (0x15fd19dac830e5e921b9575f0b64dc2e3946114f9831ee521 : ℕ) / 2 ^ 460)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).round (by decide +kernel)

/-- The panel 6. -/
theorem step6 : Passage (place 32 1 16 512 (((1 : ℤ)) : ℚ))
    (place 32 1 16 512 (((-1 : ℤ)) : ℚ))
    (fun i => valueAt 379 372 (Panel6.sol.getD i nil) (((1 : ℤ)) : ℚ))
    (fun i => (Panel6.wt.getD i 0 : ℚ))
    ((0x8e22a052771013298000000000000 : ℕ) / 2 ^ 460)
    (fun i => valueAt 379 372 (Panel6.sol.getD i nil) (((-1 : ℤ)) : ℚ))
    (fun i => (Panel6.wt.getD i 0 : ℚ))
    ((0x194c09a8b018a548f296300000000000 : ℕ) / 2 ^ 460)
    ((-34367189364086763998369856639076307222138333380141134168835305640646647 : ℤ) / 2 ^ 240)
    ((0x3e9bb200f0556b5664cb8d15b718735a63413e2d07c2d6441119fcf : ℕ) / 2 ^ 460) :=
  (Panel6.passage (ε := (0x1733ac4ab73bae838c08098755872da3413e2d07c2d6441119fce : ℕ) / 2 ^ 460)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).round (by decide +kernel)

/-- The panel 5. -/
theorem step5 : Passage (place 32 1 16 1024 (((1 : ℤ)) : ℚ))
    (place 32 1 16 1024 (((-1 : ℤ)) : ℚ))
    (fun i => valueAt 380 372 (Panel5.sol.getD i nil) (((1 : ℤ)) : ℚ))
    (fun i => (Panel5.wt.getD i 0 : ℚ))
    ((0x194c09a8b018a548f296300000000000 : ℕ) / 2 ^ 460)
    (fun i => valueAt 380 372 (Panel5.sol.getD i nil) (((-1 : ℤ)) : ℚ))
    (fun i => (Panel5.wt.getD i 0 : ℚ))
    ((0x480987815d7a31dcc9f2be500000000000 : ℕ) / 2 ^ 460)
    ((-32900717790639683338894317298779673530954177378211766180916339338950695 : ℤ) / 2 ^ 240)
    ((0x2371ac98b01dc0de13e2160fe3bf9b47f0177fca33fdc467446c9a74f : ℕ) / 2 ^ 460) :=
  (Panel5.passage (ε := (0x2349c8adceb5fbdbd07a785ed9d05831b5177fca33fdc467446c9a74e : ℕ) / 2 ^ 460)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).round (by decide +kernel)

/-- The panel 4. -/
theorem step4 : Passage (place 32 1 16 2048 (((1 : ℤ)) : ℚ))
    (place 32 1 16 2048 (((-1 : ℤ)) : ℚ))
    (fun i => valueAt 382 372 (Panel4.sol.getD i nil) (((1 : ℤ)) : ℚ))
    (fun i => (Panel4.wt.getD i 0 : ℚ))
    ((0x480987815d7a31dcc9f2be500000000000 : ℕ) / 2 ^ 460)
    (fun i => valueAt 382 372 (Panel4.sol.getD i nil) (((-1 : ℤ)) : ℚ))
    (fun i => (Panel4.wt.getD i 0 : ℚ))
    ((0x26769689e2992efb17d3c467c280000000000 : ℕ) / 2 ^ 460)
    ((-27093067793159813321020474783923808081703433790123175984454187017031527 : ℤ) / 2 ^ 240)
    ((0x2de575b0b060234f610ebed1de1dfa774378dec9c0d00f9a036c2b782075f : ℕ) / 2 ^ 460) :=
  (Panel4.passage (ε := (0x2de57594241536092a8488132549f137e95ffd29c0d00f9a036c2b782075e : ℕ) / 2 ^
    460)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).round (by decide +kernel)

/-- The panel 3. -/
theorem step3 : Passage (place 32 1 16 4096 (((1 : ℤ)) : ℚ))
    (place 32 1 16 4096 (((-1 : ℤ)) : ℚ))
    (fun i => valueAt 383 372 (Panel3.sol.getD i nil) (((1 : ℤ)) : ℚ))
    (fun i => (Panel3.wt.getD i 0 : ℚ))
    ((0x26769689e2992efb17d3c467c280000000000 : ℕ) / 2 ^ 460)
    (fun i => valueAt 383 372 (Panel3.sol.getD i nil) (((-1 : ℤ)) : ℚ))
    (fun i => (Panel3.wt.getD i 0 : ℚ))
    ((0x14897180bf2d2a45ba3b584e8e4cf00000000000 : ℕ) / 2 ^ 460)
    ((-20048757102936030456366769746749000834452737773205987618826650796259308 : ℤ) / 2 ^ 240)
    ((0x5f87f15b6e9118da646d8eb66653c7d9f0a3360e53fa4e1ef03797f46f16aa143 : ℕ) / 2 ^ 460) :=
  (Panel3.passage (ε := (0x5f87f15b6e569c9a3db7e0e76b88b588f064b44221da4e1ef03797f46f16aa142 : ℕ) /
    2 ^ 460)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).round (by decide +kernel)

/-- The panel 2. -/
theorem step2 : Passage (place 32 1 16 8192 (((1 : ℤ)) : ℚ))
    (place 32 1 16 8192 (((-1 : ℤ)) : ℚ))
    (fun i => valueAt 385 372 (Panel2.sol.getD i nil) (((1 : ℤ)) : ℚ))
    (fun i => (Panel2.wt.getD i 0 : ℚ))
    ((0x14897180bf2d2a45ba3b584e8e4cf00000000000 : ℕ) / 2 ^ 460)
    (fun i => valueAt 385 372 (Panel2.sol.getD i nil) (((-1 : ℤ)) : ℚ))
    (fun i => (Panel2.wt.getD i 0 : ℚ))
    ((0xaf722ca6e136d821ae02aea9a92eeb920000000000 : ℕ) / 2 ^ 460)
    ((-13742217682575703749410293808041009479821066533768398644746305864005109 : ℤ) / 2 ^ 240)
    ((0x113b623f081bffd85d6c35562a68c15e90c88687c2c75d1c8a3fa6d4de7e5b253299d5 : ℕ) / 2 ^ 460) :=
  (Panel2.passage (ε := (0x113b623f081bffd130ea16954c8832623c1919a46b0e7a9e8a3fa6d4de7e5b253299d4 :
    ℕ) / 2 ^ 460)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).round (by decide +kernel)

/-- The panel 1. -/
theorem step1 : Passage (place 32 1 16 16384 (((1 : ℤ)) : ℚ))
    (place 32 1 16 16384 (((-1 : ℤ)) : ℚ))
    (fun i => valueAt 386 372 (Panel1.sol.getD i nil) (((1 : ℤ)) : ℚ))
    (fun i => (Panel1.wt.getD i 0 : ℚ))
    ((0xaf722ca6e136d821ae02aea9a92eeb920000000000 : ℕ) / 2 ^ 460)
    (fun i => valueAt 386 372 (Panel1.sol.getD i nil) (((-1 : ℤ)) : ℚ))
    (fun i => (Panel1.wt.getD i 0 : ℚ))
    ((0x5dad46375a5ff8867b990f4422b84cf4d580000000000 : ℕ) / 2 ^ 460)
    ((-8920476114540302967852586089964790675071721725333400930452127009787119 : ℤ) / 2 ^ 240)
    ((0x3b98864236179be85a7a97283271a53d14245c04a3f2f49299e029d746c710565fc4af14c7 : ℕ) / 2 ^ 460)
      :=
  (Panel1.passage (ε :=
    (0x3b98864236179be85a78c8fc04de074dffb448656ab69d7e9e6c29d746c710565fc4af14c6 : ℕ) / 2 ^ 460)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).round (by decide +kernel)

/-- The panel 0. -/
theorem step0 : Passage (place 32 1 16 32768 (((1 : ℤ)) : ℚ))
    (place 32 1 16 32768 (((-1 : ℤ)) : ℚ))
    (fun i => valueAt 387 372 (Panel0.sol.getD i nil) (((1 : ℤ)) : ℚ))
    (fun i => (Panel0.wt.getD i 0 : ℚ))
    ((0x5dad46375a5ff8867b990f4422b84cf4d580000000000 : ℕ) / 2 ^ 460)
    (fun i => valueAt 387 372 (Panel0.sol.getD i nil) (((-1 : ℤ)) : ℚ))
    (fun i => (Panel0.wt.getD i 0 : ℚ))
    ((0x960d5d490a335a06ea5adc0432e439db93b8304000000000 : ℕ) / 2 ^ 460)
    ((-5571546760302726267062810031669463937081507647092870606119655292093344 : ℤ) / 2 ^ 240)
    ((0xcc1c17218828b6ad31e76ffeeec330f317c37deb717cc7001ece928244cafbf62a31c915fdb497 : ℕ) / 2 ^
      460) :=
  (Panel0.passage (ε :=
    (0xcc1c17218828b6ad31e76ff989d2d83367b382abc21fb7067ad5c55e44cafbf62a31c915fdb496 : ℕ) / 2 ^
    460)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).round (by decide +kernel)

theorem join7 : joinTest 376 377 372 460 (-1) (1)
    0x31e9beb75b5340be00000000000
    0x31e9beb75b5340be00000000000
    Panel8.sol Panel7.sol Panel8.wt Panel7.wt = true := by decide +kernel

theorem join6 : joinTest 377 379 372 460 (-1) (1)
    0x8e22a052771013298000000000000
    0x8e22a052771013298000000000000
    Panel7.sol Panel6.sol Panel7.wt Panel6.wt = true := by decide +kernel

theorem join5 : joinTest 379 380 372 460 (-1) (1)
    0x194c09a8b018a548f296300000000000
    0x194c09a8b018a548f296300000000000
    Panel6.sol Panel5.sol Panel6.wt Panel5.wt = true := by decide +kernel

theorem join4 : joinTest 380 382 372 460 (-1) (1)
    0x480987815d7a31dcc9f2be500000000000
    0x480987815d7a31dcc9f2be500000000000
    Panel5.sol Panel4.sol Panel5.wt Panel4.wt = true := by decide +kernel

theorem join3 : joinTest 382 383 372 460 (-1) (1)
    0x26769689e2992efb17d3c467c280000000000
    0x26769689e2992efb17d3c467c280000000000
    Panel4.sol Panel3.sol Panel4.wt Panel3.wt = true := by decide +kernel

theorem join2 : joinTest 383 385 372 460 (-1) (1)
    0x14897180bf2d2a45ba3b584e8e4cf00000000000
    0x14897180bf2d2a45ba3b584e8e4cf00000000000
    Panel3.sol Panel2.sol Panel3.wt Panel2.wt = true := by decide +kernel

theorem join1 : joinTest 385 386 372 460 (-1) (1)
    0xaf722ca6e136d821ae02aea9a92eeb920000000000
    0xaf722ca6e136d821ae02aea9a92eeb920000000000
    Panel2.sol Panel1.sol Panel2.wt Panel1.wt = true := by decide +kernel

theorem join0 : joinTest 386 387 372 460 (-1) (1)
    0x5dad46375a5ff8867b990f4422b84cf4d580000000000
    0x5dad46375a5ff8867b990f4422b84cf4d580000000000
    Panel1.sol Panel0.sol Panel1.wt Panel0.wt = true := by decide +kernel

/-- **From `1 / 3` to `1 / 1024`.** -/
theorem passage : Passage (1 / 3) (1 / 1024)
    (fun i => valueAt 376 372 (Panel8.sol.getD i nil) (((-5 : ℤ) : ℚ) / ((9 : ℕ) : ℚ)))
    (fun i => (Panel8.wt.getD i 0 : ℚ))
    ((2 ^ 25 : ℕ) / 2 ^ 400)
    (fun i => valueAt 387 372 (Panel0.sol.getD i nil) (((-1 : ℤ)) : ℚ))
    (fun i => (Panel0.wt.getD i 0 : ℚ))
    ((0x960d5d490a335a06ea5adc0432e439db93b8304000000000 : ℕ) / 2 ^ 460)
    ((-179041288245033580754555761957008565475074436123783934053156606562520168 : ℤ) / 2 ^ 240)
    ((0xcc1c52ba1fa654fc57dfdadd5f7ed9de177a0ebe47ef39dd9de85e539178c530d299789b488ee0 : ℕ) / 2 ^
      460) := by
  have h7 := step8.join step7 join7 (by norm_num [place]) (by norm_num [place])
  have h6 := h7.join step6 join6 (by norm_num [place]) (by norm_num [place])
  have h5 := h6.join step5 join5 (by norm_num [place]) (by norm_num [place])
  have h4 := h5.join step4 join4 (by norm_num [place]) (by norm_num [place])
  have h3 := h4.join step3 join3 (by norm_num [place]) (by norm_num [place])
  have h2 := h3.join step2 join2 (by norm_num [place]) (by norm_num [place])
  have h1 := h2.join step1 join1 (by norm_num [place]) (by norm_num [place])
  have h0 := h1.join step0 join0 (by norm_num [place]) (by norm_num [place])
  have h := h0.round (J' :=
    (-179041288245033580754555761957008565475074436123783934053156606562520168 : ℤ) / 2 ^ 240)
    (ε' := (0xcc1c52ba1fa654fc57dfdadd5f7ed9de177a0ebe47ef39dd9de85e539178c530d299789b488ee0 : ℕ) /
      2 ^ 460) (by decide +kernel)
  rwa [show (place 64 3 16 256 (((-5 : ℤ) : ℚ) / ((9 : ℕ) : ℚ))) = 1 / 3 by norm_num [place],
    show (place 32 1 16 32768 (((-1 : ℤ)) : ℚ)) = 1 / 1024 by norm_num [place]] at h

end QED.ChainPilot.Twin.Space.Path.Low

end
