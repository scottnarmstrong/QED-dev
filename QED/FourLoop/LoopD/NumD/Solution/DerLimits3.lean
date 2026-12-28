/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Values
public import QED.FourLoop.LoopD.NumD.Solution.Derivs

/-!
# The relations of the derivatives tend to zero, part 3
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB QED.FourLoop.LoopB.Passage QED.FourLoop.LoopB.NumberB

variable {bad : Finset ℝ}

theorem D.lim231 : ((D.rel 231).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d231_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim232 : ((D.rel 232).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d232_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim233 : ((D.rel 233).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d233_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim234 : ((D.rel 234).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d234_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim235 : ((D.rel 235).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d235_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim236 : ((D.rel 236).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d236_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim237 : ((D.rel 237).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d237_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim238 : ((D.rel 238).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d238_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim239 : ((D.rel 239).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d239_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim240 : ((D.rel 240).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d240_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim241 : ((D.rel 241).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d241_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim242 : ((D.rel 242).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d242_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim243 : ((D.rel 243).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d243_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim244 : ((D.rel 244).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d244_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim245 : ((D.rel 245).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d245_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim246 : ((D.rel 246).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d246_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim247 : ((D.rel 247).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d247_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim248 : ((D.rel 248).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d248_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim249 : ((D.rel 249).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d249_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim250 : ((D.rel 250).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d250_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim251 : ((D.rel 251).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d251_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim252 : ((D.rel 252).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d252_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim253 : ((D.rel 253).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d253_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim254 : ((D.rel 254).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d254_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim255 : ((D.rel 255).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d255_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim256 : ((D.rel 256).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d256_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim257 : ((D.rel 257).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d257_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim258 : ((D.rel 258).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d258_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim259 : ((D.rel 259).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d259_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim260 : ((D.rel 260).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d260_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim261 : ((D.rel 261).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d261_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim262 : ((D.rel 262).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d262_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim263 : ((D.rel 263).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d263_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim264 : ((D.rel 264).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d264_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim265 : ((D.rel 265).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d265_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim266 : ((D.rel 266).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d266_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim267 : ((D.rel 267).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d267_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim268 : ((D.rel 268).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d268_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim269 : ((D.rel 269).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d269_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim270 : ((D.rel 270).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d270_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim271 : ((D.rel 271).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d271_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim272 : ((D.rel 272).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d272_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim273 : ((D.rel 273).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d273_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim274 : ((D.rel 274).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d274_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim275 : ((D.rel 275).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d275_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim276 : ((D.rel 276).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d276_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim277 : ((D.rel 277).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d277_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim278 : ((D.rel 278).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d278_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim279 : ((D.rel 279).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d279_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim280 : ((D.rel 280).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d280_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim281 : ((D.rel 281).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d281_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim282 : ((D.rel 282).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d282_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim283 : ((D.rel 283).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d283_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim284 : ((D.rel 284).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d284_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim285 : ((D.rel 285).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d285_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim286 : ((D.rel 286).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d286_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim287 : ((D.rel 287).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d287_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim288 : ((D.rel 288).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d288_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim289 : ((D.rel 289).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d289_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim290 : ((D.rel 290).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d290_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim291 : ((D.rel 291).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d291_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim292 : ((D.rel 292).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d292_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim293 : ((D.rel 293).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d293_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim294 : ((D.rel 294).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d294_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim295 : ((D.rel 295).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d295_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim296 : ((D.rel 296).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d296_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim297 : ((D.rel 297).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d297_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim298 : ((D.rel 298).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d298_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim299 : ((D.rel 299).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d299_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim300 : ((D.rel 300).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d300_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim301 : ((D.rel 301).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d301_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim302 : ((D.rel 302).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d302_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim303 : ((D.rel 303).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d303_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim304 : ((D.rel 304).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d304_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim305 : ((D.rel 305).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d305_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim306 : ((D.rel 306).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d306_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim307 : ((D.rel 307).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d307_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

theorem D.lim308 : ((D.rel 308).form D.col).Vanishes bad W :=
  GroupData.relVanishes_own System3.d308_vanishes (by decide +kernel) rfl
    (agree_spec (by decide +kernel))

end QED.FourLoop.LoopD.NumD.Solution
