/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.ProductSplit
public import QED.FourLoop.GroupV.SetThree.Path.Columns
public import QED.FourLoop.GroupV.SetThree.Path.ProductRows
public import QED.FourLoop.GroupV.SetThree.Path.RowFactors
public import QED.FourLoop.GroupV.SetThree.Path.Limits03
public import QED.FourLoop.GroupV.SetThree.Path.Limits04

/-!
# Products of the rows of the path of set 3 with the change of columns: the rows 237 to 378

The kernel checks for each row that its products with the 438 new columns have the limits of the
table `Limits`, by the test of `RowProducts`. The numbers in a theorem are the bits of a digit, the
number of powers of `z` for which there is room, and the largest power of `d - 4` in the
denominators of the columns.

The row 360 is the largest one; its test is done in two parts.
-/

-- one theorem after the other: together they would need more than 14 GB
set_option Elab.async false

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.Path.Products

open QED.Algebra.RatCert.Replay RowFactors Columns

theorem products237 :
    checkProducts factors groups 432 94 4 ProductRows.row237 Limits.row237 = true := by
  decide +kernel

theorem products238 :
    checkProducts factors groups 432 92 4 ProductRows.row238 Limits.row238 = true := by
  decide +kernel

theorem products239 :
    checkProducts factors groups 432 94 4 ProductRows.row239 Limits.row239 = true := by
  decide +kernel

theorem products240 :
    checkProducts factors groups 432 93 4 ProductRows.row240 Limits.row240 = true := by
  decide +kernel

theorem products241 :
    checkProducts factors groups 432 83 4 ProductRows.row241 Limits.row241 = true := by
  decide +kernel

theorem products242 :
    checkProducts factors groups 432 88 4 ProductRows.row242 Limits.row242 = true := by
  decide +kernel

theorem products243 :
    checkProducts factors groups 432 88 4 ProductRows.row243 Limits.row243 = true := by
  decide +kernel

theorem products244 :
    checkProducts factors groups 432 86 4 ProductRows.row244 Limits.row244 = true := by
  decide +kernel

theorem products245 :
    checkProducts factors groups 432 86 4 ProductRows.row245 Limits.row245 = true := by
  decide +kernel

theorem products246 :
    checkProducts factors groups 432 92 4 ProductRows.row246 Limits.row246 = true := by
  decide +kernel

theorem products247 :
    checkProducts factors groups 432 89 4 ProductRows.row247 Limits.row247 = true := by
  decide +kernel

theorem products248 :
    checkProducts factors groups 432 90 4 ProductRows.row248 Limits.row248 = true := by
  decide +kernel

theorem products249 :
    checkProducts factors groups 432 91 4 ProductRows.row249 Limits.row249 = true := by
  decide +kernel

theorem products250 :
    checkProducts factors groups 432 91 4 ProductRows.row250 Limits.row250 = true := by
  decide +kernel

theorem products251 :
    checkProducts factors groups 432 85 4 ProductRows.row251 Limits.row251 = true := by
  decide +kernel

theorem products252 :
    checkProducts factors groups 432 87 4 ProductRows.row252 Limits.row252 = true := by
  decide +kernel

theorem products253 :
    checkProducts factors groups 432 83 4 ProductRows.row253 Limits.row253 = true := by
  decide +kernel

theorem products254 :
    checkProducts factors groups 432 87 4 ProductRows.row254 Limits.row254 = true := by
  decide +kernel

theorem products255 :
    checkProducts factors groups 432 87 4 ProductRows.row255 Limits.row255 = true := by
  decide +kernel

theorem products256 :
    checkProducts factors groups 432 87 4 ProductRows.row256 Limits.row256 = true := by
  decide +kernel

theorem products257 :
    checkProducts factors groups 432 91 4 ProductRows.row257 Limits.row257 = true := by
  decide +kernel

theorem products258 :
    checkProducts factors groups 432 90 4 ProductRows.row258 Limits.row258 = true := by
  decide +kernel

theorem products259 :
    checkProducts factors groups 432 89 4 ProductRows.row259 Limits.row259 = true := by
  decide +kernel

theorem products260 :
    checkProducts factors groups 432 83 4 ProductRows.row260 Limits.row260 = true := by
  decide +kernel

theorem products261 :
    checkProducts factors groups 432 85 4 ProductRows.row261 Limits.row261 = true := by
  decide +kernel

theorem products262 :
    checkProducts factors groups 432 85 4 ProductRows.row262 Limits.row262 = true := by
  decide +kernel

theorem products263 :
    checkProducts factors groups 432 85 4 ProductRows.row263 Limits.row263 = true := by
  decide +kernel

theorem products264 :
    checkProducts factors groups 432 93 4 ProductRows.row264 Limits.row264 = true := by
  decide +kernel

theorem products265 :
    checkProducts factors groups 432 89 4 ProductRows.row265 Limits.row265 = true := by
  decide +kernel

theorem products266 :
    checkProducts factors groups 432 93 4 ProductRows.row266 Limits.row266 = true := by
  decide +kernel

theorem products267 :
    checkProducts factors groups 432 92 4 ProductRows.row267 Limits.row267 = true := by
  decide +kernel

theorem products268 :
    checkProducts factors groups 432 93 4 ProductRows.row268 Limits.row268 = true := by
  decide +kernel

theorem products269 :
    checkProducts factors groups 432 92 4 ProductRows.row269 Limits.row269 = true := by
  decide +kernel

theorem products270 :
    checkProducts factors groups 432 89 4 ProductRows.row270 Limits.row270 = true := by
  decide +kernel

theorem products271 :
    checkProducts factors groups 432 91 4 ProductRows.row271 Limits.row271 = true := by
  decide +kernel

theorem products272 :
    checkProducts factors groups 432 93 4 ProductRows.row272 Limits.row272 = true := by
  decide +kernel

theorem products273 :
    checkProducts factors groups 432 93 4 ProductRows.row273 Limits.row273 = true := by
  decide +kernel

theorem products274 :
    checkProducts factors groups 432 85 4 ProductRows.row274 Limits.row274 = true := by
  decide +kernel

theorem products275 :
    checkProducts factors groups 432 85 4 ProductRows.row275 Limits.row275 = true := by
  decide +kernel

theorem products276 :
    checkProducts factors groups 432 86 4 ProductRows.row276 Limits.row276 = true := by
  decide +kernel

theorem products277 :
    checkProducts factors groups 432 89 4 ProductRows.row277 Limits.row277 = true := by
  decide +kernel

theorem products278 :
    checkProducts factors groups 432 91 4 ProductRows.row278 Limits.row278 = true := by
  decide +kernel

theorem products279 :
    checkProducts factors groups 432 88 4 ProductRows.row279 Limits.row279 = true := by
  decide +kernel

theorem products280 :
    checkProducts factors groups 432 88 4 ProductRows.row280 Limits.row280 = true := by
  decide +kernel

theorem products281 :
    checkProducts factors groups 432 85 4 ProductRows.row281 Limits.row281 = true := by
  decide +kernel

theorem products282 :
    checkProducts factors groups 432 90 4 ProductRows.row282 Limits.row282 = true := by
  decide +kernel

theorem products283 :
    checkProducts factors groups 432 89 4 ProductRows.row283 Limits.row283 = true := by
  decide +kernel

theorem products284 :
    checkProducts factors groups 432 82 4 ProductRows.row284 Limits.row284 = true := by
  decide +kernel

theorem products285 :
    checkProducts factors groups 432 86 4 ProductRows.row285 Limits.row285 = true := by
  decide +kernel

theorem products286 :
    checkProducts factors groups 432 89 4 ProductRows.row286 Limits.row286 = true := by
  decide +kernel

theorem products287 :
    checkProducts factors groups 432 86 4 ProductRows.row287 Limits.row287 = true := by
  decide +kernel

theorem products288 :
    checkProducts factors groups 432 87 4 ProductRows.row288 Limits.row288 = true := by
  decide +kernel

theorem products289 :
    checkProducts factors groups 432 82 4 ProductRows.row289 Limits.row289 = true := by
  decide +kernel

theorem products290 :
    checkProducts factors groups 432 88 4 ProductRows.row290 Limits.row290 = true := by
  decide +kernel

theorem products291 :
    checkProducts factors groups 432 92 4 ProductRows.row291 Limits.row291 = true := by
  decide +kernel

theorem products292 :
    checkProducts factors groups 432 90 4 ProductRows.row292 Limits.row292 = true := by
  decide +kernel

theorem products293 :
    checkProducts factors groups 432 90 4 ProductRows.row293 Limits.row293 = true := by
  decide +kernel

theorem products294 :
    checkProducts factors groups 432 88 4 ProductRows.row294 Limits.row294 = true := by
  decide +kernel

theorem products295 :
    checkProducts factors groups 432 90 4 ProductRows.row295 Limits.row295 = true := by
  decide +kernel

theorem products296 :
    checkProducts factors groups 432 90 4 ProductRows.row296 Limits.row296 = true := by
  decide +kernel

theorem products297 :
    checkProducts factors groups 432 90 4 ProductRows.row297 Limits.row297 = true := by
  decide +kernel

theorem products298 :
    checkProducts factors groups 432 90 4 ProductRows.row298 Limits.row298 = true := by
  decide +kernel

theorem products299 :
    checkProducts factors groups 432 86 4 ProductRows.row299 Limits.row299 = true := by
  decide +kernel

theorem products300 :
    checkProducts factors groups 432 88 4 ProductRows.row300 Limits.row300 = true := by
  decide +kernel

theorem products301 :
    checkProducts factors groups 432 86 4 ProductRows.row301 Limits.row301 = true := by
  decide +kernel

theorem products302 :
    checkProducts factors groups 432 87 4 ProductRows.row302 Limits.row302 = true := by
  decide +kernel

theorem products303 :
    checkProducts factors groups 432 89 4 ProductRows.row303 Limits.row303 = true := by
  decide +kernel

theorem products304 :
    checkProducts factors groups 432 90 4 ProductRows.row304 Limits.row304 = true := by
  decide +kernel

theorem products305 :
    checkProducts factors groups 432 91 4 ProductRows.row305 Limits.row305 = true := by
  decide +kernel

theorem products306 :
    checkProducts factors groups 432 91 4 ProductRows.row306 Limits.row306 = true := by
  decide +kernel

theorem products307 :
    checkProducts factors groups 432 92 4 ProductRows.row307 Limits.row307 = true := by
  decide +kernel

theorem products308 :
    checkProducts factors groups 432 94 4 ProductRows.row308 Limits.row308 = true := by
  decide +kernel

theorem products309 :
    checkProducts factors groups 432 84 4 ProductRows.row309 Limits.row309 = true := by
  decide +kernel

theorem products310 :
    checkProducts factors groups 432 83 4 ProductRows.row310 Limits.row310 = true := by
  decide +kernel

theorem products311 :
    checkProducts factors groups 432 82 4 ProductRows.row311 Limits.row311 = true := by
  decide +kernel

theorem products312 :
    checkProducts factors groups 432 82 4 ProductRows.row312 Limits.row312 = true := by
  decide +kernel

theorem products313 :
    checkProducts factors groups 432 82 4 ProductRows.row313 Limits.row313 = true := by
  decide +kernel

theorem products314 :
    checkProducts factors groups 432 87 4 ProductRows.row314 Limits.row314 = true := by
  decide +kernel

theorem products315 :
    checkProducts factors groups 432 88 4 ProductRows.row315 Limits.row315 = true := by
  decide +kernel

theorem products316 :
    checkProducts factors groups 432 91 4 ProductRows.row316 Limits.row316 = true := by
  decide +kernel

theorem products317 :
    checkProducts factors groups 432 91 4 ProductRows.row317 Limits.row317 = true := by
  decide +kernel

theorem products318 :
    checkProducts factors groups 432 83 4 ProductRows.row318 Limits.row318 = true := by
  decide +kernel

theorem products319 :
    checkProducts factors groups 432 84 4 ProductRows.row319 Limits.row319 = true := by
  decide +kernel

theorem products320 :
    checkProducts factors groups 432 88 4 ProductRows.row320 Limits.row320 = true := by
  decide +kernel

theorem products321 :
    checkProducts factors groups 432 89 4 ProductRows.row321 Limits.row321 = true := by
  decide +kernel

theorem products322 :
    checkProducts factors groups 432 85 4 ProductRows.row322 Limits.row322 = true := by
  decide +kernel

theorem products323 :
    checkProducts factors groups 432 86 4 ProductRows.row323 Limits.row323 = true := by
  decide +kernel

theorem products324 :
    checkProducts factors groups 432 86 4 ProductRows.row324 Limits.row324 = true := by
  decide +kernel

theorem products325 :
    checkProducts factors groups 432 85 4 ProductRows.row325 Limits.row325 = true := by
  decide +kernel

theorem products326 :
    checkProducts factors groups 432 91 4 ProductRows.row326 Limits.row326 = true := by
  decide +kernel

theorem products327 :
    checkProducts factors groups 432 90 4 ProductRows.row327 Limits.row327 = true := by
  decide +kernel

theorem products328 :
    checkProducts factors groups 432 87 4 ProductRows.row328 Limits.row328 = true := by
  decide +kernel

theorem products329 :
    checkProducts factors groups 432 88 4 ProductRows.row329 Limits.row329 = true := by
  decide +kernel

theorem products330 :
    checkProducts factors groups 432 89 4 ProductRows.row330 Limits.row330 = true := by
  decide +kernel

theorem products331 :
    checkProducts factors groups 432 88 4 ProductRows.row331 Limits.row331 = true := by
  decide +kernel

theorem products332 :
    checkProducts factors groups 432 83 4 ProductRows.row332 Limits.row332 = true := by
  decide +kernel

theorem products333 :
    checkProducts factors groups 432 82 4 ProductRows.row333 Limits.row333 = true := by
  decide +kernel

theorem products334 :
    checkProducts factors groups 432 85 4 ProductRows.row334 Limits.row334 = true := by
  decide +kernel

theorem products335 :
    checkProducts factors groups 432 87 4 ProductRows.row335 Limits.row335 = true := by
  decide +kernel

theorem products336 :
    checkProducts factors groups 432 93 4 ProductRows.row336 Limits.row336 = true := by
  decide +kernel

theorem products337 :
    checkProducts factors groups 432 93 4 ProductRows.row337 Limits.row337 = true := by
  decide +kernel

theorem products338 :
    checkProducts factors groups 432 91 4 ProductRows.row338 Limits.row338 = true := by
  decide +kernel

theorem products339 :
    checkProducts factors groups 432 90 4 ProductRows.row339 Limits.row339 = true := by
  decide +kernel

theorem products340 :
    checkProducts factors groups 432 84 4 ProductRows.row340 Limits.row340 = true := by
  decide +kernel

theorem products341 :
    checkProducts factors groups 432 87 4 ProductRows.row341 Limits.row341 = true := by
  decide +kernel

theorem products342 :
    checkProducts factors groups 432 86 4 ProductRows.row342 Limits.row342 = true := by
  decide +kernel

theorem products343 :
    checkProducts factors groups 432 86 4 ProductRows.row343 Limits.row343 = true := by
  decide +kernel

theorem products344 :
    checkProducts factors groups 432 91 4 ProductRows.row344 Limits.row344 = true := by
  decide +kernel

theorem products345 :
    checkProducts factors groups 432 90 4 ProductRows.row345 Limits.row345 = true := by
  decide +kernel

theorem products346 :
    checkProducts factors groups 432 86 4 ProductRows.row346 Limits.row346 = true := by
  decide +kernel

theorem products347 :
    checkProducts factors groups 432 87 4 ProductRows.row347 Limits.row347 = true := by
  decide +kernel

theorem products348 :
    checkProducts factors groups 432 88 4 ProductRows.row348 Limits.row348 = true := by
  decide +kernel

theorem products349 :
    checkProducts factors groups 432 82 4 ProductRows.row349 Limits.row349 = true := by
  decide +kernel

theorem products350 :
    checkProducts factors groups 432 85 4 ProductRows.row350 Limits.row350 = true := by
  decide +kernel

theorem products351 :
    checkProducts factors groups 432 82 4 ProductRows.row351 Limits.row351 = true := by
  decide +kernel

theorem products352 :
    checkProducts factors groups 432 83 4 ProductRows.row352 Limits.row352 = true := by
  decide +kernel

theorem products353 :
    checkProducts factors groups 432 85 4 ProductRows.row353 Limits.row353 = true := by
  decide +kernel

theorem products354 :
    checkProducts factors groups 432 88 4 ProductRows.row354 Limits.row354 = true := by
  decide +kernel

theorem products355 :
    checkProducts factors groups 432 91 4 ProductRows.row355 Limits.row355 = true := by
  decide +kernel

theorem products356 :
    checkProducts factors groups 432 91 4 ProductRows.row356 Limits.row356 = true := by
  decide +kernel

theorem products357 :
    checkProducts factors groups 432 82 4 ProductRows.row357 Limits.row357 = true := by
  decide +kernel

theorem products358 :
    checkProducts factors groups 432 82 4 ProductRows.row358 Limits.row358 = true := by
  decide +kernel

theorem products359 :
    checkProducts factors groups 432 82 4 ProductRows.row359 Limits.row359 = true := by
  decide +kernel

/-- The first groups of columns. -/
noncomputable def firstGroups : ColumnGroupList :=
  .c group0 (.c group1 (.c group2 (.c group3 (.c group4 (.c group5 (.c group6 (.c group7 (.c
  group8 (.c group9 (.c group10 (.c group11 (.c group12 .z))))))))))))

/-- The other groups of columns. -/
noncomputable def lastGroups : ColumnGroupList :=
  .c group13 (.c group14 (.c group15 (.c group16 (.c group17 (.c group18 (.c group19 (.c group20
  (.c group21 (.c group22 (.c group23 (.c group24 .z)))))))))))

theorem firstGroups_append : firstGroups.append lastGroups = groups := rfl

theorem products360First : checkProducts factors firstGroups 432 178 4 ProductRows.row360
    Limits.row360 = true := by
  decide +kernel

theorem products360Last : checkProducts factors lastGroups 432 178 4 ProductRows.row360
    Limits.row360 = true := by
  decide +kernel

theorem products360 :
    checkProducts factors groups 432 178 4 ProductRows.row360 Limits.row360 = true :=
  firstGroups_append ▸ checkProducts_append products360First products360Last

theorem products361 :
    checkProducts factors groups 432 96 4 ProductRows.row361 Limits.row361 = true := by
  decide +kernel

theorem products362 :
    checkProducts factors groups 432 82 4 ProductRows.row362 Limits.row362 = true := by
  decide +kernel

theorem products363 :
    checkProducts factors groups 432 112 4 ProductRows.row363 Limits.row363 = true := by
  decide +kernel

theorem products364 :
    checkProducts factors groups 432 119 4 ProductRows.row364 Limits.row364 = true := by
  decide +kernel

theorem products365 :
    checkProducts factors groups 432 117 4 ProductRows.row365 Limits.row365 = true := by
  decide +kernel

theorem products366 :
    checkProducts factors groups 432 82 4 ProductRows.row366 Limits.row366 = true := by
  decide +kernel

theorem products367 :
    checkProducts factors groups 432 82 4 ProductRows.row367 Limits.row367 = true := by
  decide +kernel

theorem products368 :
    checkProducts factors groups 432 82 4 ProductRows.row368 Limits.row368 = true := by
  decide +kernel

theorem products369 :
    checkProducts factors groups 432 82 4 ProductRows.row369 Limits.row369 = true := by
  decide +kernel

theorem products370 :
    checkProducts factors groups 432 113 4 ProductRows.row370 Limits.row370 = true := by
  decide +kernel

theorem products371 :
    checkProducts factors groups 432 82 4 ProductRows.row371 Limits.row371 = true := by
  decide +kernel

theorem products372 :
    checkProducts factors groups 432 125 4 ProductRows.row372 Limits.row372 = true := by
  decide +kernel

theorem products373 :
    checkProducts factors groups 432 82 4 ProductRows.row373 Limits.row373 = true := by
  decide +kernel

theorem products374 :
    checkProducts factors groups 432 82 4 ProductRows.row374 Limits.row374 = true := by
  decide +kernel

theorem products375 :
    checkProducts factors groups 432 173 4 ProductRows.row375 Limits.row375 = true := by
  decide +kernel

theorem products376 :
    checkProducts factors groups 432 165 4 ProductRows.row376 Limits.row376 = true := by
  decide +kernel

theorem products377 :
    checkProducts factors groups 432 82 4 ProductRows.row377 Limits.row377 = true := by
  decide +kernel

theorem products378 :
    checkProducts factors groups 432 82 4 ProductRows.row378 Limits.row378 = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Products

end
