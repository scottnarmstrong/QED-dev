/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.MeanFun
public import QED.FourLoop.GroupV.SetThree.Path.RowValues01
public import QED.FourLoop.GroupV.SetThree.Path.RowValues02
public import QED.FourLoop.GroupV.SetThree.Path.RowValues03
public import QED.FourLoop.GroupV.SetThree.Path.RowValues04
public import QED.FourLoop.GroupV.SetThree.Path.RowValues05
public import QED.FourLoop.GroupV.SetThree.Path.RowValues06
public import QED.FourLoop.GroupV.SetThree.Path.RowValues07
public import QED.FourLoop.GroupV.SetThree.Path.RowValues08

/-!
# The table of the rows along the path of set 3

The stored records of the 796 rows as one function: the 434 functions, the four hidden relations and
the slopes of the functions 0 to 357.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay

namespace QED.FourLoop.GroupV.SetThree.Path.RowValues

/-- The records of the rows as a tree. -/
noncomputable def valueTree : LookupTree StoredValue :=
  .node row0 (.node row1 (.node row3 (.node row7 (.node row15 (.node row31 (.node row63 (.node
  row127 (.node row255 (.node row511 .nil .nil) (.node row767 .nil .nil)) (.node row383 (.node
  row639 .nil .nil) .nil)) (.node row191 (.node row319 (.node row575 .nil .nil) .nil) (.node
  row447 (.node row703 .nil .nil) .nil))) (.node row95 (.node row159 (.node row287 (.node row543
  .nil .nil) .nil) (.node row415 (.node row671 .nil .nil) .nil)) (.node row223 (.node row351
  (.node row607 .nil .nil) .nil) (.node row479 (.node row735 .nil .nil) .nil)))) (.node row47
  (.node row79 (.node row143 (.node row271 (.node row527 .nil .nil) (.node row783 .nil .nil))
  (.node row399 (.node row655 .nil .nil) .nil)) (.node row207 (.node row335 (.node row591 .nil
  .nil) .nil) (.node row463 (.node row719 .nil .nil) .nil))) (.node row111 (.node row175 (.node
  row303 (.node row559 .nil .nil) .nil) (.node row431 (.node row687 .nil .nil) .nil)) (.node
  row239 (.node row367 (.node row623 .nil .nil) .nil) (.node row495 (.node row751 .nil .nil)
  .nil))))) (.node row23 (.node row39 (.node row71 (.node row135 (.node row263 (.node row519 .nil
  .nil) (.node row775 .nil .nil)) (.node row391 (.node row647 .nil .nil) .nil)) (.node row199
  (.node row327 (.node row583 .nil .nil) .nil) (.node row455 (.node row711 .nil .nil) .nil)))
  (.node row103 (.node row167 (.node row295 (.node row551 .nil .nil) .nil) (.node row423 (.node
  row679 .nil .nil) .nil)) (.node row231 (.node row359 (.node row615 .nil .nil) .nil) (.node
  row487 (.node row743 .nil .nil) .nil)))) (.node row55 (.node row87 (.node row151 (.node row279
  (.node row535 .nil .nil) (.node row791 .nil .nil)) (.node row407 (.node row663 .nil .nil) .nil))
  (.node row215 (.node row343 (.node row599 .nil .nil) .nil) (.node row471 (.node row727 .nil
  .nil) .nil))) (.node row119 (.node row183 (.node row311 (.node row567 .nil .nil) .nil) (.node
  row439 (.node row695 .nil .nil) .nil)) (.node row247 (.node row375 (.node row631 .nil .nil)
  .nil) (.node row503 (.node row759 .nil .nil) .nil)))))) (.node row11 (.node row19 (.node row35
  (.node row67 (.node row131 (.node row259 (.node row515 .nil .nil) (.node row771 .nil .nil))
  (.node row387 (.node row643 .nil .nil) .nil)) (.node row195 (.node row323 (.node row579 .nil
  .nil) .nil) (.node row451 (.node row707 .nil .nil) .nil))) (.node row99 (.node row163 (.node
  row291 (.node row547 .nil .nil) .nil) (.node row419 (.node row675 .nil .nil) .nil)) (.node
  row227 (.node row355 (.node row611 .nil .nil) .nil) (.node row483 (.node row739 .nil .nil)
  .nil)))) (.node row51 (.node row83 (.node row147 (.node row275 (.node row531 .nil .nil) (.node
  row787 .nil .nil)) (.node row403 (.node row659 .nil .nil) .nil)) (.node row211 (.node row339
  (.node row595 .nil .nil) .nil) (.node row467 (.node row723 .nil .nil) .nil))) (.node row115
  (.node row179 (.node row307 (.node row563 .nil .nil) .nil) (.node row435 (.node row691 .nil
  .nil) .nil)) (.node row243 (.node row371 (.node row627 .nil .nil) .nil) (.node row499 (.node
  row755 .nil .nil) .nil))))) (.node row27 (.node row43 (.node row75 (.node row139 (.node row267
  (.node row523 .nil .nil) (.node row779 .nil .nil)) (.node row395 (.node row651 .nil .nil) .nil))
  (.node row203 (.node row331 (.node row587 .nil .nil) .nil) (.node row459 (.node row715 .nil
  .nil) .nil))) (.node row107 (.node row171 (.node row299 (.node row555 .nil .nil) .nil) (.node
  row427 (.node row683 .nil .nil) .nil)) (.node row235 (.node row363 (.node row619 .nil .nil)
  .nil) (.node row491 (.node row747 .nil .nil) .nil)))) (.node row59 (.node row91 (.node row155
  (.node row283 (.node row539 .nil .nil) (.node row795 .nil .nil)) (.node row411 (.node row667
  .nil .nil) .nil)) (.node row219 (.node row347 (.node row603 .nil .nil) .nil) (.node row475
  (.node row731 .nil .nil) .nil))) (.node row123 (.node row187 (.node row315 (.node row571 .nil
  .nil) .nil) (.node row443 (.node row699 .nil .nil) .nil)) (.node row251 (.node row379 (.node
  row635 .nil .nil) .nil) (.node row507 (.node row763 .nil .nil) .nil))))))) (.node row5 (.node
  row9 (.node row17 (.node row33 (.node row65 (.node row129 (.node row257 (.node row513 .nil .nil)
  (.node row769 .nil .nil)) (.node row385 (.node row641 .nil .nil) .nil)) (.node row193 (.node
  row321 (.node row577 .nil .nil) .nil) (.node row449 (.node row705 .nil .nil) .nil))) (.node
  row97 (.node row161 (.node row289 (.node row545 .nil .nil) .nil) (.node row417 (.node row673
  .nil .nil) .nil)) (.node row225 (.node row353 (.node row609 .nil .nil) .nil) (.node row481
  (.node row737 .nil .nil) .nil)))) (.node row49 (.node row81 (.node row145 (.node row273 (.node
  row529 .nil .nil) (.node row785 .nil .nil)) (.node row401 (.node row657 .nil .nil) .nil)) (.node
  row209 (.node row337 (.node row593 .nil .nil) .nil) (.node row465 (.node row721 .nil .nil)
  .nil))) (.node row113 (.node row177 (.node row305 (.node row561 .nil .nil) .nil) (.node row433
  (.node row689 .nil .nil) .nil)) (.node row241 (.node row369 (.node row625 .nil .nil) .nil)
  (.node row497 (.node row753 .nil .nil) .nil))))) (.node row25 (.node row41 (.node row73 (.node
  row137 (.node row265 (.node row521 .nil .nil) (.node row777 .nil .nil)) (.node row393 (.node
  row649 .nil .nil) .nil)) (.node row201 (.node row329 (.node row585 .nil .nil) .nil) (.node
  row457 (.node row713 .nil .nil) .nil))) (.node row105 (.node row169 (.node row297 (.node row553
  .nil .nil) .nil) (.node row425 (.node row681 .nil .nil) .nil)) (.node row233 (.node row361
  (.node row617 .nil .nil) .nil) (.node row489 (.node row745 .nil .nil) .nil)))) (.node row57
  (.node row89 (.node row153 (.node row281 (.node row537 .nil .nil) (.node row793 .nil .nil))
  (.node row409 (.node row665 .nil .nil) .nil)) (.node row217 (.node row345 (.node row601 .nil
  .nil) .nil) (.node row473 (.node row729 .nil .nil) .nil))) (.node row121 (.node row185 (.node
  row313 (.node row569 .nil .nil) .nil) (.node row441 (.node row697 .nil .nil) .nil)) (.node
  row249 (.node row377 (.node row633 .nil .nil) .nil) (.node row505 (.node row761 .nil .nil)
  .nil)))))) (.node row13 (.node row21 (.node row37 (.node row69 (.node row133 (.node row261
  (.node row517 .nil .nil) (.node row773 .nil .nil)) (.node row389 (.node row645 .nil .nil) .nil))
  (.node row197 (.node row325 (.node row581 .nil .nil) .nil) (.node row453 (.node row709 .nil
  .nil) .nil))) (.node row101 (.node row165 (.node row293 (.node row549 .nil .nil) .nil) (.node
  row421 (.node row677 .nil .nil) .nil)) (.node row229 (.node row357 (.node row613 .nil .nil)
  .nil) (.node row485 (.node row741 .nil .nil) .nil)))) (.node row53 (.node row85 (.node row149
  (.node row277 (.node row533 .nil .nil) (.node row789 .nil .nil)) (.node row405 (.node row661
  .nil .nil) .nil)) (.node row213 (.node row341 (.node row597 .nil .nil) .nil) (.node row469
  (.node row725 .nil .nil) .nil))) (.node row117 (.node row181 (.node row309 (.node row565 .nil
  .nil) .nil) (.node row437 (.node row693 .nil .nil) .nil)) (.node row245 (.node row373 (.node
  row629 .nil .nil) .nil) (.node row501 (.node row757 .nil .nil) .nil))))) (.node row29 (.node
  row45 (.node row77 (.node row141 (.node row269 (.node row525 .nil .nil) (.node row781 .nil
  .nil)) (.node row397 (.node row653 .nil .nil) .nil)) (.node row205 (.node row333 (.node row589
  .nil .nil) .nil) (.node row461 (.node row717 .nil .nil) .nil))) (.node row109 (.node row173
  (.node row301 (.node row557 .nil .nil) .nil) (.node row429 (.node row685 .nil .nil) .nil))
  (.node row237 (.node row365 (.node row621 .nil .nil) .nil) (.node row493 (.node row749 .nil
  .nil) .nil)))) (.node row61 (.node row93 (.node row157 (.node row285 (.node row541 .nil .nil)
  .nil) (.node row413 (.node row669 .nil .nil) .nil)) (.node row221 (.node row349 (.node row605
  .nil .nil) .nil) (.node row477 (.node row733 .nil .nil) .nil))) (.node row125 (.node row189
  (.node row317 (.node row573 .nil .nil) .nil) (.node row445 (.node row701 .nil .nil) .nil))
  (.node row253 (.node row381 (.node row637 .nil .nil) .nil) (.node row509 (.node row765 .nil
  .nil) .nil)))))))) (.node row2 (.node row4 (.node row8 (.node row16 (.node row32 (.node row64
  (.node row128 (.node row256 (.node row512 .nil .nil) (.node row768 .nil .nil)) (.node row384
  (.node row640 .nil .nil) .nil)) (.node row192 (.node row320 (.node row576 .nil .nil) .nil)
  (.node row448 (.node row704 .nil .nil) .nil))) (.node row96 (.node row160 (.node row288 (.node
  row544 .nil .nil) .nil) (.node row416 (.node row672 .nil .nil) .nil)) (.node row224 (.node
  row352 (.node row608 .nil .nil) .nil) (.node row480 (.node row736 .nil .nil) .nil)))) (.node
  row48 (.node row80 (.node row144 (.node row272 (.node row528 .nil .nil) (.node row784 .nil
  .nil)) (.node row400 (.node row656 .nil .nil) .nil)) (.node row208 (.node row336 (.node row592
  .nil .nil) .nil) (.node row464 (.node row720 .nil .nil) .nil))) (.node row112 (.node row176
  (.node row304 (.node row560 .nil .nil) .nil) (.node row432 (.node row688 .nil .nil) .nil))
  (.node row240 (.node row368 (.node row624 .nil .nil) .nil) (.node row496 (.node row752 .nil
  .nil) .nil))))) (.node row24 (.node row40 (.node row72 (.node row136 (.node row264 (.node row520
  .nil .nil) (.node row776 .nil .nil)) (.node row392 (.node row648 .nil .nil) .nil)) (.node row200
  (.node row328 (.node row584 .nil .nil) .nil) (.node row456 (.node row712 .nil .nil) .nil)))
  (.node row104 (.node row168 (.node row296 (.node row552 .nil .nil) .nil) (.node row424 (.node
  row680 .nil .nil) .nil)) (.node row232 (.node row360 (.node row616 .nil .nil) .nil) (.node
  row488 (.node row744 .nil .nil) .nil)))) (.node row56 (.node row88 (.node row152 (.node row280
  (.node row536 .nil .nil) (.node row792 .nil .nil)) (.node row408 (.node row664 .nil .nil) .nil))
  (.node row216 (.node row344 (.node row600 .nil .nil) .nil) (.node row472 (.node row728 .nil
  .nil) .nil))) (.node row120 (.node row184 (.node row312 (.node row568 .nil .nil) .nil) (.node
  row440 (.node row696 .nil .nil) .nil)) (.node row248 (.node row376 (.node row632 .nil .nil)
  .nil) (.node row504 (.node row760 .nil .nil) .nil)))))) (.node row12 (.node row20 (.node row36
  (.node row68 (.node row132 (.node row260 (.node row516 .nil .nil) (.node row772 .nil .nil))
  (.node row388 (.node row644 .nil .nil) .nil)) (.node row196 (.node row324 (.node row580 .nil
  .nil) .nil) (.node row452 (.node row708 .nil .nil) .nil))) (.node row100 (.node row164 (.node
  row292 (.node row548 .nil .nil) .nil) (.node row420 (.node row676 .nil .nil) .nil)) (.node
  row228 (.node row356 (.node row612 .nil .nil) .nil) (.node row484 (.node row740 .nil .nil)
  .nil)))) (.node row52 (.node row84 (.node row148 (.node row276 (.node row532 .nil .nil) (.node
  row788 .nil .nil)) (.node row404 (.node row660 .nil .nil) .nil)) (.node row212 (.node row340
  (.node row596 .nil .nil) .nil) (.node row468 (.node row724 .nil .nil) .nil))) (.node row116
  (.node row180 (.node row308 (.node row564 .nil .nil) .nil) (.node row436 (.node row692 .nil
  .nil) .nil)) (.node row244 (.node row372 (.node row628 .nil .nil) .nil) (.node row500 (.node
  row756 .nil .nil) .nil))))) (.node row28 (.node row44 (.node row76 (.node row140 (.node row268
  (.node row524 .nil .nil) (.node row780 .nil .nil)) (.node row396 (.node row652 .nil .nil) .nil))
  (.node row204 (.node row332 (.node row588 .nil .nil) .nil) (.node row460 (.node row716 .nil
  .nil) .nil))) (.node row108 (.node row172 (.node row300 (.node row556 .nil .nil) .nil) (.node
  row428 (.node row684 .nil .nil) .nil)) (.node row236 (.node row364 (.node row620 .nil .nil)
  .nil) (.node row492 (.node row748 .nil .nil) .nil)))) (.node row60 (.node row92 (.node row156
  (.node row284 (.node row540 .nil .nil) .nil) (.node row412 (.node row668 .nil .nil) .nil))
  (.node row220 (.node row348 (.node row604 .nil .nil) .nil) (.node row476 (.node row732 .nil
  .nil) .nil))) (.node row124 (.node row188 (.node row316 (.node row572 .nil .nil) .nil) (.node
  row444 (.node row700 .nil .nil) .nil)) (.node row252 (.node row380 (.node row636 .nil .nil)
  .nil) (.node row508 (.node row764 .nil .nil) .nil))))))) (.node row6 (.node row10 (.node row18
  (.node row34 (.node row66 (.node row130 (.node row258 (.node row514 .nil .nil) (.node row770
  .nil .nil)) (.node row386 (.node row642 .nil .nil) .nil)) (.node row194 (.node row322 (.node
  row578 .nil .nil) .nil) (.node row450 (.node row706 .nil .nil) .nil))) (.node row98 (.node
  row162 (.node row290 (.node row546 .nil .nil) .nil) (.node row418 (.node row674 .nil .nil)
  .nil)) (.node row226 (.node row354 (.node row610 .nil .nil) .nil) (.node row482 (.node row738
  .nil .nil) .nil)))) (.node row50 (.node row82 (.node row146 (.node row274 (.node row530 .nil
  .nil) (.node row786 .nil .nil)) (.node row402 (.node row658 .nil .nil) .nil)) (.node row210
  (.node row338 (.node row594 .nil .nil) .nil) (.node row466 (.node row722 .nil .nil) .nil)))
  (.node row114 (.node row178 (.node row306 (.node row562 .nil .nil) .nil) (.node row434 (.node
  row690 .nil .nil) .nil)) (.node row242 (.node row370 (.node row626 .nil .nil) .nil) (.node
  row498 (.node row754 .nil .nil) .nil))))) (.node row26 (.node row42 (.node row74 (.node row138
  (.node row266 (.node row522 .nil .nil) (.node row778 .nil .nil)) (.node row394 (.node row650
  .nil .nil) .nil)) (.node row202 (.node row330 (.node row586 .nil .nil) .nil) (.node row458
  (.node row714 .nil .nil) .nil))) (.node row106 (.node row170 (.node row298 (.node row554 .nil
  .nil) .nil) (.node row426 (.node row682 .nil .nil) .nil)) (.node row234 (.node row362 (.node
  row618 .nil .nil) .nil) (.node row490 (.node row746 .nil .nil) .nil)))) (.node row58 (.node
  row90 (.node row154 (.node row282 (.node row538 .nil .nil) (.node row794 .nil .nil)) (.node
  row410 (.node row666 .nil .nil) .nil)) (.node row218 (.node row346 (.node row602 .nil .nil)
  .nil) (.node row474 (.node row730 .nil .nil) .nil))) (.node row122 (.node row186 (.node row314
  (.node row570 .nil .nil) .nil) (.node row442 (.node row698 .nil .nil) .nil)) (.node row250
  (.node row378 (.node row634 .nil .nil) .nil) (.node row506 (.node row762 .nil .nil) .nil))))))
  (.node row14 (.node row22 (.node row38 (.node row70 (.node row134 (.node row262 (.node row518
  .nil .nil) (.node row774 .nil .nil)) (.node row390 (.node row646 .nil .nil) .nil)) (.node row198
  (.node row326 (.node row582 .nil .nil) .nil) (.node row454 (.node row710 .nil .nil) .nil)))
  (.node row102 (.node row166 (.node row294 (.node row550 .nil .nil) .nil) (.node row422 (.node
  row678 .nil .nil) .nil)) (.node row230 (.node row358 (.node row614 .nil .nil) .nil) (.node
  row486 (.node row742 .nil .nil) .nil)))) (.node row54 (.node row86 (.node row150 (.node row278
  (.node row534 .nil .nil) (.node row790 .nil .nil)) (.node row406 (.node row662 .nil .nil) .nil))
  (.node row214 (.node row342 (.node row598 .nil .nil) .nil) (.node row470 (.node row726 .nil
  .nil) .nil))) (.node row118 (.node row182 (.node row310 (.node row566 .nil .nil) .nil) (.node
  row438 (.node row694 .nil .nil) .nil)) (.node row246 (.node row374 (.node row630 .nil .nil)
  .nil) (.node row502 (.node row758 .nil .nil) .nil))))) (.node row30 (.node row46 (.node row78
  (.node row142 (.node row270 (.node row526 .nil .nil) (.node row782 .nil .nil)) (.node row398
  (.node row654 .nil .nil) .nil)) (.node row206 (.node row334 (.node row590 .nil .nil) .nil)
  (.node row462 (.node row718 .nil .nil) .nil))) (.node row110 (.node row174 (.node row302 (.node
  row558 .nil .nil) .nil) (.node row430 (.node row686 .nil .nil) .nil)) (.node row238 (.node
  row366 (.node row622 .nil .nil) .nil) (.node row494 (.node row750 .nil .nil) .nil)))) (.node
  row62 (.node row94 (.node row158 (.node row286 (.node row542 .nil .nil) .nil) (.node row414
  (.node row670 .nil .nil) .nil)) (.node row222 (.node row350 (.node row606 .nil .nil) .nil)
  (.node row478 (.node row734 .nil .nil) .nil))) (.node row126 (.node row190 (.node row318 (.node
  row574 .nil .nil) .nil) (.node row446 (.node row702 .nil .nil) .nil)) (.node row254 (.node
  row382 (.node row638 .nil .nil) .nil) (.node row510 (.node row766 .nil .nil) .nil))))))))

/-- **The record of the row `i`.** -/
noncomputable def value : Nat → StoredValue := LookupTree.get row0 valueTree

end QED.FourLoop.GroupV.SetThree.Path.RowValues

end
