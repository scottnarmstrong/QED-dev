/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.ConvLists.F0
public import QED.FourLoop.LoopB.ConvLists.F1
public import QED.FourLoop.LoopB.ConvLists.F2
public meta import QED.FourLoop.LoopB.ConvStored

/-!
# Stored lists of monomials with two numerators

The lists for the labels with two numerators, or with one numerator of power `-2`, that occur in
the row. The kernel compares all of them with the computed ones.
-/

conv_list 0 11 11
conv_list 0 11 12
conv_list 0 11 13
conv_list 0 12 13
conv_list 1 11 11
conv_list 1 11 13
conv_list 2 11 11
conv_list 2 11 12
conv_list 2 12 12
conv_list 2 13 13
