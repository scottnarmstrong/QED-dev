/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.FourLoop.GroupV.Path.ChainText
public meta import QED.FourLoop.GroupV.Path.EliminationTextHigh
public meta import QED.FourLoop.GroupV.Path.SectorTextHigh
public meta import QED.FourLoop.GroupV.Path.SourceText

/-!
# Wrapped certificate records

A physical line beginning with a pipe continues the preceding record.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.LeanSectors

open Lean

private def unwrap (s : TSyntax `str) : TSyntax `str :=
  ⟨Syntax.mkStrLit (s.getString.replace "\n|" "")⟩

macro "sector_common " s:str : command => `(path_common $(unwrap s))
macro "sector_origins " s:str : command => `(path_origins $(unwrap s))
macro "sector_values " s:str : command => `(path_values $(unwrap s))
macro "sector_data " s:str : command => `(path_sector $(unwrap s))
macro "sector_data_high " s:str : command => `(path_sector_high $(unwrap s))
macro "sector_elimination " s:str : command => `(path_elimination $(unwrap s))
macro "sector_elimination_high " s:str : command => `(path_elimination_high $(unwrap s))
macro "sector_chain " s:str : command => `(path_chain $(unwrap s))

end QED.FourLoop.GroupV.Path.LeanSectors

end
