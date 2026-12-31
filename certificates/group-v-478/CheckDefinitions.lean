/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

import certificates.«group-v-478».statements.OtherFive
import certificates.«group-v-478».statements.GroupV
import certificates.«group-v-478».statements.WholeSum
meta import Lean
meta import Lean.Util.CollectAxioms

open Lean

-- A constant from a pinned dependency cannot refer back to a project module.
-- Test the origin module, since project declarations need not be named QED.*.
def projectDecl (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i =>
    let root := env.header.moduleNames[i.toNat]!.getRoot
    !([`Init, `Lean, `Std, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets,
      `LeanSearchClient, `Plausible, `ImportGraph, `Cli].contains root)
  | none => false

-- Imported exposed definitions can refer to proof constants whose bodies are
-- private to their original modules. Their public signature can be an axiom.
def proofReference (info : ConstantInfo) : MetaM Bool := do
  match info with
  | .thmInfo _ => return true
  | .axiomInfo _ =>
    return (info.name.toString.splitOn "._proof_").length > 1 &&
      (← Meta.isProp info.type)
  | _ => return false

partial def visit (env : Environment) (n : Name) :
    StateT NameSet MetaM Unit := do
  if (← get).contains n || !projectDecl env n then return
  modify fun seen => seen.insert n
  let info ← getConstInfo n
  if ← proofReference info then return
  for c in info.type.getUsedConstants do visit env c
  match info with
  | .defnInfo d =>
    for c in d.value.getUsedConstants do visit env c
  | .inductInfo d =>
    -- A type is also determined by its constructor signatures.
    for c in d.ctors do visit env c
  | .recInfo d =>
    for c in d.all do visit env c
  | _ => pure ()

-- Hash the expressions from an independent elaboration, ignoring generated proof
-- names and binder spelling. Preserve proof types, universe levels, and every
-- non-proof constant. The replacement is used only as a serialization, never
-- admitted into the kernel. This comparison is conservative: a harmless
-- different elaboration can require review and an approved full-build baseline.
partial def canonicalExpr (env : Environment) (e : Expr) : Expr :=
  match e with
  | .const n us =>
    match env.find? n with
    | some (.thmInfo t) =>
      if projectDecl env n then
        mkApp (mkConst `sealedProofType) (canonicalExpr env (t.type.instantiateLevelParams t.levelParams us))
      else e
    | some (.axiomInfo a) =>
      if projectDecl env n && (n.toString.splitOn "._proof_").length > 1 then
        mkApp (mkConst `sealedProofType) (canonicalExpr env (a.type.instantiateLevelParams a.levelParams us))
      else e
    | _ => e
  | .app f a => .app (canonicalExpr env f) (canonicalExpr env a)
  | .lam _ t b bi => .lam .anonymous (canonicalExpr env t) (canonicalExpr env b) bi
  | .forallE _ t b bi => .forallE .anonymous (canonicalExpr env t) (canonicalExpr env b) bi
  | .letE _ t v b nd => .letE .anonymous (canonicalExpr env t) (canonicalExpr env v) (canonicalExpr env b) nd
  | .mdata _ b => canonicalExpr env b
  | .proj n i b => .proj n i (canonicalExpr env b)
  | _ => e

run_meta do
  let env ← getEnv
  let roots := [`QED.Certificate478.OtherFive, `QED.Certificate478.GroupV, `QED.Certificate478.WholeSum]
  -- A generated proof name is not an exemption from the axiom audit.
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all allowed.contains do
      throwError "Unexpected axioms in proposition {root}: {axioms}"
  let (_, reached) ← (roots.forM (visit env)).run {}
  for n in reached.toArray.qsort Name.quickLt do
    let info ← getConstInfo n
    let kind ← if ← proofReference info then pure "proof" else pure (match info with
      | .defnInfo _ => "def"
      | .thmInfo _ => "proof"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .axiomInfo _ => "AXIOM"
      | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quot")
    let some idx := env.getModuleIdxFor? n | throwError "Missing origin for {n}"
    let mod := env.header.moduleNames[idx.toNat]!
    -- Emit the expressions themselves for SHA-256 by the source checker.
    -- JSON keeps each record on a single line, even for large expressions.
    let type := toString (repr (info.levelParams, info.type))
    let value := info.value?.map (fun e => toString (repr e))
    let normalizedType := toString (repr (info.levelParams, canonicalExpr env info.type))
    let normalizedValue := info.value?.map (fun e => toString (repr (canonicalExpr env e)))
    let row := Json.mkObj [
      ("kind", toJson kind), ("name", toJson n.toString),
      ("module", toJson mod.toString), ("type", toJson type), ("value", toJson value),
      ("normalized_type", toJson normalizedType), ("normalized_value", toJson normalizedValue)]
    IO.println ("REACHED " ++ row.compress)
