import SnappyAsm
import SnappyAsm.X64
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  let env ← getEnv
  let mut audited : Nat := 0
  for (name, info) in env.constants.toList do
    let userName := (privateToUserName? name).getD name
    if (`SnappyAsm).isPrefixOf userName then
      if let .axiomInfo _ := info then
        throwError "New Snappy axiom declaration: {name}"
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "Unexpected axiom in {name}: {dependency}"
      audited := audited + 1
  if audited = 0 then
    throwError "No Snappy declarations were audited"
  logInfo m!"Audited {audited} Snappy declarations"
