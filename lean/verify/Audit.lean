import VolumeRigidityFlex

open Lean

set_option pp.proofs false
set_option pp.funBinderTypes true
set_option pp.fullNames true

#check VR.apex_metric_flex
#check VR.cjt_conjecture_22
#check VR.lnpr_conjectures_4_1_and_4_2
#print axioms VR.apex_metric_flex
#print axioms VR.cjt_conjecture_22
#print axioms VR.lnpr_conjectures_4_1_and_4_2

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut found : NameSet := {}
  let mut count : Nat := 0
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod == `VolumeRigidityFlex || mod.toString.startsWith "VR" do continue
    count := count + 1
    for info in data.constants do
      if let .axiomInfo _ := info then throwError "Postulate {info.name}"
      for ax in ← collectAxioms info.name do
        unless allowed.contains ax do throwError "{info.name} uses {ax}"
        found := found.insert ax
      decls := decls + 1
      if info.isTheorem then proofs := proofs + 1
    logInfo m!"Audited {mod} ({data.constants.size} declarations)"
  for ax in allowed do
    unless found.contains ax do throwError "Expected dependency missing {ax}"
  logInfo m!"{count} modules, {decls} declarations, {proofs} theorems"
  logInfo m!"Axiom union {found.toList}"
  for name in #[``VR.apex_metric_flex, ``VR.cjt_conjecture_22, ``VR.lnpr_conjectures_4_1_and_4_2] do
    let some (.thmInfo info) := env.find? name | throwError "Missing theorem {name}"
    let used := info.type.getUsedConstants
    for c in used do
      let some idx := env.getModuleIdxFor? c | throwError "Unknown constant {c}"
      let mod := env.header.moduleNames[idx.toNat]!
      unless #[`Init, `Lean, `Std, `Mathlib].any (·.isPrefixOf mod) do
        throwError "{name} mentions {c} from {mod} in its statement"
    logInfo m!"Native type {name} ({used.size} constants) {used.toList}"
