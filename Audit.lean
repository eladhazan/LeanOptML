import LeanOptML
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants do
    if (`LeanOptML).isPrefixOf name && info.isTheorem && !name.isInternal then
      let axioms ← collectAxioms name
      let extra := axioms.filter fun a => !allowed.contains a
      unless extra.isEmpty do
        throwError "{name} depends on unexpected axioms {extra}"
      count := count + 1
  if count < 40 then throwError "Incomplete LeanOptML API"
  logInfo m!"Audited {count} public LeanOptML theorems."

#print axioms LeanOptML.Chapter02.polyak_rates

#print axioms LeanOptML.strong_lower_of_subgradient
#print axioms LeanOptML.Chapter02.sequence_rates

#print axioms LeanOptML.Chapter01.maxCut_reduction

#print axioms LeanOptML.Chapter03.sgd_stationarity
#print axioms LeanOptML.Chapter04.random_iterate
#print axioms LeanOptML.Chapter05.agile_regret
#print axioms LeanOptML.Chapter06.full_adagrad
#print axioms LeanOptML.Chapter06.diagonal_adagrad
