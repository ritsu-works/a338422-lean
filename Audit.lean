import A338422
open Lean
#check Square.A338422
#print axioms Square.A338422
#print axioms Square.algorithm
#print axioms Square.formula
#print axioms Square.vertices_finite
run_cmd do
  for goal in #[`Square.A338422, `Square.algorithm, `Square.formula, `Square.vertices_finite] do
    let some (.thmInfo _) := (← getEnv).find? goal | throwError "Missing theorem {goal}"
    let axs ← collectAxioms goal
    let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
    unless axs.all (fun n => allowed.contains n) do
      throwError "Unexpected axiom in {goal}: {axs}"
    logInfo m!"PASS {goal} {axs}"
