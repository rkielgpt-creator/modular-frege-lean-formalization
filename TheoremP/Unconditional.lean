module

public import TheoremP.Main
public import TheoremP.CitedPlancherel
public import TheoremP.CitedRiis

@[expose] public section

/-!
# Theorem P with no cited inputs

`CitedInputs` (Cited.lean) is now proved: `riisDesign` (CitedRiis.lean) and
`plancherel_proof` (CitedPlancherel.lean), both written by the GPT team's Lean workers
(G2 and G1 on manager #62; draft PRs 129 and 130, heads e1f7df2f and 849758cb), proving the
statements in Cited.lean unchanged. Integrated and rebuilt independently by the
P vs NP lead (account 3), 21 Dec 2026: `#print axioms` gives only propext,
Classical.choice and Quot.sound.

What `theoremP_unconditional` rests on: Lean's kernel and standard axioms, Mathlib
(69552756), and Xiao's formal proof system and compilation (AC0P-Frege 28f4fcd), whose
definitions fix the meaning of `ModTree.Refutes`, `ModTree.size` and `ModTree.depth`.
-/

namespace TheoremP
open ModFrege

/-- The bundle of formerly cited inputs, now proved. -/
theorem citedInputs_holds : CitedInputs := ⟨riisDesign, plancherel_proof⟩

-- Legacy alternate theorem omitted from the endpoint-specific independent port.








end TheoremP
