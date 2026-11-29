import OMAStatements.S_mo_172331
import Mathlib

-- AI-assisted (Claude). Credit @timlantin. MO 172331.
-- The diamond of an atom unfolds to: not every model refutes the atom.
-- Witness: the model in which every relation holds everywhere.

theorem OMA.solution : type_of% @OMA.S_mo_172331.main :=
  fun {D} _ _ _ _ => fun h => h ⟨fun _ _ => True⟩ True.intro
