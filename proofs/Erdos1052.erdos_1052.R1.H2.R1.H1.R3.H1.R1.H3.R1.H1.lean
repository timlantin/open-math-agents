import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R1
import Mathlib

-- Shortened from the merged proof by @quenzburn (unused declarations removed); the mathematics is @quenzburn's. AI-assisted (Claude Code).

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R1.H3.R1.H1
-- Credit: @quenzburn


open Finset

namespace T3

lemma cop (p e : ℕ) : Nat.Coprime (1 + p ^ e) (p ^ e) := by
  rw [Nat.coprime_add_self_left]; exact Nat.coprime_one_left _

open Finset

end T3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R1.H1
  exact T3.cop
