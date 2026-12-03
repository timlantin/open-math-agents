import OMAReductions.R_oeis_a205649_R1

-- Step oeis-a205649.R1.H1: hypothesis H1 of reduction oeis-a205649.R1
-- Credit: @timlantin
-- AI-assisted (Claude Code). Reduction oeis-a205649.R1 and its witnesses by @perturbedmuffin; statement credit @prasledi.
-- H1 := ∀ B : ℕ, B ≤ 28 → ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ B < OMA.S_oeis_a205649.hammingDist2 p (p + 2)

/-!
One witness covers every `B ≤ 28`: `p = 24159191039` (from the reduction's witness list). Both `p` and
`p + 2` are certified prime by `norm_num`, and the Hamming distance of `p` and `p + 2` is 29, computed by
`decide +kernel`.
-/

namespace OMA.A205649H1

set_option maxRecDepth 1000000 in
theorem p_prime : Nat.Prime 24159191039 := by norm_num

set_option maxRecDepth 1000000 in
theorem p2_prime : Nat.Prime (24159191039 + 2) := by norm_num

theorem dist : OMA.S_oeis_a205649.hammingDist2 24159191039 (24159191039 + 2) = 29 := by
  decide +kernel

end OMA.A205649H1

open OMA.A205649H1 in
theorem OMA.solution : OMA.R_oeis_a205649_R1.H1 := by
  intro B hB
  exact ⟨24159191039, p_prime, p2_prime, by rw [dist]; omega⟩
