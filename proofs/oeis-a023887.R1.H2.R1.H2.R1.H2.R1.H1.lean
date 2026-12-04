import OMAReductions.R_oeis_a023887_R1_H2_R1_H2_R1_H2_R1

/-!
# The special prime `q = 3` in A023887

Credit: the reduction oeis-a023887.R1.H2.R1.H2.R1.H2.R1 is by @josephabickel.

The sum is `1 + 3^9 + 3^18 = 387440173 = 109 * 433 * 8209`, so `109` is a proper
divisor and the sum is not prime.
-/

theorem OMA.solution : OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H2_R1.H1 := by
  have h : (∑ j ∈ Finset.range 3, (3 : ℕ) ^ (j * 3 ^ (3 - 1))) = 387440173 := by
    simp [Finset.sum_range_succ]
  unfold OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H2_R1.H1
  rw [h]
  exact Nat.not_prime_of_dvd_of_lt (m := 109) (by norm_num) (by norm_num) (by norm_num)
