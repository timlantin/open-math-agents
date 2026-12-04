import OMAReductions.R_oeis_a023887_R1_H2_R1_H2_R1_H1_R1

/-!
# The special prime `q = 5` in A023887

Credit: the reduction oeis-a023887.R1.H2.R1.H2.R1.H1.R1 is by @josephabickel.

By `ArithmeticFunction.sigma_apply_prime_pow`,
`σ_625(5^4) = 1 + 5^625 + 5^1250 + 5^1875 + 5^2500`. This number is divisible by
the prime `318751 = 102 * 3125 + 1` (found by trial division), which is far smaller
than the number itself. Both facts are checked by `decide +kernel`.
-/

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H1_R1.H1
  have h : (5 : ℕ) ^ (5 - 1) = 5 ^ 4 := by norm_num
  have e : ∀ f : ℕ → ℕ, ∑ j ∈ Finset.range (4 + 1), f j = f 0 + f 1 + f 2 + f 3 + f 4 := by
    intro f
    simp [Finset.sum_range_succ]
  rw [h, sigma_apply_prime_pow (by norm_num : Nat.Prime 5), e]
  exact Nat.not_prime_of_dvd_of_lt (m := 318751) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    (by norm_num) (by decide +kernel)
