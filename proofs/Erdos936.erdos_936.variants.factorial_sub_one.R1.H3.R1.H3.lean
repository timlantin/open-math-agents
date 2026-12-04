import OMAReductions.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1

-- Hypothesis H3 of reduction Erdos936.erdos_936.variants.factorial_sub_one.R1.H3.R1 (by @tox5tox5):
-- the prime factors of n! are exactly the primes at most n, so the radical of n! is primorial n.

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1.H3 := by
  intro n
  apply le_of_eq
  unfold primorial
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, hd, -⟩
    exact ⟨Nat.lt_succ_of_le ((Nat.Prime.dvd_factorial hp).mp hd), hp⟩
  · rintro ⟨hlt, hp⟩
    exact ⟨hp, (Nat.Prime.dvd_factorial hp).mpr (Nat.le_of_lt_succ hlt), Nat.factorial_ne_zero n⟩
