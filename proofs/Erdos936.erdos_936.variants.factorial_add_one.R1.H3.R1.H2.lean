import OMAReductions.R_Erdos936_erdos_936_variants_factorial_add_one_R1_H3_R1

-- Hypothesis H2 of reduction Erdos936.erdos_936.variants.factorial_add_one.R1.H3.R1 (by @tox5tox5):
-- the radical is submultiplicative. The prime factors of x * y are the union of those of x and y,
-- and the product over a union times the product over the intersection is the product of the two.

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1_H3_R1.H2 := by
  intro x y hx hy
  rw [Nat.primeFactors_mul hx hy, ← Finset.prod_union_inter]
  have h1 : 1 ≤ ∏ p ∈ x.primeFactors ∩ y.primeFactors, p :=
    Finset.one_le_prod' fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_lt.le
  calc ∏ p ∈ x.primeFactors ∪ y.primeFactors, p
      = (∏ p ∈ x.primeFactors ∪ y.primeFactors, p) * 1 := (Nat.mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ h1
