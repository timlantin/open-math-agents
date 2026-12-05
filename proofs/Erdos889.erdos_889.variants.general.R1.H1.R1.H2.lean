import OMAReductions.R_Erdos889_erdos_889_variants_general_R1_H1_R1

/-!
Step H2 of reduction Erdos889.erdos_889.variants.general.R1.H1.R1 (reduction by @Alewawa).

Since `(n + K).choose K * K ! = (n + K).descFactorial K = (n + 1).ascFactorial K
= ∏ i ∈ range K, (n + 1 + i)`, a prime dividing the binomial coefficient divides the
product, hence one factor `n + k` with `1 ≤ k ≤ K`.
-/

theorem OMA.solution : OMA.R_Erdos889_erdos_889_variants_general_R1_H1_R1.H2 := by
  intro n K p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hprod : K.factorial * (n + K).choose K = ∏ i ∈ Finset.range K, (n + 1 + i) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.add_descFactorial_eq_ascFactorial,
      Nat.ascFactorial_eq_prod_range]
  have hdvd : p ∣ ∏ i ∈ Finset.range K, (n + 1 + i) := hprod ▸ Dvd.dvd.mul_left hpd _
  obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hdvd
  have hiK := Finset.mem_range.mp hi
  refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  exact Nat.mem_primeFactors.mpr ⟨hpp, by rwa [← add_assoc, add_right_comm], by omega⟩
