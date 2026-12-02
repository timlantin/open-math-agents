import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3_H4_R3

-- Replaces the current merged proof by @parker-spec with a new, shorter argument. AI-assisted (Claude Code).

-- Shorter proof (AI-assisted). New argument: the bound is card_odd_primeFactors_le (R1 reduction); evenness by contradiction: if 2 is not a prime factor, that bound leaves at most one prime factor, and prod (1 + p^e) = 2n with n = prod p^e forces n = 1.

open OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3_H4_R3.H1 := by
  intro n hn
  have h0 := hn.2
  have h := prod_eq_two_mul hn
  have hc := card_odd_primeFactors_le hn
  rw [Finset.filter_ne', ← Nat.factorization_def n Nat.prime_two] at hc
  refine ⟨by_contra fun h2 => ?_, hc⟩
  rw [Finset.erase_eq_of_notMem h2, Nat.factorization_eq_zero_of_not_dvd fun d => h2 (Nat.mem_primeFactors.2 ⟨Nat.prime_two, d, h0.ne'⟩)] at hc
  obtain ⟨p, hp⟩ := Finset.card_le_one_iff_subset_singleton.1 hc
  have := prod_primeFactors_pow_self h0.ne'
  rcases Finset.subset_singleton_iff.1 hp with he | he <;> rw [he] at h this
  · rw [Finset.prod_empty] at h; omega
  · rw [Finset.prod_singleton] at h this
    obtain rfl : n = 1 := by omega
    simp at he
