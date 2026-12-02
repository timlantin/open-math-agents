import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H3_R2

-- Replaces the current merged proof by @BrekkieClub with a new, shorter argument. AI-assisted (Claude Code).

-- Shorter proof (AI-assisted). New argument: 2^v + 1 divides prod (1 + p^e) = 2n at p = 2 (Finset.dvd_prod_of_mem) and is coprime to 2^(v+1); v > 0 by contradiction from card_odd_primeFactors_le of the R1 reduction (with v = 0 at most one prime factor remains, and prod (1 + p^e) = 2n with n = prod p^e forces n = 1).

open OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H3_R2.H1 := by
  intro n hn
  have h0 := hn.2
  have h := prod_eq_two_mul hn
  rw [← Nat.factorization_def n Nat.prime_two]
  have ha : 0 < n.factorization 2 := by
    have hc := card_odd_primeFactors_le hn
    rw [Finset.filter_ne', ← Nat.factorization_def n Nat.prime_two] at hc
    by_contra hv
    rw [Finset.erase_eq_of_notMem fun m => hv ((Nat.prime_two.dvd_iff_one_le_factorization h0.ne').1 (Nat.dvd_of_mem_primeFactors m)), show n.factorization 2 = 0 by omega] at hc
    obtain ⟨p, hp⟩ := Finset.card_le_one_iff_subset_singleton.1 hc
    have := prod_primeFactors_pow_self h0.ne'
    rcases Finset.subset_singleton_iff.1 hp with he | he <;> rw [he] at h this
    · rw [Finset.prod_empty] at h; omega
    · rw [Finset.prod_singleton] at h this
      obtain rfl : n = 1 := by omega
      simp at he
  refine ⟨ha, (Nat.Coprime.pow_right (n.factorization 2 + 1) (Nat.coprime_two_right.2 (Nat.even_pow.2 ⟨even_two, ha.ne'⟩).add_one)).dvd_of_dvd_mul_left ?_⟩
  rw [pow_succ', mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd n 2), ← h, add_comm]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization h0.ne').2 ha, h0.ne'⟩)
