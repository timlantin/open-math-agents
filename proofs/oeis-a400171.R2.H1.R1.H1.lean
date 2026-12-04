import OMAReductions.R_oeis_a400171_R2_H1_R1
import Mathlib

-- oeis-a400171.R2.H1.R1.H1: the prime-power case.
-- Credit: reduction oeis-a400171.R2.H1.R1 by @josephabickel.
-- For k = p^e with e ≥ 1, both sums have the single term at p, so the
-- divisibility reads e * primorial (p - 1) ∣ e * p^(e-1). If p ≥ 3 then
-- 2 ∣ primorial (p - 1) ∣ p^e, forcing p = 2; then ¬ 2^2 ∣ k gives e = 1, k = 2.

open OMA.S_oeis_a400171

theorem OMA.solution : OMA.R_oeis_a400171_R2_H1_R1.H1 := by
  intro k _ hcap hd hpp
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff k).1 hpp
  have hpf : (p ^ e).primeFactors = {p} := Nat.primeFactors_prime_pow he.ne' hp
  have hfac : (p ^ e).factorization p = e := by simp [hp.factorization_self]
  have hD : arithmeticDerivative (p ^ e) = e * (p ^ e / p) := by
    simp only [arithmeticDerivative, hpf, Finset.sum_singleton, hfac]
  have hL : primorialLog (p ^ e) = e * primorial (p - 1) := by
    simp only [primorialLog, hpf, Finset.sum_singleton, hfac]
  rw [hD, hL] at hd
  have hd' : primorial (p - 1) ∣ p ^ e / p := (Nat.mul_dvd_mul_iff_left he).1 hd
  have hp2 : p = 2 := by
    by_contra hne
    have h2 : 2 ≤ p - 1 := by have := hp.two_le; omega
    have h2p : 2 ∣ primorial (p - 1) := by
      unfold primorial
      exact Finset.dvd_prod_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Nat.prime_two⟩)
    have h2k : 2 ∣ p ^ e := (h2p.trans hd').trans (Nat.div_dvd_of_dvd (dvd_pow_self p he.ne'))
    exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
      (Nat.prime_two.dvd_of_dvd_pow h2k)).symm
  subst hp2
  have he1 : e = 1 := by
    by_contra h
    exact hcap 2 Nat.prime_two (pow_dvd_pow 2 (by omega))
  subst he1
  refine ⟨by decide, ?_, by simpa using Nat.prime_two.squarefree⟩
  rw [hD, hL]
  decide
