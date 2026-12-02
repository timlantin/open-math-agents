-- Shortened from the merged proof by @parker-spec (unused declarations removed); the mathematics and every remaining lemma are @parker-spec's. AI-assisted (Claude Code).
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1_H2_R3

-- Shorter proof (AI-assisted). Adapts the 2-adic divisibility argument (prod_dvd_prod_of_dvd, then coprimality with the odd part) of the merged proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R2.H2.R1.H2.R3.H1 by matheusjunior.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1_H2_R3.H3 := by
  intro c a S hc ha hS h
  have h2 : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hd := (Finset.prod_dvd_prod_of_dvd (fun p => 2 ^ (1 + if p % 4 = 3 then 1 else 0)) (fun p => 1 + p) fun p hq => by
    have := ((hS p hq).1.eq_two_or_odd).resolve_left fun e => (hS p hq).2 (e ▸ h2)
    split_ifs <;> simp <;> omega).mul_left (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p))
  rw [h, Finset.prod_pow_eq_pow_sum, show 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) by ring] at hd
  have := (Nat.pow_dvd_pow_iff_le_right one_lt_two).1 ((Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ?_)).dvd_of_dvd_mul_right hd)
  · simp [Finset.sum_add_distrib, Finset.sum_boole] at this; omega
  rw [Nat.prime_two.dvd_mul, Prime.dvd_finsetProd_iff Nat.prime_two.prime]
  rintro (h | ⟨p, hq, h⟩)
  · exact Nat.not_even_iff_odd.2 hc (even_iff_two_dvd.2 h)
  · exact (hS p hq).2 (((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hq).1).1 h) ▸ h2)
