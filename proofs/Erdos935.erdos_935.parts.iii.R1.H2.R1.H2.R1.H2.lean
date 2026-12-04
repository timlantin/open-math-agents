import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R1
import Mathlib

-- Credit: the factorization of `Erdos367.B 2 m` (`B_two_ne_zero`, `B_two_factorization`) follows
-- @Oceanswave's proof of step Erdos935.erdos_935.parts.iii.R1.H1.

/-!
# Erdos935.erdos_935.parts.iii.R1.H2.R1.H2.R1.H2: `Q₂(m) · rad(m)² ≤ m²`

Compare `p`-adic valuations. With `e = v_p(m)`, the left side has valuation `e + 2` if `e ≥ 2`,
`2` if `e = 1` and `0` if `e = 0`; each is at most `2e`. So the left side divides `m²`.
-/

private lemma B_two_ne_zero (m : ℕ) : Erdos367.B 2 m ≠ 0 := by
  unfold Erdos367.B
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hp_mem : p ∈ m.factorization.support := (Finset.mem_filter.mp hp).1
  have hp_prime : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp_mem)
  exact pow_ne_zero _ hp_prime.ne_zero

private lemma B_two_factorization (m p : ℕ) :
    (Erdos367.B 2 m).factorization p =
      if 2 ≤ m.factorization p then m.factorization p else 0 := by
  unfold Erdos367.B
  rw [Nat.factorization_prod]
  · simp only [Finsupp.finset_sum_apply]
    have hterm : ∀ q ∈ m.factorization.support.filter (fun i => 2 ≤ m.factorization i),
        (q ^ m.factorization q).factorization p =
          if q = p then m.factorization p else 0 := by
      intro q hq
      have hq_supp : q ∈ m.factorization.support := (Finset.mem_filter.mp hq).1
      have hq_prime : Nat.Prime q :=
        Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq_supp)
      rw [hq_prime.factorization_pow, Finsupp.single_apply]
      split_ifs with hqp
      · subst hqp; rfl
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem h2 h2
    · rfl
    · exact False.elim (h2 (Finset.mem_filter.mp hmem).2)
    · exfalso; apply hmem
      refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega), h2⟩
    · rfl
  · intro q hq
    have hq_supp : q ∈ m.factorization.support := (Finset.mem_filter.mp hq).1
    have hq_prime : Nat.Prime q :=
      Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq_supp)
    exact pow_ne_zero _ hq_prime.ne_zero

private lemma rad_ne_zero (m : ℕ) : (∏ p ∈ m.primeFactors, p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero

private lemma rad_factorization (m p : ℕ) :
    (∏ q ∈ m.primeFactors, q).factorization p = if p ∈ m.primeFactors then 1 else 0 := by
  rw [Nat.factorization_prod fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero]
  simp only [Finsupp.finset_sum_apply]
  have hterm : ∀ q ∈ m.primeFactors, q.factorization p = if q = p then 1 else 0 := by
    intro q hq
    rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R1.H2 := by
  intro m hm
  have hm0 : m ≠ 0 := hm.ne'
  have hL : Erdos367.B 2 m * (∏ p ∈ m.primeFactors, p) ^ 2 ≠ 0 :=
    mul_ne_zero (B_two_ne_zero m) (pow_ne_zero _ (rad_ne_zero m))
  apply Nat.le_of_dvd (by positivity)
  rw [← Nat.factorization_prime_le_iff_dvd hL (pow_ne_zero _ hm0)]
  intro p hp
  rw [Nat.factorization_mul (B_two_ne_zero m) (pow_ne_zero _ (rad_ne_zero m)),
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, B_two_factorization, rad_factorization]
  have hmem : p ∈ m.primeFactors ↔ m.factorization p ≠ 0 := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  simp only [smul_eq_mul]
  split_ifs with h1 h2 h2 <;> simp_all <;> omega
