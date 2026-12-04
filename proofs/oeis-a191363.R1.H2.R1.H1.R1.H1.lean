import OMAReductions.R_oeis_a191363_R1_H2_R1_H1_R1
import Mathlib

-- Credit: the reduction oeis-a191363.R1.H2.R1.H1.R1 is by @josephabickel.

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a191363_R1_H2_R1_H1_R1.H1 := by
  intro a u b p w _ _ _ _ _ _ _ hp _ hcop hform hne heq
  subst hform
  -- σ(p) = p + 1
  have hsp : sigma 1 p = p + 1 := by
    have h := sigma_one_apply_prime_pow (i := 1) hp
    rw [pow_one] at h
    rw [h]
    simp [Finset.sum_range_succ] <;> omega
  -- multiplicativity: σ(p w²) = σ(p) σ(w²)
  have hmul : sigma 1 (p * w ^ 2) = sigma 1 p * sigma 1 (w ^ 2) :=
    isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow_right 2 hcop)
  rw [hmul, hsp] at heq
  apply hne
  have e1 : (p + 1) * sigma 1 (w ^ 2) = sigma 1 (w ^ 2) + p * sigma 1 (w ^ 2) := by ring
  have e2 : p * w ^ 2 + b = b + p * w ^ 2 := by ring
  rw [e1, e2] at heq
  have := congrArg (· % p) heq
  simpa [Nat.add_mul_mod_self_left] using this
