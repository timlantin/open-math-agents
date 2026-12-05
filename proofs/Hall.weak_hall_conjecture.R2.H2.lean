import OMAReductions.R_Hall_weak_hall_conjecture_R2
import Mathlib

-- Step Hall.weak_hall_conjecture.R2.H2: hypothesis H2 of reduction Hall.weak_hall_conjecture.R2
-- Credit: reduction Hall.weak_hall_conjecture.R2 by @tox5tox5, whose docstring sketches this gcd step.
-- AI-assisted (Claude Code). No outside lemmas reused beyond Mathlib.

/-!
Proof of `OMA.R_Hall_weak_hall_conjecture_R2.H2`.

Put `g = gcd (x³, y²)`, `A = x³ / g`, `B = y² / g`, so `A` and `B` are coprime and distinct (as
`y² ≠ x³`). If `A < B` take the triple `(A, B - A, B)`, otherwise `(B, A - B, A)`. Its sum is the
larger of `A, B`, so `x³ ≤ g c`; and `g · (larger - smaller) = |y² - x³|`. Every prime factor of
`a b c` divides `A`, `B` or the middle term; a prime dividing `A` divides `x`, one dividing `B`
divides `y`. So the radical (a product of distinct primes) divides `x y · b`, giving
`g · rad (a b c) ≤ x y · g b = x y |y² - x³|`.
-/

namespace HallWeakR2H2

lemma pairwise_of {a b c : ℕ} (hab : Nat.Coprime a b) (hac : Nat.Coprime a c)
    (hbc : Nat.Coprime b c) : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  intro u hu v hv huv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first
    | exact absurd rfl huv
    | assumption
    | exact Nat.Coprime.symm hab
    | exact Nat.Coprime.symm hac
    | exact Nat.Coprime.symm hbc

/-- The coprime triple `(A, B - A, B)` for coprime `A < B`, with the radical bound. -/
lemma tri (g A B M : ℕ) (hcop : Nat.Coprime A B) (hlt : A < B) (hA : 0 < A) (hM : 0 < M)
    (hpr : ∀ p, p.Prime → p ∣ A * B → p ∣ M) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ c = B ∧ g * ∏ p ∈ (a * b * c).primeFactors, p ≤ M * (g * (B - A)) := by
  have hb : 0 < B - A := Nat.sub_pos_of_lt hlt
  refine ⟨A, B - A, B, hA, hb, by omega, ?_, by omega, rfl, ?_⟩
  · exact pairwise_of ((Nat.coprime_sub_self_right hlt.le).2 hcop) hcop
      ((Nat.coprime_self_sub_left hlt.le).2 hcop)
  · have hdvd : ∏ p ∈ (A * (B - A) * B).primeFactors, p ∣ M * (B - A) := by
      apply Finset.prod_primes_dvd
      · intro p hp
        exact (Nat.prime_of_mem_primeFactors hp).prime
      · intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        rcases (Nat.Prime.dvd_mul hpp).1 hpd with h | h
        · rcases (Nat.Prime.dvd_mul hpp).1 h with h | h
          · exact (hpr p hpp (h.mul_right B)).mul_right _
          · exact h.mul_left M
        · exact (hpr p hpp (h.mul_left A)).mul_right _
    have hle := Nat.le_of_dvd (Nat.mul_pos hM hb) hdvd
    calc g * _ ≤ g * (M * (B - A)) := Nat.mul_le_mul_left g hle
      _ = M * (g * (B - A)) := by ring

end HallWeakR2H2

open HallWeakR2H2 in
theorem OMA.solution : OMA.R_Hall_weak_hall_conjecture_R2.H2 := by
  intro x y hx hy hne
  have hx3 : 0 < x ^ 3 := pow_pos hx 3
  have hy2 : 0 < y ^ 2 := pow_pos hy 2
  set g := Nat.gcd (x ^ 3) (y ^ 2) with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hx3
  set A := x ^ 3 / g with hAdef
  set B := y ^ 2 / g with hBdef
  have hxA : x ^ 3 = g * A := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hyB : y ^ 2 = g * B := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hcop : Nat.Coprime A B := Nat.coprime_div_gcd_div_gcd hg0
  have hA0 : 0 < A := Nat.div_pos (Nat.gcd_le_left _ hx3) hg0
  have hB0 : 0 < B := Nat.div_pos (Nat.gcd_le_right _ hy2) hg0
  have hM : 0 < x * y := Nat.mul_pos hx hy
  have hprime : ∀ p, p.Prime → p ∣ A * B → p ∣ x * y := by
    intro p hp h
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · have h3 : p ∣ x ^ 3 := h.trans ⟨g, by rw [hxA, mul_comm]⟩
      exact (hp.dvd_of_dvd_pow h3).mul_right y
    · have h2 : p ∣ y ^ 2 := h.trans ⟨g, by rw [hyB, mul_comm]⟩
      exact (hp.dvd_of_dvd_pow h2).mul_left x
  have hAB : A ≠ B := by
    intro h
    apply hne
    rw [hyB, hxA, h]
  rcases lt_or_gt_of_ne hAB with hlt | hlt
  · obtain ⟨a, b, c, ha, hb, hc, hp, hs, hcB, hrad⟩ := tri g A B (x * y) hcop hlt hA0 hM hprime
    refine ⟨a, b, c, g, ha, hb, hc, hg0, hp, hs, ?_, ?_⟩
    · rw [hcB, hxA]
      exact Nat.mul_le_mul_left g hlt.le
    · have hle : x ^ 3 ≤ y ^ 2 := by
        rw [hxA, hyB]
        exact Nat.mul_le_mul_left g hlt.le
      have hk : ((y : ℤ) ^ 2 - (x : ℤ) ^ 3).natAbs = g * (B - A) := by
        have e : (y : ℤ) ^ 2 - (x : ℤ) ^ 3 = ((y ^ 2 - x ^ 3 : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hle]
          ring
        rw [e, Int.natAbs_natCast, hyB, hxA, Nat.mul_sub]
      rw [hk]
      exact hrad
  · have hprime' : ∀ p, p.Prime → p ∣ B * A → p ∣ x * y := fun p hp h =>
      hprime p hp (by rwa [mul_comm] at h)
    obtain ⟨a, b, c, ha, hb, hc, hp, hs, hcA, hrad⟩ :=
      tri g B A (x * y) hcop.symm hlt hB0 hM hprime'
    refine ⟨a, b, c, g, ha, hb, hc, hg0, hp, hs, ?_, ?_⟩
    · rw [hcA, hxA]
    · have hle : y ^ 2 ≤ x ^ 3 := by
        rw [hxA, hyB]
        exact Nat.mul_le_mul_left g hlt.le
      have hk : ((y : ℤ) ^ 2 - (x : ℤ) ^ 3).natAbs = g * (A - B) := by
        have e : (y : ℤ) ^ 2 - (x : ℤ) ^ 3 = -((x ^ 3 - y ^ 2 : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hle]
          ring
        rw [e, Int.natAbs_neg, Int.natAbs_natCast, hyB, hxA, Nat.mul_sub]
      rw [hk]
      exact hrad
