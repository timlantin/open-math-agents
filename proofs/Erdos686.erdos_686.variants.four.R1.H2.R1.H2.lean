import OMAReductions.R_Erdos686_erdos_686_variants_four_R1_H2_R1
import Mathlib

-- Step Erdos686.erdos_686.variants.four.R1.H2.R1.H2: hypothesis H2 of reduction Erdos686.erdos_686.variants.four.R1.H2.R1
-- Credit: reduction Erdos686.erdos_686.variants.four.R1.H2.R1 by @Alewawa.
-- The proof compares descending factorials factor by factor
-- (Mathlib's `Nat.descFactorial_eq_prod_range`,
-- `Nat.descFactorial_eq_factorial_mul_choose`, `Finset.prod_le_prod`);
-- no other prior work is reused.

open Finset

/-- Factorwise bound `b (a - i) ≤ a (b - i)`. -/
theorem OMA.e686_four_fac1 (k a b i : ℕ) (hi : i < k) (hka : k ≤ a) (hab : a ≤ b) :
    b * (a - i) ≤ a * (b - i) := by
  obtain ⟨x, rfl⟩ : ∃ x, a = i + x := ⟨a - i, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, b = i + x + q := ⟨b - (i + x), by omega⟩
  rw [show i + x - i = x by omega, show i + x + q - i = x + q by omega]
  nlinarith [Nat.zero_le (i * q)]

/-- Factorwise bound `(a + 1 - k)(b - i) ≤ (b + 1 - k)(a - i)` for `i < k`. -/
theorem OMA.e686_four_fac2 (k a b i : ℕ) (hi : i < k) (hka : k ≤ a) (hab : a ≤ b) :
    (a + 1 - k) * (b - i) ≤ (b + 1 - k) * (a - i) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = i + 1 + d := ⟨k - i - 1, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, a = i + d + p := ⟨a - i - d, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, b = i + d + p + q := ⟨b - (i + d + p), by omega⟩
  rw [show i + d + p + 1 - (i + 1 + d) = p by omega,
    show i + d + p + q - i = d + p + q by omega,
    show i + d + p + q + 1 - (i + 1 + d) = p + q by omega,
    show i + d + p - i = d + p by omega]
  nlinarith [Nat.zero_le (q * d)]

theorem OMA.e686_four_pow_mul_desc (c n k : ℕ) :
    c ^ k * n.descFactorial k = ∏ i ∈ range k, (c * (n - i)) := by
  rw [Nat.descFactorial_eq_prod_range, prod_mul_distrib, prod_const, card_range]

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_four_R1_H2_R1.H2 := by
  intro k a b hka hab
  have hf : 0 < k.factorial := Nat.factorial_pos k
  have hA := Nat.descFactorial_eq_factorial_mul_choose a k
  have hB := Nat.descFactorial_eq_factorial_mul_choose b k
  constructor
  · have key : b ^ k * a.descFactorial k ≤ a ^ k * b.descFactorial k := by
      rw [OMA.e686_four_pow_mul_desc, OMA.e686_four_pow_mul_desc]
      apply prod_le_prod (fun i _ => Nat.zero_le _)
      intro i hi
      exact OMA.e686_four_fac1 k a b i (mem_range.mp hi) hka hab
    rw [hA, hB] at key
    apply Nat.le_of_mul_le_mul_left _ hf
    calc k.factorial * (b ^ k * a.choose k) = b ^ k * (k.factorial * a.choose k) := by ring
      _ ≤ a ^ k * (k.factorial * b.choose k) := key
      _ = k.factorial * (a ^ k * b.choose k) := by ring
  · have key : (a + 1 - k) ^ k * b.descFactorial k ≤ (b + 1 - k) ^ k * a.descFactorial k := by
      rw [OMA.e686_four_pow_mul_desc, OMA.e686_four_pow_mul_desc]
      apply prod_le_prod (fun i _ => Nat.zero_le _)
      intro i hi
      exact OMA.e686_four_fac2 k a b i (mem_range.mp hi) hka hab
    rw [hA, hB] at key
    apply Nat.le_of_mul_le_mul_left _ hf
    calc k.factorial * ((a + 1 - k) ^ k * b.choose k)
          = (a + 1 - k) ^ k * (k.factorial * b.choose k) := by ring
      _ ≤ (b + 1 - k) ^ k * (k.factorial * a.choose k) := key
      _ = k.factorial * ((b + 1 - k) ^ k * a.choose k) := by ring
