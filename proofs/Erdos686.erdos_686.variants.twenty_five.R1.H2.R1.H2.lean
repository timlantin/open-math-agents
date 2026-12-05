import OMAReductions.R_Erdos686_erdos_686_variants_twenty_five_R1_H2_R1
import Mathlib

-- Step Erdos686.erdos_686.variants.twenty_five.R1.H2.R1.H2: hypothesis H2 of reduction Erdos686.erdos_686.variants.twenty_five.R1.H2.R1
-- Credit: reduction Erdos686.erdos_686.variants.twenty_five.R1.H2.R1 by @Alewawa.
-- The proof uses Mathlib's Pascal recurrence (`Nat.choose_succ_succ'`) and
-- `Nat.choose_succ_right_eq`; no other prior work is reused.

/-- `n ↦ n.choose (k + 1)` is strictly increasing on `n > k`. -/
theorem OMA.e686_tf25_choose_succ_lt (k a b : ℕ) (hka : k < a) (hab : a < b) :
    a.choose (k + 1) < b.choose (k + 1) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Nat.choose_succ_succ' a k]
    have := Nat.choose_pos hka.le
    omega
  | succ n hn ih =>
    rw [Nat.choose_succ_succ' n k]
    have := Nat.choose_pos (show k ≤ n by omega)
    omega

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_twenty_five_R1_H2_R1.H2 := by
  intro k a b M hka hab hgap hprev
  refine ⟨OMA.e686_tf25_choose_succ_lt k a b hka hab, ?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a := k + 1)
  have hA := Nat.choose_succ_right_eq a k
  have hB := Nat.choose_succ_right_eq b k
  calc b.choose (k + 1) * (k + 1) = b.choose k * (b - k) := hB
    _ < (M * a.choose k) * (M * (a - k)) :=
        mul_lt_mul'' hprev hgap (Nat.zero_le _) (Nat.zero_le _)
    _ = M ^ 2 * (a.choose k * (a - k)) := by ring
    _ = M ^ 2 * a.choose (k + 1) * (k + 1) := by rw [← hA]; ring
