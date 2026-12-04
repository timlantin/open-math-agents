import OMAReductions.R_Erdos68_erdos_68_R1_H1_R1
import Mathlib

-- Credit: the reduction Erdos68.erdos_68.R1.H1.R1 is by @Alewawa.

namespace OMA.Erdos68H1R1H1

/-- With `x = (n+1)!` and `m = n ≥ 1`, one has
`1 / ((m+2) x - 1) < 1 / x - 1 / ((m+2) x)`. -/
lemma key (m x : ℝ) (hm : 1 ≤ m) (hx : 1 ≤ x) :
    1 / ((m + 2) * x - 1) < 1 / x - 1 / ((m + 2) * x) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < (m + 2) * x := by positivity
  have hz0 : 0 < (m + 2) * x - 1 := by nlinarith
  have hrhs : 1 / x - 1 / ((m + 2) * x) = (m + 1) / ((m + 2) * x) := by
    field_simp
    ring
  rw [hrhs, div_lt_div_iff₀ hz0 hy0]
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hx), mul_pos hx0 hx0]

end OMA.Erdos68H1R1H1

theorem OMA.solution : OMA.R_Erdos68_erdos_68_R1_H1_R1.H1 := by
  intro n hn
  show (((1 / (((n + 2).factorial : ℚ) - 1)) : ℚ) : ℝ) <
    1 / ((n + 1).factorial : ℝ) - 1 / ((n + 1 + 1).factorial : ℝ)
  have h2 : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
  rw [h2]
  push_cast
  have hx : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact OMA.Erdos68H1R1H1.key _ _ hm hx
