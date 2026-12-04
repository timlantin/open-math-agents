import OMAReductions.R_mo_212234_R1
import Mathlib

-- Step mo-212234.R1.H1: hypothesis H1 of reduction mo-212234.R1 (the affine moment)
-- Credit: @RGerhardt-Pressmind (statement and reduction)

/-!
For `0 ≤ t ≤ 1`, `∫₀¹ ∫₀¹ |x - 1/2 + t (y - 1/2)| dx dy = 1/4 + t²/12`.

Inner integral: with `a = t (y - 1/2) - 1/2 ∈ [-1, 0]`, split `∫₀¹ |x + a| dx` at `x = -a`
to get `a²/2 + (1 + a)²/2 = 1/4 + t² (y - 1/2)²`. The outer integral of that quadratic
is `1/4 + t²/12`.
-/

namespace OMA.P_mo_212234_R1_H1

open MeasureTheory Set intervalIntegral

lemma inner_abs (a : ℝ) (h0 : -1 ≤ a) (h1 : a ≤ 0) :
    ∫ x in (0 : ℝ)..1, |x + a| = a ^ 2 / 2 + (1 + a) ^ 2 / 2 := by
  have hc : Continuous fun x : ℝ => |x + a| := by fun_prop
  rw [← integral_add_adjacent_intervals (b := -a)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : ∫ x in (0 : ℝ)..(-a), |x + a| = ∫ x in (0 : ℝ)..(-a), (-x - a) := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    simp only
    rw [abs_of_nonpos (by linarith [hx.2])]
    ring
  have e2 : ∫ x in (-a)..1, |x + a| = ∫ x in (-a)..1, (x + a) := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    simp only
    rw [abs_of_nonneg (by linarith [hx.1])]
  rw [e1, e2,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_neg, integral_id, integral_id, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

end OMA.P_mo_212234_R1_H1

open OMA.P_mo_212234_R1_H1 intervalIntegral Set in
theorem OMA.solution : OMA.R_mo_212234_R1.H1 := by
  intro t ht
  obtain ⟨t0, t1⟩ := ht
  unfold OMA.S_mo_212234.affineMoment
  have key : ∀ y ∈ uIcc (0 : ℝ) 1,
      (∫ x in (0 : ℝ)..1, |x - 1/2 + t*(y-1/2)|) = 1/4 + t^2 * (y^2 - y + 1/4) := by
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    obtain ⟨y0, y1⟩ := hy
    have hb1 : t * (y - 1/2) ≤ 1/2 := by nlinarith
    have hb2 : -(1/2) ≤ t * (y - 1/2) := by nlinarith
    have := inner_abs (t*(y-1/2) - 1/2) (by linarith) (by linarith)
    calc (∫ x in (0 : ℝ)..1, |x - 1/2 + t*(y-1/2)|)
        = ∫ x in (0 : ℝ)..1, |x + (t*(y-1/2) - 1/2)| := by
          congr 1; funext x; ring_nf
      _ = _ := by rw [this]; ring
  rw [integral_congr key]
  have hp : ∀ y : ℝ, 1/4 + t^2 * (y^2 - y + 1/4) = (1/4 + t^2/4) + (t^2 * y^2 - t^2 * y) := by
    intro y; ring
  simp_rw [hp]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring
