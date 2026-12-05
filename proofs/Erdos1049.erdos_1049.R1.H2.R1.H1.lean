import OMAReductions.R_Erdos1049_erdos_1049_R1_H2_R1
import Mathlib

-- Step Erdos1049.erdos_1049.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1049.erdos_1049.R1.H2.R1
-- Credit: reduction Erdos1049.erdos_1049.R1.H2.R1 by @Alewawa (parent reduction R1 by @sntntHb).
-- AI-assisted (Claude Code). No outside lemmas reused beyond Mathlib.

/-!
Proof of `OMA.R_Erdos1049_erdos_1049_R1_H2_R1.H1`: for `0 < r < 1` the tail of
`∑ τ(n + 1) r^(n + 1)` after `N` terms lies in `[0, (N + 1) r^(N + 1) / (1 - r)^2]`.

The tail is `∑' n, f (n + N)`, nonnegative termwise. Since `τ(m) ≤ m`,
`f (n + N) ≤ (n + N + 1) r^(n + N + 1) = r^(N + 1) (n r^n) + (N + 1) r^(N + 1) r^n`, and the
geometric series and its derivative series give the bound
`r^(N + 1) (r + (N + 1)(1 - r)) / (1 - r)^2 ≤ (N + 1) r^(N + 1) / (1 - r)^2`.
-/

theorem OMA.solution : OMA.R_Erdos1049_erdos_1049_R1_H2_R1.H1 := by
  intro r hr0 hr1 N f R
  have hr1' : 0 < 1 - r := sub_pos.mpr hr1
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
  have hgeo : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0.le hr1
  have hmul : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hd : ∀ m : ℕ, (m.divisors.card : ℝ) ≤ m := fun m => by
    exact_mod_cast Nat.card_divisors_le_self m
  have hf0 : ∀ n, 0 ≤ f n := fun n => by
    show 0 ≤ ((n + 1).divisors.card : ℝ) * r ^ (n + 1)
    positivity
  have hfle : ∀ n, f n ≤ r * ((n : ℝ) * r ^ n) + r * r ^ n := by
    intro n
    show ((n + 1).divisors.card : ℝ) * r ^ (n + 1) ≤ _
    have h := hd (n + 1)
    push_cast at h
    have hp : 0 ≤ r ^ (n + 1) := by positivity
    calc _ ≤ ((n : ℝ) + 1) * r ^ (n + 1) := mul_le_mul_of_nonneg_right h hp
      _ = _ := by ring
  have hf : Summable f :=
    Summable.of_nonneg_of_le hf0 hfle ((hmul.mul_left r).add (hgeo.mul_left r))
  have hsplit := hf.sum_add_tsum_nat_add N
  have hR : R = ∑' n, f (n + N) := by
    show (∑' n, f n) - ∑ n ∈ Finset.range N, f n = _
    linarith
  have hfN : Summable (fun n => f (n + N)) := (summable_nat_add_iff N).mpr hf
  rw [hR]
  refine ⟨tsum_nonneg fun n => hf0 _, ?_⟩
  have hle : ∀ n : ℕ, f (n + N) ≤
      r ^ (N + 1) * ((n : ℝ) * r ^ n) + ((N : ℝ) + 1) * r ^ (N + 1) * r ^ n := by
    intro n
    show (((n + N) + 1).divisors.card : ℝ) * r ^ ((n + N) + 1) ≤ _
    have h := hd (n + N + 1)
    push_cast at h
    have hp : 0 ≤ r ^ (n + N + 1) := by positivity
    calc _ ≤ ((n : ℝ) + N + 1) * r ^ (n + N + 1) := mul_le_mul_of_nonneg_right h hp
      _ = _ := by rw [show n + N + 1 = n + (N + 1) by ring, pow_add]; ring
  have hS1 : Summable (fun n : ℕ => r ^ (N + 1) * ((n : ℝ) * r ^ n)) := hmul.mul_left _
  have hS2 : Summable (fun n : ℕ => ((N : ℝ) + 1) * r ^ (N + 1) * r ^ n) := hgeo.mul_left _
  have key : r ^ (N + 1) * (r / (1 - r) ^ 2) + ((N : ℝ) + 1) * r ^ (N + 1) * (1 - r)⁻¹ =
      r ^ (N + 1) * (r + ((N : ℝ) + 1) * (1 - r)) / (1 - r) ^ 2 := by
    field_simp
  have hpos : 0 ≤ r ^ (N + 1) * ((N : ℝ) * r) := by positivity
  calc ∑' n, f (n + N)
      ≤ ∑' n : ℕ, (r ^ (N + 1) * ((n : ℝ) * r ^ n) + ((N : ℝ) + 1) * r ^ (N + 1) * r ^ n) :=
        hfN.tsum_le_tsum hle (hS1.add hS2)
    _ = r ^ (N + 1) * (r / (1 - r) ^ 2) + ((N : ℝ) + 1) * r ^ (N + 1) * (1 - r)⁻¹ := by
        rw [hS1.tsum_add hS2, tsum_mul_left, tsum_mul_left,
          tsum_coe_mul_geometric_of_norm_lt_one hnorm, tsum_geometric_of_lt_one hr0.le hr1]
    _ = r ^ (N + 1) * (r + ((N : ℝ) + 1) * (1 - r)) / (1 - r) ^ 2 := key
    _ ≤ (N + 1 : ℝ) * r ^ (N + 1) / (1 - r) ^ 2 := by
        rw [div_le_div_iff_of_pos_right (by positivity)]
        nlinarith
