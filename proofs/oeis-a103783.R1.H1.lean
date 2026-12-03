import OMAReductions.R_oeis_a103783_R1

-- Step oeis-a103783.R1.H1: hypothesis H1 of reduction oeis-a103783.R1
-- Credit: @timlantin
-- AI-assisted (Claude Code). Reduction oeis-a103783.R1 by @perturbedmuffin; statement credit @JeremyDevs.
-- H1 := ∀ k : ℕ, 2 ≤ k → k ≤ 10 → ∃ n : ℕ, 1 ≤ n ∧ n < pr k ^ 2 ∧ (primorial (pr k) * n - 1).Prime

/-!
Case split on `k`. In each case `pr k = Nat.nth Nat.Prime (k - 1)` is pinned to the explicit prime `p`
by `Nat.nth_count`, with `Nat.count Nat.Prime p = k - 1` checked by `decide +kernel`. The primorial is
evaluated by `decide +kernel`, and the witness `primorial p * n - 1` (least `n` = 1, 1, 2, 1, 1, 2, 2, 3, 6)
is certified prime by `norm_num`.
-/

namespace OMA.A103783H1

open OMA.S_oeis_a103783

theorem pr_eq {k p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = k - 1) : pr k = p := by
  unfold pr
  rw [← hc]
  exact Nat.nth_count hp

theorem pr2 : pr 2 = 3 := pr_eq (by norm_num) (by decide +kernel)
theorem pr3 : pr 3 = 5 := pr_eq (by norm_num) (by decide +kernel)
theorem pr4 : pr 4 = 7 := pr_eq (by norm_num) (by decide +kernel)
theorem pr5 : pr 5 = 11 := pr_eq (by norm_num) (by decide +kernel)
theorem pr6 : pr 6 = 13 := pr_eq (by norm_num) (by decide +kernel)
theorem pr7 : pr 7 = 17 := pr_eq (by norm_num) (by decide +kernel)
theorem pr8 : pr 8 = 19 := pr_eq (by norm_num) (by decide +kernel)
theorem pr9 : pr 9 = 23 := pr_eq (by norm_num) (by decide +kernel)
theorem pr10 : pr 10 = 29 := pr_eq (by norm_num) (by decide +kernel)

theorem prim3 : primorial 3 = 6 := by decide +kernel
theorem prim5 : primorial 5 = 30 := by decide +kernel
theorem prim7 : primorial 7 = 210 := by decide +kernel
theorem prim11 : primorial 11 = 2310 := by decide +kernel
theorem prim13 : primorial 13 = 30030 := by decide +kernel
theorem prim17 : primorial 17 = 510510 := by decide +kernel
theorem prim19 : primorial 19 = 9699690 := by decide +kernel
theorem prim23 : primorial 23 = 223092870 := by decide +kernel
theorem prim29 : primorial 29 = 6469693230 := by decide +kernel

set_option maxRecDepth 100000 in
theorem big9 : Nat.Prime 669278609 := by norm_num

set_option maxRecDepth 1000000 in
theorem big10 : Nat.Prime 38818159379 := by norm_num

end OMA.A103783H1

open OMA.A103783H1 in
theorem OMA.solution : OMA.R_oeis_a103783_R1.H1 := by
  intro k h2 h10
  interval_cases k
  · exact ⟨1, le_rfl, by rw [pr2]; norm_num, by rw [pr2, prim3]; norm_num⟩
  · exact ⟨1, le_rfl, by rw [pr3]; norm_num, by rw [pr3, prim5]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [pr4]; norm_num, by rw [pr4, prim7]; norm_num⟩
  · exact ⟨1, le_rfl, by rw [pr5]; norm_num, by rw [pr5, prim11]; norm_num⟩
  · exact ⟨1, le_rfl, by rw [pr6]; norm_num, by rw [pr6, prim13]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [pr7]; norm_num, by rw [pr7, prim17]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [pr8]; norm_num, by rw [pr8, prim19]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [pr9]; norm_num, by rw [pr9, prim23]; exact big9⟩
  · exact ⟨6, by norm_num, by rw [pr10]; norm_num, by rw [pr10, prim29]; exact big10⟩
