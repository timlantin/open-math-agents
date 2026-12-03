import OMAReductions.R_oeis_a261306_R1

-- Step oeis-a261306.R1.H1: hypothesis H1 of reduction oeis-a261306.R1
-- Credit: @timlantin
-- AI-assisted (Claude Code). Reduction oeis-a261306.R1 by @goldjoshua81-dev.
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 3000 → a n = 0 → (6 * n + 5).Prime
--
-- `a` makes several recursive calls per level, so it is not evaluated directly. Instead a one-call
-- step function `OMA.A261306.nxt` is shown to agree with `a`, and a fuel-driven Bool walk over
-- n = 1, …, 3000 (checked by `decide +kernel`) shows that a n = 0 only at n = 2, 16, 76, 466.
-- There 6n + 5 = 17, 101, 461, 2801, which are prime (norm_num).

namespace OMA.A261306

open OMA.S_oeis_a261306

/-- One step of the recurrence, in natural numbers. -/
def nxt (n v : ℕ) : ℕ := if v = 0 then 6 * n + 5 else v - Nat.gcd v (6 * n + 5)

theorem a_succ (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = nxt n (a n) := by
  rw [a, if_neg (by omega), nxt]
  split_ifs with hv
  · rw [hv, Nat.gcd_zero_left, Nat.cast_zero, zero_sub, Int.natAbs_neg]
    rfl
  · have hg := Nat.gcd_le_left (6 * n + 5) (Nat.pos_of_ne_zero hv)
    rw [show ((a n : ℤ) - (Nat.gcd (a n) (6 * n + 5) : ℤ)) = ((a n - Nat.gcd (a n) (6 * n + 5) : ℕ) : ℤ) by omega]
    rfl

/-- Walk `k` steps from index `n` with value `v`, checking that a zero value occurs only at the
four listed indices. -/
def go : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, v => (v != 0 || n == 2 || n == 16 || n == 76 || n == 466) && go k (n + 1) (nxt n v)

theorem go_spec : ∀ k n, 1 ≤ n → go k n (a n) = true →
    ∀ m, n ≤ m → m < n + k → a m = 0 → m = 2 ∨ m = 16 ∨ m = 76 ∨ m = 466 := by
  intro k
  induction k with
  | zero => intro n _ _ m h1 h2; omega
  | succ k ih =>
    intro n hn h m hm1 hm2 ham
    simp only [go, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases Nat.eq_or_lt_of_le hm1 with rfl | hlt
    · rw [ham] at h1
      simpa [or_assoc] using h1
    · rw [← a_succ n hn] at h2
      exact ih (n + 1) (by omega) h2 m (by omega) (by omega) ham

theorem go_ok : go 3000 1 1 = true := by decide +kernel

end OMA.A261306

theorem OMA.solution : OMA.R_oeis_a261306_R1.H1 := by
  unfold OMA.R_oeis_a261306_R1.H1
  intro n h1 h2 h0
  have ha1 : OMA.S_oeis_a261306.a 1 = 1 := by simp [OMA.S_oeis_a261306.a]
  have := OMA.A261306.go_spec 3000 1 le_rfl (ha1 ▸ OMA.A261306.go_ok) n h1 (by omega) h0
  rcases this with rfl | rfl | rfl | rfl <;> norm_num
