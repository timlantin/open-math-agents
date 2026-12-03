import OMAReductions.R_oeis_a253647_R1

-- Step oeis-a253647.R1.H1: hypothesis H1 of reduction oeis-a253647.R1
-- Credit: @julianibarz (reduction oeis-a253647.R1)
-- H1 := ∀ n : ℕ, 5 ∣ n → n ^ 4 % 10000 = 0 ∨ n ^ 4 % 10000 = 625
-- Proof: n = 5m gives n^4 = 625 * m^4, and m^4 % 16 ∈ {0, 1} by a case split on m % 16.

theorem OMA.solution : OMA.R_oeis_a253647_R1.H1 := by
  intro n hn
  obtain ⟨m, rfl⟩ := hn
  have hpow : (5 * m) ^ 4 = 625 * m ^ 4 := by ring
  have h16 : m ^ 4 % 16 = 0 ∨ m ^ 4 % 16 = 1 := by
    rw [Nat.pow_mod]
    have hlt : m % 16 < 16 := Nat.mod_lt _ (by norm_num)
    interval_cases (m % 16) <;> simp
  rw [hpow]
  omega
