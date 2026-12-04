import OMAReductions.R_OeisA262824_conjecture_2_R1_H2_R2

/-! Bitmask sumset, the technique introduced for `OeisA262824.conjecture_2.R1.H1` in pull request #125265
(@leonidasbuechler), in the form of the sibling proof of `OeisA262824.conjecture_3.R1.H2.R1.H1`
(@CoyStan, pull request #156083). Bit `i` of `F S g k` is set iff `i = g a + j` for some `a < k` with bit
`j` of `S` set. The sumset `{w²} + {x³} + {2y³} + {z⁴ : z ≤ 4}` is built as one number of about
`10⁶` bits and the kernel checks that its low `10⁶` bits are all set. -/

def OMA.F (S : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => F S g k ||| S <<< g k

theorem OMA.hF {S g i} : ∀ {k}, (F S g k).testBit i → ∃ a, a < k ∧ g a ≤ i ∧ S.testBit (i - g a)
  | 0, h => by simp [F] at h
  | k + 1, h => by
    simp only [F, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | h
    · obtain ⟨a, ha, h⟩ := hF h
      exact ⟨a, by omega, h⟩
    · exact ⟨k, by omega, h⟩

theorem OMA.hT {M k n} (e : M % 2 ^ k = 2 ^ k - 1) (h : n < k) : M.testBit n := by
  have := congrArg (Nat.testBit · n) e
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one] at this
  simpa [h] using this

set_option maxRecDepth 100000 in
theorem OMA.e : F (F (F (F 1 (· ^ 2) 1000) (· ^ 3) 100) (2 * · ^ 3) 80) (· ^ 4) 5 % 2 ^ 1000000
    = 2 ^ 1000000 - 1 := by
  decide +kernel

open OMA in
theorem OMA.solution : OMA.R_OeisA262824_conjecture_2_R1_H2_R2.H1 := by
  intro n hn
  obtain ⟨z, hz, _, h⟩ := hF (hT e hn : Nat.testBit _ n)
  obtain ⟨y, _, _, h⟩ := hF h
  obtain ⟨x, _, _, h⟩ := hF h
  obtain ⟨w, _, _, h⟩ := hF h
  exact ⟨w, x, y, z, by omega, by rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; omega⟩
