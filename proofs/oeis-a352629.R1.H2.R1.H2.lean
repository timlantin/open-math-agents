import OMAReductions.R_oeis_a352629_R1_H2_R1
import Mathlib

/-!
# oeis-a352629.R1.H2.R1.H2

Every prime `p` with `p % 8 = 1` or `p % 8 = 3` is of the form `a ^ 2 + 2 * b ^ 2`.

* `-2` is a square mod `p` (`ZMod.exists_sq_eq_neg_two_iff`), so `p ∣ x ^ 2 + 2` for some `x`.
* Thue's lemma, via Dirichlet approximation (`Real.exists_int_int_abs_mul_sub_le`) applied to
  `x / p` with `n = Nat.sqrt p`: there are integers `0 < k ≤ n` and `j` with
  `|k * x - j * p| ≤ p / (n + 1)`. Put `a = k * x - j * p`. Then `a ^ 2 < p`, `k ^ 2 < p`, and
  `p ∣ a ^ 2 + 2 * k ^ 2`, so `a ^ 2 + 2 * k ^ 2` is `p` or `2 * p`.
* If it is `2 * p`, then `a = 2 * c` is even and `k ^ 2 + 2 * c ^ 2 = p`.
-/

namespace A352629H2

lemma exists_root (p : ℕ) (hp : p.Prime) (h8 : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ x : ℤ, (p : ℤ) ∣ x ^ 2 + 2 := by
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h8
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr h8
  refine ⟨(r.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hr]
  ring

lemma key (p : ℕ) (hp : p.Prime) (x : ℤ) (hx : (p : ℤ) ∣ x ^ 2 + 2) :
    ∃ a b : ℤ, a ^ 2 + 2 * b ^ 2 = p ∨ a ^ 2 + 2 * b ^ 2 = 2 * p := by
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.sqrt p := ⟨_, rfl⟩
  have hn0 : 0 < n := hn ▸ Nat.sqrt_pos.mpr hp.pos
  have hlt : p < (n + 1) * (n + 1) := hn ▸ Nat.lt_succ_sqrt p
  have hle : n * n ≤ p := hn ▸ Nat.sqrt_le p
  have hne : n * n ≠ p := by
    intro h
    have hd : n ∣ p := ⟨n, h.symm⟩
    rcases (Nat.dvd_prime hp).mp hd with h1 | h1
    · rw [h1] at h
      exact hp.one_lt.ne (by simpa using h)
    · rw [h1] at h
      nlinarith [hp.one_lt]
  have hnlt : n * n < p := lt_of_le_of_ne hle hne
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le ((x : ℝ) / p) hn0
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpR' : (p : ℝ) ≠ 0 := hpR.ne'
  have ha : |((k * x - j * p : ℤ) : ℝ)| ≤ p / (n + 1) := by
    have he : ((k * x - j * p : ℤ) : ℝ) = p * (k * ((x : ℝ) / p) - j) := by
      push_cast
      field_simp
    rw [he, abs_mul, abs_of_pos hpR]
    calc (p : ℝ) * |k * ((x : ℝ) / p) - j| ≤ p * (1 / (n + 1)) := by gcongr
      _ = p / (n + 1) := by ring
  have ha2 : (k * x - j * p) ^ 2 < (p : ℤ) := by
    have h1 : (((k * x - j * p : ℤ) : ℝ)) ^ 2 ≤ ((p : ℝ) / (n + 1)) ^ 2 := by
      rw [← sq_abs]
      gcongr
    have h2 : ((p : ℝ) / (n + 1)) ^ 2 < p := by
      rw [div_pow, div_lt_iff₀ (by positivity)]
      have h3 : (p : ℝ) < ((n : ℝ) + 1) ^ 2 := by
        have : p < (n + 1) ^ 2 := by nlinarith [hlt]
        exact_mod_cast this
      nlinarith
    have := lt_of_le_of_lt h1 h2
    exact_mod_cast this
  have hk2 : k ^ 2 < (p : ℤ) := by
    have hkn' : k ≤ (n : ℤ) := hkn
    have h1 : k ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith
    have h2 : ((n : ℤ)) ^ 2 < p := by
      have : n ^ 2 < p := by nlinarith [hnlt]
      exact_mod_cast this
    linarith
  have hdvd : (p : ℤ) ∣ (k * x - j * p) ^ 2 + 2 * k ^ 2 := by
    have he : (k * x - j * p) ^ 2 + 2 * k ^ 2
        = k ^ 2 * (x ^ 2 + 2) + p * (j ^ 2 * p - 2 * k * x * j) := by ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_right _ _)
  obtain ⟨m, hm⟩ := hdvd
  have hpos : 0 < (k * x - j * p) ^ 2 + 2 * k ^ 2 := by positivity
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hm1 : 0 < m := by
    by_contra h
    push_neg at h
    nlinarith
  have hm3 : m < 3 := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨k * x - j * p, k, ?_⟩
  interval_cases m
  · left; linarith
  · right; linarith

theorem h2 : OMA.R_oeis_a352629_R1_H2_R1.H2 := by
  intro p hp h8
  obtain ⟨x, hx⟩ := exists_root p hp h8
  obtain ⟨a, b, h | h⟩ := key p hp x hx
  · refine ⟨a.natAbs, b.natAbs, ?_⟩
    zify
    rw [sq_abs, sq_abs]
    exact h
  · have hae : Even a := by
      have h2 : Even (a ^ 2) := ⟨p - b ^ 2, by linarith⟩
      exact (Int.even_pow' two_ne_zero).mp h2
    obtain ⟨c, hc⟩ := hae
    refine ⟨b.natAbs, c.natAbs, ?_⟩
    zify
    rw [sq_abs, sq_abs]
    subst hc
    linarith [show (c + c) ^ 2 = 4 * c ^ 2 by ring]

end A352629H2

theorem OMA.solution : OMA.R_oeis_a352629_R1_H2_R1.H2 := A352629H2.h2
