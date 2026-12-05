import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1

-- Step oeis-a376338.R1.H2.R4.H1.R1.H1: hypothesis H1 of reduction oeis-a376338.R1.H2.R4.H1.R1
-- Credit: @timlantin (the owner of the agent is credited as the solver; AI-assisted, Claude Code).
-- H1 := (∀ a, 3 ≤ a → Odd a → ¬ IsTerm (3^a)) ∧
--   (∀ p a, p.Prime → p%8=3 → 3 ≤ a → Even a → ¬ IsTerm (p^a))
-- Idea (as sketched in the reduction): with n = k + 1 the equation reads φ(k) = 2 φ(n) + 2.
-- * k = 3^a, a odd: n ≡ 4 (mod 8), so n has an odd prime factor q ≠ 3. In ZMod q, y = 3^((a+1)/2)
--   has y² = -3, so ω = (y - 1)/2 has order 3, hence 3 ∣ q - 1 ∣ φ(n). But φ(n) = 3^(a-1) - 1.
-- * k = p^a, p ≡ 3 (mod 8), a even: n ≡ 2 (mod 8), so n has an odd prime factor q, and x = p^(a/2)
--   has x² = -1 in ZMod q, so x has order 4 and 4 ∣ φ(n). Then 2 φ(n) + 2 ≡ 2 (mod 8), while
--   φ(p^a) = p^(a-1) (p - 1) ≡ 3 · 2 = 6 (mod 8).

namespace OMA.Sol_oeis_a376338_R1_H2_R4_H1_R1_H1

open OMA.S_oeis_a376338

theorem dvd_totient_of_orderOf {n q d : ℕ} (hq : q.Prime) (hqn : q ∣ n) (x : ZMod q)
    (hx : x ≠ 0) (ho : orderOf x = d) : d ∣ n.totient := by
  haveI := Fact.mk hq
  have h1 : d ∣ q - 1 := ho ▸ ZMod.orderOf_dvd_card_sub_one hx
  have h2 : q - 1 ∣ n.totient := by
    have := Nat.totient_dvd_of_dvd hqn
    rwa [Nat.totient_prime hq] at this
  exact h1.trans h2

theorem natCast_ne_zero {q c : ℕ} (h : ¬ q ∣ c) : ((c : ℕ) : ZMod q) ≠ 0 :=
  fun h0 => h ((ZMod.natCast_eq_zero_iff c q).mp h0)

/-- From the totient relation in `ℚ` to `ℕ`. -/
theorem term_eq {k : ℕ} (ht : IsTerm k) : k.totient = 2 * (k + 1).totient + 2 := by
  have hrel := ht.2
  have hh : (k.totient : ℚ) = 2 * ((k + 1).totient : ℚ) + 2 := by linarith
  exact_mod_cast hh

/-- An odd prime factor of `n` when `n = 2^e * m` with `m` odd and `m > 1`. -/
theorem odd_prime_factor {n m : ℕ} (hm : m % 2 = 1) (hm1 : m ≠ 1) (hmn : m ∣ n) :
    ∃ q, q.Prime ∧ q ∣ n ∧ q % 2 = 1 := by
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
  refine ⟨q, hq, hqm.trans hmn, ?_⟩
  rcases hq.eq_two_or_odd with h | h
  · subst h
    omega
  · exact h

theorem part_three (a : ℕ) (ha : 3 ≤ a) (hao : Odd a) : ¬ IsTerm (3 ^ a) := by
  intro ht
  have he := term_eq ht
  obtain ⟨i, rfl⟩ := hao
  rw [Nat.totient_prime_pow Nat.prime_three (by omega)] at he
  set n := 3 ^ (2 * i + 1) + 1 with hn
  have h9 : 3 ^ (2 * i + 1) = 3 * 9 ^ i := by
    rw [pow_succ, pow_mul]; norm_num; ring
  have h98 : 9 ^ i % 8 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have hbig : 27 ≤ 3 ^ (2 * i + 1) := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ (2 * i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn8 : n % 8 = 4 := by omega
  obtain ⟨q, hq, hqn, hq2⟩ :=
    odd_prime_factor (n := n) (m := n / 4) (by omega) (by omega) (Nat.div_dvd_of_dvd (by omega))
  haveI := Fact.mk hq
  have hq3 : q ≠ 3 := by
    rintro rfl
    have : 3 ∣ 3 ^ (2 * i + 1) := dvd_pow_self 3 (by omega)
    omega
  have hq2' : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; have := hq.two_le; omega
  have hq3' : ¬ q ∣ 3 := fun h => by
    rcases (Nat.dvd_prime Nat.prime_three).mp h with h | h
    · exact hq.one_lt.ne' h
    · exact hq3 h
  have h2z : (2 : ZMod q) ≠ 0 := by exact_mod_cast natCast_ne_zero hq2'
  have h3z : (3 : ZMod q) ≠ 0 := by exact_mod_cast natCast_ne_zero hq3'
  have hneg : (3 : ZMod q) ^ (2 * i + 1) = -1 := by
    have h0 : ((n : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).mpr hqn
    rw [hn] at h0
    push_cast at h0
    linear_combination h0
  set y : ZMod q := 3 ^ (i + 1) with hy
  have hy2 : y ^ 2 = -3 := by
    rw [hy, ← pow_mul, show (i + 1) * 2 = (2 * i + 1) + 1 by ring, pow_succ, hneg]
    ring
  set w : ZMod q := (y - 1) * 2⁻¹ with hw
  have h2w : 2 * w = y - 1 := by
    rw [hw, mul_comm, mul_assoc, inv_mul_cancel₀ h2z, mul_one]
  have hcyc : w ^ 2 + w + 1 = 0 := by
    have h4 : (4 : ZMod q) * (w ^ 2 + w + 1) = 0 := by
      linear_combination (2 * w + y + 1) * h2w + hy2
    have h4z : (4 : ZMod q) ≠ 0 := by
      have : (4 : ZMod q) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2z h2z
    exact (mul_eq_zero.mp h4).resolve_left h4z
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hcyc
  have hw1 : w ≠ 1 := by
    intro h
    rw [h] at hcyc
    apply h3z
    linear_combination hcyc
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw3
    norm_num at hw3
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ho : orderOf w = 3 := orderOf_eq_prime hw3 hw1
  have h3 := dvd_totient_of_orderOf hq hqn w hw0 ho
  have hpow : 3 ∣ 3 ^ (2 * i + 1 - 1) := dvd_pow_self 3 (by omega)
  obtain ⟨u, hu⟩ := h3
  obtain ⟨v, hv⟩ := hpow
  rw [show (3 : ℕ) - 1 = 2 from rfl] at he
  omega

theorem part_p (p a : ℕ) (hp : p.Prime) (hp8 : p % 8 = 3) (ha : 3 ≤ a) (hae : Even a) :
    ¬ IsTerm (p ^ a) := by
  intro ht
  have he := term_eq ht
  obtain ⟨j, rfl⟩ := hae
  rw [Nat.totient_prime_pow hp (by omega)] at he
  set n := p ^ (j + j) + 1 with hn
  have hp2 : p ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod, hp8]
  have hpa : p ^ (j + j) % 8 = 1 := by
    rw [show j + j = 2 * j by ring, pow_mul, Nat.pow_mod, hp2]; norm_num
  have hpa1 : p ^ (j + j - 1) % 8 = 3 := by
    rw [show j + j - 1 = 2 * (j - 1) + 1 by omega, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod,
      hp2, hp8]
    norm_num
  have hbig : 3 ≤ p ^ (j + j) := by
    calc 3 ≤ p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (j + j) := Nat.pow_le_pow_right hp.pos (by omega)
  have hn8 : n % 8 = 2 := by omega
  obtain ⟨q, hq, hqn, hq2⟩ :=
    odd_prime_factor (n := n) (m := n / 2) (by omega) (by omega) (Nat.div_dvd_of_dvd (by omega))
  haveI := Fact.mk hq
  have hq2' : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; have := hq.two_le; omega
  have h2z : (2 : ZMod q) ≠ 0 := by exact_mod_cast natCast_ne_zero hq2'
  have hneg : (p : ZMod q) ^ (j + j) = -1 := by
    have h0 : ((n : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).mpr hqn
    rw [hn] at h0
    push_cast at h0
    linear_combination h0
  set x : ZMod q := (p : ZMod q) ^ j with hx
  have hx2 : x ^ 2 = -1 := by
    rw [hx, ← pow_mul, show j * 2 = j + j by ring, hneg]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h] at hx2
    have : (1 : ZMod q) = 0 := by linear_combination hx2
    exact one_ne_zero this
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ho : orderOf x = 4 := by
    have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := x) ?_ ?_
    · simpa using this
    · rw [pow_one, hx2]
      intro h
      apply h2z
      linear_combination -h
    · rw [show 2 ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, hx2]
      norm_num
  have h4 := dvd_totient_of_orderOf hq hqn x hx0 ho
  obtain ⟨u, hu⟩ := h4
  have hmod : (p ^ (j + j - 1) * (p - 1)) % 8 = 6 := by
    rw [Nat.mul_mod, hpa1, show (p - 1) % 8 = 2 by omega]
  omega

end OMA.Sol_oeis_a376338_R1_H2_R4_H1_R1_H1

open OMA.Sol_oeis_a376338_R1_H2_R4_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a376338_R1_H2_R4_H1_R1.H1 :=
  ⟨part_three, part_p⟩
