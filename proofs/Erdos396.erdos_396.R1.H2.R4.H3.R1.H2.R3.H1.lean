import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R3

/-!
Kummer's carry count: if `p ^ (2 * a) ∣ n + r` with `0 < r < p ^ a`, then `n` ends in
`p - r` modulo every `p ^ j` with `a < j ≤ 2 * a`, so doubling `n` carries at those `a`
positions, while `v_p(n) ≤ a`. The carry lemma adapts `small_prime_bound` from
@Alewawa's reduction `Erdos396.erdos_396.R3.H2.R4.H3.R1.H3.R3`. For the small-prime
step we take `a = log_p r + 1`, and `p ^ a ∣ K! * K! ∣ (2K)!`.
-/

open Finset

private theorem offset_bound {p n r a : ℕ} (hp : p.Prime) (hn : 0 < n) (hr : 0 < r)
    (hra : r < p ^ a) (hmod : p ^ (2 * a) ∣ n + r) :
    n.factorization p ≤ n.centralBinom.factorization p := by
  have hval : n.factorization p ≤ a := by
    by_contra! h
    have hdn := (hp.pow_dvd_iff_le_factorization hn.ne').mpr (show a ≤ n.factorization p by omega)
    have hsum : p ^ a ∣ n + r := (Nat.pow_dvd_pow p (by omega)).trans hmod
    exact (not_le_of_gt hra) (Nat.le_of_dvd hr ((Nat.dvd_add_iff_right hdn).mpr hsum))
  let B := Nat.log p (n + n) + 2 * a + 1
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' (b := B) hp (by dsimp [B]; omega)]
  have hcard : (Ico (a + 1) (2 * a + 1)).card = a := by
    rw [Nat.card_Ico]
    omega
  rw [← hcard] at hval
  refine hval.trans (card_le_card ?_)
  intro j hj
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
  have hq : 2 * r < p ^ j := calc
    2 * r < 2 * p ^ a := by omega
    _ ≤ p ^ (a + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hp.two_le
    _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hlo
  have hdiv : p ^ j ∣ n + r := (Nat.pow_dvd_pow p (by omega)).trans hmod
  have hsum := Nat.mod_add_mod_eq (a := n) (b := r) (c := p ^ j)
  rw [Nat.mod_eq_zero_of_dvd hdiv, Nat.mod_eq_of_lt (show r < p ^ j by omega)] at hsum
  have hrem : 0 ≤ n % p ^ j := Nat.zero_le _
  have hres : n % p ^ j + r = p ^ j := by split at hsum <;> omega
  have hcarry : p ^ j ≤ n % p ^ j + n % p ^ j := by omega
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by dsimp [B]; omega⟩, hcarry⟩

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R3.H1 := by
  intro K n r p hr hrK hp hpK hdvd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set a := Nat.log p r + 1 with ha
  have hra : r < p ^ a := Nat.lt_pow_succ_log_self hp.one_lt r
  have hpow : p ^ a ∣ (2 * K).factorial := by
    have h1 : p ^ Nat.log p r ∣ K.factorial :=
      Nat.dvd_factorial (pow_pos hp.pos _) ((Nat.pow_log_le_self p hr.ne').trans hrK)
    have h2 : p ∣ K.factorial := Nat.dvd_factorial hp.pos hpK
    have h3 : K.factorial * K.factorial ∣ (2 * K).factorial := by
      simpa [two_mul] using Nat.factorial_mul_factorial_dvd_factorial_add K K
    rw [ha, pow_succ]
    exact (mul_dvd_mul h1 h2).trans h3
  have h2a : p ^ (2 * a) ∣ (2 * K).factorial ^ 2 := by
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd hpow 2
  exact offset_bound hp hn hr hra (h2a.trans hdvd)
