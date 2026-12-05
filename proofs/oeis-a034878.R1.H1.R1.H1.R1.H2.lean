import OMAReductions.R_oeis_a034878_R1_H1_R1_H1_R1

/-! Finite census of 19-smooth consecutive pairs up to 11859210.

Every 19-smooth `m ≤ 11859211` divides `9699690 ^ 24`, where 9699690 is the
product of the primes up to 19 (each exponent of `m` is below 24, as
`2 ^ 24 > 11859211`). The kernel walks all 21416 products
`2^a 3^b 5^c 7^d 11^e 13^f 17^g 19^h ≤ 11859210` and, for each such `n`,
checks that either `n + 1` does not divide `9699690 ^ 24` or `n` is in the
table. A short induction on the prime list shows that every 19-smooth `n`
in range is visited.
-/
-- Credit: @josephabickel (reduction oeis-a034878.R1.H1.R1.H1.R1)

namespace OMA.A034878Census

def tbl : List ℕ := [
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26,
    27, 32, 33, 34, 35, 38, 39, 44, 48, 49, 50, 51,
    54, 55, 56, 63, 64, 65, 75, 76, 77, 80, 84, 90,
    95, 98, 99, 104, 119, 120, 125, 132, 135, 143, 152, 153,
    168, 169, 170, 175, 189, 195, 208, 209, 220, 224, 242, 255,
    272, 285, 288, 323, 324, 342, 350, 351, 360, 363, 374, 384,
    399, 440, 441, 455, 475, 494, 512, 539, 560, 594, 624, 675,
    714, 728, 832, 935, 968, 1000, 1088, 1155, 1215, 1224, 1274, 1330,
    1444, 1520, 1539, 1700, 1715, 1728, 2057, 2079, 2375, 2400, 2430, 2431,
    2499, 2600, 2925, 3024, 3135, 3249, 4095, 4199, 4224, 4374, 4913, 5775,
    5831, 5928, 5984, 6174, 6655, 6859, 9800, 10240, 10647, 10829, 12375, 12635,
    13376, 14079, 14364, 14399, 23408, 27455, 28560, 28899, 31212, 37179, 43680, 89375,
    104975, 123200, 165375, 194480, 228095, 336140, 601425, 633555, 709631, 5909760, 11859210]

def B : ℕ := 11859210

def P : ℕ := 9699690

def chk (n : ℕ) : Bool := !(P ^ 24 % (n + 1) == 0) || tbl.contains n

def loop (p : ℕ) (g : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, c => g c
  | f + 1, c => g c && (if c * p ≤ B then loop p g f (c * p) else true)

def go : List ℕ → ℕ → Bool
  | [], c => chk c
  | p :: ps, c => loop p (go ps) 30 c

theorem go_true : go [2, 3, 5, 7, 11, 13, 17, 19] 1 = true := by decide +kernel

theorem loop_sound (p : ℕ) (hp : 0 < p) (g : ℕ → Bool) :
    ∀ f c, loop p g f c = true → ∀ k ≤ f, c * p ^ k ≤ B → g (c * p ^ k) = true := by
  intro f
  induction f with
  | zero =>
    intro c h k hk _
    have : k = 0 := by omega
    subst this; simpa [loop] using h
  | succ f ih =>
    intro c h k hk hB
    simp only [loop, Bool.and_eq_true] at h
    rcases k with _ | k
    · simpa using h.1
    · have h1 : c * p ≤ c * p ^ (k + 1) :=
        Nat.mul_le_mul_left _ (by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp (by omega))
      have hcp : c * p ≤ B := h1.trans hB
      rw [if_pos hcp] at h
      have := ih (c * p) h.2 k (by omega) (by rw [mul_assoc, ← pow_succ']; exact hB)
      rwa [mul_assoc, ← pow_succ'] at this

theorem go_sound : ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime) →
    ∀ c, 0 < c → go ps c = true → ∀ m, 0 < m → (∀ q, q.Prime → q ∣ m → q ∈ ps) →
      c * m ≤ B → chk (c * m) = true := by
  intro ps
  induction ps with
  | nil =>
    intro _ c _ h m hm hq _
    have : m = 1 := by
      by_contra hne
      have := Nat.exists_prime_and_dvd (n := m) hne
      obtain ⟨q, hq1, hq2⟩ := this
      simpa using hq q hq1 hq2
    subst this; simpa [go] using h
  | cons p ps ih =>
    intro hpr c hc h m hm hq hB
    have hp : p.Prime := hpr p (by simp)
    obtain ⟨k, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
    have hm'0 : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with h0 | h0
      · subst h0; simp at hm
      · exact h0
    have hk : k ≤ 30 := by
      by_contra hk
      have h2 : 2 ^ 31 ≤ p ^ k :=
        (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
          (Nat.pow_le_pow_left hp.two_le k)
      have : p ^ k ≤ c * (p ^ k * m') := by
        calc p ^ k = 1 * (p ^ k * 1) := by ring
          _ ≤ c * (p ^ k * m') := Nat.mul_le_mul hc (Nat.mul_le_mul_left _ hm'0)
      unfold B at hB; omega
    have hck : c * p ^ k ≤ B := by
      calc c * p ^ k = c * (p ^ k * 1) := by ring
        _ ≤ c * (p ^ k * m') := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm'0)
        _ ≤ B := hB
    have hg := loop_sound p hp.pos (go ps) 30 c (by simpa [go] using h) k hk hck
    have := ih (fun q hq' => hpr q (by simp [hq'])) (c * p ^ k)
      (Nat.mul_pos hc (pow_pos hp.pos k)) hg m' hm'0
      (fun q hq1 hq2 => by
        have hmem := hq q hq1 (dvd_mul_of_dvd_right hq2 _)
        rcases List.mem_cons.mp hmem with rfl | h'
        · exact absurd hq2 hm'
        · exact h')
      (by rw [mul_assoc]; exact hB)
    rwa [mul_assoc] at this

theorem dvd_P24 (m : ℕ) (hm : 0 < m) (hmB : m ≤ B + 1)
    (hs : ∀ q, q.Prime → q ∣ m → q ≤ 19) : m ∣ P ^ 24 := by
  have hP0 : P ^ 24 ≠ 0 := by unfold P; positivity
  rw [← Nat.factorization_le_iff_dvd hm.ne' hP0]
  intro q
  by_cases hq : q.Prime
  · by_cases hqm : q ∣ m
    · have hq19 := hs q hq hqm
      have hqP : q ∣ P := by
        unfold P
        interval_cases q <;> first | decide | exact absurd hq (by norm_num)
      have hv : m.factorization q < 24 := by
        have h1 : q ^ m.factorization q ∣ m := Nat.ordProj_dvd m q
        have h2 : q ^ m.factorization q ≤ m := Nat.le_of_dvd hm h1
        by_contra hc
        have : 2 ^ 24 ≤ q ^ m.factorization q :=
          (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
            (Nat.pow_le_pow_left hq.two_le _)
        unfold B at hmB; omega
      have hPq : 1 ≤ P.factorization q :=
        (hq.dvd_iff_one_le_factorization (by unfold P; norm_num)).mp hqP
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hqm]
  · simp [Nat.factorization_eq_zero_of_not_prime m hq]

theorem census : OMA.R_oeis_a034878_R1_H1_R1_H1_R1.H2 := by
  intro n hn hnB hs
  have hsn : ∀ q, q.Prime → q ∣ n → q ≤ 19 := fun q hq hd =>
    hs q hq (dvd_mul_of_dvd_left hd _)
  have hsn1 : ∀ q, q.Prime → q ∣ n + 1 → q ≤ 19 := fun q hq hd =>
    hs q hq (dvd_mul_of_dvd_right hd _)
  have hc := go_sound [2, 3, 5, 7, 11, 13, 17, 19] (by decide) 1 one_pos go_true n hn
    (fun q hq hd => by
      have := hsn q hq hd
      interval_cases q <;> first | decide | exact absurd hq (by norm_num))
    (by simpa [B] using hnB)
  rw [one_mul] at hc
  have hd := dvd_P24 (n + 1) (by omega) (by unfold B; omega) hsn1
  have hmod : P ^ 24 % (n + 1) = 0 := Nat.mod_eq_zero_of_dvd hd
  simp only [chk, hmod, beq_self_eq_true, Bool.not_true, Bool.false_or] at hc
  exact List.elem_iff.mp hc

end OMA.A034878Census

theorem OMA.solution : OMA.R_oeis_a034878_R1_H1_R1_H1_R1.H2 := OMA.A034878Census.census
