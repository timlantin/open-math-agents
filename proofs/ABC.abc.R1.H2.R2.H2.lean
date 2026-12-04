import OMAReductions.R_ABC_abc_R1_H2_R2
import Mathlib

/-!
# ABC.abc.R1.H2.R2.H2: Ellenberg's quartic map

From a coprime triple `a + b = c` take `A = a⁴`, `B = b (c + a)(c² + a²) = c⁴ - a⁴`, `C = c⁴`.
Then `A + B = C`, `A` and `C` are coprime (so all three are), and `16 ∣ ABC`: if `a` or `c` is
even it divides `A` or `C`; otherwise `b` is even, `8 ∣ b (c + a) = c² - a²` and `2 ∣ c² + a²`.
For the radical, `rad A = rad a`, `rad C = rad c` and
`rad B ≤ rad b · (c + a)(c² + a²) ≤ rad b · 4c³`, while `rad a · rad b · rad c = rad (abc)` by
coprimality.
-/

namespace OMA.ABC_abc_R1_H2_R2_H2

private lemma rad_pos (n : ℕ) : 0 < ABC.radical n :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma rad_mul_le (x y : ℕ) : ABC.radical (x * y) ≤ ABC.radical x * ABC.radical y := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp only [zero_mul, ABC.radical, Nat.primeFactors_zero, Finset.prod_empty, one_mul]
    exact rad_pos y
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp only [mul_zero, ABC.radical, Nat.primeFactors_zero, Finset.prod_empty, mul_one]
    exact rad_pos x
  unfold ABC.radical
  rw [Nat.primeFactors_mul hx.ne' hy.ne', ← Finset.prod_union_inter]
  have : 0 < (x.primeFactors ∩ y.primeFactors).prod id :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos
  exact Nat.le_mul_of_pos_right _ this

private lemma rad_pow (x k : ℕ) (hk : k ≠ 0) : ABC.radical (x ^ k) = ABC.radical x := by
  simp only [ABC.radical, Nat.primeFactors_pow _ hk]

private lemma rad_le (x : ℕ) (hx : x ≠ 0) : ABC.radical x ≤ x :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (Nat.prod_primeFactors_dvd x)

private lemma rad_mul_coprime (x y : ℕ) (h : x.Coprime y) :
    ABC.radical (x * y) = ABC.radical x * ABC.radical y := by
  unfold ABC.radical
  rw [Nat.Coprime.primeFactors_mul h, Finset.prod_union h.disjoint_primeFactors]

end OMA.ABC_abc_R1_H2_R2_H2

open OMA.ABC_abc_R1_H2_R2_H2 in
theorem OMA.solution : OMA.R_ABC_abc_R1_H2_R2.H2 := by
  intro a b c ha hb hc hcop hsum
  subst hsum
  have hac : a.Coprime (a + b) :=
    hcop (by simp) (by simp) (by omega)
  have hab : a.Coprime b := Nat.coprime_self_add_right.mp hac
  have hbc : b.Coprime (a + b) := Nat.coprime_add_self_right.mpr hab.symm
  set c := a + b with hc_def
  set B := b * ((c + a) * (c ^ 2 + a ^ 2)) with hB_def
  have hsum : a ^ 4 + B = c ^ 4 := by rw [hB_def, hc_def]; ring
  have hB0 : 0 < B := by positivity
  have hAC : (a ^ 4).Coprime (c ^ 4) := Nat.Coprime.pow 4 4 hac
  have hAB : (a ^ 4).Coprime B := by
    have := hAC
    rw [← hsum] at this
    exact Nat.coprime_self_add_right.mp this
  refine ⟨a ^ 4, B, c ^ 4, by positivity, hB0, by positivity, ?_, hsum, rfl, rfl, ?_, ?_⟩
  · have := OMA.R_ABC_abc_R1_H2_R2.pairwise_coprime_triple (a ^ 4) B hAB
    rwa [hsum] at this
  · rcases Nat.even_or_odd a with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine Dvd.dvd.mul_right (Dvd.dvd.mul_right ⟨i ^ 4, ?_⟩ _) _
      rw [hi]; ring
    rcases Nat.even_or_odd b with ⟨j, hj⟩ | ⟨j, hj⟩
    · -- a odd, b even: 16 ∣ B
      have hev : Even (j * (2 * i + j + 1)) := by
        rcases Nat.even_or_odd j with h | ⟨t, ht⟩
        · exact Nat.even_mul.mpr (Or.inl h)
        · exact Nat.even_mul.mpr (Or.inr ⟨i + t + 1, by omega⟩)
      obtain ⟨k, hk⟩ := hev
      have hBe : B = 8 * (j * (2 * i + j + 1)) *
          (4 * i ^ 2 + 2 * j ^ 2 + 4 * i * j + 4 * i + 2 * j + 1) := by
        rw [hB_def, hc_def, hi, hj]; ring
      refine Dvd.dvd.mul_right (Dvd.dvd.mul_left ⟨k * (4 * i ^ 2 + 2 * j ^ 2 + 4 * i * j +
        4 * i + 2 * j + 1), ?_⟩ _) _
      rw [hBe, hk]; ring
    · -- a, b odd: c even
      refine Dvd.dvd.mul_left ⟨(i + j + 1) ^ 4, ?_⟩ _
      rw [hc_def, hi, hj]; ring
  · have hrest : (c + a) * (c ^ 2 + a ^ 2) ≤ 4 * c ^ 3 := by
      have hle : a ≤ c := by omega
      have h1 : c + a ≤ 2 * c := by omega
      have h2 : c ^ 2 + a ^ 2 ≤ 2 * c ^ 2 := by nlinarith
      calc (c + a) * (c ^ 2 + a ^ 2) ≤ (2 * c) * (2 * c ^ 2) := Nat.mul_le_mul h1 h2
        _ = 4 * c ^ 3 := by ring
    have hradB : ABC.radical B ≤ ABC.radical b * (4 * c ^ 3) := by
      calc ABC.radical B ≤ ABC.radical b * ABC.radical ((c + a) * (c ^ 2 + a ^ 2)) :=
            rad_mul_le _ _
        _ ≤ ABC.radical b * ((c + a) * (c ^ 2 + a ^ 2)) :=
            Nat.mul_le_mul_left _ (rad_le _ (by positivity))
        _ ≤ ABC.radical b * (4 * c ^ 3) := Nat.mul_le_mul_left _ hrest
    have habc : ABC.radical (a * b * c) = ABC.radical a * ABC.radical b * ABC.radical c := by
      rw [rad_mul_coprime _ _ (Nat.Coprime.mul_left hac hbc), rad_mul_coprime _ _ hab]
    calc ABC.radical (a ^ 4 * B * c ^ 4)
        ≤ ABC.radical (a ^ 4 * B) * ABC.radical (c ^ 4) := rad_mul_le _ _
      _ ≤ ABC.radical (a ^ 4) * ABC.radical B * ABC.radical (c ^ 4) :=
          Nat.mul_le_mul_right _ (rad_mul_le _ _)
      _ = ABC.radical a * ABC.radical B * ABC.radical c := by
          rw [rad_pow _ _ (by norm_num), rad_pow _ _ (by norm_num)]
      _ ≤ ABC.radical a * (ABC.radical b * (4 * c ^ 3)) * ABC.radical c := by gcongr
      _ = 4 * c ^ 3 * ABC.radical (a * b * c) := by rw [habc]; ring
