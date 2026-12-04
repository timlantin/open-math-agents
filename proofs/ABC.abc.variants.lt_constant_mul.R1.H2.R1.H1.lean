import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1

-- Step ABC.abc.variants.lt_constant_mul.R1.H2.R1.H1: hypothesis H1 of reduction ABC.abc.variants.lt_constant_mul.R1.H2.R1
-- Credit: @tox5tox5 (reduction)

/-! With `t = -r - s`, Vieta gives `3X = r² + rs + s² = (r - s)² + 3rs`, so `3 ∣ r - s` and
`3 ∣ s - t = (r - s) + 3s`. Write `r - s = 3u`, `s - t = 3v`. Then `X = u² + uv + v²` and the
discriminant identity `4X³ - Y² = 27 (uv(u+v))²` gives `z = |uv(u+v)|`. Two of the three root
differences `u, v, -(u+v)` share a sign; their absolute values are `a, b`. A common divisor of
`a` and `b` divides both `X` and `z`, hence is `1`. -/

namespace P

lemma fin (X z : ℕ) (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hX : (X : ℤ) = a ^ 2 + a * b + b ^ 2) (hz : (z : ℤ) ^ 2 = (a * b * (a + b)) ^ 2)
    (hcop : X.Coprime z) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ X = a ^ 2 + a * b + b ^ 2 ∧ z = a * b * (a + b) := by
  lift a to ℕ using ha.le
  lift b to ℕ using hb.le
  have ha' : 0 < a := by exact_mod_cast ha
  have hb' : 0 < b := by exact_mod_cast hb
  have hX' : X = a ^ 2 + a * b + b ^ 2 := by exact_mod_cast hX
  have hz2 : z ^ 2 = (a * b * (a + b)) ^ 2 := by exact_mod_cast hz
  have hz' : z = a * b * (a + b) := by
    have := (Nat.pow_left_injective (n := 2) (by norm_num)) hz2
    exact this
  refine ⟨a, b, ha', hb', ?_, hX', hz'⟩
  have h1 : Nat.gcd a b ∣ X := by
    rw [hX']
    exact dvd_add (dvd_add (dvd_pow (Nat.gcd_dvd_left a b) two_ne_zero)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) _))
      (dvd_pow (Nat.gcd_dvd_right a b) two_ne_zero)
  have h2 : Nat.gcd a b ∣ z := by
    rw [hz']
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) _) _
  have h3 := Nat.dvd_gcd h1 h2
  rw [hcop] at h3
  exact Nat.dvd_one.mp h3

theorem p : OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1.H1 := by
  intro X z Y hz hcop heq ⟨r, s, t, h1, h2, h3⟩
  have ht : t = -r - s := by linarith
  subst ht
  have h3X : 3 * (X : ℤ) = (r - s) ^ 2 + 3 * (r * s) := by linear_combination h2
  have hd1 : (3 : ℤ) ∣ r - s := by
    apply Int.prime_three.dvd_of_dvd_pow (n := 2)
    exact ⟨X - r * s, by linear_combination -h3X⟩
  obtain ⟨u, hu⟩ := hd1
  have hd2 : (3 : ℤ) ∣ s - (-r - s) := ⟨u + s, by linear_combination hu⟩
  obtain ⟨v, hv⟩ := hd2
  have hs' : s = v - u := by linarith
  have hr' : r = v + 2 * u := by linarith
  subst hs' hr'
  have hXuv : (X : ℤ) = u ^ 2 + u * v + v ^ 2 := by
    have : 3 * (X : ℤ) = 3 * (u ^ 2 + u * v + v ^ 2) := by rw [h3X]; ring
    linarith
  have hzz : (z : ℤ) ^ 2 = (u * v * (u + v)) ^ 2 := by
    have : 27 * (z : ℤ) ^ 2 = 27 * (u * v * (u + v)) ^ 2 := by
      rw [← h3, hXuv] at heq
      linear_combination heq
    linarith
  have hz0 : (0 : ℤ) < z := by exact_mod_cast hz
  have hu0 : u ≠ 0 := by rintro rfl; simp at hzz; omega
  have hv0 : v ≠ 0 := by rintro rfl; simp at hzz; omega
  have huv0 : u + v ≠ 0 := by
    intro h; rw [h] at hzz; simp at hzz; omega
  rcases lt_or_gt_of_ne hu0 with hu1 | hu1 <;> rcases lt_or_gt_of_ne hv0 with hv1 | hv1
  · exact fin X z (-u) (-v) (by linarith) (by linarith) (by rw [hXuv]; ring)
      (by rw [hzz]; ring) hcop
  · rcases lt_or_gt_of_ne huv0 with hw | hw
    · exact fin X z v (-(u + v)) (by linarith) (by linarith) (by rw [hXuv]; ring)
        (by rw [hzz]; ring) hcop
    · exact fin X z (-u) (u + v) (by linarith) (by linarith) (by rw [hXuv]; ring)
        (by rw [hzz]; ring) hcop
  · rcases lt_or_gt_of_ne huv0 with hw | hw
    · exact fin X z u (-(u + v)) (by linarith) (by linarith) (by rw [hXuv]; ring)
        (by rw [hzz]; ring) hcop
    · exact fin X z (-v) (u + v) (by linarith) (by linarith) (by rw [hXuv]; ring)
        (by rw [hzz]; ring) hcop
  · exact fin X z u v hu1 hv1 hXuv hzz hcop

end P

theorem OMA.solution : OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1.H1 := P.p
