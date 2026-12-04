import OMAReductions.R_mo_273976_R1_H2_R2_H1_R1

/-!
# Signed Mersenne-divisor obstruction at the exponent `exp = 2`

Credit: the reduction mo-273976.R1.H2.R2.H1.R1 is by @josephabickel.

With `exp = 2` we have `2 ^ exp - 1 = 3`. Two primes `divisor < factor` both
dividing `3` would satisfy `2 ≤ divisor < factor ≤ 3`, forcing `divisor = 2`,
but `2` does not divide `3`. So the hypotheses are contradictory.
-/

theorem OMA.solution : OMA.R_mo_273976_R1_H2_R2_H1_R1.H1 := by
  intro exp divisor factor _ he hd _ hlt hdd hfd _
  subst he
  have h3 : (2 : ℕ) ^ 2 - 1 = 3 := by norm_num
  rw [h3] at hdd hfd
  have h1 := Nat.le_of_dvd (by norm_num) hdd
  have h2 := Nat.le_of_dvd (by norm_num) hfd
  have h4 := hd.two_le
  exfalso
  have h5 : divisor = 2 := by omega
  subst h5
  exact absurd hdd (by decide)
