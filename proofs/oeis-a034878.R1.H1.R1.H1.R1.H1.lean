import OMAReductions.R_oeis_a034878_R1_H1_R1_H1_R1
import Mathlib

-- Step oeis-a034878.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a034878.R1.H1.R1.H1.R1
-- Credit: @timlantin
-- H1 := ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n * (n + 1) → p ≤ 19) →     n ≤ 11859210

/-!
# Effective Størmer bound for consecutive 19-smooth numbers

AI-assisted (Claude Code, Opus). If `n (n + 1)` is 19-smooth, put `X = 2n + 1`, so
`X ^ 2 - 1 = 4 n (n + 1) = E * Y0 ^ 2` with `E` squarefree, hence `E ∣ 9699690`.
With `s = gcd Y0 9699690` the pair `(X, Y0 / s)` solves the Pell equation with parameter
`E * s ^ 2`, and every prime of `Y0 / s` divides that parameter. By Størmer's lemma it is
the fundamental solution. For each of the 255 values of `E > 1` the table lists a solution
`η` of `x ^ 2 - E y ^ 2 = 1` and an exponent `J` with `9699690 ∣ (η ^ J).y`, so `η ^ J`
gives a solution for the parameter `E * s ^ 2`, which is a power of the fundamental one.
Hence `Y0 ∣ (η ^ J).y`. Modular powering bounds the 19-adic part of `(η ^ J).y`
(`q ^ K ∤ (η ^ J).y`), so `Y0` is one of finitely many products of prime powers, and for
each of them `1 + E Y0 ^ 2` is either at most `23718421 ^ 2` or not a square.
All finite checks run in the kernel (`decide +kernel`).

The method is Størmer (1897) and Lehmer (On a problem of Størmer, Illinois J. Math. 8
(1964)). The section `A034878H1.Stormer` (Størmer's lemma: a Pell solution whose
`y` has only prime factors dividing the parameter is fundamental) is copied, with minor
renaming, from `CollatzPrimeSupport/Stormer.lean` in github.com/fqlx/CollatzPrimeSupport,
Copyright (c) 2026 Alexander Benjamin Worth Burns, released under the Apache 2.0 license.
-/


namespace A034878H1.Stormer

private lemma choose_three_add_choose_three (n : ℕ) :
    (n + 2).choose 3 + n.choose 3 =
      n + 2 * (n + 1).choose 3 := by
  rw [show n + 2 = (n + 1) + 1 by omega]
  simp only [Nat.choose_succ_succ, Nat.choose_one_right]
  norm_num
  omega

/-- The Lucas coefficient occurring in the `y`-coordinate of powers of a Pell solution. -/
def pellY (x : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * x * pellY x (n + 1) - pellY x n

@[simp] lemma pellY_zero (x : ℤ) : pellY x 0 = 0 := rfl

@[simp] lemma pellY_one (x : ℤ) : pellY x 1 = 1 := rfl

lemma pellY_add_two (x : ℤ) (n : ℕ) :
    pellY x (n + 2) = 2 * x * pellY x (n + 1) - pellY x n := rfl

@[simp] lemma pellY_two (x : ℤ) : pellY x 2 = 2 * x := by
  simp [pellY_add_two]

@[simp] lemma pellY_three (x : ℤ) : pellY x 3 = 4 * x ^ 2 - 1 := by
  simp [pellY_add_two]
  ring

private lemma pell_y_pow_add_two {d : ℤ} (a : Pell.Solution₁ d) (n : ℕ) :
    (a ^ (n + 2)).y =
      2 * a.x * (a ^ (n + 1)).y - (a ^ n).y := by
  rw [show n + 2 = (n + 1) + 1 by omega, pow_add, pow_one,
    Pell.Solution₁.y_mul, show n + 1 = n + 1 by rfl, pow_succ,
    Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
  ring_nf
  have hy : d * (a ^ n).y * a.y ^ 2 =
      (a ^ n).y * (a.x ^ 2 - 1) := by
    calc
      d * (a ^ n).y * a.y ^ 2 =
          (a ^ n).y * (d * a.y ^ 2) := by ring
      _ = (a ^ n).y * (a.x ^ 2 - 1) := by rw [a.prop_y]
  rw [hy]
  ring

/-- The `y`-coordinate of `a ^ n` is `a.y` times its Lucas coefficient. -/
lemma pell_y_pow_eq_mul_pellY {d : ℤ} (a : Pell.Solution₁ d) (n : ℕ) :
    (a ^ n).y = a.y * pellY a.x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n hn hn1 =>
      rw [pell_y_pow_add_two, pellY_add_two, hn, hn1]
      ring

/-- The `y`-coordinate of one power divides that of every exponent multiple. -/
lemma pell_y_pow_dvd_y_pow_mul {d : ℤ}
    (a : Pell.Solution₁ d) (m k : ℕ) :
    (a ^ m).y ∣ (a ^ (m * k)).y := by
  induction k with
  | zero =>
      simp only [mul_zero, pow_zero, Pell.Solution₁.y_one]
      exact dvd_zero _
  | succ k ih =>
      rw [Nat.mul_succ, pow_add, Pell.Solution₁.y_mul]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

lemma pellY_nonneg_and_lt_succ {x : ℤ} (hx : 1 < x) (n : ℕ) :
    0 ≤ pellY x n ∧ pellY x n < pellY x (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hnextpos : 0 < pellY x (n + 1) := ih.1.trans_lt ih.2
      have hfactor : 0 ≤ 2 * x - 4 := by omega
      have hmul : 0 ≤ (2 * x - 4) * pellY x (n + 1) :=
        mul_nonneg hfactor hnextpos.le
      rw [show n + 1 + 1 = n + 2 by omega, pellY_add_two]
      constructor
      · exact hnextpos.le
      · nlinarith

lemma pellY_lt_of_lt {x : ℤ} (hx : 1 < x) {m n : ℕ} (hmn : m < n) :
    pellY x m < pellY x n := by
  exact (strictMono_nat_of_lt_succ fun k ↦ (pellY_nonneg_and_lt_succ hx k).2) hmn

lemma natCast_le_pellY {x : ℤ} (hx : 1 < x) (n : ℕ) :
    (n : ℤ) ≤ pellY x n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hstep := (pellY_nonneg_and_lt_succ hx n).2
      push_cast
      omega

lemma natCast_lt_pellY {x : ℤ} (hx : 1 < x) {n : ℕ} (hn : 1 < n) :
    (n : ℤ) < pellY x n := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn' : 1 < n
      · have hprev := ih hn'
        have hstep := (pellY_nonneg_and_lt_succ hx n).2
        push_cast at hprev ⊢
        omega
      · have hn_eq : n = 1 := by omega
        subst n
        norm_num [pellY]
        omega

/--
The second-order expansion of the Pell/Lucas coefficient in powers of
`x ^ 2 - 1`.
-/
lemma pellY_eq_second_order (x : ℤ) (n : ℕ) :
    ∃ z : ℤ,
      pellY x n =
        (n : ℤ) * x ^ (n - 1) +
          (n.choose 3 : ℤ) * x ^ (n - 3) * (x ^ 2 - 1) +
            (x ^ 2 - 1) ^ 2 * z := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0, by simp⟩
  | one =>
      refine ⟨0, ?_⟩
      rw [Nat.choose_eq_zero_of_lt (by omega : 1 < 3)]
      simp
  | more n hn hn1 =>
      rcases hn with ⟨z, hz⟩
      rcases hn1 with ⟨z1, hz1⟩
      by_cases hsmall : n < 3
      · interval_cases n <;>
          refine ⟨0, by norm_num [pellY_add_two, Nat.choose] <;> ring⟩
      · have hn3 : 3 ≤ n := by omega
        have hx1 : x ^ (n + 1) = x ^ (n - 1) * x ^ 2 := by
          rw [← pow_add]
          congr 1
          omega
        have hx2 : x * x ^ (n - 2) = x ^ (n - 1) := by
          rw [mul_comm, ← pow_succ]
          congr 1
          omega
        have hx3 : x ^ (n - 3) * x ^ 2 = x ^ (n - 1) := by
          rw [← pow_add]
          congr 1
          omega
        have hx0 : x * x ^ n = x ^ (n + 1) := by
          rw [mul_comm, ← pow_succ]
        have hx4 : x ^ 3 * x ^ (n - 2) = x ^ (n + 1) := by
          rw [← pow_add]
          congr 1
          omega
        have hx5 : x ^ 2 * x ^ (n - 3) = x ^ (n - 1) := by
          rw [← pow_add]
          congr 1
          omega
        have hx6 : x ^ 4 * x ^ (n - 3) = x ^ (n + 1) := by
          rw [← pow_add]
          congr 1
          omega
        have hx7 : x ^ 2 * x ^ (n - 1) = x ^ (n + 1) := by
          rw [← pow_add]
          congr 1
          omega
        have hc :
            (n : ℤ) + 2 * ((n + 1).choose 3 : ℤ) =
              (n.choose 3 : ℤ) + ((n + 2).choose 3 : ℤ) := by
          have h := choose_three_add_choose_three n |>.symm
          exact_mod_cast (by simpa [add_comm] using h)
        have hc' :
            (n : ℤ) + 2 * ((1 + n).choose 3 : ℤ) =
              (n.choose 3 : ℤ) + ((2 + n).choose 3 : ℤ) := by
          simpa only [add_comm] using hc
        refine
          ⟨2 * x * z1 - z + (n.choose 3 : ℤ) * x ^ (n - 3), ?_⟩
        rw [pellY_add_two, hz1, hz]
        push_cast
        ring_nf
        rw [hx0, hx2, hx4, hx5, hx6]
        rw [← hx7]
        have hcm := congrArg
          (fun t : ℤ ↦ t * x ^ (n - 1) * (x ^ 2 - 1)) hc'
        ring_nf at hcm ⊢
        linarith [hcm]

/-- Modulo `x ^ 2 - 1`, a Pell/Lucas coefficient is its first-order term. -/
lemma pellY_eq_add_sq_sub_one_mul (x : ℤ) (n : ℕ) :
    ∃ z : ℤ, pellY x n =
      (n : ℤ) * x ^ (n - 1) + (x ^ 2 - 1) * z := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp⟩
  | more n hn hn1 =>
      rcases hn with ⟨z, hz⟩
      rcases hn1 with ⟨z1, hz1⟩
      cases n with
      | zero =>
          exact ⟨0, by simp [pellY_add_two]⟩
      | succ n =>
          refine ⟨2 * x * z1 - z + (n + 1 : ℕ) * x ^ n, ?_⟩
          rw [pellY_add_two, hz1, hz]
          push_cast
          simp only [pow_succ]
          ring

lemma pellY_modEq_of_dvd_sq_sub_one {x m : ℤ} (n : ℕ)
    (hm : m ∣ x ^ 2 - 1) :
    Int.ModEq m (pellY x n) ((n : ℤ) * x ^ (n - 1)) := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨z, hz⟩ := pellY_eq_add_sq_sub_one_mul x n
  rw [hz]
  have heq :
      (n : ℤ) * x ^ (n - 1) -
          ((n : ℤ) * x ^ (n - 1) + (x ^ 2 - 1) * z) =
        -((x ^ 2 - 1) * z) := by
    ring
  rw [heq]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left hm z)

lemma coprime_x_parameter {x y d : ℕ}
    (h : x ^ 2 = 1 + d * y ^ 2) :
    x.Coprime d := by
  rw [← Nat.coprime_pow_left_iff (n := 2) (by omega)]
  rw [h, Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left d

lemma prime_eq_of_dvd_parameter_and_pellY
    {x y d p q : ℕ} (hxy : x ^ 2 = 1 + d * y ^ 2)
    (hp : p.Prime) (hq : q.Prime) (hqd : q ∣ d)
    (hqc : (q : ℤ) ∣ pellY (x : ℤ) p) :
    q = p := by
  have hxy' : (x : ℤ) ^ 2 = 1 + (d : ℤ) * (y : ℤ) ^ 2 := by
    exact_mod_cast hxy
  have hdvd : (d : ℤ) ∣ (x : ℤ) ^ 2 - 1 := by
    refine ⟨(y : ℤ) ^ 2, ?_⟩
    linarith
  have hqd' : (q : ℤ) ∣ (d : ℤ) := by exact_mod_cast hqd
  have hmod := pellY_modEq_of_dvd_sq_sub_one
    (x := (x : ℤ)) (m := (q : ℤ)) p (hqd'.trans hdvd)
  have hprod' : (q : ℤ) ∣ (p : ℤ) * (x : ℤ) ^ (p - 1) :=
    Int.modEq_zero_iff_dvd.mp (hmod.symm.trans hqc.modEq_zero_int)
  have hprod : q ∣ p * x ^ (p - 1) := by exact_mod_cast hprod'
  rcases hq.dvd_mul.mp hprod with hqp | hqx
  · exact (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
  · have hqx' : q ∣ x := hq.dvd_of_dvd_pow hqx
    exact False.elim
      (hq.ne_one
        (Nat.eq_one_of_dvd_coprimes (coprime_x_parameter hxy) hqx' hqd))

lemma pellY_natAbs_eq_prime_pow
    {x y d p : ℕ} (hxy : x ^ 2 = 1 + d * y ^ 2)
    (hp : p.Prime) (hnz : pellY (x : ℤ) p ≠ 0)
    (hsmooth :
      ∀ q : ℕ, q.Prime → q ∣ (pellY (x : ℤ) p).natAbs → q ∣ d) :
    ∃ k : ℕ, (pellY (x : ℤ) p).natAbs = p ^ k := by
  refine ⟨(pellY (x : ℤ) p).natAbs.primeFactorsList.length,
    Nat.eq_prime_pow_of_unique_prime_dvd (Int.natAbs_ne_zero.mpr hnz) ?_⟩
  intro q hq hqc
  apply prime_eq_of_dvd_parameter_and_pellY hxy hp hq
    (hsmooth q hq hqc)
  exact Int.natAbs_dvd_natAbs.mp hqc

/--
For a prime at least five dividing `x ^ 2 - 1` but not `x`, the
prime-index Lucas coefficient is not divisible by the square of that prime.
-/
lemma prime_sq_not_dvd_pellY
    {x p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpm : (p : ℤ) ∣ (x : ℤ) ^ 2 - 1) (hpx : ¬p ∣ x) :
    ¬(p : ℤ) ^ 2 ∣ pellY (x : ℤ) p := by
  intro hsq
  obtain ⟨z, hz⟩ := pellY_eq_second_order (x : ℤ) p
  have hpchooseNat : p ∣ p.choose 3 :=
    hp.dvd_choose_self (by omega) (by omega)
  have hpchoose : (p : ℤ) ∣ (p.choose 3 : ℤ) := by
    exact_mod_cast hpchooseNat
  rcases hpchoose with ⟨u, hu⟩
  rcases hpm with ⟨v, hv⟩
  have hsecond :
      (p : ℤ) ^ 2 ∣
        (p.choose 3 : ℤ) * (x : ℤ) ^ (p - 3) *
          ((x : ℤ) ^ 2 - 1) := by
    refine ⟨u * (x : ℤ) ^ (p - 3) * v, ?_⟩
    rw [hu, hv]
    ring
  have hthird :
      (p : ℤ) ^ 2 ∣ (((x : ℤ) ^ 2 - 1) ^ 2 * z) := by
    refine ⟨v ^ 2 * z, ?_⟩
    rw [hv]
    ring
  rcases hsq with ⟨w, hw⟩
  rcases hsecond with ⟨s, hs⟩
  rcases hthird with ⟨t, ht⟩
  have hfirst :
      (p : ℤ) ^ 2 ∣ (p : ℤ) * (x : ℤ) ^ (p - 1) := by
    refine ⟨w - s - t, ?_⟩
    calc
      (p : ℤ) * (x : ℤ) ^ (p - 1) =
          pellY (x : ℤ) p -
              (p.choose 3 : ℤ) * (x : ℤ) ^ (p - 3) *
                ((x : ℤ) ^ 2 - 1) -
                (((x : ℤ) ^ 2 - 1) ^ 2 * z) := by rw [hz]; ring
      _ = (p : ℤ) ^ 2 * w - (p : ℤ) ^ 2 * s -
          (p : ℤ) ^ 2 * t := by rw [hw, hs, ht]
      _ = (p : ℤ) ^ 2 * (w - s - t) := by ring
  have hfirstNat : p ^ 2 ∣ p * x ^ (p - 1) := by
    exact_mod_cast hfirst
  have hpdvdPow : p ∣ x ^ (p - 1) := by
    rw [show p ^ 2 = p * p by ring] at hfirstNat
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hfirstNat
  exact hpx (hp.dvd_of_dvd_pow hpdvdPow)

/-- Positivity of a Pell/Lucas coefficient for a positive Pell solution. -/
lemma pellY_pos_of_pell
    {x y d n : ℕ} (hxy : x ^ 2 = 1 + d * y ^ 2)
    (hx : 0 < x) (hy : 0 < y) (hn : n ≠ 0) :
    0 < pellY (x : ℤ) n := by
  have hprop :
      (x : ℤ) ^ 2 - (d : ℤ) * (y : ℤ) ^ 2 = 1 := by
    have hxy' :
        (x : ℤ) ^ 2 = 1 + (d : ℤ) * (y : ℤ) ^ 2 := by
      exact_mod_cast hxy
    linarith
  let a : Pell.Solution₁ (d : ℤ) :=
    Pell.Solution₁.mk (x : ℤ) (y : ℤ) hprop
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hpow : 0 < (a ^ k.succ).y :=
    Pell.Solution₁.y_pow_succ_pos
      (by simpa [a] using hx) (by simpa [a] using hy) k
  rw [pell_y_pow_eq_mul_pellY] at hpow
  simpa only [a, Pell.Solution₁.x_mk, Pell.Solution₁.y_mk] using
    (pos_of_mul_pos_right hpow (by positivity : (0 : ℤ) ≤ (y : ℤ)))

private lemma two_le_of_prime_pow_lt {p k c : ℕ} (hp : 1 < p)
    (hc : c = p ^ k) (hpc : p < c) :
    2 ≤ k := by
  subst c
  cases k with
  | zero => simp at hpc; omega
  | succ k =>
      cases k with
      | zero => simp at hpc
      | succ k => omega

/--
A prime-index Pell/Lucas coefficient always has a prime factor outside the
Pell parameter. This is the key arithmetic lemma in Størmer's proof.
-/
theorem exists_prime_dvd_pellY_not_dvd_parameter
    {x y d p : ℕ} (hxy : x ^ 2 = 1 + d * y ^ 2)
    (hx : 1 < x) (hp : p.Prime) :
    ∃ q : ℕ,
      q.Prime ∧ (q : ℤ) ∣ pellY (x : ℤ) p ∧ ¬q ∣ d := by
  by_contra h
  have hsmooth :
      ∀ q : ℕ,
        q.Prime → q ∣ (pellY (x : ℤ) p).natAbs → q ∣ d := by
    intro q hq hqc
    by_contra hqd
    exact h ⟨q, hq, Int.natAbs_dvd_natAbs.mp hqc, hqd⟩
  have hy : 0 < y := by
    apply Nat.pos_of_ne_zero
    intro hy
    subst y
    norm_num at hxy
    nlinarith
  have hcpos : 0 < pellY (x : ℤ) p :=
    pellY_pos_of_pell hxy (by omega) hy hp.ne_zero
  obtain ⟨k, hk⟩ :=
    pellY_natAbs_eq_prime_pow hxy hp hcpos.ne' hsmooth
  let c := (pellY (x : ℤ) p).natAbs
  have hceq : (c : ℤ) = pellY (x : ℤ) p :=
    Int.natAbs_of_nonneg hcpos.le
  have hcgtInt : (p : ℤ) < (c : ℤ) := by
    rw [hceq]
    exact natCast_lt_pellY (by exact_mod_cast hx) hp.one_lt
  have hcgt : p < c := by exact_mod_cast hcgtInt
  have hk2 : 2 ≤ k := two_le_of_prime_pow_lt hp.one_lt hk hcgt
  have hcdef : c = p ^ k := by simpa only [c] using hk
  have hpsqNat : p ^ 2 ∣ c := by
    rw [hcdef]
    exact pow_dvd_pow p hk2
  have hpsqInt : (p : ℤ) ^ 2 ∣ pellY (x : ℤ) p := by
    rw [← hceq]
    exact_mod_cast hpsqNat
  have hpdvdC : p ∣ c := by
    rw [hcdef]
    exact dvd_pow_self p (by omega)
  have hpd : p ∣ d := hsmooth p hp hpdvdC
  have hpx : ¬p ∣ x := by
    intro hpx
    exact hp.ne_one
      (Nat.eq_one_of_dvd_coprimes
        (coprime_x_parameter hxy) hpx hpd)
  by_cases hp5 : 5 ≤ p
  · exact (prime_sq_not_dvd_pellY hp hp5
      (by
        have hxy' :
            (x : ℤ) ^ 2 = 1 + (d : ℤ) * (y : ℤ) ^ 2 := by
          exact_mod_cast hxy
        have hdvd : (d : ℤ) ∣ (x : ℤ) ^ 2 - 1 := by
          refine ⟨(y : ℤ) ^ 2, ?_⟩
          linarith
        exact
          (by exact_mod_cast hpd : (p : ℤ) ∣ (d : ℤ)).trans hdvd)
      hpx) hpsqInt
  · have hp_lt : p < 5 := by omega
    have hp2 : 2 ≤ p := hp.two_le
    interval_cases p
    · have hfour : 4 ∣ 2 * x := by
        rw [pellY_two] at hpsqInt
        norm_num at hpsqInt
        exact_mod_cast hpsqInt
      have htwo : 2 ∣ x := by
        change 2 * 2 ∣ 2 * x at hfour
        exact (Nat.mul_dvd_mul_iff_left (by omega)).mp hfour
      exact hpx htwo
    · have hAB :
          (2 * x - 1) * (2 * x + 1) = c := by
        apply Nat.cast_injective (R := ℤ)
        rw [hceq]
        push_cast [show 1 ≤ 2 * x by omega]
        rw [pellY_three]
        ring
      have hA : 2 * x - 1 ∣ 3 ^ k := by
        rw [← hcdef, ← hAB]
        exact dvd_mul_right _ _
      have hB : 2 * x + 1 ∣ 3 ^ k := by
        rw [← hcdef, ← hAB]
        exact dvd_mul_left _ _
      obtain ⟨i, -, hi⟩ :=
        (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hA
      obtain ⟨j, -, hj⟩ :=
        (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hB
      have hi0 : i ≠ 0 := by
        intro hi0
        subst i
        simp at hi
        omega
      have hj0 : j ≠ 0 := by
        intro hj0
        subst j
        simp at hj
        omega
      have hdvdA : 3 ∣ 2 * x - 1 := by
        rw [hi]
        exact dvd_pow_self 3 hi0
      have hdvdB : 3 ∣ 2 * x + 1 := by
        rw [hj]
        exact dvd_pow_self 3 hj0
      have : 3 ∣ 2 := by
        convert Nat.dvd_sub hdvdB hdvdA using 1
        omega
      norm_num at this
    · exact (by decide : ¬Nat.Prime 4) hp

/-- The key arithmetic lemma, specialized to a fundamental Pell solution. -/
lemma exists_prime_dvd_pellY_not_dvd_parameter_of_isFundamental
    {d : ℤ} {a : Pell.Solution₁ d} (ha : Pell.IsFundamental a)
    {p : ℕ} (hp : p.Prime) :
    ∃ q : ℕ,
      q.Prime ∧ (q : ℤ) ∣ pellY a.x p ∧ ¬q ∣ d.natAbs := by
  let x := a.x.natAbs
  let y := a.y.natAbs
  let dn := d.natAbs
  have hxcast : (x : ℤ) = a.x :=
    Int.natAbs_of_nonneg (zero_le_one.trans ha.1.le)
  have hycast : (y : ℤ) = a.y :=
    Int.natAbs_of_nonneg ha.2.1.le
  have hdcast : (dn : ℤ) = d :=
    Int.natAbs_of_nonneg ha.d_pos.le
  have hxy : x ^ 2 = 1 + dn * y ^ 2 := by
    exact_mod_cast
      (show (x : ℤ) ^ 2 = 1 + (dn : ℤ) * (y : ℤ) ^ 2 by
        rw [hxcast, hycast, hdcast]
        exact a.prop_x)
  have hx : 1 < x := by
    exact_mod_cast
      (show (1 : ℤ) < (x : ℤ) by rw [hxcast]; exact ha.1)
  simpa only [hxcast, dn] using
    exists_prime_dvd_pellY_not_dvd_parameter hxy hx hp

/--
A positive Pell solution whose `y`-coordinate has no prime factor outside
the Pell parameter equals the fundamental solution.
-/
theorem eq_fundamental_of_primeFactors_y_subset_parameter
    {d : ℤ} {a b : Pell.Solution₁ d}
    (ha : Pell.IsFundamental a)
    (hbx : 1 < b.x) (hby : 0 < b.y)
    (hsmooth :
      ∀ q : ℕ, q.Prime → q ∣ b.y.natAbs → q ∣ d.natAbs) :
    b = a := by
  obtain ⟨n, hbpow⟩ := ha.eq_pow_of_nonneg (by omega) hby.le
  have hn0 : n ≠ 0 := by
    intro hn
    subst n
    simp at hbpow
    subst b
    simp at hbx
  have hn1 : n = 1 := by
    by_contra hn1
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    obtain ⟨k, hk⟩ := hpn
    obtain ⟨q, hq, hqpell, hqparameter⟩ :=
      exists_prime_dvd_pellY_not_dvd_parameter_of_isFundamental ha hp
    have hqap : (q : ℤ) ∣ (a ^ p).y := by
      rw [pell_y_pow_eq_mul_pellY]
      exact hqpell.mul_left a.y
    have hqpow : (q : ℤ) ∣ (a ^ n).y := by
      rw [hk]
      exact hqap.trans (pell_y_pow_dvd_y_pow_mul a p k)
    have hqby : (q : ℤ) ∣ b.y := by
      rw [hbpow]
      exact hqpow
    exact hqparameter (hsmooth q hq (Int.natCast_dvd.mp hqby))
  subst n
  simpa using hbpow

end A034878H1.Stormer

namespace A034878H1


def P : ℕ := 9699690
def XB : ℕ := 23718421
def primes8 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

/-- Modular multiplication of Pell pairs `(x, y) ↔ x + y √d`. -/
def pm (d M : ℤ) (a b : ℤ × ℤ) : ℤ × ℤ :=
  ((a.1 * b.1 + d * (a.2 * b.2)) % M, (a.1 * b.2 + a.2 * b.1) % M)

/-- Binary powering with fuel. -/
def ppow (d M : ℤ) : ℕ → ℕ → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ
  | 0, _, _, acc => acc
  | f + 1, J, b, acc =>
    ppow d M f (J / 2) (pm d M b b) (if J % 2 = 1 then pm d M acc b else acc)

def nsq : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | f + 1, n, g => if (g + n / g) / 2 < g then nsq f n ((g + n / g) / 2) else g

/-- `d` is harmless: either `1 + E d²` is at most `XB²`, or it lies strictly between
two consecutive squares. -/
def okN (E sE d : ℕ) : Bool :=
  decide (1 + E * d * d ≤ XB * XB) ||
    (decide (nsq 64 (1 + E * d * d) (d * (sE + 1)) * nsq 64 (1 + E * d * d) (d * (sE + 1))
        < 1 + E * d * d) &&
     decide (1 + E * d * d <
        (nsq 64 (1 + E * d * d) (d * (sE + 1)) + 1) * (nsq 64 (1 + E * d * d) (d * (sE + 1)) + 1)))

def prods : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (q, K) :: t => (List.range K).flatMap (fun e => (prods t).map (fun d => q ^ e * d))

def rowOK : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ → Bool
  | (E, x, y, J, sE, Ks) =>
    decide (x ^ 2 = 1 + E * y ^ 2) && decide (0 < y) && decide (J < 2 ^ 24) &&
    decide ((ppow (E : ℤ) (P : ℤ) 24 J ((x : ℤ), (y : ℤ)) (1, 0)).2 % (P : ℤ) = 0) &&
    ((primes8.zip Ks).all fun qK =>
      decide ((ppow (E : ℤ) ((qK.1 ^ qK.2 : ℕ) : ℤ) 24 J ((x : ℤ), (y : ℤ)) (1, 0)).2
        % ((qK.1 ^ qK.2 : ℕ) : ℤ) ≠ 0)) &&
    decide (Ks.length = 8) &&
    ((prods (primes8.zip Ks)).all fun d => okN E sE d)

def divsOf : List ℕ → List ℕ
  | [] => [1]
  | q :: t => divsOf t ++ (divsOf t).map (q * ·)

def t0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (2, 3, 2, 420, 1, [4, 3, 3, 3, 2, 3, 2, 2]),
  (3, 2, 1, 180, 1, [4, 3, 3, 2, 2, 2, 2, 2]),
  (6, 5, 2, 252, 2, [4, 4, 2, 4, 2, 2, 2, 2]),
  (5, 9, 4, 420, 2, [5, 4, 2, 3, 2, 2, 2, 2]),
  (10, 19, 6, 180, 3, [4, 4, 2, 2, 2, 2, 2, 2]),
  (15, 4, 1, 840, 3, [6, 3, 2, 3, 2, 2, 2, 2]),
  (30, 11, 2, 360, 5, [5, 3, 2, 2, 2, 2, 2, 2]),
  (7, 8, 3, 126, 2, [5, 4, 2, 2, 2, 2, 2, 2]),
  (14, 15, 4, 630, 3, [4, 4, 3, 2, 2, 2, 2, 2]),
  (21, 55, 12, 280, 4, [6, 2, 3, 2, 2, 2, 2, 2]),
  (42, 13, 2, 2520, 6, [5, 5, 4, 2, 2, 2, 2, 2]),
  (35, 6, 1, 2520, 5, [5, 4, 2, 2, 2, 2, 2, 2]),
  (70, 251, 30, 280, 8, [5, 2, 3, 2, 2, 2, 2, 2]),
  (105, 41, 4, 630, 10, [4, 6, 2, 2, 2, 2, 3, 2]),
  (210, 29, 2, 315, 14, [2, 3, 2, 2, 2, 2, 2, 2]),
  (11, 10, 3, 1386, 3, [3, 4, 2, 3, 2, 2, 2, 2])]

set_option maxRecDepth 100000 in
theorem t0_ok : (t0).all rowOK = true := by decide +kernel

def t1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (22, 197, 42, 990, 4, [3, 4, 3, 2, 2, 2, 2, 2]),
  (33, 23, 4, 9240, 5, [6, 3, 3, 3, 2, 2, 2, 2]),
  (66, 65, 8, 396, 8, [6, 3, 2, 2, 2, 2, 2, 2]),
  (55, 89, 12, 3960, 7, [6, 4, 2, 2, 2, 2, 2, 2]),
  (110, 21, 2, 3080, 10, [5, 2, 2, 3, 2, 2, 2, 3]),
  (165, 1079, 84, 330, 12, [4, 3, 2, 2, 2, 2, 2, 2]),
  (330, 109, 6, 3465, 18, [2, 4, 2, 3, 2, 2, 2, 2]),
  (77, 351, 40, 1848, 8, [7, 5, 2, 2, 2, 2, 2, 2]),
  (154, 21295, 1716, 280, 12, [6, 2, 3, 2, 2, 2, 2, 2]),
  (231, 76, 5, 462, 15, [4, 3, 2, 2, 2, 2, 2, 2]),
  (462, 43, 2, 693, 21, [2, 3, 2, 2, 2, 2, 2, 2]),
  (385, 95831, 4884, 315, 19, [3, 4, 2, 2, 2, 2, 2, 2]),
  (770, 111, 4, 2310, 27, [4, 3, 2, 2, 2, 2, 2, 2]),
  (1155, 34, 1, 2310, 33, [3, 2, 2, 2, 2, 2, 2, 2]),
  (2310, 769, 16, 9240, 48, [8, 5, 2, 2, 2, 2, 2, 2]),
  (13, 649, 180, 260, 3, [5, 3, 3, 2, 2, 2, 2, 2])]

set_option maxRecDepth 100000 in
theorem t1_ok : (t1).all rowOK = true := by decide +kernel

def t2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (26, 51, 10, 2340, 5, [4, 4, 3, 2, 2, 2, 2, 2]),
  (39, 25, 4, 234, 6, [4, 3, 3, 3, 2, 2, 2, 2]),
  (78, 53, 6, 1170, 8, [3, 4, 3, 2, 2, 2, 2, 3]),
  (65, 129, 16, 1170, 8, [6, 4, 2, 2, 2, 2, 2, 2]),
  (130, 6499, 570, 585, 11, [2, 4, 3, 2, 2, 2, 2, 2]),
  (195, 14, 1, 2340, 13, [4, 5, 2, 2, 2, 2, 2, 2]),
  (390, 79, 4, 1560, 19, [6, 2, 2, 2, 3, 2, 2, 2]),
  (91, 1574, 165, 8190, 9, [3, 4, 3, 2, 2, 2, 2, 2]),
  (182, 27, 2, 1638, 13, [3, 6, 2, 2, 2, 2, 2, 2]),
  (273, 727, 44, 6552, 16, [6, 3, 2, 2, 2, 2, 2, 2]),
  (546, 701, 30, 10920, 23, [5, 3, 3, 2, 2, 2, 2, 3]),
  (455, 64, 3, 3640, 21, [10, 2, 2, 2, 2, 2, 2, 2]),
  (910, 181, 6, 10920, 30, [5, 3, 2, 2, 3, 2, 2, 3]),
  (1365, 25271, 684, 1365, 36, [3, 4, 2, 2, 4, 2, 2, 2]),
  (2730, 209, 4, 8190, 52, [4, 3, 2, 2, 2, 2, 2, 2]),
  (143, 12, 1, 25740, 11, [5, 4, 4, 2, 2, 2, 2, 2])]

set_option maxRecDepth 100000 in
theorem t2_ok : (t2).all rowOK = true := by decide +kernel

def t3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (286, 561835, 33222, 2574, 16, [3, 4, 2, 3, 2, 2, 2, 2]),
  (429, 1524095, 73584, 3432, 20, [8, 4, 2, 2, 2, 2, 2, 2]),
  (858, 703, 24, 3432, 29, [7, 3, 2, 2, 2, 2, 2, 2]),
  (715, 75646, 2829, 17160, 26, [5, 3, 2, 2, 2, 2, 2, 2]),
  (1430, 13311, 352, 1170, 37, [7, 6, 2, 2, 2, 2, 2, 2]),
  (2145, 28159, 608, 25740, 46, [8, 3, 2, 2, 2, 2, 2, 2]),
  (4290, 131, 2, 25740, 65, [4, 4, 2, 2, 2, 2, 2, 2]),
  (1001, 1060905, 33532, 20020, 31, [5, 2, 3, 2, 2, 2, 2, 2]),
  (2002, 11325887, 253128, 72072, 44, [7, 4, 3, 2, 2, 2, 2, 2]),
  (3003, 274, 5, 18018, 54, [3, 4, 2, 2, 2, 2, 2, 2]),
  (6006, 155, 2, 90090, 77, [3, 3, 3, 2, 2, 2, 2, 2]),
  (5005, 44268809311, 625742712, 4290, 70, [5, 5, 2, 2, 2, 2, 2, 2]),
  (10010, 2001, 20, 18018, 100, [4, 4, 2, 2, 2, 2, 2, 2]),
  (15015, 3431, 28, 25740, 122, [5, 3, 2, 2, 2, 2, 2, 2]),
  (30030, 4159, 24, 40040, 173, [7, 2, 2, 2, 2, 2, 2, 2]),
  (17, 33, 8, 612, 4, [6, 4, 2, 2, 2, 2, 2, 2])]

set_option maxRecDepth 100000 in
theorem t3_ok : (t3).all rowOK = true := by decide +kernel

def t4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (34, 35, 6, 1190, 5, [3, 2, 3, 3, 2, 2, 2, 2]),
  (51, 50, 7, 510, 7, [3, 3, 4, 2, 2, 2, 2, 2]),
  (102, 101, 10, 5355, 10, [2, 3, 3, 3, 2, 2, 2, 2]),
  (85, 285769, 30996, 3570, 9, [4, 5, 2, 3, 2, 2, 2, 2]),
  (170, 339, 26, 510, 13, [3, 3, 2, 2, 2, 2, 2, 2]),
  (255, 16, 1, 7140, 15, [7, 2, 2, 3, 2, 2, 2, 2]),
  (510, 271, 12, 3060, 22, [5, 4, 2, 2, 2, 2, 2, 2]),
  (119, 120, 11, 2142, 10, [5, 4, 2, 2, 2, 2, 2, 2]),
  (238, 11663, 756, 510, 15, [4, 5, 4, 2, 3, 2, 2, 2]),
  (357, 3401, 180, 1190, 18, [4, 3, 3, 2, 2, 2, 2, 2]),
  (714, 4115, 154, 306, 26, [3, 3, 2, 2, 2, 2, 2, 3]),
  (595, 18514, 759, 10710, 24, [3, 4, 2, 2, 2, 2, 2, 2]),
  (1190, 69, 2, 3570, 34, [3, 3, 2, 2, 2, 2, 2, 2]),
  (1785, 169, 4, 3570, 42, [4, 2, 2, 2, 2, 3, 2, 2]),
  (3570, 239, 4, 10710, 59, [4, 4, 2, 2, 2, 3, 2, 2]),
  (187, 1682, 123, 15708, 13, [4, 3, 2, 3, 2, 2, 2, 2])]

set_option maxRecDepth 100000 in
theorem t4_ok : (t4).all rowOK = true := by decide +kernel

def t5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (374, 3365, 174, 11220, 19, [4, 3, 3, 2, 2, 2, 2, 2]),
  (561, 522785, 22072, 7854, 23, [5, 2, 2, 3, 2, 2, 2, 2]),
  (1122, 67, 2, 1122, 33, [3, 4, 2, 2, 2, 2, 2, 2]),
  (935, 1376, 45, 3366, 30, [7, 5, 2, 2, 2, 2, 2, 2]),
  (1870, 19682191, 455148, 39270, 43, [4, 4, 2, 3, 2, 2, 2, 2]),
  (2805, 74359, 1404, 3740, 52, [5, 4, 2, 2, 2, 2, 2, 2]),
  (5610, 749, 10, 23562, 74, [3, 3, 2, 3, 2, 2, 2, 2]),
  (1309, 803170174072265, 22199221738044, 2618, 36, [4, 3, 2, 2, 2, 2, 2, 2]),
  (2618, 307, 6, 39270, 51, [3, 3, 3, 2, 2, 2, 2, 2]),
  (3927, 188, 3, 39270, 62, [4, 3, 5, 2, 2, 2, 2, 2]),
  (7854, 573035, 6466, 23562, 88, [3, 6, 2, 2, 2, 2, 2, 2]),
  (6545, 7040991, 87032, 3570, 80, [5, 3, 2, 2, 2, 2, 2, 2]),
  (13090, 10002970781, 87429738, 3570, 114, [3, 3, 2, 2, 2, 2, 2, 2]),
  (19635, 1121, 8, 39270, 140, [5, 4, 2, 2, 2, 2, 2, 2]),
  (39270, 1189, 6, 58905, 198, [2, 4, 2, 2, 2, 2, 2, 2]),
  (221, 1665, 112, 2210, 14, [6, 3, 3, 2, 2, 2, 2, 2])]

set_option maxRecDepth 100000 in
theorem t5_ok : (t5).all rowOK = true := by decide +kernel

def t6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (442, 883, 42, 1326, 21, [3, 3, 2, 2, 2, 2, 2, 2]),
  (663, 103, 4, 39780, 25, [5, 4, 3, 3, 3, 2, 2, 2]),
  (1326, 2549, 70, 6630, 36, [3, 2, 3, 2, 2, 2, 2, 2]),
  (1105, 1623132289, 48828432, 4420, 33, [7, 2, 2, 2, 2, 2, 2, 2]),
  (2210, 4419, 94, 39780, 47, [4, 5, 2, 2, 2, 2, 2, 2]),
  (3315, 12494, 217, 19890, 57, [3, 3, 2, 2, 2, 2, 2, 2]),
  (6630, 21659, 266, 6630, 81, [3, 3, 2, 2, 3, 2, 2, 2]),
  (1547, 118, 3, 46410, 39, [3, 3, 3, 2, 2, 2, 2, 2]),
  (3094, 5499853978555, 98876026314, 630, 55, [3, 5, 3, 2, 2, 2, 2, 2]),
  (4641, 545, 8, 27846, 68, [5, 4, 2, 2, 3, 2, 2, 2]),
  (9282, 9827, 102, 2730, 96, [3, 3, 3, 2, 2, 2, 2, 2]),
  (7735, 672281, 7644, 510, 87, [4, 3, 2, 3, 2, 2, 2, 2]),
  (15470, 1629109, 13098, 69615, 124, [2, 4, 2, 2, 2, 2, 2, 2]),
  (23205, 47721311, 313272, 15470, 152, [5, 3, 2, 2, 3, 2, 2, 2]),
  (46410, 174929, 812, 6630, 215, [4, 3, 2, 2, 2, 2, 2, 2]),
  (2431, 189161350676, 3836541735, 5610, 49, [4, 4, 3, 2, 2, 2, 2, 2])]

set_option maxRecDepth 100000 in
theorem t6_ok : (t6).all rowOK = true := by decide +kernel

def t7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (4862, 90507, 1298, 1326, 69, [3, 3, 2, 2, 2, 2, 2, 2]),
  (7293, 38926601, 455820, 14586, 85, [4, 3, 2, 2, 2, 2, 2, 2]),
  (14586, 76398035, 632578, 72930, 120, [3, 3, 3, 2, 2, 2, 2, 2]),
  (12155, 441, 4, 24310, 110, [4, 3, 2, 3, 2, 2, 2, 2]),
  (24310, 1871, 12, 145860, 155, [5, 3, 2, 2, 2, 2, 2, 2]),
  (36465, 3434831542999, 17987356140, 1683, 190, [3, 4, 2, 2, 2, 3, 2, 2]),
  (72930, 4861, 18, 72930, 270, [3, 4, 2, 2, 2, 2, 2, 2]),
  (17017, 309651497, 2373732, 510510, 130, [4, 5, 3, 2, 2, 2, 2, 2]),
  (34034, 2543376835, 13786506, 306306, 184, [3, 5, 2, 2, 2, 2, 2, 2]),
  (51051, 85433074, 378115, 306306, 225, [3, 3, 2, 2, 2, 2, 2, 2]),
  (102102, 5792513, 18128, 23205, 319, [5, 6, 4, 2, 2, 2, 2, 2]),
  (85085, 5235200293751, 17947617300, 170170, 291, [4, 3, 4, 2, 2, 2, 2, 2]),
  (170170, 24751, 60, 153153, 412, [3, 4, 2, 2, 2, 2, 2, 2]),
  (255255, 1267111, 2508, 7735, 505, [3, 2, 2, 2, 2, 2, 2, 2]),
  (510510, 1429, 2, 510510, 714, [3, 2, 2, 2, 2, 2, 2, 2]),
  (19, 170, 39, 228, 4, [4, 3, 2, 2, 2, 2, 2, 2])]

set_option maxRecDepth 100000 in
theorem t7_ok : (t7).all rowOK = true := by decide +kernel

def t8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (38, 37, 6, 1140, 6, [4, 3, 4, 2, 2, 2, 2, 2]),
  (57, 151, 20, 2394, 7, [4, 3, 2, 3, 2, 2, 2, 2]),
  (114, 1025, 96, 1710, 10, [7, 4, 4, 2, 2, 2, 2, 2]),
  (95, 39, 4, 1710, 9, [4, 4, 2, 2, 2, 2, 2, 2]),
  (190, 52021, 3774, 1995, 13, [2, 3, 2, 3, 2, 2, 2, 2]),
  (285, 2431, 144, 380, 16, [7, 3, 2, 2, 2, 2, 2, 2]),
  (570, 191, 8, 15960, 23, [7, 2, 2, 4, 2, 2, 2, 2]),
  (133, 2588599, 224460, 3990, 11, [4, 4, 3, 2, 2, 2, 2, 2]),
  (266, 685, 42, 2394, 16, [3, 4, 2, 3, 2, 2, 3, 2]),
  (399, 20, 1, 7980, 19, [5, 2, 3, 2, 2, 2, 2, 2]),
  (798, 113, 4, 3192, 28, [6, 3, 3, 2, 2, 2, 2, 2]),
  (665, 13719, 532, 70, 25, [4, 2, 2, 3, 2, 2, 2, 2]),
  (1330, 1246589, 34182, 15960, 36, [5, 6, 2, 2, 3, 2, 3, 2]),
  (1995, 134, 3, 11970, 44, [3, 4, 2, 2, 2, 2, 2, 2]),
  (3990, 379, 6, 11970, 63, [3, 4, 2, 2, 2, 2, 2, 2]),
  (209, 46551, 3220, 3762, 14, [4, 4, 2, 2, 2, 2, 2, 2])]

set_option maxRecDepth 100000 in
theorem t8_ok : (t8).all rowOK = true := by decide +kernel

def t9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (418, 33857, 1656, 52668, 20, [6, 5, 2, 3, 2, 2, 2, 2]),
  (627, 626, 25, 2508, 25, [4, 3, 3, 2, 2, 2, 2, 2]),
  (1254, 362405, 10234, 8778, 35, [3, 2, 2, 3, 2, 2, 2, 2]),
  (1045, 456191, 14112, 58520, 32, [9, 3, 2, 4, 2, 2, 2, 2]),
  (2090, 20481, 448, 25080, 45, [10, 3, 2, 2, 2, 2, 2, 2]),
  (3135, 56, 1, 131670, 55, [5, 3, 2, 3, 2, 2, 2, 2]),
  (6270, 4751, 60, 2508, 79, [5, 3, 2, 2, 2, 2, 2, 2]),
  (1463, 153, 4, 8778, 38, [4, 4, 2, 2, 2, 2, 2, 2]),
  (2926, 273337816949, 5053154310, 1848, 54, [5, 4, 2, 2, 2, 2, 2, 2]),
  (4389, 265, 4, 26334, 66, [4, 4, 2, 2, 2, 2, 2, 2]),
  (8778, 70643, 754, 4389, 93, [2, 2, 2, 2, 2, 2, 2, 2]),
  (7315, 3079, 36, 131670, 85, [4, 5, 2, 2, 2, 2, 2, 2]),
  (14630, 2661, 22, 3990, 120, [3, 3, 2, 2, 2, 2, 2, 2]),
  (21945, 3004586089, 20282284, 7980, 148, [5, 2, 2, 2, 2, 2, 2, 2]),
  (43890, 419, 2, 175560, 209, [5, 4, 2, 2, 2, 2, 2, 2]),
  (247, 85292, 5427, 14820, 15, [5, 6, 3, 2, 2, 2, 2, 2])]

set_option maxRecDepth 100000 in
theorem t9_ok : (t9).all rowOK = true := by decide +kernel

def t10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (494, 73035, 3286, 2964, 22, [4, 5, 2, 3, 2, 2, 2, 2]),
  (741, 7352695, 270108, 7410, 27, [4, 5, 3, 3, 2, 2, 2, 2]),
  (1482, 77, 2, 1482, 38, [3, 3, 2, 2, 2, 2, 2, 2]),
  (1235, 246, 7, 7410, 35, [3, 3, 2, 2, 2, 2, 2, 2]),
  (2470, 2426111, 48816, 44460, 49, [7, 6, 2, 2, 3, 2, 2, 2]),
  (3705, 126202751, 2073360, 29640, 60, [8, 3, 3, 2, 2, 2, 2, 2]),
  (7410, 312131, 3626, 29640, 86, [5, 2, 2, 3, 2, 2, 2, 2]),
  (1729, 44611924489705, 1072885712316, 31122, 41, [4, 4, 2, 2, 2, 2, 2, 2]),
  (3458, 12349, 210, 11115, 58, [2, 4, 3, 2, 2, 2, 2, 2]),
  (5187, 3457, 48, 41496, 72, [8, 3, 2, 2, 2, 2, 2, 2]),
  (10374, 375233585, 3684076, 20748, 101, [5, 3, 2, 2, 2, 2, 2, 2]),
  (8645, 402039, 4324, 69160, 92, [6, 3, 2, 2, 2, 2, 2, 2]),
  (17290, 1975740088321, 15025617024, 69160, 131, [11, 2, 2, 2, 2, 2, 2, 2]),
  (25935, 3704, 23, 155610, 161, [5, 4, 2, 2, 4, 2, 2, 2]),
  (51870, 911, 4, 77805, 227, [3, 3, 2, 2, 2, 2, 2, 2]),
  (2717, 417, 8, 16302, 52, [5, 3, 2, 3, 2, 2, 2, 2])]

set_option maxRecDepth 100000 in
theorem t10_ok : (t10).all rowOK = true := by decide +kernel

def t11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (5434, 160161299, 2172690, 1881, 73, [2, 6, 2, 2, 2, 2, 2, 2]),
  (8151, 693824, 7685, 32604, 90, [9, 3, 2, 2, 2, 2, 2, 2]),
  (16302, 178751, 1400, 65208, 127, [7, 2, 3, 2, 2, 2, 2, 2]),
  (13585, 284744536284158081, 2443011875875056, 108680, 116, [8, 2, 2, 2, 2, 2, 2, 2]),
  (27170, 989, 6, 54340, 164, [4, 2, 2, 2, 2, 2, 3, 2]),
  (40755, 54911, 272, 40755, 201, [5, 2, 2, 2, 2, 2, 2, 2]),
  (81510, 571, 2, 122265, 285, [2, 4, 2, 2, 2, 2, 2, 2]),
  (19019, 25397945, 184164, 152152, 137, [6, 2, 2, 2, 2, 2, 2, 2]),
  (38038, 5851, 30, 76076, 195, [4, 2, 2, 2, 2, 2, 2, 2]),
  (57057, 26753, 112, 24453, 238, [5, 4, 2, 2, 2, 2, 2, 2]),
  (114114, 1000697699, 2962330, 8151, 337, [2, 2, 2, 2, 2, 2, 2, 2]),
  (95095, 139371532209064, 451955039349, 155610, 308, [5, 4, 2, 2, 2, 2, 2, 2]),
  (190190, 1060841781, 2432522, 1711710, 436, [3, 5, 2, 2, 2, 2, 2, 2]),
  (285285, 675770838945929, 1265202316188, 760760, 534, [6, 4, 2, 2, 2, 2, 2, 2]),
  (570570, 110385939091, 146136698, 2282280, 755, [5, 5, 2, 2, 2, 2, 2, 2]),
  (323, 18, 1, 67830, 17, [3, 4, 3, 3, 4, 2, 2, 2])]

set_option maxRecDepth 100000 in
theorem t11_ok : (t11).all rowOK = true := by decide +kernel

def t12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (646, 305, 12, 1938, 25, [4, 3, 2, 2, 2, 2, 2, 2]),
  (969, 13588951, 436540, 19380, 31, [5, 4, 3, 2, 2, 2, 2, 2]),
  (1938, 1937, 44, 3876, 44, [5, 2, 4, 2, 2, 2, 2, 2]),
  (1615, 3284569, 81732, 9690, 40, [4, 3, 2, 3, 2, 3, 2, 2]),
  (3230, 341, 6, 45220, 56, [4, 2, 2, 3, 2, 4, 2, 2]),
  (4845, 6059722591, 87057432, 3230, 69, [5, 3, 2, 2, 2, 2, 2, 2]),
  (9690, 330751, 3360, 13566, 98, [7, 3, 2, 3, 2, 2, 2, 2]),
  (2261, 951, 20, 13566, 47, [4, 3, 2, 2, 2, 2, 2, 2]),
  (4522, 143687501, 2136750, 2261, 67, [2, 2, 4, 3, 2, 3, 2, 2]),
  (6783, 3212, 39, 13566, 82, [4, 3, 3, 2, 2, 2, 2, 2]),
  (13566, 54296299, 466170, 11305, 116, [2, 2, 3, 2, 2, 2, 2, 2]),
  (11305, 3732946479902359, 35108839958604, 33915, 106, [3, 3, 2, 2, 2, 3, 2, 2]),
  (22610, 6704529, 44588, 22610, 150, [4, 2, 2, 2, 2, 2, 2, 2]),
  (33915, 28729, 156, 67830, 184, [4, 3, 2, 2, 2, 2, 2, 2]),
  (67830, 4281108539, 16437862, 4845, 260, [2, 4, 2, 2, 2, 2, 2, 2]),
  (3553, 1308524604187890583, 21952515342262236, 21318, 59, [4, 3, 2, 3, 2, 2, 2, 2])]

set_option maxRecDepth 100000 in
theorem t12_ok : (t12).all rowOK = true := by decide +kernel

def t13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (7106, 6132769345, 72751848, 21318, 84, [5, 3, 2, 2, 2, 2, 2, 2]),
  (10659, 11607650, 112431, 3876, 103, [4, 3, 3, 2, 2, 3, 2, 2]),
  (21318, 21317, 146, 298452, 146, [4, 4, 2, 3, 2, 2, 2, 2]),
  (17765, 406081719, 3046708, 248710, 133, [4, 3, 2, 3, 2, 2, 2, 2]),
  (35530, 675192133598509, 3582034547094, 213180, 188, [4, 4, 2, 2, 2, 2, 2, 2]),
  (53295, 1616, 7, 746130, 230, [6, 3, 2, 3, 2, 2, 2, 2]),
  (106590, 711673462721, 2179829576, 106590, 326, [5, 2, 2, 2, 2, 2, 2, 2]),
  (24871, 13630705119495001, 86431430078700, 24871, 157, [3, 2, 3, 4, 2, 2, 2, 2]),
  (49742, 639556149, 2867590, 13566, 223, [3, 3, 2, 2, 2, 2, 2, 2]),
  (74613, 22388341249, 81962400, 24871, 273, [6, 2, 3, 2, 2, 2, 2, 2]),
  (149226, 6463535, 16732, 149226, 386, [4, 3, 2, 2, 2, 2, 2, 2]),
  (124355, 8181249, 23200, 149226, 352, [7, 3, 3, 2, 2, 2, 2, 2]),
  (248710, 11969, 24, 124355, 498, [4, 2, 2, 2, 2, 2, 2, 2]),
  (373065, 12016782337595881, 19674148336492, 373065, 610, [3, 3, 2, 2, 2, 2, 2, 2]),
  (746130, 1606818751, 1860200, 74613, 863, [4, 2, 3, 2, 2, 2, 2, 2]),
  (4199, 324, 5, 50388, 64, [5, 6, 2, 2, 2, 2, 2, 2])]

set_option maxRecDepth 100000 in
theorem t13_ok : (t13).all rowOK = true := by decide +kernel

def t14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (8398, 4046849, 44160, 83980, 91, [10, 2, 3, 2, 2, 2, 2, 2]),
  (12597, 117613940599, 1047913020, 4199, 112, [3, 3, 2, 4, 2, 2, 2, 2]),
  (25194, 659146766523725, 4152728739314, 125970, 158, [3, 2, 4, 2, 2, 2, 2, 2]),
  (20995, 8022285326366, 55365619647, 9690, 144, [3, 3, 2, 2, 2, 2, 2, 2]),
  (41990, 1542263631, 7526372, 41990, 204, [4, 2, 2, 2, 2, 2, 2, 2]),
  (62985, 1952934569, 7781604, 251940, 250, [5, 3, 2, 2, 2, 2, 2, 2]),
  (125970, 5911528559, 16655828, 62985, 354, [3, 3, 2, 2, 2, 2, 2, 2]),
  (29393, 24676213226601, 143931733820, 41990, 171, [4, 2, 3, 2, 2, 2, 2, 2]),
  (58786, 73449277081267567530205, 302935779463416243078, 58786, 242, [3, 2, 2, 2, 2, 2, 2, 2]),
  (88179, 1645377826, 5540935, 881790, 296, [3, 5, 3, 2, 3, 2, 2, 2]),
  (176358, 8399, 20, 88179, 419, [3, 2, 2, 2, 2, 2, 2, 2]),
  (146965, 2654547678719, 6924422688, 146965, 383, [6, 2, 2, 2, 2, 2, 2, 2]),
  (293930, 31580531711, 58250208, 881790, 542, [7, 3, 2, 2, 2, 2, 2, 2]),
  (440895, 664, 1, 881790, 663, [5, 2, 2, 2, 2, 2, 2, 2]),
  (881790, 27890114251, 29700770, 88179, 939, [2, 4, 2, 2, 2, 2, 2, 2]),
  (46189, 18645756161036250254287160594778625, 86758237470381438680540739974304, 92378, 214, [7, 3, 4, 2, 2, 2, 2, 2])]

set_option maxRecDepth 100000 in
theorem t14_ok : (t14).all rowOK = true := by decide +kernel

def t15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (92378, 4863, 16, 554268, 303, [7, 3, 3, 2, 2, 2, 2, 2]),
  (138567, 10445385224, 28060445, 277134, 372, [5, 2, 2, 2, 2, 2, 2, 2]),
  (277134, 309260470871734799, 587461632350660, 138567, 526, [3, 5, 2, 2, 2, 2, 2, 2]),
  (230945, 166960639, 347424, 20995, 480, [6, 2, 2, 2, 2, 2, 2, 2]),
  (461890, 329540717427494949505030867131869, 484886176336583551028915219862, 692835, 679, [2, 4, 2, 3, 2, 2, 2, 2]),
  (692835, 122343358279, 146982452, 2771340, 832, [5, 3, 2, 2, 2, 2, 2, 2]),
  (1385670, 955652084469809, 811838987988, 230945, 1177, [3, 2, 2, 4, 2, 2, 2, 2]),
  (323323, 1419263, 2496, 74613, 568, [7, 3, 3, 2, 2, 2, 2, 2]),
  (646646, 4874715, 6062, 92378, 804, [3, 4, 2, 2, 2, 2, 2, 2]),
  (969969, 12231773852593716695, 12419683134452564, 1939938, 984, [4, 2, 2, 2, 2, 2, 2, 2]),
  (1939938, 60327312256690753, 43313178145496, 138567, 1392, [4, 3, 2, 2, 2, 2, 2, 2]),
  (1616615, 106932503404, 84102021, 3233230, 1271, [4, 3, 2, 2, 2, 2, 2, 2]),
  (3233230, 4036903892227333959514032661739, 2245071156129804883433689038, 13585, 1798, [2, 2, 2, 2, 2, 2, 2, 2]),
  (4849845, 888484511162249, 403446481020, 29393, 2202, [3, 4, 2, 2, 2, 2, 2, 2]),
  (9699690, 69158780182494876719, 22205900901368228, 440895, 3114, [3, 2, 2, 2, 3, 2, 2, 2])]

set_option maxRecDepth 100000 in
theorem t15_ok : (t15).all rowOK = true := by decide +kernel

def table : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) :=
  t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15

theorem table_ok : table.all rowOK = true := by
  simp only [table, List.all_append, t0_ok, t1_ok, t2_ok, t3_ok, t4_ok, t5_ok, t6_ok, t7_ok, t8_ok, t9_ok, t10_ok, t11_ok, t12_ok, t13_ok, t14_ok, t15_ok, Bool.and_self]

set_option maxRecDepth 100000 in
theorem table_cover : (divsOf primes8).all
    (fun e => e == 1 || table.any (fun r => r.1 == e)) = true := by decide +kernel

open Pell

section modular

variable {d : ℤ}

/-- `a` represents the Pell solution `u` modulo `M`. -/
def Rel (M : ℤ) (a : ℤ × ℤ) (u : Solution₁ d) : Prop :=
  a.1 ≡ u.x [ZMOD M] ∧ a.2 ≡ u.y [ZMOD M]

lemma pm_rel {M : ℤ} {a b : ℤ × ℤ} {u v : Solution₁ d} (ha : Rel M a u) (hb : Rel M b v) :
    Rel M (pm d M a b) (u * v) := by
  refine ⟨?_, ?_⟩
  · show (a.1 * b.1 + d * (a.2 * b.2)) % M ≡ (u * v).x [ZMOD M]
    rw [Solution₁.x_mul]
    exact (Int.mod_modEq _ _).trans
      ((ha.1.mul hb.1).add ((Int.ModEq.refl d).mul (ha.2.mul hb.2)))
  · show (a.1 * b.2 + a.2 * b.1) % M ≡ (u * v).y [ZMOD M]
    rw [Solution₁.y_mul]
    exact (Int.mod_modEq _ _).trans ((ha.1.mul hb.2).add (ha.2.mul hb.1))

lemma ppow_rel (M : ℤ) : ∀ (f J : ℕ) (b acc : ℤ × ℤ) (w v : Solution₁ d),
    J < 2 ^ f → Rel M b w → Rel M acc v → Rel M (ppow d M f J b acc) (v * w ^ J)
  | 0, J, b, acc, w, v, hJ, _, hacc => by
      have hJ0 : J = 0 := by simpa using hJ
      subst hJ0
      simpa [ppow] using hacc
  | f + 1, J, b, acc, w, v, hJ, hb, hacc => by
      have hJ' : J / 2 < 2 ^ f := by rw [pow_succ] at hJ; omega
      have key : v * w ^ J = (if J % 2 = 1 then v * w else v) * (w * w) ^ (J / 2) := by
        rcases Nat.even_or_odd' J with ⟨k, rfl | rfl⟩
        · have h1 : 2 * k % 2 = 0 := by omega
          have h2 : 2 * k / 2 = k := by omega
          rw [h1, h2, if_neg (by omega), pow_mul, sq]
        · have h1 : (2 * k + 1) % 2 = 1 := by omega
          have h2 : (2 * k + 1) / 2 = k := by omega
          rw [h1, h2, if_pos rfl, pow_succ, pow_mul, sq, mul_assoc]
          exact congrArg (v * ·) (mul_comm _ _)
      rw [key]
      simp only [ppow]
      apply ppow_rel M f (J / 2) _ _ (w * w) _ hJ' (pm_rel hb hb)
      split_ifs
      · exact pm_rel hacc hb
      · exact hacc

lemma ppow_y_modEq (η : Solution₁ d) (M : ℤ) (J : ℕ) (hJ : J < 2 ^ 24) :
    (ppow d M 24 J (η.x, η.y) (1, 0)).2 ≡ (η ^ J).y [ZMOD M] := by
  have h := ppow_rel M 24 J (η.x, η.y) (1, 0) η 1 hJ ⟨rfl, rfl⟩
    ⟨by simp [Solution₁.x_one], by simp [Solution₁.y_one]⟩
  simpa using h.2

end modular

lemma mem_prods : ∀ (l : List (ℕ × ℕ)) (e : ℕ → ℕ), (∀ p ∈ l, e p.1 < p.2) →
    (l.map (fun p => p.1 ^ e p.1)).prod ∈ prods l
  | [], _, _ => by simp [prods]
  | (q, K) :: t, e, h => by
      simp only [prods, List.map_cons, List.prod_cons, List.mem_flatMap, List.mem_range,
        List.mem_map]
      exact ⟨e q, h (q, K) (by simp), _, mem_prods t e (fun p hp => h p (by simp [hp])), rfl⟩

lemma mem_divsOf : ∀ (l : List ℕ), (∀ q ∈ l, q.Prime) → ∀ E, E ∣ l.prod → E ∈ divsOf l
  | [], _, E, h => by
      simp only [List.prod_nil, Nat.dvd_one] at h
      simp [divsOf, h]
  | q :: t, hp, E, h => by
      rw [List.prod_cons] at h
      obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp h
      have ih := mem_divsOf t (fun r hr => hp r (by simp [hr])) b hb
      rcases (Nat.Prime.eq_one_or_self_of_dvd (hp q (by simp)) a ha) with rfl | rfl
      · simp [divsOf, ih]
      · simp only [divsOf, List.mem_append, List.mem_map]
        exact Or.inr ⟨b, ih, rfl⟩

lemma primes8_prime : ∀ q ∈ primes8, q.Prime := by
  intro q hq
  simp only [primes8, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma prime_le19_dvd_P {q : ℕ} (hq : q.Prime) (h : q ≤ 19) : q ∣ P := by
  have h2 := hq.two_le
  interval_cases q <;> first | (norm_num at hq; done) | (norm_num [P])

lemma dvd_P {E : ℕ} (hsq : Squarefree E) (hsm : ∀ p, p.Prime → p ∣ E → p ≤ 19) :
    E ∣ primes8.prod := by
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  have : primes8.prod = ∏ p ∈ primes8.toFinset, p := by
    rw [List.prod_toFinset _ (by decide)]
    simp
  rw [this]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have h19 := hsm p hpp (Nat.dvd_of_mem_primeFactors hp)
  have h2 := hpp.two_le
  interval_cases p <;> first | (norm_num at hpp; done) | decide

lemma smooth_repr {n : ℕ} (hn : n ≠ 0) (hsm : ∀ p, p.Prime → p ∣ n → p ≤ 19) :
    n = 2 ^ n.factorization 2 * (3 ^ n.factorization 3 * (5 ^ n.factorization 5 *
      (7 ^ n.factorization 7 * (11 ^ n.factorization 11 * (13 ^ n.factorization 13 *
      (17 ^ n.factorization 17 * (19 ^ n.factorization 19 * 1))))))) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod_of_support_subset _ (s := ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ)) ?_ _
    (by simp)]
  · simp [Finset.prod_insert]
  · intro p hp
    rw [Nat.support_factorization] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h19 := hsm p hpp (Nat.dvd_of_mem_primeFactors hp)
    have h2 := hpp.two_le
    interval_cases p <;> first | (norm_num at hpp; done) | simp

lemma list8 {α : Type} (l : List α) (h : l.length = 8) :
    ∃ a1 a2 a3 a4 a5 a6 a7 a8, l = [a1, a2, a3, a4, a5, a6, a7, a8] := by
  rcases l with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ |
    ⟨a8, _ | ⟨a9, l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨_, _, _, _, _, _, _, _, rfl⟩

lemma okN_bound {E sE d X : ℕ} (h : okN E sE d = true) (hX : X ^ 2 = 1 + E * d ^ 2) :
    X ≤ XB := by
  simp only [okN, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hX' : X * X = 1 + E * d * d := by rw [← sq, hX]; ring
  rcases h with h | ⟨h1, h2⟩
  · rw [← hX'] at h
    exact Nat.mul_self_le_mul_self_iff.mp h
  · exfalso
    rw [← hX'] at h1 h2
    have := Nat.mul_self_lt_mul_self_iff.mp h1
    have := Nat.mul_self_lt_mul_self_iff.mp h2
    omega

theorem bound_of_row {E x y J sE : ℕ} {Ks : List ℕ} (hrow : rowOK (E, x, y, J, sE, Ks) = true)
    {X Y0 : ℕ} (hX : 1 < X) (hY0 : 0 < Y0) (hpell : X ^ 2 = 1 + E * Y0 ^ 2)
    (hsm : ∀ p, p.Prime → p ∣ Y0 → p ≤ 19) : X ≤ XB := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrow
  obtain ⟨⟨⟨⟨⟨⟨hxy, hy⟩, hJ⟩, hP⟩, hK⟩, hlen⟩, hprods⟩ := hrow
  have hη : (x : ℤ) ^ 2 - (E : ℤ) * (y : ℤ) ^ 2 = 1 := by
    have := congrArg (Nat.cast (R := ℤ)) hxy
    push_cast at this
    linarith
  let η : Solution₁ (E : ℤ) := Solution₁.mk x y hη
  have hηx : 0 < η.x := by
    simp only [η, Solution₁.x_mk]
    have : x ≠ 0 := by rintro rfl; omega
    exact_mod_cast Nat.pos_of_ne_zero this
  have hηy : 0 < η.y := by simp only [η, Solution₁.y_mk]; exact_mod_cast hy
  have hres : ∀ M : ℤ, (ppow (E : ℤ) M 24 J ((x : ℤ), (y : ℤ)) (1, 0)).2 ≡ (η ^ J).y [ZMOD M] :=
    fun M => by simpa [η] using ppow_y_modEq η M J hJ
  have hζP : (P : ℤ) ∣ (η ^ J).y := by
    apply Int.dvd_of_emod_eq_zero
    rw [← (hres (P : ℤ))]
    exact hP
  have hζK : ∀ qK ∈ primes8.zip Ks, ¬ ((qK.1 ^ qK.2 : ℕ) : ℤ) ∣ (η ^ J).y := by
    intro qK hqK hdvd
    apply hK qK hqK
    rw [hres]
    exact Int.emod_eq_zero_of_dvd hdvd
  -- Størmer reduction to the Pell equation with parameter `E * s ^ 2`
  set s := Nat.gcd Y0 P with hs
  have hs0 : 0 < s := Nat.gcd_pos_of_pos_left _ hY0
  have hsP : s ∣ P := Nat.gcd_dvd_right _ _
  obtain ⟨Y, hYdef⟩ : s ∣ Y0 := Nat.gcd_dvd_left _ _
  have hYpos : 0 < Y := by
    rcases Nat.eq_zero_or_pos Y with h | h
    · rw [h, mul_zero] at hYdef; omega
    · exact h
  have hb : (X : ℤ) ^ 2 - ((E : ℤ) * (s : ℤ) ^ 2) * (Y : ℤ) ^ 2 = 1 := by
    have := congrArg (Nat.cast (R := ℤ)) hpell
    rw [hYdef] at this
    push_cast at this
    linear_combination this
  let b : Solution₁ ((E : ℤ) * (s : ℤ) ^ 2) := Solution₁.mk X Y hb
  have hbx : 1 < b.x := by simp only [b, Solution₁.x_mk]; exact_mod_cast hX
  have hby : 0 < b.y := by simp only [b, Solution₁.y_mk]; exact_mod_cast hYpos
  obtain ⟨f, hf⟩ := IsFundamental.exists_of_not_isSquare (Solution₁.d_pos_of_one_lt_x hbx)
    (Solution₁.d_nonsquare_of_one_lt_x hbx)
  have hbf : b = f := by
    apply Stormer.eq_fundamental_of_primeFactors_y_subset_parameter hf hbx hby
    intro q hq hqd
    have hqY : q ∣ Y := by simpa [b] using hqd
    have hqY0 : q ∣ Y0 := hYdef ▸ dvd_mul_of_dvd_right hqY s
    have hqs : q ∣ s := Nat.dvd_gcd hqY0 (prime_le19_dvd_P hq (hsm q hq hqY0))
    have hnat : ((E : ℤ) * (s : ℤ) ^ 2).natAbs = E * s ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; simp
    rw [hnat]
    exact dvd_mul_of_dvd_right (dvd_pow hqs two_ne_zero) E
  rw [← hbf] at hf
  obtain ⟨t, ht⟩ : (s : ℤ) ∣ (η ^ J).y := (Int.natCast_dvd_natCast.mpr hsP).trans hζP
  have hζ' : (η ^ J).x ^ 2 - ((E : ℤ) * (s : ℤ) ^ 2) * t ^ 2 = 1 := by
    have := (η ^ J).prop
    rw [ht] at this
    linear_combination this
  let ζ' : Solution₁ ((E : ℤ) * (s : ℤ) ^ 2) := Solution₁.mk _ t hζ'
  have hζx : 0 < ζ'.x := by
    simp only [ζ', Solution₁.x_mk]; exact Solution₁.x_pow_pos hηx J
  have hζyJ : 0 ≤ (η ^ J).y := by
    rcases J with _ | J
    · simp
    · exact (Solution₁.y_pow_succ_pos hηx hηy J).le
  have hζy : 0 ≤ ζ'.y := by
    simp only [ζ', Solution₁.y_mk]
    rw [ht] at hζyJ
    exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hs0)).mp hζyJ
  obtain ⟨k, hk⟩ := hf.eq_pow_of_nonneg hζx hζy
  have hdvd : b.y ∣ ζ'.y := by
    rw [hk]
    simpa using Stormer.pell_y_pow_dvd_y_pow_mul b 1 k
  have hYt : (Y : ℤ) ∣ t := by simpa [b, ζ'] using hdvd
  have hY0ζ : (Y0 : ℤ) ∣ (η ^ J).y := by
    rw [ht, hYdef]; push_cast; exact mul_dvd_mul_left _ hYt
  -- exponents are bounded
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, rfl⟩ := list8 Ks hlen
  have hv : ∀ q K, (q, K) ∈ primes8.zip [k1, k2, k3, k4, k5, k6, k7, k8] →
      Y0.factorization q < K := by
    intro q K hmem
    by_contra hle'
    have hle := le_of_not_gt hle'
    apply hζK (q, K) hmem
    have h1 : q ^ K ∣ Y0 :=
      (Nat.pow_dvd_pow q hle).trans (Nat.ordProj_dvd Y0 q)
    exact (Int.natCast_dvd_natCast.mpr h1).trans hY0ζ
  have hmem := mem_prods (primes8.zip [k1, k2, k3, k4, k5, k6, k7, k8]) (Y0.factorization)
    (fun p hp => hv p.1 p.2 hp)
  simp only [primes8, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil] at hmem
  rw [← smooth_repr hY0.ne' hsm] at hmem
  exact okN_bound (hprods _ hmem) hpell


theorem main_bound : ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n * (n + 1) → p ≤ 19) →
    n ≤ 11859210 := by
  intro n hn hsm
  obtain ⟨E, Y0, hm, hsq⟩ := Nat.sq_mul_squarefree (4 * (n * (n + 1)))
  have hmpos : 0 < 4 * (n * (n + 1)) := by positivity
  have hY0 : 0 < Y0 := by
    rcases Nat.eq_zero_or_pos Y0 with h | h
    · subst h; simp at hm; omega
    · exact h
  have hsm4 : ∀ p, p.Prime → p ∣ 4 * (n * (n + 1)) → p ≤ 19 := by
    intro p hp hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h4 | h
    · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h4)
      have := Nat.le_of_dvd (by norm_num) h2
      omega
    · exact hsm p hp h
  have hE : ∀ p, p.Prime → p ∣ E → p ≤ 19 := fun p hp h =>
    hsm4 p hp (hm ▸ dvd_mul_of_dvd_right h _)
  have hYs : ∀ p, p.Prime → p ∣ Y0 → p ≤ 19 := fun p hp h =>
    hsm4 p hp (hm ▸ dvd_mul_of_dvd_left (dvd_pow h two_ne_zero) _)
  have hpell : (2 * n + 1) ^ 2 = 1 + E * Y0 ^ 2 := by
    rw [mul_comm E, hm]; ring
  have hEP := mem_divsOf primes8 primes8_prime E (dvd_P hsq hE)
  have hcov := List.all_eq_true.mp table_cover E hEP
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hcov
  rcases hcov with rfl | ⟨r, hr, hrE⟩
  · exfalso
    rcases Nat.lt_or_ge Y0 (2 * n + 1) with h | h
    · have : Y0 ≤ 2 * n := by omega
      nlinarith
    · nlinarith
  · obtain ⟨E', x, y, J, sE, Ks⟩ := r
    simp only at hrE
    subst hrE
    have hrow := List.all_eq_true.mp table_ok _ hr
    have := bound_of_row hrow (X := 2 * n + 1) (by omega) hY0 hpell hYs
    unfold XB at this
    omega

end A034878H1

theorem OMA.solution : OMA.R_oeis_a034878_R1_H1_R1_H1_R1.H1 :=
  A034878H1.main_bound
