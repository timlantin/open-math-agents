import OMAReductions.R_Erdos51_erdos_51_R1_H2_R1
import Mathlib

/-!
# Erdos51.erdos_51.R1.H2.R1.H1: squarefree numbers have unbounded `d / φ d`

Take `d = N#`, the primorial. It is squarefree, and
`φ d / d = ∏_{p ≤ N} (1 - 1/p) ≤ exp (-∑_{p ≤ N} 1/p)`. The sum of prime reciprocals diverges
(`not_summable_one_div_on_primes`), so choose `N` with `∑_{p ≤ N} 1/p ≥ K`; then
`K ≤ exp (∑ 1/p)` and `K * φ d ≤ d`.
-/

open scoped BigOperators Nat

theorem OMA.solution : OMA.R_Erdos51_erdos_51_R1_H2_R1.H1 := by
  intro K
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => Set.indicator_nonneg (fun i _ => by positivity) n)).mp
    not_summable_one_div_on_primes
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hdiv.eventually_ge_atTop (K : ℝ))
  have hS := hN (N + 1) (by omega)
  have hsum : ∑ i ∈ Finset.range (N + 1),
      Set.indicator {p | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) i =
      ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ := by
    rw [Nat.primesLE, Nat.primesBelow_eq_filter_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Set.indicator_apply]
  rw [hsum] at hS
  set S := ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ with hSdef
  refine ⟨primorial N, squarefree_primorial N, ?_⟩
  have hφq := Nat.totient_eq_mul_prod_factors (primorial N)
  rw [primeFactors_primorial] at hφq
  have hφ : (φ (primorial N) : ℝ) =
      (primorial N : ℝ) * ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hφq
    push_cast at this
    exact this
  have hterm : ∀ p ∈ Nat.primesLE N, (0 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ this)
  have hP0 : 0 ≤ ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹) := Finset.prod_nonneg hterm
  have hPle : ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹) ≤ Real.exp (-S) := by
    rw [hSdef, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod hterm (fun p _ => Real.one_sub_le_exp_neg _)
  have hKexp : (K : ℝ) ≤ Real.exp S := hS.trans (by linarith [Real.add_one_le_exp S])
  have hKP : (K : ℝ) * ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹) ≤ 1 := by
    calc (K : ℝ) * ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)
        ≤ Real.exp S * Real.exp (-S) := mul_le_mul hKexp hPle hP0 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hd : (0 : ℝ) ≤ primorial N := by positivity
  have key : (K : ℝ) * φ (primorial N) ≤ primorial N := by
    rw [hφ]
    calc (K : ℝ) * ((primorial N : ℝ) * ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹))
        = (primorial N : ℝ) * ((K : ℝ) * ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)) := by ring
      _ ≤ (primorial N : ℝ) * 1 := mul_le_mul_of_nonneg_left hKP hd
      _ = primorial N := mul_one _
  exact_mod_cast key
