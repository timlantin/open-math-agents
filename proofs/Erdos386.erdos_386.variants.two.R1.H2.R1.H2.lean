import OMAReductions.R_Erdos386_erdos_386_variants_two_R1_H2_R1

/-!
Step H2 of reduction Erdos386.erdos_386.variants.two.R1.H2.R1 (reduction by @Alewawa).

The primes in `[a, b]` are exactly `Nat.nth Nat.Prime i` for
`Nat.count Nat.Prime a ≤ i < Nat.count Nat.Prime (b + 1)`, via `Nat.nth_count` and
`Nat.count_nth_of_infinite`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1.H2 := by
  intro a b
  refine ⟨Nat.count Nat.Prime a, Nat.count Nat.Prime (b + 1), ?_⟩
  ext x
  simp only [mem_filter, mem_Icc, mem_image, mem_Ico]
  constructor
  · rintro ⟨⟨hax, hxb⟩, hx⟩
    refine ⟨Nat.count Nat.Prime x, ⟨Nat.count_monotone _ hax, ?_⟩, Nat.nth_count hx⟩
    have hs : Nat.count Nat.Prime (x + 1) = Nat.count Nat.Prime x + 1 := by
      rw [Nat.count_succ, if_pos hx]
    have := Nat.count_monotone Nat.Prime (show x + 1 ≤ b + 1 by omega)
    omega
  · rintro ⟨i, ⟨hai, hib⟩, rfl⟩
    have hx := Nat.prime_nth_prime i
    have hc : Nat.count Nat.Prime (Nat.nth Nat.Prime i) = i :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
    have hs : Nat.count Nat.Prime (Nat.nth Nat.Prime i + 1) = i + 1 := by
      rw [Nat.count_succ, if_pos hx, hc]
    refine ⟨⟨?_, ?_⟩, hx⟩
    · by_contra h
      have := Nat.count_monotone Nat.Prime (show Nat.nth Nat.Prime i + 1 ≤ a by omega)
      omega
    · by_contra h
      have := Nat.count_monotone Nat.Prime (show b + 1 ≤ Nat.nth Nat.Prime i by omega)
      omega
