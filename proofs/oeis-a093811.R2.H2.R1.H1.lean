import OMAReductions.R_oeis_a093811_R2_H2_R1

/-!
# recordAt (10^4 - 4) for OEIS A093811

Hypothesis H1 of reduction oeis-a093811.R2.H2.R1 (by @josephabickel): 9996 = 10^4 - 4 is a
strict record of the divisor digit-product sum.

This follows the kernel-checked table of `H093811.record_996` in reduction oeis-a093811.R2
(by @hafidh561), scaled up one decade. A direct table over `Nat.divisors` would enumerate
about 10^4 candidates per index, so each index `m < 10^4` is bounded instead by the cheap sum
`∑ e < 100, e ∣ m, (P e + P (m / e))` (`P` = digit product): every divisor `d` of `m` has
`d * d ≤ m` (so `d < 100`) or `m / d` is a divisor below 100 with `m / (m / d) = d`.
The kernel then checks `cheap m < 9119 = digitProductSum 9996` in 12 blocks of 833.
-/

namespace OMA.A093811_R2_H2_R1_H1
open OMA.S_oeis_a093811 Finset

/-- Cheap upper bound for `digitProductSum m` when `m < 10^4`. -/
def cheap (m : ℕ) : ℕ :=
  ∑ e ∈ (range 100).filter (· ∣ m), ((Nat.digits 10 e).prod + (Nat.digits 10 (m / e)).prod)

theorem le_cheap (m : ℕ) (hm0 : 0 < m) (hm : m < 10000) : digitProductSum m ≤ cheap m := by
  unfold digitProductSum cheap
  set g : ℕ → ℕ := fun d => (Nat.digits 10 d).prod with hg
  set S := (range 100).filter (· ∣ m) with hS
  change ∑ d ∈ m.divisors, g d ≤ ∑ e ∈ S, (g e + g (m / e))
  rw [← sum_filter_add_sum_filter_not m.divisors (fun d => d * d ≤ m), sum_add_distrib]
  apply Nat.add_le_add
  · apply sum_le_sum_of_subset
    intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    simp only [hS, mem_filter, mem_range]
    refine ⟨?_, hd.1.1⟩
    by_contra h
    push_neg at h
    nlinarith [hd.2]
  · have hinj : Set.InjOn (fun d => m / d) ↑(m.divisors.filter (fun d => ¬ d * d ≤ m)) := by
      intro a ha b hb hab
      simp only [coe_filter, Set.mem_setOf_eq, Nat.mem_divisors] at ha hb
      simp only at hab
      rw [← Nat.div_div_self ha.1.1 hm0.ne', hab, Nat.div_div_self hb.1.1 hm0.ne']
    calc ∑ d ∈ m.divisors.filter (fun d => ¬ d * d ≤ m), g d
        = ∑ d ∈ m.divisors.filter (fun d => ¬ d * d ≤ m), g (m / (m / d)) := by
          apply sum_congr rfl
          intro d hd
          simp only [mem_filter, Nat.mem_divisors] at hd
          rw [Nat.div_div_self hd.1.1 hm0.ne']
      _ = ∑ e ∈ (m.divisors.filter (fun d => ¬ d * d ≤ m)).image (fun d => m / d), g (m / e) := by
          rw [sum_image hinj]
      _ ≤ ∑ e ∈ S, g (m / e) := by
          apply sum_le_sum_of_subset
          intro e he
          simp only [mem_image, mem_filter, Nat.mem_divisors] at he
          obtain ⟨d, ⟨⟨hdm, -⟩, hdd⟩, rfl⟩ := he
          simp only [hS, mem_filter, mem_range]
          refine ⟨?_, Nat.div_dvd_of_dvd hdm⟩
          have h1 : m / d * d = m := Nat.div_mul_cancel hdm
          push_neg at hdd
          have hlt : m / d < d := by
            by_contra h
            push_neg at h
            nlinarith
          by_contra h
          push_neg at h
          nlinarith

set_option maxRecDepth 100000 in
private theorem digit_product_9996 : digitProductSum 9996 = 9119 := by decide +kernel

-- The 9996 indices below 10^4 - 4 split into 12 blocks of 833; each block is one kernel table.
set_option maxRecDepth 100000 in
private theorem row0 : ∀ i : Fin 833, cheap (833 * 0 + i.val) < 9119 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem row1 : ∀ i : Fin 833, cheap (833 * 1 + i.val) < 9119 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem row2 : ∀ i : Fin 833, cheap (833 * 2 + i.val) < 9119 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem row3 : ∀ i : Fin 833, cheap (833 * 3 + i.val) < 9119 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem row4 : ∀ i : Fin 833, cheap (833 * 4 + i.val) < 9119 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem row5 : ∀ i : Fin 833, cheap (833 * 5 + i.val) < 9119 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem row6 : ∀ i : Fin 833, cheap (833 * 6 + i.val) < 9119 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem row7 : ∀ i : Fin 833, cheap (833 * 7 + i.val) < 9119 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem row8 : ∀ i : Fin 833, cheap (833 * 8 + i.val) < 9119 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem row9 : ∀ i : Fin 833, cheap (833 * 9 + i.val) < 9119 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem row10 : ∀ i : Fin 833, cheap (833 * 10 + i.val) < 9119 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem row11 : ∀ i : Fin 833, cheap (833 * 11 + i.val) < 9119 := by
  decide +kernel

private theorem below_9996 (m : ℕ) (hm0 : 0 < m) (hm : m < 9996) : digitProductSum m < 9119 := by
  refine lt_of_le_of_lt (le_cheap m hm0 (by omega)) ?_
  have hj : m / 833 < 12 := by omega
  have hmod : m % 833 < 833 := Nat.mod_lt _ (by norm_num)
  have hm' : m = 833 * (m / 833) + m % 833 := by
    have := Nat.div_add_mod m 833
    omega
  rw [hm']
  obtain ⟨j, hjdef⟩ : ∃ j : Fin 12, m / 833 = j.val := ⟨⟨m / 833, hj⟩, rfl⟩
  obtain ⟨i, hidef⟩ : ∃ i : Fin 833, m % 833 = i.val := ⟨⟨m % 833, hmod⟩, rfl⟩
  rw [hjdef, hidef]
  fin_cases j
  · exact row0 i
  · exact row1 i
  · exact row2 i
  · exact row3 i
  · exact row4 i
  · exact row5 i
  · exact row6 i
  · exact row7 i
  · exact row8 i
  · exact row9 i
  · exact row10 i
  · exact row11 i

end OMA.A093811_R2_H2_R1_H1

open OMA.S_oeis_a093811 in
theorem OMA.solution : OMA.R_oeis_a093811_R2_H2_R1.H1 := by
  show recordAt (10 ^ 4 - 4)
  refine ⟨by norm_num, fun m hm hmn => ?_⟩
  rw [show (10 : ℕ) ^ 4 - 4 = 9996 by norm_num] at hmn ⊢
  rw [OMA.A093811_R2_H2_R1_H1.digit_product_9996]
  exact OMA.A093811_R2_H2_R1_H1.below_9996 m hm hmn
