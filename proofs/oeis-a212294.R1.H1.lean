import OMAReductions.R_oeis_a212294_R1

-- Step oeis-a212294.R1.H1: hypothesis H1 of reduction oeis-a212294.R1
-- Credit: @timlantin (AI-assisted, Claude Code). Reduction by @josephabickel;
-- statement formalization by @iancbaer.
-- H1 := ∀ n : ℕ, 10 ≤ n → n ≤ 65 → isSum n
--
-- Proof: the twin primes up to 61 are listed in `T`; each n in [10, 65] gets an
-- explicit subset of `T` summing to n, checked by `decide`.

namespace OMA.Sol_oeis_a212294_R1_H1
open OMA.S_oeis_a212294

def T : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 43, 59, 61}

theorem T_twin : ∀ p ∈ T, isTwinPrime p := by
  intro p hp
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [isTwinPrime]

theorem of_sub (s : Finset ℕ) (n : ℕ) (hs : s ⊆ T) (hn : ∑ p ∈ s, p = n) : isSum n :=
  ⟨s, fun p hp => T_twin p (hs hp), hn⟩

end OMA.Sol_oeis_a212294_R1_H1

open OMA.Sol_oeis_a212294_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a212294_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact of_sub {3, 7} _ (by decide) (by decide)
  · exact of_sub {11} _ (by decide) (by decide)
  · exact of_sub {5, 7} _ (by decide) (by decide)
  · exact of_sub {13} _ (by decide) (by decide)
  · exact of_sub {3, 11} _ (by decide) (by decide)
  · exact of_sub {3, 5, 7} _ (by decide) (by decide)
  · exact of_sub {3, 13} _ (by decide) (by decide)
  · exact of_sub {17} _ (by decide) (by decide)
  · exact of_sub {5, 13} _ (by decide) (by decide)
  · exact of_sub {19} _ (by decide) (by decide)
  · exact of_sub {3, 17} _ (by decide) (by decide)
  · exact of_sub {3, 5, 13} _ (by decide) (by decide)
  · exact of_sub {3, 19} _ (by decide) (by decide)
  · exact of_sub {3, 7, 13} _ (by decide) (by decide)
  · exact of_sub {5, 19} _ (by decide) (by decide)
  · exact of_sub {3, 5, 17} _ (by decide) (by decide)
  · exact of_sub {7, 19} _ (by decide) (by decide)
  · exact of_sub {3, 5, 19} _ (by decide) (by decide)
  · exact of_sub {11, 17} _ (by decide) (by decide)
  · exact of_sub {29} _ (by decide) (by decide)
  · exact of_sub {11, 19} _ (by decide) (by decide)
  · exact of_sub {31} _ (by decide) (by decide)
  · exact of_sub {3, 29} _ (by decide) (by decide)
  · exact of_sub {3, 11, 19} _ (by decide) (by decide)
  · exact of_sub {3, 31} _ (by decide) (by decide)
  · exact of_sub {3, 13, 19} _ (by decide) (by decide)
  · exact of_sub {5, 31} _ (by decide) (by decide)
  · exact of_sub {3, 5, 29} _ (by decide) (by decide)
  · exact of_sub {7, 31} _ (by decide) (by decide)
  · exact of_sub {3, 5, 31} _ (by decide) (by decide)
  · exact of_sub {11, 29} _ (by decide) (by decide)
  · exact of_sub {41} _ (by decide) (by decide)
  · exact of_sub {11, 31} _ (by decide) (by decide)
  · exact of_sub {43} _ (by decide) (by decide)
  · exact of_sub {3, 41} _ (by decide) (by decide)
  · exact of_sub {3, 11, 31} _ (by decide) (by decide)
  · exact of_sub {3, 43} _ (by decide) (by decide)
  · exact of_sub {3, 13, 31} _ (by decide) (by decide)
  · exact of_sub {5, 43} _ (by decide) (by decide)
  · exact of_sub {3, 5, 41} _ (by decide) (by decide)
  · exact of_sub {7, 43} _ (by decide) (by decide)
  · exact of_sub {3, 5, 43} _ (by decide) (by decide)
  · exact of_sub {11, 41} _ (by decide) (by decide)
  · exact of_sub {3, 7, 43} _ (by decide) (by decide)
  · exact of_sub {11, 43} _ (by decide) (by decide)
  · exact of_sub {3, 11, 41} _ (by decide) (by decide)
  · exact of_sub {13, 43} _ (by decide) (by decide)
  · exact of_sub {3, 11, 43} _ (by decide) (by decide)
  · exact of_sub {17, 41} _ (by decide) (by decide)
  · exact of_sub {59} _ (by decide) (by decide)
  · exact of_sub {17, 43} _ (by decide) (by decide)
  · exact of_sub {61} _ (by decide) (by decide)
  · exact of_sub {3, 59} _ (by decide) (by decide)
  · exact of_sub {3, 17, 43} _ (by decide) (by decide)
  · exact of_sub {3, 61} _ (by decide) (by decide)
  · exact of_sub {3, 19, 43} _ (by decide) (by decide)
