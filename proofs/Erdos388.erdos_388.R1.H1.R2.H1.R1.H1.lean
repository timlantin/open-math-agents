import OMAReductions.R_Erdos388_erdos_388_R1_H1_R2_H1_R1

-- Step Erdos388.erdos_388.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos388.erdos_388.R1.H1.R2.H1.R1
-- Credit: @josephabickel
-- If b ≥ a + k, each factor b + j exceeds a + j, so the product of the k consecutive integers above b
-- is strictly larger than the one above a. The set has no elements, hence is finite.
-- (The termwise strict-product argument follows the merged proof of step Erdos388.erdos_388.R1.H1.R1.H1.)

theorem OMA.solution : OMA.R_Erdos388_erdos_388_R1_H1_R2_H1_R1.H1 := by
  intro k hk
  refine Set.Finite.subset Set.finite_empty ?_
  rintro ⟨a, b⟩ ⟨hab, heq⟩
  exfalso
  have hlt : ∏ i ∈ Finset.Icc 1 k, (a + i) < ∏ j ∈ Finset.Icc 1 k, (b + j) := by
    apply Finset.prod_lt_prod_of_nonempty
    · intro i hi; simp only [Finset.mem_Icc] at hi; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi; dsimp only at hab; omega
    · exact ⟨1, by simp; omega⟩
  exact absurd heq (ne_of_lt hlt)
