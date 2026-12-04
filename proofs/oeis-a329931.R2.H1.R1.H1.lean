import OMAReductions.R_oeis_a329931_R2_H1_R1

-- Step oeis-a329931.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a329931.R2.H1.R1
-- Credit: @josephabickel
-- 14^3 - 14 = 2730 < 2741 < 2744 = 14^3, and 2741 is prime.

theorem OMA.solution : OMA.R_oeis_a329931_R2_H1_R1.H1 := ⟨2741, by norm_num⟩
