import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R2

-- Credit: the reduction Erdos382.erdos_382.parts.ii.R1.H2.R2 is by @Alewawa.
-- The `small_divisor` certificate pattern follows the merged proof of
-- Erdos382.erdos_382.parts.ii.R1.H2.R1.H1 by @jaredwilder.

/-!
# Prime-factor certificate for the interval [p^2 - 17, p^2], p = 111084983

`111084983` is certified prime by `norm_num`. Each of the 18 integers in the
interval is written as an explicit product of factors, each at most `p`; any
prime dividing the product divides one factor and so is at most `p`.
-/

private lemma small_divisor {q m bound : ℕ} (hq : q.Prime) (hd : q ∣ m)
    (factors : List ℕ) (hfac : m = factors.prod)
    (hsmall : ∀ a ∈ factors, 0 < a ∧ a ≤ bound) : q ≤ bound := by
  rw [hfac] at hd
  obtain ⟨a, ha, hqa⟩ := (hq.prime.dvd_prod_iff).1 hd
  exact (Nat.le_of_dvd (hsmall a ha).1 hqa).trans (hsmall a ha).2

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2.H1 := by
  refine ⟨by norm_num, ?_⟩
  intro m hm q hq hqm
  have hmlo : 12339873448110272 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmhi : m ≤ 12339873448110289 := (Finset.mem_Icc.mp hm).2
  interval_cases m
  · exact small_divisor hq hqm [2,2,2,2,2,2,127,414503,3662683] (by norm_num) (by decide)
  · exact small_divisor hq hqm [3,13,17,53,131,1279,2095943] (by norm_num) (by decide)
  · exact small_divisor hq hqm [2,11,11,478063,106662119] (by norm_num) (by decide)
  · exact small_divisor hq hqm [5,5,101,5483,16843,52919] (by norm_num) (by decide)
  · exact small_divisor hq hqm [2,2,3,29,4387367,8082161] (by norm_num) (by decide)
  · exact small_divisor hq hqm [13451,298799,3070273] (by norm_num) (by decide)
  · exact small_divisor hq hqm [2,7,1451,9377,64781551] (by norm_num) (by decide)
  · exact small_divisor hq hqm [3,3,31,67,107,409,15084281] (by norm_num) (by decide)
  · exact small_divisor hq hqm [2,2,2,5,23,1549,1559,5554249] (by norm_num) (by decide)
  · exact small_divisor hq hqm [41,743,14489,27957583] (by norm_num) (by decide)
  · exact small_divisor hq hqm [2,3,59,277,22699,5543971] (by norm_num) (by decide)
  · exact small_divisor hq hqm [149,3268103,25341289] (by norm_num) (by decide)
  · exact small_divisor hq hqm [2,2,44332831,69586541] (by norm_num) (by decide)
  · exact small_divisor hq hqm [3,5,7,11,79,103,19609,66959] (by norm_num) (by decide)
  · exact small_divisor hq hqm [2,13,1187,21397,18686749] (by norm_num) (by decide)
  · exact small_divisor hq hqm [599,195127,105576319] (by norm_num) (by decide)
  · exact small_divisor hq hqm [2,2,2,2,3,3,19,97,199,7753,30137] (by norm_num) (by decide)
  · exact small_divisor hq hqm [111084983,111084983] (by norm_num) (by decide)
