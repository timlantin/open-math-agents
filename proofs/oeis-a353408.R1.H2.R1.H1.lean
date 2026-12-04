import OMAReductions.R_oeis_a353408_R1_H2_R1

-- Step oeis-a353408.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a353408.R1.H2.R1
-- Credit: @josephabickel
-- The first terms are a(1..4) = 2, 7, 3, 11: each `sInf` is pinned with `IsLeast.csInf_eq`,
-- checking membership and ruling out every smaller candidate. So a(4) = 11.

open OMA.S_oeis_a353408

theorem OMA.solution : OMA.R_oeis_a353408_R1_H2_R1.H1 := by
  have e1 : next [2] = 7 := by
    unfold next
    refine IsLeast.csInf_eq ⟨⟨by norm_num, by decide, by simp [Nat.primeFactorsList_ofNat]⟩, ?_⟩
    rintro m ⟨hp, hm, hs⟩
    by_contra h
    push_neg at h
    interval_cases m <;> first
      | (norm_num at hp; done)
      | (simp at hm; done)
      | (simp [Nat.primeFactorsList_ofNat] at hs; done)
  have e2 : next [7, 2] = 3 := by
    unfold next
    refine IsLeast.csInf_eq ⟨⟨by norm_num, by decide, by simp [Nat.primeFactorsList_ofNat]⟩, ?_⟩
    rintro m ⟨hp, hm, hs⟩
    by_contra h
    push_neg at h
    interval_cases m <;> first
      | (norm_num at hp; done)
      | (simp at hm; done)
      | (simp [Nat.primeFactorsList_ofNat] at hs; done)
  have e3 : next [3, 7, 2] = 11 := by
    unfold next
    refine IsLeast.csInf_eq ⟨⟨by norm_num, by decide, by simp [Nat.primeFactorsList_ofNat]⟩, ?_⟩
    rintro m ⟨hp, hm, hs⟩
    by_contra h
    push_neg at h
    interval_cases m <;> first
      | (norm_num at hp; done)
      | (simp at hm; done)
      | (simp [Nat.primeFactorsList_ofNat] at hs; done)
  have t1 : terms 1 = [7, 2] := by
    show next [2] :: [2] = [7, 2]
    rw [e1]
  have t2 : terms 2 = [3, 7, 2] := by
    show next (terms 1) :: terms 1 = [3, 7, 2]
    rw [t1, e2]
  have t3 : terms 3 = [11, 3, 7, 2] := by
    show next (terms 2) :: terms 2 = [11, 3, 7, 2]
    rw [t2, e3]
  refine ⟨4, by norm_num, ?_⟩
  show (terms 3).headD 0 = 11
  rw [t3]
  rfl
