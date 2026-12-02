import OMAReductions.R_oeis_a000961_R2_H2_R1
/- AI-assisted (Claude Code). Proves step H2 of joe-salamy-2's reduction
   oeis-a000961.R2.H2.R1: the integer Weierstrass inequality
   `prod r <= prod (r-1) + sum_r prod_{q != r} q` for factors `r >= 1`,
   by induction on the finite set. -/
open Finset in
theorem OMA.solution : OMA.R_oeis_a000961_R2_H2_R1.H2 := by
  have key : ∀ T : Finset ℕ, (∀ r ∈ T, 1 ≤ r) →
      (∏ r ∈ T, (r : ℤ)) ≤
        (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert x T hx ih =>
      intro h1
      have ih' := ih (fun r hr => h1 r (mem_insert_of_mem hr))
      have hx1 : (0 : ℤ) ≤ (x : ℤ) - 1 := by
        have : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast h1 x (mem_insert_self x T)
        linarith
      have hS0 : (0 : ℤ) ≤ ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) :=
        Finset.sum_nonneg (fun r _ => Finset.prod_nonneg (fun q _ => Int.natCast_nonneg q))
      have hS : (∑ r ∈ insert x T, ∏ q ∈ (insert x T).erase r, (q : ℤ)) =
          (∏ q ∈ T, (q : ℤ)) + (x : ℤ) * ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
        rw [Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro r hr
        have hne : x ≠ r := fun h => hx (h ▸ hr)
        rw [Finset.erase_insert_of_ne hne,
          Finset.prod_insert (fun h => hx (Finset.mem_of_mem_erase h))]
      rw [hS, Finset.prod_insert hx,
        Finset.prod_insert (f := fun r : ℕ => ((r : ℤ) - 1)) hx]
      nlinarith [mul_nonneg hx1 (sub_nonneg.mpr ih'), hS0]
  intro T _ hall
  exact key T (fun r hr => (hall r hr).1.one_le)
