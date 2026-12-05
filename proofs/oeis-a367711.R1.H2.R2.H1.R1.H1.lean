import OMAReductions.R_oeis_a367711_R1_H2_R2_H1_R1

-- Credit: the reduction oeis-a367711.R1.H2.R2.H1.R1 is by @josephabickel.
-- The term-pinning certificate (`allowed` / `checked` / `checked_next` /
-- `table_succ` / `a_at`) is reused from the merged proof of
-- oeis-a367711.R1.H2.R2.H1 by @i-qedaudit.

/-!
# The first seven terms of OEIS A367711 exceed their indices

Each `sInf`-defined term is pinned by a kernel-checked certificate: the
candidate is admissible and every smaller number is not. This gives
a(1..7) = 2, 4, 6, 5, 10, 7, 14, each larger than its index.
-/

namespace A367711FirstSeven
open OMA.S_oeis_a367711

private theorem length_terms (k : ℕ) : (terms k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private theorem a_at (k : ℕ) : a (k+1) = (terms k).headD 0 := by
  have hk : k < (terms (k+1)).length := by rw [length_terms]; omega
  unfold a
  rw [if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, List.getD_reverse k hk, length_terms]
  have eq : k+1+1-1-k=1 := by omega
  rw [eq]
  change (next (terms k) :: terms k).getD 1 0 = (terms k).headD 0
  cases terms k <;> rfl

private def allowed (l : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (sopfr (l.headD 0)))

private def checked (l : List ℕ) (y : ℕ) : Bool :=
  allowed l y && (List.range y).all (fun z => !(allowed l z))

private theorem checked_next (l : List ℕ) (y : ℕ) (pass : checked l y = true) : next l = y := by
  let A := {z : ℕ | 0 < z ∧ z ∉ l ∧ 1 < Nat.gcd z (sopfr (l.headD 0))}
  obtain ⟨hy, smaller⟩ := Bool.and_eq_true_iff.mp pass
  have info : y ∈ A := of_decide_eq_true hy
  change sInf A = y
  apply le_antisymm (Nat.sInf_le info) (le_csInf ⟨y,info⟩ ?_)
  intro z hz
  by_contra! low
  have blocked := List.all_eq_true.mp smaller z (List.mem_range.mpr low)
  have yes : allowed l z = true := decide_eq_true hz
  simp [yes] at blocked

private theorem table_succ {n : ℕ} {l : List ℕ} (old : terms n = l) (y : ℕ)
    (pass : checked l y = true) : terms (n+1) = y::l := by
  rw [terms,old,checked_next l y pass]

private theorem row0 : terms 0 = [2] := rfl
private theorem row1 : terms 1 = [4, 2] :=
  table_succ row0 4 (by decide +kernel)
private theorem row2 : terms 2 = [6, 4, 2] :=
  table_succ row1 6 (by decide +kernel)
private theorem row3 : terms 3 = [5, 6, 4, 2] :=
  table_succ row2 5 (by decide +kernel)
private theorem row4 : terms 4 = [10, 5, 6, 4, 2] :=
  table_succ row3 10 (by decide +kernel)
private theorem row5 : terms 5 = [7, 10, 5, 6, 4, 2] :=
  table_succ row4 7 (by decide +kernel)
private theorem row6 : terms 6 = [14, 7, 10, 5, 6, 4, 2] :=
  table_succ row5 14 (by decide +kernel)

theorem initial_seven {n : ℕ} (positive : 1 ≤ n) (early : n < 8) : n < a n := by
  interval_cases n <;> simp [a_at, row0, row1, row2, row3, row4, row5, row6]

end A367711FirstSeven

theorem OMA.solution : OMA.R_oeis_a367711_R1_H2_R2_H1_R1.H1 :=
  fun _ => A367711FirstSeven.initial_seven
