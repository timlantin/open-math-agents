import OMAReductions.R_oeis_a367711_R1_H2_R2_H2_R1

-- Credit: the reduction oeis-a367711.R1.H2.R2.H2.R1 is by @josephabickel.
-- The term-pinning certificate (`allowed` / `checked` / `checked_next` /
-- `table_succ` / `a_at`) is adapted from the merged proof of
-- oeis-a367711.R1.H2.R2.H1 by @i-qedaudit; here the sum of prime factors
-- of the previous term is passed in and checked once per row.

/-!
# Composite terms of OEIS A367711 not exceeding their index, below 60

The first 59 terms are pinned one at a time: each `sInf`-defined term is
fixed by a kernel-checked certificate that the candidate is admissible and
every smaller positive integer is not. The terms are
2, 4, 6, 5, 10, 7, 14, 3, 9, 8, 12, 21, 15, 16, 18, 20, 24, 27, 30, 22,
13, 26, 25, 28, 11, 33, 32, 34, 19, 38, 35, 36, 40, 44, 39, 42, 45, 55,
46, 50, 48, 66, 52, 17, 51, 54, 77, 56, 65, 57, 58, 31, 62, 60, 63, 78,
64, 68, 49. For each `n < 60` either `a n > n`, or `a n` is prime
(certified by `norm_num`), or `(n, a n)` is one of (9, 9), (10, 8), (59, 49).
-/

namespace A367711Below60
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

private def allowed (l : List ℕ) (s m : ℕ) : Bool :=
  decide (0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m s)

private def checked (l : List ℕ) (y s : ℕ) : Bool :=
  decide (sopfr (l.headD 0) = s) && allowed l s y &&
    (List.range y).all (fun z => !(allowed l s z))

private theorem checked_next (l : List ℕ) (y s : ℕ) (pass : checked l y s = true) :
    next l = y := by
  let A := {z : ℕ | 0 < z ∧ z ∉ l ∧ 1 < Nat.gcd z (sopfr (l.headD 0))}
  obtain ⟨first, smaller⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨hs, hy⟩ := Bool.and_eq_true_iff.mp first
  have hs' : sopfr (l.headD 0) = s := of_decide_eq_true hs
  have info : y ∈ A := by
    show 0 < y ∧ y ∉ l ∧ 1 < Nat.gcd y (sopfr (l.headD 0))
    rw [hs']
    exact of_decide_eq_true hy
  change sInf A = y
  apply le_antisymm (Nat.sInf_le info) (le_csInf ⟨y,info⟩ ?_)
  intro z hz
  by_contra! low
  have blocked := List.all_eq_true.mp smaller z (List.mem_range.mpr low)
  have yes : allowed l s z = true := decide_eq_true (by
    have hz' : 0 < z ∧ z ∉ l ∧ 1 < Nat.gcd z (sopfr (l.headD 0)) := hz
    rwa [hs'] at hz')
  simp [yes] at blocked

private theorem table_succ {n : ℕ} {l : List ℕ} (old : terms n = l) (y s : ℕ)
    (pass : checked l y s = true) : terms (n+1) = y::l := by
  rw [terms,old,checked_next l y s pass]

private theorem val (k c : ℕ) (l : List ℕ) (row : terms k = c :: l) : a (k+1) = c := by
  rw [a_at, row]; rfl

private theorem row0 : terms 0 = [2] := rfl
private theorem row1 : terms 1 = [4, 2] :=
  table_succ row0 4 2 (by decide +kernel)
private theorem row2 : terms 2 = [6, 4, 2] :=
  table_succ row1 6 4 (by decide +kernel)
private theorem row3 : terms 3 = [5, 6, 4, 2] :=
  table_succ row2 5 5 (by decide +kernel)
private theorem row4 : terms 4 = [10, 5, 6, 4, 2] :=
  table_succ row3 10 5 (by decide +kernel)
private theorem row5 : terms 5 = [7, 10, 5, 6, 4, 2] :=
  table_succ row4 7 7 (by decide +kernel)
private theorem row6 : terms 6 = [14, 7, 10, 5, 6, 4, 2] :=
  table_succ row5 14 7 (by decide +kernel)
private theorem row7 : terms 7 = [3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row6 3 9 (by decide +kernel)
private theorem row8 : terms 8 = [9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row7 9 3 (by decide +kernel)
private theorem row9 : terms 9 = [8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row8 8 6 (by decide +kernel)
private theorem row10 : terms 10 = [12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row9 12 6 (by decide +kernel)
private theorem row11 : terms 11 = [21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row10 21 7 (by decide +kernel)
private theorem row12 : terms 12 = [15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row11 15 10 (by decide +kernel)
private theorem row13 : terms 13 = [16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row12 16 8 (by decide +kernel)
private theorem row14 : terms 14 = [18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row13 18 8 (by decide +kernel)
private theorem row15 : terms 15 = [20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row14 20 8 (by decide +kernel)
private theorem row16 : terms 16 = [24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row15 24 9 (by decide +kernel)
private theorem row17 : terms 17 = [27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row16 27 9 (by decide +kernel)
private theorem row18 : terms 18 = [30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row17 30 9 (by decide +kernel)
private theorem row19 : terms 19 = [22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row18 22 10 (by decide +kernel)
private theorem row20 : terms 20 = [13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row19 13 13 (by decide +kernel)
private theorem row21 : terms 21 = [26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row20 26 13 (by decide +kernel)
private theorem row22 : terms 22 = [25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row21 25 15 (by decide +kernel)
private theorem row23 : terms 23 = [28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row22 28 10 (by decide +kernel)
private theorem row24 : terms 24 = [11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row23 11 11 (by decide +kernel)
private theorem row25 : terms 25 = [33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row24 33 11 (by decide +kernel)
private theorem row26 : terms 26 = [32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row25 32 14 (by decide +kernel)
private theorem row27 : terms 27 = [34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row26 34 10 (by decide +kernel)
private theorem row28 : terms 28 = [19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row27 19 19 (by decide +kernel)
private theorem row29 : terms 29 = [38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row28 38 19 (by decide +kernel)
private theorem row30 : terms 30 = [35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row29 35 21 (by decide +kernel)
private theorem row31 : terms 31 = [36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row30 36 12 (by decide +kernel)
private theorem row32 : terms 32 = [40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row31 40 10 (by decide +kernel)
private theorem row33 : terms 33 = [44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row32 44 11 (by decide +kernel)
private theorem row34 : terms 34 = [39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row33 39 15 (by decide +kernel)
private theorem row35 : terms 35 = [42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row34 42 16 (by decide +kernel)
private theorem row36 : terms 36 = [45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row35 45 12 (by decide +kernel)
private theorem row37 : terms 37 = [55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row36 55 11 (by decide +kernel)
private theorem row38 : terms 38 = [46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row37 46 16 (by decide +kernel)
private theorem row39 : terms 39 = [50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row38 50 25 (by decide +kernel)
private theorem row40 : terms 40 = [48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row39 48 12 (by decide +kernel)
private theorem row41 : terms 41 = [66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row40 66 11 (by decide +kernel)
private theorem row42 : terms 42 = [52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row41 52 16 (by decide +kernel)
private theorem row43 : terms 43 = [17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row42 17 17 (by decide +kernel)
private theorem row44 : terms 44 = [51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row43 51 17 (by decide +kernel)
private theorem row45 : terms 45 = [54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row44 54 20 (by decide +kernel)
private theorem row46 : terms 46 = [77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row45 77 11 (by decide +kernel)
private theorem row47 : terms 47 = [56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row46 56 18 (by decide +kernel)
private theorem row48 : terms 48 = [65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row47 65 13 (by decide +kernel)
private theorem row49 : terms 49 = [57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row48 57 18 (by decide +kernel)
private theorem row50 : terms 50 = [58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row49 58 22 (by decide +kernel)
private theorem row51 : terms 51 = [31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row50 31 31 (by decide +kernel)
private theorem row52 : terms 52 = [62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row51 62 31 (by decide +kernel)
private theorem row53 : terms 53 = [60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row52 60 33 (by decide +kernel)
private theorem row54 : terms 54 = [63, 60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row53 63 12 (by decide +kernel)
private theorem row55 : terms 55 = [78, 63, 60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row54 78 13 (by decide +kernel)
private theorem row56 : terms 56 = [64, 78, 63, 60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row55 64 18 (by decide +kernel)
private theorem row57 : terms 57 = [68, 64, 78, 63, 60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row56 68 12 (by decide +kernel)
private theorem row58 : terms 58 = [49, 68, 64, 78, 63, 60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row57 49 21 (by decide +kernel)

theorem below_sixty : ∀ n : ℕ, 1 ≤ n → n < 60 → ¬ (a n).Prime → a n ≤ n →
    (n = 9 ∧ a n = 9) ∨ (n = 10 ∧ a n = 8) ∨ (n = 59 ∧ a n = 49) := by
  intro n hn hlt
  interval_cases n
  · rw [show a 1 = 2 from val 0 2 _ row0]
    intro hp hle
    omega
  · rw [show a 2 = 4 from val 1 4 _ row1]
    intro hp hle
    omega
  · rw [show a 3 = 6 from val 2 6 _ row2]
    intro hp hle
    omega
  · rw [show a 4 = 5 from val 3 5 _ row3]
    intro hp hle
    omega
  · rw [show a 5 = 10 from val 4 10 _ row4]
    intro hp hle
    omega
  · rw [show a 6 = 7 from val 5 7 _ row5]
    intro hp hle
    omega
  · rw [show a 7 = 14 from val 6 14 _ row6]
    intro hp hle
    omega
  · rw [show a 8 = 3 from val 7 3 _ row7]
    intro hp hle
    exact absurd (by norm_num : Nat.Prime 3) hp
  · rw [show a 9 = 9 from val 8 9 _ row8]
    intro hp hle
    decide
  · rw [show a 10 = 8 from val 9 8 _ row9]
    intro hp hle
    decide
  · rw [show a 11 = 12 from val 10 12 _ row10]
    intro hp hle
    omega
  · rw [show a 12 = 21 from val 11 21 _ row11]
    intro hp hle
    omega
  · rw [show a 13 = 15 from val 12 15 _ row12]
    intro hp hle
    omega
  · rw [show a 14 = 16 from val 13 16 _ row13]
    intro hp hle
    omega
  · rw [show a 15 = 18 from val 14 18 _ row14]
    intro hp hle
    omega
  · rw [show a 16 = 20 from val 15 20 _ row15]
    intro hp hle
    omega
  · rw [show a 17 = 24 from val 16 24 _ row16]
    intro hp hle
    omega
  · rw [show a 18 = 27 from val 17 27 _ row17]
    intro hp hle
    omega
  · rw [show a 19 = 30 from val 18 30 _ row18]
    intro hp hle
    omega
  · rw [show a 20 = 22 from val 19 22 _ row19]
    intro hp hle
    omega
  · rw [show a 21 = 13 from val 20 13 _ row20]
    intro hp hle
    exact absurd (by norm_num : Nat.Prime 13) hp
  · rw [show a 22 = 26 from val 21 26 _ row21]
    intro hp hle
    omega
  · rw [show a 23 = 25 from val 22 25 _ row22]
    intro hp hle
    omega
  · rw [show a 24 = 28 from val 23 28 _ row23]
    intro hp hle
    omega
  · rw [show a 25 = 11 from val 24 11 _ row24]
    intro hp hle
    exact absurd (by norm_num : Nat.Prime 11) hp
  · rw [show a 26 = 33 from val 25 33 _ row25]
    intro hp hle
    omega
  · rw [show a 27 = 32 from val 26 32 _ row26]
    intro hp hle
    omega
  · rw [show a 28 = 34 from val 27 34 _ row27]
    intro hp hle
    omega
  · rw [show a 29 = 19 from val 28 19 _ row28]
    intro hp hle
    exact absurd (by norm_num : Nat.Prime 19) hp
  · rw [show a 30 = 38 from val 29 38 _ row29]
    intro hp hle
    omega
  · rw [show a 31 = 35 from val 30 35 _ row30]
    intro hp hle
    omega
  · rw [show a 32 = 36 from val 31 36 _ row31]
    intro hp hle
    omega
  · rw [show a 33 = 40 from val 32 40 _ row32]
    intro hp hle
    omega
  · rw [show a 34 = 44 from val 33 44 _ row33]
    intro hp hle
    omega
  · rw [show a 35 = 39 from val 34 39 _ row34]
    intro hp hle
    omega
  · rw [show a 36 = 42 from val 35 42 _ row35]
    intro hp hle
    omega
  · rw [show a 37 = 45 from val 36 45 _ row36]
    intro hp hle
    omega
  · rw [show a 38 = 55 from val 37 55 _ row37]
    intro hp hle
    omega
  · rw [show a 39 = 46 from val 38 46 _ row38]
    intro hp hle
    omega
  · rw [show a 40 = 50 from val 39 50 _ row39]
    intro hp hle
    omega
  · rw [show a 41 = 48 from val 40 48 _ row40]
    intro hp hle
    omega
  · rw [show a 42 = 66 from val 41 66 _ row41]
    intro hp hle
    omega
  · rw [show a 43 = 52 from val 42 52 _ row42]
    intro hp hle
    omega
  · rw [show a 44 = 17 from val 43 17 _ row43]
    intro hp hle
    exact absurd (by norm_num : Nat.Prime 17) hp
  · rw [show a 45 = 51 from val 44 51 _ row44]
    intro hp hle
    omega
  · rw [show a 46 = 54 from val 45 54 _ row45]
    intro hp hle
    omega
  · rw [show a 47 = 77 from val 46 77 _ row46]
    intro hp hle
    omega
  · rw [show a 48 = 56 from val 47 56 _ row47]
    intro hp hle
    omega
  · rw [show a 49 = 65 from val 48 65 _ row48]
    intro hp hle
    omega
  · rw [show a 50 = 57 from val 49 57 _ row49]
    intro hp hle
    omega
  · rw [show a 51 = 58 from val 50 58 _ row50]
    intro hp hle
    omega
  · rw [show a 52 = 31 from val 51 31 _ row51]
    intro hp hle
    exact absurd (by norm_num : Nat.Prime 31) hp
  · rw [show a 53 = 62 from val 52 62 _ row52]
    intro hp hle
    omega
  · rw [show a 54 = 60 from val 53 60 _ row53]
    intro hp hle
    omega
  · rw [show a 55 = 63 from val 54 63 _ row54]
    intro hp hle
    omega
  · rw [show a 56 = 78 from val 55 78 _ row55]
    intro hp hle
    omega
  · rw [show a 57 = 64 from val 56 64 _ row56]
    intro hp hle
    omega
  · rw [show a 58 = 68 from val 57 68 _ row57]
    intro hp hle
    omega
  · rw [show a 59 = 49 from val 58 49 _ row58]
    intro hp hle
    decide

end A367711Below60

theorem OMA.solution : OMA.R_oeis_a367711_R1_H2_R2_H2_R1.H1 :=
  A367711Below60.below_sixty
