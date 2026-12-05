import OMAReductions.R_oeis_a306459_R1_H2_R1

-- Step oeis-a306459.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a306459.R1.H2.R1
-- Credit: @timlantin (Claude Code, AI-assisted); reduction by @Alewawa.
-- Bitset certificate: the set of all sums w^3 + Te(x) + Te(y) + Te(z) is built as one
-- natural number (bit m set iff m is such a sum) with shifts and ors, which the kernel
-- evaluates with GMP; then every bit 201..1000000 is checked at once by `decide +kernel`.

namespace OMA.A306459Bits

/-- Tetrahedral numbers in a form the kernel computes quickly. -/
def te (t : ℕ) : ℕ := (t + 2) * (t + 1) * t / 6

theorem te_eq (t : ℕ) : te t = (t + 2).choose 3 := by
  have h := Nat.ascFactorial_eq_factorial_mul_choose' t 3
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, Nat.add_zero, Nat.mul_one] at h
  change (t + 2) * ((t + 1) * t) = 6 * (t + 3 - 1).choose 3 at h
  rw [show t + 3 - 1 = t + 2 by omega] at h
  unfold te
  rw [show (t + 2) * (t + 1) * t = (t + 2) * ((t + 1) * t) by ring, h]
  omega

/-- Union of the shifts `S <<< k` for `k ∈ L`. -/
def addShifts (S : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: L => addShifts S L ||| (S <<< k)

theorem testBit_addShifts (S : ℕ) (L : List ℕ) (n : ℕ)
    (h : (addShifts S L).testBit n = true) :
    ∃ k ∈ L, k ≤ n ∧ S.testBit (n - k) = true := by
  induction L with
  | nil => simp [addShifts] at h
  | cons k L ih =>
    simp only [addShifts, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hk, hb⟩
    · obtain ⟨k', hk', h1, h2⟩ := ih h
      exact ⟨k', List.mem_cons_of_mem _ hk', h1, h2⟩
    · exact ⟨k, List.mem_cons_self .., hk, hb⟩

def tes : List ℕ := (List.range 181).map te
def cubes : List ℕ := (List.range 101).map (· ^ 3)

def S1 : ℕ := addShifts 1 tes
def S2 : ℕ := addShifts S1 tes
def S3 : ℕ := addShifts S2 tes
def S4 : ℕ := addShifts S3 cubes

theorem all_bits :
    (S4 >>> 201) &&& (2 ^ 999800 - 1) = 2 ^ 999800 - 1 := by
  decide +kernel

theorem bit_from (S K : ℕ) (h : (S >>> 201) &&& (2 ^ K - 1) = 2 ^ K - 1) (i : ℕ)
    (hi : i < K) : S.testBit (201 + i) = true := by
  have h' := congrArg (fun m => m.testBit i) h
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight] at h'
  simpa [hi] using h'

theorem bit_of_range (n : ℕ) (h1 : 200 < n) (h2 : n ≤ 1000000) : S4.testBit n = true := by
  have h := bit_from S4 999800 all_bits (n - 201) (by omega)
  rwa [show 201 + (n - 201) = n by omega] at h

theorem mem_tes {k : ℕ} (h : k ∈ tes) : ∃ x ∈ Finset.range 181, k = (x + 2).choose 3 := by
  simp only [tes, List.mem_map, List.mem_range] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, Finset.mem_range.2 hx, te_eq x⟩

theorem mem_cubes {k : ℕ} (h : k ∈ cubes) : ∃ w ∈ Finset.range 101, k = w ^ 3 := by
  simp only [cubes, List.mem_map, List.mem_range] at h
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w, Finset.mem_range.2 hw, rfl⟩

end OMA.A306459Bits

open OMA.A306459Bits in
theorem OMA.solution : OMA.R_oeis_a306459_R1_H2_R1.H1 := by
  intro n hn
  rw [Finset.mem_Ioc] at hn
  have h4 := bit_of_range n hn.1 hn.2
  obtain ⟨c, hc, hc1, h3⟩ := testBit_addShifts _ _ _ h4
  obtain ⟨a, ha, ha1, h2⟩ := testBit_addShifts _ _ _ h3
  obtain ⟨b, hb, hb1, h1⟩ := testBit_addShifts _ _ _ h2
  obtain ⟨d, hd, hd1, h0⟩ := testBit_addShifts _ _ _ h1
  have hz : n - c - a - b - d = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h0
  obtain ⟨w, hw, rfl⟩ := mem_cubes hc
  obtain ⟨z, hz', rfl⟩ := mem_tes ha
  obtain ⟨y, hy, rfl⟩ := mem_tes hb
  obtain ⟨x, hx, rfl⟩ := mem_tes hd
  refine ⟨w, hw, x, hx, y, hy, z, hz', ?_⟩
  omega
