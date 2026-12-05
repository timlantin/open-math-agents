import OMAReductions.R_oeis_a131617_R1_H2_R2

-- Step oeis-a131617.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a131617.R1.H2.R2
-- Credit: @timlantin (AI-assisted: Claude Code, claude-opus-5-5)
-- H1 := ∀ k : ℕ, 10 ^ 9 < k → k ≤ 10 ^ 9 + 10 ^ 6 → 5 ∈ Nat.digits 10 (3 ^ k % 10 ^ 146)

/-! Certified computation (no `native_decide`).

* `pmod b m f e` is a fuel-bounded binary modular power; `pmod_eq` shows it equals `b ^ e % m`
  whenever `e < 2 ^ f`.
* `has5 f x` scans the base-10 digits of `x` from the low end and returns `true` on a digit 5;
  `has5_sound` links it to `Nat.digits`.
* `check n x` runs `x ↦ 3 * x % 10 ^ 146` for `n` steps, requiring `has5` at each step;
  `check_sound` turns `check n (3 ^ k % M) = true` into the digit statement for `k, …, k + n - 1`.
* The exponents `10 ^ 9 + 1, …, 10 ^ 9 + 10 ^ 6` are split into 100 chunks of `10 ^ 4`, each
  certified by `decide +kernel` from a kernel-computed starting residue `pmod 3 M 31 _`. -/

namespace OMA.A131617_R1_H2_R2_H1

def M : ℕ := 10 ^ 146

def S : ℕ := 10 ^ 9 + 1

def C : ℕ := 10000

def has5 (f : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => false) (fun _ ih x => !(Nat.beq x 0) && (Nat.beq (x % 10) 5 || ih (x / 10))) f

def pmod (b m f : ℕ) : ℕ → ℕ :=
  Nat.rec (fun _ => 1 % m)
    (fun _ ih e => bif e % 2 == 0 then ih (e / 2) * ih (e / 2) % m
      else ih (e / 2) * ih (e / 2) % m * b % m) f

def check (n : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => true) (fun _ ih x => has5 147 x && ih (3 * x % M)) n

theorem has5_sound : ∀ f x, has5 f x = true → 5 ∈ Nat.digits 10 x := by
  intro f
  induction f with
  | zero => intro x h; simp [has5] at h
  | succ f ih =>
    intro x h
    have hu : has5 (f + 1) x =
        (!(Nat.beq x 0) && (Nat.beq (x % 10) 5 || has5 f (x / 10))) := rfl
    rw [hu, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h0, h1⟩ := h
    have hx : x ≠ 0 := by
      intro e; subst e; exact absurd h0 (by decide)
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hx)]
    rcases h1 with h | h
    · exact (Nat.eq_of_beq_eq_true h) ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ h)

theorem pmod_eq (b m : ℕ) : ∀ f e, e < 2 ^ f → pmod b m f e = b ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; simp at he; subst he; simp [pmod]
  | succ f ih =>
    intro e he
    have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    have hh : pmod b m f (e / 2) * pmod b m f (e / 2) % m = b ^ (e / 2 + e / 2) % m := by
      rw [ih _ h2, ← Nat.mul_mod, ← pow_add]
    simp only [pmod, Bool.cond_eq_ite, beq_iff_eq] at hh ⊢
    split_ifs with hp
    · rw [hh]; congr 1; congr 1; omega
    · rw [hh, Nat.mod_mul_mod, ← pow_succ]; congr 2; omega

theorem check_sound : ∀ n k, check n (3 ^ k % M) = true →
    ∀ j < n, 5 ∈ Nat.digits 10 (3 ^ (k + j) % M) := by
  intro n
  induction n with
  | zero => intro k _ j hj; omega
  | succ n ih =>
    intro k h j hj
    have h' : has5 147 (3 ^ k % M) = true ∧ check n (3 * (3 ^ k % M) % M) = true := by
      simpa [check] using h
    have e : 3 * (3 ^ k % M) % M = 3 ^ (k + 1) % M := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ, mul_comm]
    rw [e] at h'
    rcases j with _ | j
    · simpa using has5_sound _ _ h'.1
    · have := ih (k + 1) h'.2 j (by omega)
      rwa [show k + 1 + j = k + (j + 1) by omega] at this

/-- Chunk `i` of the range passes the checker. -/
abbrev ok (i : ℕ) : Prop := check C (pmod 3 M 31 (S + i * C)) = true

set_option maxRecDepth 100000 in
theorem c0 : ok 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c1 : ok 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2 : ok 2 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3 : ok 3 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4 : ok 4 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5 : ok 5 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6 : ok 6 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7 : ok 7 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8 : ok 8 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9 : ok 9 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c10 : ok 10 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c11 : ok 11 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c12 : ok 12 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c13 : ok 13 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c14 : ok 14 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c15 : ok 15 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c16 : ok 16 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c17 : ok 17 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c18 : ok 18 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c19 : ok 19 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c20 : ok 20 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c21 : ok 21 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c22 : ok 22 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c23 : ok 23 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c24 : ok 24 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c25 : ok 25 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c26 : ok 26 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c27 : ok 27 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c28 : ok 28 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c29 : ok 29 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c30 : ok 30 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c31 : ok 31 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c32 : ok 32 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c33 : ok 33 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c34 : ok 34 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c35 : ok 35 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c36 : ok 36 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c37 : ok 37 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c38 : ok 38 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c39 : ok 39 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c40 : ok 40 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c41 : ok 41 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c42 : ok 42 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c43 : ok 43 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c44 : ok 44 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c45 : ok 45 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c46 : ok 46 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c47 : ok 47 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c48 : ok 48 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c49 : ok 49 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c50 : ok 50 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c51 : ok 51 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c52 : ok 52 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c53 : ok 53 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c54 : ok 54 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c55 : ok 55 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c56 : ok 56 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c57 : ok 57 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c58 : ok 58 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c59 : ok 59 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c60 : ok 60 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c61 : ok 61 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c62 : ok 62 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c63 : ok 63 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c64 : ok 64 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c65 : ok 65 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c66 : ok 66 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c67 : ok 67 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c68 : ok 68 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c69 : ok 69 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c70 : ok 70 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c71 : ok 71 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c72 : ok 72 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c73 : ok 73 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c74 : ok 74 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c75 : ok 75 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c76 : ok 76 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c77 : ok 77 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c78 : ok 78 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c79 : ok 79 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c80 : ok 80 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c81 : ok 81 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c82 : ok 82 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c83 : ok 83 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c84 : ok 84 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c85 : ok 85 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c86 : ok 86 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c87 : ok 87 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c88 : ok 88 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c89 : ok 89 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c90 : ok 90 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c91 : ok 91 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c92 : ok 92 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c93 : ok 93 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c94 : ok 94 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c95 : ok 95 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c96 : ok 96 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c97 : ok 97 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c98 : ok 98 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c99 : ok 99 := by decide +kernel

theorem all_ok : ∀ i < 100, ok i := by
  intro i hi
  interval_cases i
  exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64, c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79, c80, c81, c82, c83, c84, c85, c86, c87, c88, c89, c90, c91, c92, c93, c94, c95, c96, c97, c98, c99]

end OMA.A131617_R1_H2_R2_H1

open OMA.A131617_R1_H2_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a131617_R1_H2_R2.H1 := by
  intro k h1 h2
  have h1' : 1000000000 < k := by norm_num at h1; exact h1
  have h2' : k ≤ 1001000000 := by norm_num at h2; exact h2
  have hS : S = 1000000001 := by norm_num [S]
  have hC : C = 10000 := rfl
  have h31 : (2 : ℕ) ^ 31 = 2147483648 := by norm_num
  obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, i < 100 ∧ j < C ∧ k = S + i * C + j :=
    ⟨(k - S) / C, (k - S) % C, by rw [hS, hC]; omega, by rw [hC]; omega,
      by rw [hS, hC]; omega⟩
  have h := all_ok i hi
  rw [ok, pmod_eq 3 M 31 _ (by rw [hS, hC, h31]; omega)] at h
  exact check_sound C _ h j hj
