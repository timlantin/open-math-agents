import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2

/-! Proof of `CollatzConjecture.collatz_conjecture.R2.H2.R2.H1`.

The parity of the `i`-th iterate depends only on `n mod 2^(i+1)`, so the first `m ≤ 13`
parities of `n` agree with those of `n % 8192`. A kernel `decide` certificate then checks the
416 residues `n % 8192` with `n % 256` in the list. The certificate shape (`decide +kernel` over
residues with an existential `Fin` witness) follows the merged sibling proof
`CollatzConjecture.collatz_conjecture.R2.H2.R1.H1`. -/

open CollatzConjecture

namespace OMA.P_CollatzConjecture_collatz_conjecture_R2_H2_R2_H1

lemma step_modEq (k a b : ℕ) (h : a ≡ b [MOD 2 ^ (k + 1)]) :
    collatzStep a ≡ collatzStep b [MOD 2 ^ k] := by
  have h2 : a ≡ b [MOD 2] := Nat.ModEq.of_dvd (dvd_pow_self 2 (by omega)) h
  have hp : a % 2 = b % 2 := h2
  unfold collatzStep
  by_cases ha : Even a
  · have hb : Even b := by
      rw [Nat.even_iff] at ha ⊢; omega
    rw [if_pos ha, if_pos hb]
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    have e1 : (a' + a') / 2 = a' := by omega
    have e2 : (b' + b') / 2 = b' := by omega
    rw [e1, e2]
    have h' : 2 * a' ≡ 2 * b' [MOD 2 * 2 ^ k] := by
      rw [show 2 * a' = a' + a' by ring, show 2 * b' = b' + b' by ring,
        show 2 * 2 ^ k = 2 ^ (k + 1) by ring]
      exact h
    exact Nat.ModEq.mul_left_cancel' (by norm_num) h'
  · have hb : ¬ Even b := by
      rw [Nat.not_even_iff] at ha ⊢; omega
    rw [if_neg ha, if_neg hb]
    have h3 : 3 * a + 1 ≡ 3 * b + 1 [MOD 2 ^ (k + 1)] := (h.mul_left 3).add_right 1
    exact Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega)) h3

lemma iter_modEq (i : ℕ) : ∀ (k a b : ℕ), a ≡ b [MOD 2 ^ (k + i)] →
    collatzStep^[i] a ≡ collatzStep^[i] b [MOD 2 ^ k] := by
  induction i with
  | zero => intro k a b h; simpa using h
  | succ i ih =>
    intro k a b h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    apply ih
    apply step_modEq
    rw [show k + i + 1 = k + (i + 1) by ring]
    exact h

lemma parity_eq {n s m i : ℕ} (h : n ≡ s [MOD 2 ^ m]) (hi : i < m) :
    collatzStep^[i] n % 2 = collatzStep^[i] s % 2 := by
  have h' : n ≡ s [MOD 2 ^ (1 + i)] := Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega)) h
  have := iter_modEq i 1 n s h'
  rw [pow_one] at this
  exact this

end OMA.P_CollatzConjecture_collatz_conjecture_R2_H2_R2_H1

open OMA.P_CollatzConjecture_collatz_conjecture_R2_H2_R2_H1 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2.H1 := by
  intro n hn
  have cert : ∀ q : Fin 32,
      ∀ r ∈ ([7, 15, 39, 59, 79, 95, 123, 135, 143, 175, 187, 199, 219] : List ℕ),
      ∃ m : Fin 14, 1 ≤ m.val ∧
        27 * m.val ≤ 44 * ((Finset.range m.val).filter
          (fun i => collatzStep^[i] (256 * q.val + r) % 2 = 0)).card := by
    decide +kernel
  let q : Fin 32 := ⟨n % 8192 / 256, by omega⟩
  have hs : 256 * q.val + n % 256 = n % 8192 := by dsimp [q]; omega
  obtain ⟨m, hm1, hm⟩ := cert q (n % 256) hn
  rw [hs] at hm
  refine ⟨m.val, hm1, by have := m.isLt; omega, ?_⟩
  have hmod : n ≡ n % 8192 [MOD 2 ^ 13] := by
    rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]
    exact (Nat.mod_modEq n 8192).symm
  have hcard : (Finset.range m.val).filter (fun i => collatzStep^[i] n % 2 = 0) =
      (Finset.range m.val).filter (fun i => collatzStep^[i] (n % 8192) % 2 = 0) := by
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    have := m.isLt
    rw [parity_eq hmod (by omega)]
  rw [hcard]
  exact hm
