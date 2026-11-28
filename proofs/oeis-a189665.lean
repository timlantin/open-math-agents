import OMAStatements.S_oeis_a189665

-- Problem: A189665 conjecture (Clark Kimberling, 2017): 2*a(n) = A284794(n) for n >= 1.
-- Upstream: statements/oeis-a189665.lean (declaration OMA.S_oeis_a189665.main)
-- Credit: @timlantin (AI-assisted: proof found and formalized with Claude Code)
--
-- Proof idea.  Index both fixed points from 0.  Write w for the fixed point of
-- 0 -> 010, 1 -> 001, so w(3j) = 0, w(3j+1) = 1 - w(j), w(3j+2) = w(j), and x for the fixed
-- point of 0 -> 01, 1 -> 0011.  The key fact is x = 0 c(w) for the coding c: 0 -> 10,
-- 1 -> 01, that is x(0) = 0, x(2m+1) = 1 - w(m), x(2m+2) = w(m).  It is proved by checking that
-- the right-hand side y is fixed by the morphism: the image of y(0..N-1) is y(0..L(N)-1), where
-- L(2k+1) = 6k+2 and L(2k+2) = 6k+6-2w(k), and the block y(L(N)..L(N+1)-1) is the image of the
-- letter y(N) by the recursion for w.  Given this, a descent 10 of x at the 1-based position
-- 2m happens exactly when the m-th letter of w is 0, and never at an odd position, because w
-- has no factor 11.  So the positions of -1 in the differences of x are the doubles of the
-- positions of 0 in w.

namespace OMA.P189665
open OMA.S_oeis_a189665

/-- The fixed point of `0 → 010, 1 → 001`, indexed from 0, by its recursion. -/
def w (n : ℕ) : ℕ :=
  if h : n % 3 = 0 then 0 else if n % 3 = 1 then 1 - w (n / 3) else w (n / 3)
decreasing_by all_goals omega

lemma w0 (j : ℕ) : w (3 * j) = 0 := by
  rw [w]; simp

lemma w1 (j : ℕ) : w (3 * j + 1) = 1 - w j := by
  rw [w]
  have h1 : (3 * j + 1) % 3 = 1 := by omega
  have h2 : (3 * j + 1) / 3 = j := by omega
  simp [h1, h2]

lemma w2 (j : ℕ) : w (3 * j + 2) = w j := by
  rw [w]
  have h1 : (3 * j + 2) % 3 = 2 := by omega
  have h2 : (3 * j + 2) / 3 = j := by omega
  simp [h1, h2]

lemma w_le (n : ℕ) : w n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨j, rfl | rfl | rfl⟩ : ∃ j, n = 3 * j ∨ n = 3 * j + 1 ∨ n = 3 * j + 2 :=
      ⟨n / 3, by omega⟩
    · rw [w0]; omega
    · rw [w1]; omega
    · rw [w2]; exact ih j (by omega)

lemma no11 (k : ℕ) : ¬ (w k = 1 ∧ w (k + 1) = 1) := by
  obtain ⟨j, rfl | rfl | rfl⟩ : ∃ j, k = 3 * j ∨ k = 3 * j + 1 ∨ k = 3 * j + 2 :=
    ⟨k / 3, by omega⟩
  · rw [w0]; omega
  · rw [w1, show 3 * j + 1 + 1 = 3 * j + 2 by ring, w2]; omega
  · rw [show 3 * j + 2 + 1 = 3 * (j + 1) by ring, w0]; omega

/-- The word `0 c(w)` with the coding `c : 0 → 10, 1 → 01`, indexed from 0. -/
def y (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n % 2 = 1 then 1 - w (n / 2) else w (n / 2 - 1)

lemma y_zero : y 0 = 0 := by simp [y]

lemma y_odd (m : ℕ) : y (2 * m + 1) = 1 - w m := by
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp [y, h1, h2]

lemma y_even (m : ℕ) : y (2 * m + 2) = w m := by
  have h1 : (2 * m + 2) % 2 = 0 := by omega
  simp [y, h1]

/-- Length of the image of the first `n` letters of `y` under `tau`. -/
def Ls (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n % 2 = 1 then 3 * n - 1 else 3 * n - 2 * w (n / 2 - 1)

lemma Ls_zero : Ls 0 = 0 := by simp [Ls]

lemma Ls_odd (m : ℕ) : Ls (2 * m + 1) = 6 * m + 2 := by
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  simp [Ls, h1]; omega

lemma Ls_even (m : ℕ) : Ls (2 * m + 2) = 6 * m + 6 - 2 * w m := by
  have h1 : (2 * m + 2) % 2 = 0 := by omega
  simp [Ls, h1]; omega

lemma flat_prefix (s : ℕ → List ℕ) (z : ℕ → ℕ) (L : ℕ → ℕ) (hL0 : L 0 = 0)
    (h : ∀ N, ∃ d, L (N + 1) = L N + d ∧
      s (z N) = (List.range d).map (fun j => z (L N + j))) :
    ∀ N, ((List.range N).map z).flatMap s = (List.range (L N)).map z := by
  intro N
  induction N with
  | zero => simp [hL0]
  | succ N ih =>
    obtain ⟨d, h1, h2⟩ := h N
    rw [List.range_succ, List.map_append, List.flatMap_append, ih, h1, List.range_add,
      List.map_append, List.map_map]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, h2]
    rfl

lemma iter_prefix (s : ℕ → List ℕ) (z : ℕ → ℕ) (L : ℕ → ℕ)
    (hflat : ∀ N, ((List.range N).map z).flatMap s = (List.range (L N)).map z)
    (hz0 : z 0 = 0) (hg : ∀ N, 1 ≤ N → N < L N) :
    ∀ m, ∃ N, m < N ∧ (fun l : List ℕ => l.flatMap s)^[m] [0] = (List.range N).map z := by
  intro m
  induction m with
  | zero => exact ⟨1, by omega, by simp [hz0]⟩
  | succ m ih =>
    obtain ⟨N, hN, e⟩ := ih
    refine ⟨L N, ?_, ?_⟩
    · have := hg N (by omega); omega
    · rw [Function.iterate_succ_apply', e, hflat]

lemma term (s : ℕ → List ℕ) (z : ℕ → ℕ) (L : ℕ → ℕ)
    (hflat : ∀ N, ((List.range N).map z).flatMap s = (List.range (L N)).map z)
    (hz0 : z 0 = 0) (hg : ∀ N, 1 ≤ N → N < L N) (i : ℕ) :
    ((fun l : List ℕ => l.flatMap s)^[i + 1] [0]).getD i 0 = z i := by
  obtain ⟨N, hN, e⟩ := iter_prefix s z L hflat hz0 hg (i + 1)
  have hi : i < N := by omega
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

lemma sigma_flat : ∀ N, ((List.range N).map w).flatMap sigma = (List.range (3 * N)).map w := by
  apply flat_prefix sigma w (fun N => 3 * N) rfl
  intro N
  refine ⟨3, by ring, ?_⟩
  have e0 := w0 N
  have e1 := w1 N
  have e2 := w2 N
  have hw := w_le N
  have hc : w N = 0 ∨ w N = 1 := by omega
  rcases hc with hc | hc <;> simp [List.range_succ, sigma, hc, e0, e1, e2]

lemma A189664_eq (i : ℕ) : A189664 (i + 1) = w i := by
  have := term sigma w (fun N => 3 * N) sigma_flat (w0 0) (fun N hN => by omega) i
  simpa [A189664, iterA] using this

lemma tau_flat : ∀ N, ((List.range N).map y).flatMap tau = (List.range (Ls N)).map y := by
  apply flat_prefix tau y Ls Ls_zero
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨2, by rw [Ls_zero]; exact Ls_odd 0, ?_⟩
    have e1 : y 1 = 1 := by
      have := y_odd 0
      rw [w0 0] at this
      simpa using this
    simp [List.range_succ, tau, y_zero, Ls_zero, e1]
  · obtain ⟨k, rfl | rfl⟩ : ∃ k, N = 2 * k + 1 ∨ N = 2 * k + 2 := ⟨(N - 1) / 2, by omega⟩
    · have hw := w_le k
      have a2 : y (6 * k + 2) = 0 := by
        rw [show 6 * k + 2 = 2 * (3 * k) + 2 by ring, y_even, w0]
      have a3 : y (6 * k + 3) = w k := by
        rw [show 6 * k + 3 = 2 * (3 * k + 1) + 1 by ring, y_odd, w1]; omega
      have a4 : y (6 * k + 4) = 1 - w k := by
        rw [show 6 * k + 4 = 2 * (3 * k + 1) + 2 by ring, y_even, w1]
      have a5 : y (6 * k + 5) = 1 - w k := by
        rw [show 6 * k + 5 = 2 * (3 * k + 2) + 1 by ring, y_odd, w2]
      have hc : w k = 0 ∨ w k = 1 := by omega
      rcases hc with hc | hc
      · refine ⟨4, ?_, ?_⟩
        · rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, Ls_even, Ls_odd, hc]; omega
        · rw [Ls_odd, y_odd, hc]
          simp [List.range_succ, tau, a2, a3, a4, a5, hc]
      · refine ⟨2, ?_, ?_⟩
        · rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, Ls_even, Ls_odd, hc]; omega
        · rw [Ls_odd, y_odd, hc]
          simp [List.range_succ, tau, a2, a3, hc]
    · have hw := w_le k
      have a4 : y (6 * k + 4) = 1 - w k := by
        rw [show 6 * k + 4 = 2 * (3 * k + 1) + 2 by ring, y_even, w1]
      have a5 : y (6 * k + 5) = 1 - w k := by
        rw [show 6 * k + 5 = 2 * (3 * k + 2) + 1 by ring, y_odd, w2]
      have a6 : y (6 * k + 6) = w k := by
        rw [show 6 * k + 6 = 2 * (3 * k + 2) + 2 by ring, y_even, w2]
      have a7 : y (6 * k + 7) = 1 := by
        rw [show 6 * k + 7 = 2 * (3 * (k + 1)) + 1 by ring, y_odd, w0]
      have hc : w k = 0 ∨ w k = 1 := by omega
      rcases hc with hc | hc
      · refine ⟨2, ?_, ?_⟩
        · rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring, Ls_even, Ls_odd, hc]; omega
        · rw [Ls_even, y_even, hc]
          simp [List.range_succ, tau, a6, a7, hc]
      · refine ⟨4, ?_, ?_⟩
        · rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring, Ls_even, Ls_odd, hc]; omega
        · rw [Ls_even, y_even, hc]
          simp [List.range_succ, tau, a4, a5, a6, a7, hc]

lemma Ls_grow (N : ℕ) (hN : 1 ≤ N) : N < Ls N := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, N = 2 * k + 1 ∨ N = 2 * k + 2 := ⟨(N - 1) / 2, by omega⟩
  · rw [Ls_odd]; omega
  · rw [Ls_even]; have := w_le k; omega

lemma A284775_eq (i : ℕ) : A284775 (i + 1) = y i := by
  have := term tau y Ls tau_flat y_zero Ls_grow i
  simpa [A284775, iterB] using this

lemma P_iff (m : ℕ) : (1 ≤ m + 1 ∧ A189664 (m + 1) = 0) ↔ w m = 0 := by
  rw [A189664_eq]; simp

lemma Q_even (m : ℕ) : (1 ≤ 2 * m + 2 ∧ A284793 (2 * m + 2) = -1) ↔ w m = 0 := by
  have hw := w_le m
  have e1 : A284775 (2 * m + 2 + 1) = w m := by rw [A284775_eq, y_even]
  have e2 : A284775 (2 * m + 2) = 1 - w m := by
    rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring, A284775_eq, y_odd]
  unfold A284793
  rw [e1, e2]
  have hc : w m = 0 ∨ w m = 1 := by omega
  rcases hc with hc | hc <;> simp [hc]

lemma Q_odd (m : ℕ) : ¬ (1 ≤ 2 * m + 1 ∧ A284793 (2 * m + 1) = -1) := by
  rintro ⟨-, h⟩
  unfold A284793 at h
  rw [show 2 * m + 1 + 1 = 2 * m + 1 + 1 from rfl, A284775_eq, A284775_eq, y_odd] at h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [y_zero, w0 0] at h
    simp at h
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, y_even] at h
    have h1 := w_le k
    have h2 := w_le (k + 1)
    have h3 := no11 k
    have hc : w (k + 1) = 0 ∨ w (k + 1) = 1 := by omega
    rcases hc with hc | hc
    · rw [hc] at h
      simp at h
      omega
    · have hk : w k = 0 := by omega
      rw [hc, hk] at h
      simp at h

end OMA.P189665

open OMA.S_oeis_a189665 OMA.P189665 in
theorem OMA.solution : type_of% @OMA.S_oeis_a189665.main := by
  classical
  intro n hn
  unfold a A284794
  set P : ℕ → Prop := fun p : ℕ => 1 ≤ p ∧ A189664 p = 0 with hP
  set Q : ℕ → Prop := fun p : ℕ => 1 ≤ p ∧ A284793 p = -1 with hQ
  have hPQ : ∀ m, Q (2 * m) ↔ P m := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hP, hQ]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [show 2 * (k + 1) = 2 * k + 2 by ring]
      exact (Q_even k).trans (P_iff k).symm
  have hQo : ∀ m, ¬ Q (2 * m + 1) := fun m => Q_odd m
  have hcount : ∀ m, Nat.count Q (2 * m) = Nat.count P m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.count_succ, Nat.count_succ,
        Nat.count_succ, ih, if_neg (hQo m)]
      by_cases hm : P m
      · rw [if_pos hm, if_pos ((hPQ m).2 hm)]
      · rw [if_neg hm, if_neg (fun hq => hm ((hPQ m).1 hq))]
  have hinf : (setOf P).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro b
    exact ⟨3 * b + 1, (P_iff (3 * b)).2 (w0 b), by omega⟩
  have hm : P (Nat.nth P (n - 1)) := Nat.nth_mem_of_infinite hinf (n - 1)
  have hc : Nat.count P (Nat.nth P (n - 1)) = n - 1 := Nat.count_nth_of_infinite hinf (n - 1)
  have hq : Q (2 * Nat.nth P (n - 1)) := (hPQ _).2 hm
  have := Nat.nth_count hq
  rw [hcount, hc] at this
  exact this.symm
