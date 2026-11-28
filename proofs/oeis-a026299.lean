import OMAStatements.S_oeis_a026299

-- Problem: A026299: row sums of the triangle A026268; Mathar's conjectured recurrence
--   (n+2)*a(n) + (-3*n-4)*a(n-1) + (-n+2)*a(n-2) + 3*(n-4)*a(n-3) = 0   (n >= 4)
-- Upstream: statements/oeis-a026299.lean (declaration OMA.S_oeis_a026299.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- Proof sketch. Let t(n,k) be the centred trinomial coefficients (coefficient of x^k in
-- (1/x + 1 + x)^n), defined by t(n+1,k) = t(n,k-1) + t(n,k) + t(n,k+1). They are symmetric in k,
-- vanish for k > n, and satisfy (n+k+1) t(n,k+1) + k t(n,k) - (n-k+1) t(n,k-1) = 0 (induction on n).
-- Writing h = n+3-k, row n+3 of the triangle is a Motzkin-type walk count from the start row
-- (2,2,2,1), so by reflection T(n+3,k) = G(n,h) with
--   G(n,h) = 2(t(n,h)-t(n,h+2)) + 2(t(n,h-1)-t(n,h+3)) + 2(t(n,h-2)-t(n,h+4)) + (t(n,h-3)-t(n,h+5)).
-- G telescopes in h, so the row sum is F(n) = 7t(n,0) + 12t(n,1) + 8t(n,2) + 4t(n,3) + t(n,4) = a(n+2).
-- The k-recurrence reduces F(n) to t(n,0), t(n,1), which obey a first-order 2x2 system in n, and the
-- conjectured recurrence becomes a polynomial identity (an explicit linear combination).

namespace OMA.P026299
open OMA.S_oeis_a026299

def t : ℕ → ℤ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => t n (k - 1) + t n k + t n (k + 1)

theorem t_succ (n : ℕ) (k : ℤ) : t (n + 1) k = t n (k - 1) + t n k + t n (k + 1) := by
  rw [t]

theorem t_neg (n : ℕ) : ∀ k : ℤ, t n (-k) = t n k := by
  induction n with
  | zero => intro k; simp [t]
  | succ n ih =>
    intro k
    rw [t_succ, t_succ]
    have h1 : -k - 1 = -(k + 1) := by ring
    have h2 : -k + 1 = -(k - 1) := by ring
    rw [h1, h2, ih, ih, ih]; ring

theorem t_big (n : ℕ) : ∀ k : ℤ, (n : ℤ) < k → t n k = 0 := by
  induction n with
  | zero =>
    intro k hk
    have h : k ≠ 0 := by push_cast at hk; omega
    simp [t, h]
  | succ n ih =>
    intro k hk
    push_cast at hk
    rw [t_succ, ih _ (by omega), ih _ (by omega), ih _ (by omega)]; simp

theorem t_B (n : ℕ) : ∀ k : ℤ,
    ((n : ℤ) + k + 1) * t n (k + 1) + k * t n k - ((n : ℤ) - k + 1) * t n (k - 1) = 0 := by
  induction n with
  | zero =>
    intro k
    simp only [t]
    by_cases h1 : k = 0
    · subst h1; simp
    by_cases h2 : k = 1
    · subst h2; simp
    by_cases h3 : k = -1
    · subst h3; simp
    have h4 : k + 1 ≠ 0 := by omega
    have h5 : k - 1 ≠ 0 := by omega
    simp [h1, h4, h5]
  | succ n ih =>
    intro k
    have a1 := ih (k - 1)
    have a2 := ih k
    have a3 := ih (k + 1)
    have e1 : k - 1 + 1 = k := by ring
    have e2 : k + 1 - 1 = k := by ring
    rw [e1] at a1
    rw [e2] at a3
    simp only [t_succ, e1, e2]
    push_cast
    linear_combination a1 + a2 + a3

def G (n : ℕ) (h : ℤ) : ℤ :=
  2 * (t n h - t n (h + 2)) + 2 * (t n (h - 1) - t n (h + 3))
    + 2 * (t n (h - 2) - t n (h + 4)) + (t n (h - 3) - t n (h + 5))

def W (n : ℕ) (x : ℤ) : ℤ :=
  2 * (t n x + t n (x + 1))
    + 2 * (t n (x - 1) + t n x + t n (x + 1) + t n (x + 2))
    + 2 * (t n (x - 2) + t n (x - 1) + t n x + t n (x + 1) + t n (x + 2) + t n (x + 3))
    + (t n (x - 3) + t n (x - 2) + t n (x - 1) + t n x + t n (x + 1) + t n (x + 2)
        + t n (x + 3) + t n (x + 4))

def F (n : ℕ) : ℤ := 7 * t n 0 + 12 * t n 1 + 8 * t n 2 + 4 * t n 3 + t n 4

theorem G_succ (n : ℕ) (h : ℤ) : G (n + 1) h = G n (h - 1) + G n h + G n (h + 1) := by
  simp only [G, t_succ]
  ring_nf

theorem G_neg_one (n : ℕ) : G n (-1) = 0 := by
  have h1 := t_neg n 1
  have h2 := t_neg n 2
  have h3 := t_neg n 3
  have h4 := t_neg n 4
  simp only [G]
  norm_num
  linear_combination 2 * h1 + 2 * h2 + 2 * h3 + h4

theorem G_big (n : ℕ) (h : ℤ) (hh : (n : ℤ) + 3 < h) : G n h = 0 := by
  simp only [G]
  rw [t_big n h (by omega), t_big n (h + 2) (by omega), t_big n (h - 1) (by omega),
    t_big n (h + 3) (by omega), t_big n (h - 2) (by omega), t_big n (h + 4) (by omega),
    t_big n (h - 3) (by omega), t_big n (h + 5) (by omega)]
  norm_num

theorem W_big (n : ℕ) (x : ℤ) (hx : (n : ℤ) + 3 < x) : W n x = 0 := by
  simp only [W]
  rw [t_big n x (by omega), t_big n (x + 1) (by omega), t_big n (x - 1) (by omega),
    t_big n (x + 2) (by omega), t_big n (x - 2) (by omega), t_big n (x + 3) (by omega),
    t_big n (x - 3) (by omega), t_big n (x + 4) (by omega)]
  norm_num

theorem G_W (n : ℕ) (x : ℤ) : G n x = W n x - W n (x + 1) := by
  simp only [G, W]
  ring_nf

theorem W_zero (n : ℕ) : W n 0 = F n := by
  have h1 := t_neg n 1
  have h2 := t_neg n 2
  have h3 := t_neg n 3
  simp only [W, F]
  norm_num
  linear_combination 5 * h1 + 3 * h2 + h3

theorem sumG (n : ℕ) : ∀ H : ℕ, ∑ h ∈ Finset.range H, G n (h : ℤ) = F n - W n (H : ℤ) := by
  intro H
  induction H with
  | zero => simp [W_zero]
  | succ H ih =>
    rw [Finset.sum_range_succ, ih, G_W]
    push_cast
    ring

theorem T_zero (m : ℕ) : T (m + 3) 0 = 1 := by
  cases m <;> simp [T]

theorem T_one (m : ℕ) : T (m + 3) 1 = m + 2 := by
  cases m <;> simp [T]

theorem T_eq (n : ℕ) : ∀ (k : ℕ) (h : ℤ), (k : ℤ) + h = (n : ℤ) + 3 → 0 ≤ h →
    (T (n + 3) k : ℤ) = G n h := by
  induction n with
  | zero =>
    intro k h hk hh
    have hk3 : k ≤ 3 := by push_cast at hk; omega
    interval_cases k
    · have : h = 3 := by push_cast at hk; omega
      subst this; simp [T, G, t]
    · have : h = 2 := by push_cast at hk; omega
      subst this; simp [T, G, t]
    · have : h = 1 := by push_cast at hk; omega
      subst this; simp [T, G, t]
    · have : h = 0 := by push_cast at hk; omega
      subst this; simp [T, G, t]
  | succ n ih =>
    intro k h hk hh
    push_cast at hk
    rw [G_succ]
    rcases k with _ | _ | k
    · have hh' : h = (n : ℤ) + 4 := by push_cast at hk; omega
      subst hh'
      have i0 := ih 0 ((n : ℤ) + 3) (by push_cast; ring) (by omega)
      have e : (n : ℤ) + 4 - 1 = (n : ℤ) + 3 := by ring
      rw [e, ← i0, G_big n _ (by omega), G_big n _ (by omega), T_zero, T_zero]
      simp
    · have hh' : h = (n : ℤ) + 3 := by push_cast at hk; omega
      subst hh'
      have i0 := ih 0 ((n : ℤ) + 3) (by push_cast; ring) (by omega)
      have i1 := ih 1 ((n : ℤ) + 2) (by push_cast; ring) (by omega)
      have e : (n : ℤ) + 3 - 1 = (n : ℤ) + 2 := by ring
      rw [e, ← i0, ← i1, G_big n _ (by omega), T_zero, T_one, T_one]
      push_cast
      ring
    · push_cast at hk
      by_cases hkn : k + 2 = n + 4
      · have hh' : h = 0 := by omega
        subst hh'
        have hT : T (n + 1 + 3) (k + 2) = T (n + 3) k + T (n + 3) (k + 1) := by
          rw [T, if_pos hkn]
        have i0 := ih k 1 (by omega) (by omega)
        have i1 := ih (k + 1) 0 (by push_cast; omega) (by omega)
        have e1 : (0 : ℤ) - 1 = -1 := by norm_num
        have e2 : (0 : ℤ) + 1 = 1 := by norm_num
        rw [e1, e2, G_neg_one, ← i0, ← i1, hT]
        push_cast
        ring
      · have hT : T (n + 1 + 3) (k + 2)
            = T (n + 3) k + T (n + 3) (k + 1) + T (n + 3) (k + 2) := by
          rw [T, if_neg hkn]
        have i0 := ih k (h + 1) (by omega) (by omega)
        have i1 := ih (k + 1) h (by push_cast; omega) (by omega)
        have i2 := ih (k + 2) (h - 1) (by push_cast; omega) (by omega)
        rw [← i0, ← i1, ← i2, hT]
        push_cast
        ring

theorem rowsum (n : ℕ) : ∑ k ∈ Finset.range (n + 4), (T (n + 3) k : ℤ) = F n := by
  have h1 : ∑ k ∈ Finset.range (n + 4), (T (n + 3) k : ℤ)
      = ∑ k ∈ Finset.range (n + 4), G n ((n + 4 - 1 - k : ℕ) : ℤ) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    apply T_eq n k _ _ (by omega)
    omega
  rw [h1, Finset.sum_range_reflect (fun j => G n (j : ℤ)) (n + 4), sumG, W_big n _ (by push_cast; omega)]
  ring

theorem a_eq (n : ℕ) : (a (n + 2) : ℤ) = F n := by
  have h : a (n + 2) = ∑ k ∈ Finset.range (n + 4), T (n + 3) k := by
    simp only [a]
    rw [if_neg (by omega)]
  rw [h, ← rowsum n]
  push_cast
  rfl

theorem tP (n : ℕ) : t (n + 1) 0 = t n 0 + 2 * t n 1 := by
  have h := t_neg n 1
  have hs := t_succ n 0
  norm_num at hs
  linear_combination hs + h

theorem tB1 (n : ℕ) (x : ℤ) (hx : x = n) : (x + 2) * t n 2 + t n 1 - x * t n 0 = 0 := by
  subst hx
  have h := t_B n 1
  norm_num at h
  linear_combination h

theorem tB2 (n : ℕ) (x : ℤ) (hx : x = n) : (x + 3) * t n 3 + 2 * t n 2 - (x - 1) * t n 1 = 0 := by
  subst hx
  have h := t_B n 2
  norm_num at h
  linear_combination h

theorem tB3 (n : ℕ) (x : ℤ) (hx : x = n) : (x + 4) * t n 4 + 3 * t n 3 - (x - 2) * t n 2 = 0 := by
  subst hx
  have h := t_B n 3
  norm_num at h
  linear_combination h

theorem tQ (n : ℕ) (x : ℤ) (hx : x = n) :
    (x + 2) * t (n + 1) 1 = (x + 1) * (2 * t n 0 + t n 1) := by
  have hs := t_succ n 1
  norm_num at hs
  linear_combination (x + 2) * hs + tB1 n x hx

theorem tF (n : ℕ) (x : ℤ) (hx : x = n) :
    (x + 2) * (x + 3) * (x + 4) * F n
      = 2 * (8 * x ^ 3 + 56 * x ^ 2 + 123 * x + 84) * t n 0
        + 2 * (4 * x + 9) * (2 * x ^ 2 + 10 * x + 11) * t n 1 := by
  simp only [F]
  linear_combination (9 * x ^ 2 + 49 * x + 64) * tB1 n x hx
    + (x + 2) * (4 * x + 13) * tB2 n x hx + (x + 2) * (x + 3) * tB3 n x hx

theorem key (N : ℕ) :
    ((N : ℤ) + 7) * F (N + 3) - (3 * (N : ℤ) + 19) * F (N + 2) - ((N : ℤ) + 3) * F (N + 1)
      + 3 * ((N : ℤ) + 1) * F N = 0 := by
  have hF0 := tF N (N : ℤ) rfl
  have hF1 := tF (N + 1) ((N : ℤ) + 1) (by push_cast; ring)
  have hF2 := tF (N + 2) ((N : ℤ) + 2) (by push_cast; ring)
  have hF3 := tF (N + 3) ((N : ℤ) + 3) (by push_cast; ring)
  have hP0 : t (N + 1) 0 = t N 0 + 2 * t N 1 := tP N
  have hP1 : t (N + 2) 0 = t (N + 1) 0 + 2 * t (N + 1) 1 := tP (N + 1)
  have hP2 : t (N + 3) 0 = t (N + 2) 0 + 2 * t (N + 2) 1 := tP (N + 2)
  have hQ0 : ((N : ℤ) + 2) * t (N + 1) 1 = ((N : ℤ) + 1) * (2 * t N 0 + t N 1) := tQ N (N : ℤ) rfl
  have hQ1 : ((N : ℤ) + 1 + 2) * t (N + 2) 1
      = ((N : ℤ) + 1 + 1) * (2 * t (N + 1) 0 + t (N + 1) 1) :=
    tQ (N + 1) ((N : ℤ) + 1) (by push_cast; ring)
  have hQ2 : ((N : ℤ) + 2 + 2) * t (N + 3) 1
      = ((N : ℤ) + 2 + 1) * (2 * t (N + 2) 0 + t (N + 2) 1) :=
    tQ (N + 2) ((N : ℤ) + 2) (by push_cast; ring)
  have hD : ((N : ℤ) + 2) * ((N : ℤ) + 3) * ((N : ℤ) + 4) * ((N : ℤ) + 5) * ((N : ℤ) + 6) ≠ 0 := by
    positivity
  refine (mul_eq_zero.mp ?_).resolve_left hD
  linear_combination (3*((N:ℤ) + 1)*((N:ℤ) + 5)*((N:ℤ) + 6)) * hF0 + (-((N:ℤ) + 2)*((N:ℤ) + 3)*((N:ℤ) + 6)) * hF1 + (-((N:ℤ) + 2)*((N:ℤ) + 3)*(3*(N:ℤ) + 19)) * hF2 + (((N:ℤ) + 2)*((N:ℤ) + 3)*((N:ℤ) + 4)) * hF3 + (-2*((N:ℤ) + 1)*((N:ℤ) + 2)*((N:ℤ) + 5)*((N:ℤ) + 6)*(8*(N:ℤ)^2 + 44*(N:ℤ) + 57)) * hP0 + (4*((N:ℤ) + 2)*((N:ℤ) + 3)*((N:ℤ) + 6)*(2*(N:ℤ)^2 + 17*(N:ℤ) + 32)) * hP1 + (2*((N:ℤ) + 2)*((N:ℤ) + 3)*((N:ℤ) + 4)*(8*(N:ℤ)^3 + 128*(N:ℤ)^2 + 675*(N:ℤ) + 1173)) * hP2 + (-2*((N:ℤ) + 5)*((N:ℤ) + 6)*(8*(N:ℤ)^3 + 54*(N:ℤ)^2 + 112*(N:ℤ) + 69)) * hQ0 + (4*((N:ℤ) + 2)*((N:ℤ) + 6)^2*(2*(N:ℤ) + 7)) * hQ1 + (2*((N:ℤ) + 2)*((N:ℤ) + 3)*(4*(N:ℤ) + 21)*(2*(N:ℤ)^2 + 22*(N:ℤ) + 59)) * hQ2

end OMA.P026299

theorem OMA.solution : type_of% @OMA.S_oeis_a026299.main := by
  intro n hn
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · have h4 : n = 4 := by omega
    subst h4
    decide
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
    have h3 : (OMA.S_oeis_a026299.a (N + 5) : ℤ) = OMA.P026299.F (N + 3) := OMA.P026299.a_eq (N + 3)
    have h2 : (OMA.S_oeis_a026299.a (N + 4) : ℤ) = OMA.P026299.F (N + 2) := OMA.P026299.a_eq (N + 2)
    have h1 : (OMA.S_oeis_a026299.a (N + 3) : ℤ) = OMA.P026299.F (N + 1) := OMA.P026299.a_eq (N + 1)
    have h0 : (OMA.S_oeis_a026299.a (N + 2) : ℤ) = OMA.P026299.F N := OMA.P026299.a_eq N
    have hk := OMA.P026299.key N
    rw [show N + 5 - 1 = N + 4 by omega, show N + 5 - 2 = N + 3 by omega,
      show N + 5 - 3 = N + 2 by omega, h3, h2, h1, h0]
    push_cast
    linear_combination hk
