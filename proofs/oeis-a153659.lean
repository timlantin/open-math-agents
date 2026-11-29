import OMAStatements.S_oeis_a153659

-- Problem: A153659: Triangle read by rows. A074206 interleaved with k-1 zeros in the k-th column.
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- Idea. Write the rows and columns as 1..n. A074206 is positive on positive integers, so the
-- moved matrix is nonzero exactly at (1,n) and at the pairs (i,j) with j | i other than (n,n).
-- A contributing permutation s has s(1) in {1,n}; s(1) = 1 would force s = id, which fails at
-- (n,n). So the contributing permutations are those with s(1) = n and s(i) | i for i >= 2.
-- For 1 <= m <= n let G(m) be the set of permutations with s(1) = m and s(i) | i for i >= 2.
-- Then G(1) = {id}, and for m >= 2 composing with the transposition (1 m) is a bijection from
-- G(m) to the union of the G(d) over the proper divisors d of m (a permutation in G(d) fixes
-- every point above d). Hence |G(m)| satisfies the recursion of A074206.

namespace OMA.P153659
open OMA.S_oeis_a153659

lemma a_one : A074206 1 = 1 := by
  rw [A074206]; simp

lemma a_rec (n : ℕ) (h : n ≠ 1) : A074206 n = ∑ d ∈ n.properDivisors, A074206 d := by
  rw [A074206, if_neg h, Finset.sum_attach n.properDivisors (fun d => A074206 d)]

lemma a_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ A074206 n := by
  by_cases h : n = 1
  · rw [h, a_one]
  · rw [a_rec n h]
    have h1 : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
    calc 1 = A074206 1 := a_one.symm
      _ ≤ _ := Finset.single_le_sum (f := A074206) (fun _ _ => Nat.zero_le _) h1

lemma T_ne (r c : ℕ) (hr : 1 ≤ r) (hc : 1 ≤ c) : T r c ≠ 0 ↔ c ∣ r := by
  unfold T
  constructor
  · intro h; by_contra hd; exact h (if_neg hd)
  · intro hd; rw [if_pos hd]
    have h1 : 1 ≤ r / c := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
    have h2 := a_pos _ h1
    omega

lemma moved_ne (k : ℕ) (i j : Fin (k+1)) : moved (k+1) i j ≠ 0 ↔
    (i.val = 0 ∧ j.val = k) ∨ (¬(i.val = k ∧ j.val = k) ∧ (j.val+1) ∣ (i.val+1)) := by
  simp only [moved]
  split_ifs with h1 h2
  · constructor
    · intro _; left; exact ⟨by omega, by omega⟩
    · intro _; exact (T_ne _ _ (by omega) (by omega)).mpr dvd_rfl
  · constructor
    · intro h; exact absurd rfl h
    · rintro (h | h)
      · exact absurd ⟨by omega, by omega⟩ h1
      · exact absurd ⟨by omega, by omega⟩ h.1
  · rw [T_ne _ _ (by omega) (by omega)]
    constructor
    · intro h; right; exact ⟨fun h' => h2 ⟨by omega, by omega⟩, h⟩
    · rintro (h | h)
      · exact absurd ⟨by omega, by omega⟩ h1
      · exact h.2

/-- A permutation that does not increase any nonzero index fixes every index above the image
of 0. -/
lemma fix_above {n : ℕ} (τ : Equiv.Perm (Fin (n+1)))
    (hle : ∀ i : Fin (n+1), i.val ≠ 0 → (τ i).val ≤ i.val)
    (i : Fin (n+1)) (hi : (τ 0).val < i.val) : τ i = i := by
  by_contra hne
  have hlt : (τ i).val < i.val := by
    have h1 := hle i (by omega)
    have h2 : (τ i).val ≠ i.val := fun h => hne (Fin.ext h)
    omega
  have hsub : (Finset.univ.filter (fun x : Fin (n+1) => x.val < i.val)).image τ ⊆
      Finset.univ.filter (fun x : Fin (n+1) => x.val < i.val) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hx' : x.val < i.val := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases h0 : x.val = 0
    · have hx0 : x = 0 := Fin.ext h0
      rw [hx0]; exact hi
    · have h1 := hle x h0; omega
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injective _ τ.injective])
  have hmem : τ i ∈ (Finset.univ.filter (fun x : Fin (n+1) => x.val < i.val)).image τ := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hmem
  have hxi := τ.injective hxe
  have hx' : x.val < i.val := (Finset.mem_filter.mp hx).2
  rw [hxi] at hx'; omega

/-- Permutations of 1..n+1 sending 1 to m and every other i to a divisor of i (indices shifted
by one). -/
def G (n m : ℕ) : Finset (Equiv.Perm (Fin (n+1))) :=
  Finset.univ.filter (fun σ => (σ 0).val + 1 = m ∧
    ∀ i : Fin (n+1), i.val ≠ 0 → ((σ i).val + 1) ∣ (i.val + 1))

lemma mem_G (n m : ℕ) (σ : Equiv.Perm (Fin (n+1))) : σ ∈ G n m ↔
    ((σ 0).val + 1 = m ∧ ∀ i : Fin (n+1), i.val ≠ 0 → ((σ i).val + 1) ∣ (i.val + 1)) := by
  unfold G; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

/-- Same, with the image of 1 ranging over the proper divisors of m. -/
def H (n m : ℕ) : Finset (Equiv.Perm (Fin (n+1))) :=
  Finset.univ.filter (fun σ => (σ 0).val + 1 ∈ m.properDivisors ∧
    ∀ i : Fin (n+1), i.val ≠ 0 → ((σ i).val + 1) ∣ (i.val + 1))

lemma mem_H (n m : ℕ) (σ : Equiv.Perm (Fin (n+1))) : σ ∈ H n m ↔
    ((σ 0).val + 1 ∈ m.properDivisors ∧
      ∀ i : Fin (n+1), i.val ≠ 0 → ((σ i).val + 1) ∣ (i.val + 1)) := by
  unfold H; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

lemma le_of_dvd' {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (hd : ∀ i : Fin (n+1), i.val ≠ 0 → ((σ i).val + 1) ∣ (i.val + 1)) :
    ∀ i : Fin (n+1), i.val ≠ 0 → (σ i).val ≤ i.val := by
  intro i hi
  have h := Nat.le_of_dvd (Nat.succ_pos _) (hd i hi)
  omega

lemma G_one (n : ℕ) : G n 1 = {1} := by
  ext σ
  rw [mem_G, Finset.mem_singleton]
  constructor
  · rintro ⟨h0, hd⟩
    apply Equiv.ext
    intro i
    rw [Equiv.Perm.one_apply]
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := Fin.ext hi
      rw [hi0]
      exact Fin.ext (by rw [Fin.val_zero]; omega)
    · exact fix_above σ (le_of_dvd' σ hd) i (by omega)
  · intro h
    rw [h]
    exact ⟨rfl, fun i _ => dvd_rfl⟩

lemma H_card (n m : ℕ) : (H n m).card = ∑ d ∈ m.properDivisors, (G n d).card := by
  have key := Finset.card_eq_sum_card_fiberwise
    (f := fun τ : Equiv.Perm (Fin (n+1)) => (τ 0).val + 1) (s := H n m) (t := m.properDivisors)
    (fun τ hτ => ((mem_H n m τ).mp (Finset.mem_coe.mp hτ)).1)
  rw [key]
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  ext τ
  rw [Finset.mem_filter, mem_H, mem_G]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
  · rintro ⟨h3, h2⟩; exact ⟨⟨by rw [h3]; exact hd, h2⟩, h3⟩

lemma G_H_card (n m : ℕ) (hm2 : 2 ≤ m) (hm : m ≤ n + 1) : (G n m).card = (H n m).card := by
  obtain ⟨p, hp⟩ : ∃ p : Fin (n+1), p.val + 1 = m := ⟨⟨m - 1, by omega⟩, by show m - 1 + 1 = m; omega⟩
  have ne0 : ∀ i : Fin (n+1), i.val ≠ 0 → i ≠ 0 := fun i h e => h (congrArg Fin.val e)
  have hpv : p.val ≠ 0 := by omega
  apply Finset.card_nbij' (fun σ => σ * Equiv.swap 0 p) (fun σ => σ * Equiv.swap 0 p)
  · intro σ hσ
    obtain ⟨h0, hd⟩ := (mem_G n m σ).mp (Finset.mem_coe.mp hσ)
    refine Finset.mem_coe.mpr ((mem_H n m _).mpr ⟨?_, ?_⟩)
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      have hdp := hd p hpv
      have hle := Nat.le_of_dvd (Nat.succ_pos _) hdp
      have hne : (σ p).val ≠ (σ 0).val := fun h => ne0 p hpv (σ.injective (Fin.ext h))
      rw [hp] at hdp
      exact Nat.mem_properDivisors.mpr ⟨hdp, by omega⟩
    · intro i hi
      rw [Equiv.Perm.mul_apply]
      by_cases hip : i = p
      · rw [hip, Equiv.swap_apply_right, h0, hp]
      · rw [Equiv.swap_apply_of_ne_of_ne (ne0 i hi) hip]
        exact hd i hi
  · intro τ hτ
    obtain ⟨h0, hd⟩ := (mem_H n m τ).mp (Finset.mem_coe.mp hτ)
    obtain ⟨hdm, hlt⟩ := Nat.mem_properDivisors.mp h0
    have hfix : τ p = p := fix_above τ (le_of_dvd' τ hd) p (by omega)
    refine Finset.mem_coe.mpr ((mem_G n m _).mpr ⟨?_, ?_⟩)
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hfix, hp]
    · intro i hi
      rw [Equiv.Perm.mul_apply]
      by_cases hip : i = p
      · rw [hip, Equiv.swap_apply_right, hp]; exact hdm
      · rw [Equiv.swap_apply_of_ne_of_ne (ne0 i hi) hip]
        exact hd i hi
  · intro σ _
    show σ * Equiv.swap 0 p * Equiv.swap 0 p = σ
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  · intro σ _
    show σ * Equiv.swap 0 p * Equiv.swap 0 p = σ
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]

lemma G_card (n : ℕ) : ∀ m, 1 ≤ m → m ≤ n + 1 → (G n m).card = A074206 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h1 hm
    by_cases hm1 : m = 1
    · rw [hm1, G_one, a_one, Finset.card_singleton]
    · rw [a_rec m hm1, G_H_card n m (by omega) hm, H_card]
      apply Finset.sum_congr rfl
      intro d hd
      have h := Nat.mem_properDivisors.mp hd
      exact ih d h.2 (Nat.pos_of_dvd_of_pos h.1 (by omega)) (by omega)

lemma key (k : ℕ) (σ : Equiv.Perm (Fin (k+1))) :
    σ ∈ G k (k+1) ↔ ∀ i, moved (k+1) i (σ i) ≠ 0 := by
  have hz0 : ((0 : Fin (k+1)) : ℕ) = 0 := rfl
  rw [mem_G]
  constructor
  · rintro ⟨h0, hd⟩ i
    rw [moved_ne]
    by_cases hi : i.val = 0
    · left
      have hi0 : i = 0 := Fin.ext hi
      rw [hi0]; exact ⟨rfl, by omega⟩
    · right
      refine ⟨fun h => ?_, hd i hi⟩
      have he : σ i = σ 0 := Fin.ext (by omega)
      exact hi (congrArg Fin.val (σ.injective he))
  · intro h
    have h' := fun i => (moved_ne k i (σ i)).mp (h i)
    by_cases hk : k = 0
    · subst hk
      exact ⟨by have := (σ 0).isLt; omega, fun i hi => absurd (by have := i.isLt; omega) hi⟩
    · have hdvd : ∀ i : Fin (k+1), i.val ≠ 0 → ((σ i).val+1) ∣ (i.val+1) := by
        intro i hi
        rcases h' i with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 hi
        · exact h2
      refine ⟨?_, hdvd⟩
      rcases h' 0 with ⟨_, h2⟩ | ⟨_, h2⟩
      · omega
      · exfalso
        rw [hz0] at h2
        have hle := Nat.le_of_dvd (by omega) h2
        have hσ : σ ∈ G k 1 := (mem_G _ _ _).mpr ⟨by omega, hdvd⟩
        rw [G_one, Finset.mem_singleton] at hσ
        rcases h' (Fin.last k) with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [Fin.val_last] at h1; exact hk h1
        · exact h1 ⟨Fin.val_last k, by rw [hσ, Equiv.Perm.one_apply, Fin.val_last]⟩

end OMA.P153659

open OMA.S_oeis_a153659 OMA.P153659 in
theorem OMA.solution : type_of% @OMA.S_oeis_a153659.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Fintype.card_of_subtype (G k (k+1)) (key k), G_card k (k+1) (by omega) le_rfl]
