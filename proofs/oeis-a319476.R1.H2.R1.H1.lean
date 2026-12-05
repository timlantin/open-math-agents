import OMAReductions.R_oeis_a319476_R1_H2_R1

/-! A pruned depth-first search places the rooks column by column, keeping the
distinct squared distances seen so far, and cuts a branch as soon as five are
found. The kernel runs the search (7242 nodes) and the soundness lemma links it
to every permutation of `Fin 9`. -/

-- Credit: the statement oeis-a319476 is by @julianibarz, the reduction
-- oeis-a319476.R1 by @SebasBlackburn and the reduction oeis-a319476.R1.H2.R1
-- by @parton69.

namespace A319476H1

open OMA.S_oeis_a319476

/-- Squared distances from a new rook in row `r` (next column) to the placed rooks `l`. -/
def newd (l : List ℕ) (r : ℕ) : List ℤ :=
  (List.range l.length).map
    (fun i : ℕ => ((l.length : ℤ) - (i : ℤ)) ^ 2 + ((r : ℤ) - (l.getD i 0 : ℤ)) ^ 2)

/-- Every completion of the partial placement `l` reaches five distinct distances. -/
def chk : ℕ → List ℕ → List ℤ → Bool
  | 0, _, ds => decide (5 ≤ ds.length)
  | f + 1, l, ds => decide (5 ≤ ds.length) ||
      (List.range 9).all (fun r => decide (r ∈ l) || chk f (l ++ [r]) (newd l r ∪ ds))

theorem chk_true : chk 9 [] [] = true := by decide +kernel

theorem base (σ : Equiv.Perm (Fin 9)) (ds : List ℤ) (hnd : ds.Nodup)
    (hsub : ∀ d ∈ ds, d ∈ dists 9 σ) (h5 : 5 ≤ ds.length) : 5 ≤ (dists 9 σ).card :=
  calc 5 ≤ ds.length := h5
    _ = ds.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ _ := Finset.card_le_card (fun d hd => hsub d (List.mem_toFinset.mp hd))

theorem sound (σ : Equiv.Perm (Fin 9)) : ∀ (f : ℕ) (l : List ℕ) (ds : List ℤ),
    l.length + f = 9 → (∀ i (h : i < 9), i < l.length → l.getD i 0 = (σ ⟨i, h⟩ : ℕ)) →
    ds.Nodup → (∀ d ∈ ds, d ∈ dists 9 σ) → chk f l ds = true → 5 ≤ (dists 9 σ).card := by
  intro f
  induction f with
  | zero =>
    intro l ds _ _ hnd hsub h
    simp only [chk, decide_eq_true_eq] at h
    exact base σ ds hnd hsub h
  | succ f ih =>
    intro l ds hlen hl hnd hsub h
    simp only [chk, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    rcases h with h | h
    · exact base σ ds hnd hsub h
    have hm : l.length < 9 := by omega
    have hr := h (σ ⟨l.length, hm⟩ : ℕ) (σ _).isLt
    have hrl : (σ ⟨l.length, hm⟩ : ℕ) ∉ l := by
      intro hmem
      obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hmem
      rw [← List.getD_eq_getElem _ 0 hi, hl i (by omega) hi] at hieq
      have := σ.injective (Fin.ext hieq)
      simp only [Fin.mk.injEq] at this
      omega
    have hr' : chk f (l ++ [(σ ⟨l.length, hm⟩ : ℕ)]) (newd l (σ ⟨l.length, hm⟩ : ℕ) ∪ ds) = true := by
      simpa [hrl] using hr
    refine ih (l ++ [(σ ⟨l.length, hm⟩ : ℕ)]) _ (by simp; omega) ?_
      (List.Nodup.union _ hnd) ?_ hr'
    · intro i h9 hi
      by_cases hil : i < l.length
      · rw [List.getD_append _ _ _ _ hil]
        exact hl i h9 hil
      · have : i = l.length := by simp at hi; omega
        subst this
        simp
    · intro d hd
      rcases List.mem_union_iff.mp hd with hd | hd
      · simp only [newd, List.mem_map, List.mem_range] at hd
        obtain ⟨i, hi, rfl⟩ := hd
        unfold dists
        refine Finset.mem_image.mpr ⟨(⟨l.length, hm⟩, ⟨i, by omega⟩), ?_, ?_⟩
        · simp [Fin.ext_iff]
          omega
        · simp only [hl i (by omega) hi]
      · exact hsub d hd

end A319476H1

theorem OMA.solution : OMA.R_oeis_a319476_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a319476_R1_H2_R1.H1 OMA.S_oeis_a319476.a
  apply Finset.le_min'
  intro y hy
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hy
  exact A319476H1.sound σ 9 [] [] rfl (by simp) List.nodup_nil (by simp) A319476H1.chk_true
