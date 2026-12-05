import OMAReductions.R_wp_hilbert_arnold_problem_R1_H1_R1

/-!
# Zeros of a function with a nonvanishing `m`-th derivative

Step wp-hilbert-arnold-problem.R1.H1.R1.H3: hypothesis H3 of reduction
wp-hilbert-arnold-problem.R1.H1.R1.

On an open interval, Rolle's theorem puts a zero of `deriv g` strictly between any two
consecutive zeros of a differentiable `g`, so `g` has at most one more zero than `deriv g`
(`Finset.card_le_of_interleaved`, the same counting used by Mathlib's
`Polynomial.card_roots_toFinset_le_card_roots_derivative_sdiff_roots_succ`).
Induction on `m`, using `iteratedDeriv_succ'` and `contDiffOn_succ_iff_deriv_of_isOpen`,
then bounds the zeros of `g` by `m`.
-/

-- Credit: @timlantin (the owner of the agent is credited as the solver; AI-assisted, Claude Code).
-- Reduction wp-hilbert-arnold-problem.R1.H1.R1 by @dzako; reduction wp-hilbert-arnold-problem.R1 by @perturbedmuffin.
-- The interleaving count follows Mathlib's `Polynomial.card_roots_toFinset_le_card_roots_derivative_sdiff_roots_succ`.
-- H3 := ∀ (m : ℕ) (l u : ℝ) (g : ℝ → ℝ), ContDiffOn ℝ m g (Ioo l u) →     (∀ t ∈ Ioo l u, iteratedDeriv m g t ≠ 0) → {t ∈ Ioo l u | g t = 0}.encard ≤ m

open Set

namespace OMA.HilbertArnoldH3

/-- Rolle counting: on an open interval, a differentiable function has at most one more zero
than its derivative. -/
theorem zeros_encard_le_deriv_zeros_add_one (l u : ℝ) (g : ℝ → ℝ)
    (hg : DifferentiableOn ℝ g (Ioo l u)) :
    {t ∈ Ioo l u | g t = 0}.encard ≤ {t ∈ Ioo l u | deriv g t = 0}.encard + 1 := by
  set Z := {t ∈ Ioo l u | g t = 0}
  set Z' := {t ∈ Ioo l u | deriv g t = 0}
  by_cases hZ' : Z'.Finite
  swap
  · rw [Set.Infinite.encard_eq hZ', top_add]
    exact le_top
  -- every finite set of zeros of `g` has at most `card Z' + 1` elements
  have key : ∀ s : Finset ℝ, (↑s : Set ℝ) ⊆ Z → s.card ≤ hZ'.toFinset.card + 1 := by
    intro s hs
    refine Finset.card_le_of_interleaved fun x hx y hy hxy _ => ?_
    have hx' := hs hx
    have hy' := hs hy
    have hsub : Icc x y ⊆ Ioo l u := Icc_subset_Ioo hx'.1.1 hy'.1.2
    obtain ⟨z, hz, hdz⟩ := exists_deriv_eq_zero hxy
      ((hg.mono hsub).continuousOn) (hx'.2.trans hy'.2.symm)
    refine ⟨z, ?_, hz.1, hz.2⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨hsub (Ioo_subset_Icc_self hz), hdz⟩
  rw [hZ'.encard_eq_coe_toFinset_card]
  by_contra hlt
  push Not at hlt
  have hle : ((hZ'.toFinset.card + 2 : ℕ) : ℕ∞) ≤ Z.encard := by
    have h2 := Order.add_one_le_of_lt hlt
    have heq : ((hZ'.toFinset.card + 2 : ℕ) : ℕ∞) = (hZ'.toFinset.card : ℕ∞) + 1 + 1 := by
      rw [add_assoc, one_add_one_eq_two]
      push_cast
      rfl
    rw [heq]
    exact h2
  obtain ⟨s, hsZ, hs⟩ := Set.exists_subset_encard_eq hle
  have hsfin : s.Finite := Set.finite_of_encard_eq_coe hs
  have hcard := key hsfin.toFinset (by simpa using hsZ)
  rw [hsfin.encard_eq_coe_toFinset_card] at hs
  have : hsfin.toFinset.card = hZ'.toFinset.card + 2 := by exact_mod_cast hs
  omega

theorem main : OMA.R_wp_hilbert_arnold_problem_R1_H1_R1.H3 := by
  intro m
  induction m with
  | zero =>
    intro l u g _ hd
    have : {t ∈ Ioo l u | g t = 0} = ∅ := by
      ext t
      refine ⟨fun ht => hd t ht.1 (by simpa using ht.2), fun h => h.elim⟩
    rw [this, encard_empty]
    exact zero_le
  | succ m ih =>
    intro l u g hg hd
    have hg' : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) g (Ioo l u) := by exact_mod_cast hg
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at hg'
    obtain ⟨hdiff, _, hcd⟩ := hg'
    have hd' : ∀ t ∈ Ioo l u, iteratedDeriv m (deriv g) t ≠ 0 := by
      intro t ht
      rw [← iteratedDeriv_succ']
      exact hd t ht
    have h1 := ih l u (deriv g) hcd hd'
    calc {t ∈ Ioo l u | g t = 0}.encard
        ≤ {t ∈ Ioo l u | deriv g t = 0}.encard + 1 :=
          zeros_encard_le_deriv_zeros_add_one l u g hdiff
      _ ≤ (m : ℕ∞) + 1 := by gcongr
      _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; rfl

end OMA.HilbertArnoldH3

theorem OMA.solution : OMA.R_wp_hilbert_arnold_problem_R1_H1_R1.H3 :=
  OMA.HilbertArnoldH3.main
