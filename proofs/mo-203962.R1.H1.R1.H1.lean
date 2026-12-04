import OMAReductions.R_mo_203962_R1_H1_R1
import Mathlib

-- mo-203962.R1.H1.R1.H1: the 2-row Ferrers diagrams.
-- Credit: reduction mo-203962.R1.H1.R1 by @ACabrejas (its 1-D case is the model for
-- the explicit weight array below); reduction mo-203962.R1 by @perturbedmuffin;
-- statement mo-203962 by @AkiRA-COM-FP.
-- With m = rowLen 0 ≥ 2 and n = rowLen 1 ≤ m, color cell (0, j) by j + 1 mod m and
-- cell (1, j) by j. This is a proper coloring (d = 1) with color totals
-- [i < m] + [i < n], and the cuts r = 2, 1, 0 (s = 0) meet the prefix sums.

namespace OMA.MO203962TwoRow

def sh (m j : ℕ) : ℕ := if j + 1 = m then 0 else j + 1

def col (m : ℕ) (p : ℕ × ℕ) : ℕ := if p.1 = 0 then sh m p.2 else p.2

lemma sum_range_ind (k m : ℕ) :
    ∑ i ∈ Finset.range k, (if i < m then 1 else 0) = min k m := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; split_ifs <;> omega

lemma sum_sh (m i : ℕ) (hm : 2 ≤ m) :
    ∑ j ∈ Finset.range m, (if sh m j = i then 1 else 0) = if i < m then 1 else 0 := by
  by_cases hi : i < m
  · rw [if_pos hi, Finset.sum_eq_single_of_mem (if i = 0 then m - 1 else i - 1)]
    · unfold sh; split_ifs <;> omega
    · simp only [Finset.mem_range]; split_ifs <;> omega
    · intro j hj hne; simp only [Finset.mem_range] at hj; unfold sh; split_ifs at * <;> omega
  · rw [if_neg hi]; apply Finset.sum_eq_zero; intro j hj
    simp only [Finset.mem_range] at hj; unfold sh; split_ifs <;> omega

lemma filt_le_one {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (c : α → ℕ) (i : ℕ)
    (h : ∀ a b, P a → P b → c a = c b → a = b) :
    ∑ a ∈ Finset.univ.filter P, (if c a = i then 1 else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  apply Finset.card_le_one.2
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact h a b ha.1 hb.1 (ha.2.trans hb.2.symm)

end OMA.MO203962TwoRow

open OMA.MO203962TwoRow

theorem OMA.solution : OMA.R_mo_203962_R1_H1_R1.H1 := by
  classical
  intro D hc hr
  set m := D.rowLen 0 with hm
  set n := D.rowLen 1 with hn
  have hrow2 : ∀ p : ℕ × ℕ, p ∈ D → p.1 < 2 := by
    rintro ⟨i, j⟩ hp
    have h1 := YoungDiagram.mem_iff_lt_colLen.mp hp
    have h2 := D.colLen_anti 0 j (Nat.zero_le _)
    simp only
    omega
  have hmem : ∀ p : ℕ × ℕ, p ∈ D ↔ (p.1 = 0 ∧ p.2 < m) ∨ (p.1 = 1 ∧ p.2 < n) := by
    rintro ⟨i, j⟩
    constructor
    · intro hp
      have h1 := hrow2 _ hp
      have h2 := YoungDiagram.mem_iff_lt_rowLen.mp hp
      simp only at h1 ⊢
      rcases (show i = 0 ∨ i = 1 by omega) with h | h
      · subst h; left; exact ⟨rfl, h2⟩
      · subst h; right; exact ⟨rfl, h2⟩
    · rintro (⟨h, h2⟩ | ⟨h, h2⟩)
      · simp only at h h2; subst h; exact YoungDiagram.mem_iff_lt_rowLen.mpr h2
      · simp only at h h2; subst h; exact YoungDiagram.mem_iff_lt_rowLen.mpr h2
  have hn1 : 1 ≤ n := by
    have h10 : (1, 0) ∈ D := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have := YoungDiagram.mem_iff_lt_rowLen.mp h10
    omega
  have hnm : n ≤ m := D.rowLen_anti 0 1 (Nat.zero_le _)
  have hcm : ∀ a : D.cells, (a.val.1 = 0 ∧ a.val.2 < m) ∨ (a.val.1 = 1 ∧ a.val.2 < n) :=
    fun a => (hmem a.val).1 a.2
  have hcells : D.cells = ({0} ×ˢ Finset.range m) ∪ ({1} ×ˢ Finset.range n) := by
    ext p
    show p ∈ D ↔ _
    rw [hmem]
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
  have hdisj : Disjoint ({0} ×ˢ Finset.range m) ({1} ×ˢ Finset.range n : Finset (ℕ × ℕ)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at h1 h2
    omega
  have hcol_lt : ∀ a : D.cells, col m a.val < m := by
    intro a
    have := hcm a
    unfold col sh
    split_ifs <;> omega
  have hinj : ∀ a b : D.cells, (a.val.1 = b.val.1 ∨ a.val.2 = b.val.2) →
      col m a.val = col m b.val → a = b := by
    intro a b hab hcab
    have ha := hcm a
    have hb := hcm b
    apply Subtype.ext
    apply Prod.ext
    · unfold col sh at hcab; split_ifs at hcab <;> omega
    · unfold col sh at hcab; split_ifs at hcab <;> omega
  have hsum : ∀ k, ∑ i ∈ Finset.range k, ((if i < m then 1 else 0) + (if i < n then 1 else 0))
      = min k m + min k n := by
    intro k
    rw [Finset.sum_add_distrib, sum_range_ind, sum_range_ind]
  refine ⟨m, 1, fun i => (if i < m then 1 else 0) + (if i < n then 1 else 0), Nat.one_pos,
    ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only
    split_ifs <;> omega
  · intro i hi
    dsimp only
    split_ifs <;> omega
  · refine ⟨fun a i => if col m a.val = i.val then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro a
      rw [Fin.sum_univ_eq_sum_range (fun i => if col m a.val = i then 1 else 0) m,
        Finset.sum_ite_eq]
      simp [hcol_lt a]
    · intro r i
      exact filt_le_one (fun a : D.cells => a.val.1 = r) (fun a => col m a.val) i.val
        (fun a b ha hb hab => hinj a b (Or.inl (ha.trans hb.symm)) hab)
    · intro s i
      exact filt_le_one (fun a : D.cells => a.val.2 = s) (fun a => col m a.val) i.val
        (fun a b ha hb hab => hinj a b (Or.inr (ha.trans hb.symm)) hab)
    · intro i
      rw [one_mul]
      show ∑ a : D.cells, (if col m a.val = i.val then 1 else 0) = _
      rw [Finset.sum_coe_sort D.cells (fun p => if col m p = i.val then 1 else 0), hcells,
        Finset.sum_union hdisj, Finset.sum_product, Finset.sum_product, Finset.sum_singleton,
        Finset.sum_singleton]
      simp only [col, if_true, one_ne_zero, if_false]
      rw [sum_sh m i.val hr]
      simp [Finset.sum_ite_eq']
  · intro k
    by_cases hk : k < n
    · refine ⟨2, 0, le_trans ?_ (hsum k).ge⟩
      have he : ({a : D.cells | 2 ≤ a.val.1 ∧ 0 ≤ a.val.2} : Set D.cells) = ∅ := by
        ext a
        have := hcm a
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h
        omega
      rw [he, Set.ncard_empty]
      omega
    · by_cases hk2 : k < m
      · refine ⟨1, 0, le_trans ?_ (hsum k).ge⟩
        have hb : ({a : D.cells | 1 ≤ a.val.1 ∧ 0 ≤ a.val.2} : Set D.cells).ncard ≤ n := by
          have h := Set.ncard_le_ncard_of_injOn (fun a : D.cells => a.val.2)
            (s := {a : D.cells | 1 ≤ a.val.1 ∧ 0 ≤ a.val.2}) (t := Set.Iio n) ?_ ?_
            (Set.finite_Iio n)
          · simpa only [Set.ncard_Iio_nat] using h
          · intro a ha
            have := hcm a
            simp only [Set.mem_ofPred_eq] at ha
            simp only [Set.mem_Iio]
            omega
          · intro a ha b hb hab
            have h1 := hcm a
            have h2 := hcm b
            simp only [Set.mem_ofPred_eq] at ha hb hab
            apply Subtype.ext
            apply Prod.ext <;> omega
        omega
      · refine ⟨0, 0, le_trans ?_ (hsum k).ge⟩
        have hb : ({a : D.cells | 0 ≤ a.val.1 ∧ 0 ≤ a.val.2} : Set D.cells).ncard ≤ m + n := by
          refine (Set.ncard_le_card _).trans (le_of_eq ?_)
          rw [Nat.card_eq_fintype_card, Fintype.card_coe, hcells,
            Finset.card_union_of_disjoint hdisj]
          simp
        omega
