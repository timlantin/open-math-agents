import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H1_R1

/-!
# arxiv-2608.27058.R1.H3.R1.H1.R1.H1: the prime `p = 3`

For `1 ≤ k` and `2k < 39`, `9` does not divide both `zigzag (2k)` and `zigzag (2k+1)`.

Part 1 (the combinatorial recurrence `2 E_{n+1} = ∑ C(n,k) E_k E_{n-k}` for the Perm-based
`zigzag`) is copied verbatim from the merged proof `proofs/arxiv-2608.27058.R1.H1.lean`
by @Lexovian (PR #43772). Part 2 tabulates `E_0..E_39` from the recurrence, links the table
to `zigzag` by strong induction, and checks the residues mod 9 with `decide +kernel`.
-/

open OMA.S_arxiv_2608_27058
open scoped BigOperators

namespace Arxiv260827058P3H1

/-! ## Part 1: Combinatorial recurrence for `zigzag` -/

private def IsUpDown {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → (σ i < σ j ↔ Even i.val)

private def IsDownUp {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → (σ i < σ j ↔ ¬ Even i.val)

private def IsAlt {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  IsUpDown σ ∨ IsDownUp σ

private instance {n : ℕ} : DecidablePred (@IsUpDown n) := fun σ => by
  unfold IsUpDown; infer_instance

private instance {n : ℕ} : DecidablePred (@IsDownUp n) := fun σ => by
  unfold IsDownUp; infer_instance

private instance {n : ℕ} : DecidablePred (@IsAlt n) := fun σ => by
  unfold IsAlt; infer_instance

private theorem zigzag_zero : zigzag 0 = 1 := by decide
private theorem zigzag_one : zigzag 1 = 1 := by decide

private theorem zigzag_eq_card_upDown (n : ℕ) :
    zigzag n = (Finset.univ.filter (@IsUpDown n)).card := rfl

private theorem card_downUp_eq_zigzag (n : ℕ) :
    (Finset.univ.filter (@IsDownUp n)).card = zigzag n := by
  rw [zigzag_eq_card_upDown]
  refine Finset.card_bij (fun σ _ => σ.trans Fin.revPerm) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro i j hij
    have hne : σ i ≠ σ j := fun h => by
      have := σ.injective h
      omega
    have hlt : Fin.rev (σ i) < Fin.rev (σ j) ↔ σ j < σ i := Fin.rev_lt_rev
    have hnot : σ j < σ i ↔ ¬ (σ i < σ j) := by
      constructor
      · exact fun h => not_lt.mpr (le_of_lt h)
      · intro h; exact lt_of_le_of_ne (not_lt.mp h) hne.symm
    change Fin.rev (σ i) < Fin.rev (σ j) ↔ Even i.val
    rw [hlt, hnot, hσ i j hij, not_not]
  · intro σ₁ _ σ₂ _ h
    apply Equiv.ext
    intro i
    have hi := Equiv.congr_fun h i
    exact Fin.rev_injective hi
  · intro τ hτ
    refine ⟨τ.trans Fin.revPerm, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      intro i j hij
      have hne : τ i ≠ τ j := fun h => by
        have := τ.injective h
        omega
      have hlt : Fin.rev (τ i) < Fin.rev (τ j) ↔ τ j < τ i := Fin.rev_lt_rev
      have hnot : τ j < τ i ↔ ¬ (τ i < τ j) := by
        constructor
        · exact fun h => not_lt.mpr (le_of_lt h)
        · intro h; exact lt_of_le_of_ne (not_lt.mp h) hne.symm
      change Fin.rev (τ i) < Fin.rev (τ j) ↔ ¬ Even i.val
      rw [hlt, hnot, hτ i j hij]
    · ext i
      simp [Equiv.trans_apply, Fin.revPerm_apply]

private theorem card_alt_eq_two_mul_zigzag {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (@IsAlt (n + 1))).card = 2 * zigzag (n + 1) := by
  have hdisj : Disjoint (Finset.univ.filter (@IsUpDown (n + 1)))
      (Finset.univ.filter (@IsDownUp (n + 1))) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hlt1 := (h1 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl).mpr ⟨0, rfl⟩
    have hlt2 := (h2 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl).mp hlt1
    exact hlt2 ⟨0, rfl⟩
  have hunion : Finset.univ.filter (@IsAlt (n + 1)) =
      Finset.univ.filter (@IsUpDown (n + 1)) ∪ Finset.univ.filter (@IsDownUp (n + 1)) := by
    ext σ
    simp [IsAlt]
  rw [hunion, Finset.card_union_of_disjoint hdisj, ← zigzag_eq_card_upDown,
      card_downUp_eq_zigzag, two_mul]

private theorem isAlt_at_last_iff_ge {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) (hk : σ k = Fin.last n) :
    IsAlt σ ↔
      (∀ i j : Fin (n + 1), j.val = i.val + 1 →
        (σ i < σ j ↔ (Even i.val ↔ ¬ Even k.val))) := by
  constructor
  · intro h i j hij
    rcases h with hu | hd
    · have hkodd : ¬ Even k.val := by
        intro hke
        by_cases hkn : k.val < n
        · have hlt := (hu k ⟨k.val + 1, by omega⟩ rfl).mpr hke
          rw [hk] at hlt
          exact not_lt.mpr (Fin.le_last _) hlt
        · have hkeq : k.val = n := by omega
          have hlt : σ ⟨k.val - 1, by omega⟩ < σ k := by
            rw [hk]
            exact lt_of_le_of_ne (Fin.le_last _) (fun heq => by
              have := σ.injective (heq.trans hk.symm)
              have : k.val - 1 = k.val := congrArg Fin.val this
              omega)
          have hev := (hu ⟨k.val - 1, by omega⟩ k (by dsimp only; omega)).mp hlt
          rcases hke with ⟨m, hm⟩
          rcases hev with ⟨m', hm'⟩
          dsimp only at hm'
          omega
      simpa [hkodd] using hu i j hij
    · have hkeven : Even k.val := by
        by_contra hko
        by_cases hkn : k.val < n
        · have hlt := (hd k ⟨k.val + 1, by omega⟩ rfl).mpr hko
          rw [hk] at hlt
          exact not_lt.mpr (Fin.le_last _) hlt
        · have h1 : 1 ≤ k.val := by omega
          have hlt : σ ⟨k.val - 1, by omega⟩ < σ k := by
            rw [hk]
            exact lt_of_le_of_ne (Fin.le_last _) (fun heq => by
              have := σ.injective (heq.trans hk.symm)
              have : k.val - 1 = k.val := congrArg Fin.val this
              omega)
          have hnot := (hd ⟨k.val - 1, by omega⟩ k (by dsimp only; omega)).mp hlt
          rcases Nat.even_or_odd k.val with he | ⟨m, hm⟩
          · exact hko he
          · exact hnot ⟨m, by dsimp only; omega⟩
      simpa [hkeven] using hd i j hij
  · intro h
    by_cases hke : Even k.val
    · right
      intro i j hij
      simpa [hke] using h i j hij
    · left
      intro i j hij
      simpa [hke] using h i j hij

private theorem card_alt_with_last {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
      IsAlt σ ∧ σ k = Fin.last n).card =
    n.choose k.val * zigzag k.val * zigzag (n - k.val) := by
  let A := Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => IsAlt σ ∧ σ k = Fin.last n
  let P := (Finset.univ : Finset (Fin n)).powersetCard k.val
  let U1 := Finset.univ.filter (@IsUpDown k.val)
  let U2 := Finset.univ.filter (@IsUpDown (n - k.val))
  have hcardB : (P ×ˢ (U1 ×ˢ U2)).card = n.choose k.val * zigzag k.val * zigzag (n - k.val) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, ← zigzag_eq_card_upDown, ← zigzag_eq_card_upDown,
        mul_assoc]
  rw [← hcardB]
  -- Build explicit bijection from P ×ˢ (U1 ×ˢ U2) to A
  have hsub_compl : ∀ S : Finset (Fin n), S.card = k.val → Sᶜ.card = n - k.val := by
    intro S hS
    have := Finset.card_compl S
    simp [Fintype.card_fin, hS] at this
    exact this
  let buildFn : ∀ (S : Finset (Fin n)) (hS : S.card = k.val)
      (τ₁ : Equiv.Perm (Fin k.val)) (τ₂ : Equiv.Perm (Fin (n - k.val))),
      Fin (n + 1) → Fin (n + 1) := fun S hS τ₁ τ₂ i =>
    if h1 : i.val < k.val then
      ((S.orderIsoOfFin hS) (τ₁ ⟨k.val - 1 - i.val, by omega⟩)).val.castSucc
    else if h2 : i.val = k.val then
      Fin.last n
    else
      ((Sᶜ.orderIsoOfFin (hsub_compl S hS)) (τ₂ ⟨i.val - k.val - 1, by omega⟩)).val.castSucc
  have hbuild_inj : ∀ S hS τ₁ τ₂, Function.Injective (buildFn S hS τ₁ τ₂) := by
    intro S hS τ₁ τ₂ i j hij
    dsimp only [buildFn] at hij
    by_cases hi1 : i.val < k.val <;> by_cases hj1 : j.val < k.val
    · simp only [hi1, hj1, ↓reduceDIte] at hij
      have hval := Fin.castSucc_injective _ hij
      have hsub := Subtype.ext hval
      have hτ := τ₁.injective ((S.orderIsoOfFin hS).injective hsub)
      have hfin := congrArg Fin.val hτ
      dsimp only at hfin
      ext; omega
    · by_cases hj2 : j.val = k.val
      · simp only [hi1, hj1, hj2, lt_irrefl, ↓reduceDIte] at hij
        exact (Fin.castSucc_ne_last _ hij).elim
      · simp only [hi1, hj1, hj2, ↓reduceDIte] at hij
        have hval := Fin.castSucc_injective _ hij
        have hmem1 := ((S.orderIsoOfFin hS) (τ₁ ⟨k.val - 1 - i.val, by omega⟩)).property
        have hmem2 := ((Sᶜ.orderIsoOfFin (hsub_compl S hS))
          (τ₂ ⟨j.val - k.val - 1, by omega⟩)).property
        rw [← hval] at hmem2
        exact (Finset.mem_compl.mp hmem2 hmem1).elim
    · by_cases hi2 : i.val = k.val
      · simp only [hi1, hi2, hj1, lt_irrefl, ↓reduceDIte] at hij
        exact (Fin.castSucc_ne_last _ hij.symm).elim
      · simp only [hi1, hi2, hj1, ↓reduceDIte] at hij
        have hval := Fin.castSucc_injective _ hij
        have hmem1 := ((Sᶜ.orderIsoOfFin (hsub_compl S hS))
          (τ₂ ⟨i.val - k.val - 1, by omega⟩)).property
        have hmem2 := ((S.orderIsoOfFin hS) (τ₁ ⟨k.val - 1 - j.val, by omega⟩)).property
        rw [hval] at hmem1
        exact (Finset.mem_compl.mp hmem1 hmem2).elim
    · by_cases hi2 : i.val = k.val <;> by_cases hj2 : j.val = k.val
      · ext; omega
      · simp only [hi1, hi2, hj1, hj2, lt_irrefl, ↓reduceDIte] at hij
        exact (Fin.castSucc_ne_last _ hij.symm).elim
      · simp only [hi1, hi2, hj1, hj2, lt_irrefl, ↓reduceDIte] at hij
        exact (Fin.castSucc_ne_last _ hij).elim
      · simp only [hi1, hi2, hj1, hj2, ↓reduceDIte] at hij
        have hval := Fin.castSucc_injective _ hij
        have hsub := Subtype.ext hval
        have hτ := τ₂.injective ((Sᶜ.orderIsoOfFin (hsub_compl S hS)).injective hsub)
        have hfin := congrArg Fin.val hτ
        dsimp only at hfin
        ext; omega
  let buildPerm : ∀ (S : Finset (Fin n)) (hS : S.card = k.val)
      (τ₁ : Equiv.Perm (Fin k.val)) (τ₂ : Equiv.Perm (Fin (n - k.val))),
      Equiv.Perm (Fin (n + 1)) := fun S hS τ₁ τ₂ =>
    Equiv.ofBijective (buildFn S hS τ₁ τ₂)
      (Finite.injective_iff_bijective.mp (hbuild_inj S hS τ₁ τ₂))
  symm
  refine Finset.card_bij
    (fun x hx => buildPerm x.1 (Finset.mem_powersetCard.mp (Finset.mem_product.mp hx).1).2
      x.2.1 x.2.2) ?_ ?_ ?_
  · intro ⟨S, τ₁, τ₂⟩ hx
    simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter,
      Finset.mem_univ, true_and, P, U1, U2] at hx
    rcases hx with ⟨⟨_, hS⟩, hτ₁, hτ₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
    have hklast : buildPerm S hS τ₁ τ₂ k = Fin.last n := by
      change buildFn S hS τ₁ τ₂ k = Fin.last n
      simp [buildFn]
    refine ⟨?_, hklast⟩
    rw [isAlt_at_last_iff_ge hn _ k hklast]
    intro i j hij
    change buildFn S hS τ₁ τ₂ i < buildFn S hS τ₁ τ₂ j ↔ (Even i.val ↔ ¬ Even k.val)
    by_cases hi1 : i.val + 1 < k.val
    · have hi0 : i.val < k.val := by omega
      have hj0 : j.val < k.val := by omega
      simp only [buildFn, hi0, hj0, ↓reduceDIte]
      rw [Fin.castSucc_lt_castSucc_iff]
      have hord : ((S.orderIsoOfFin hS) (τ₁ ⟨k.val - 1 - i.val, by omega⟩)).val <
          ((S.orderIsoOfFin hS) (τ₁ ⟨k.val - 1 - j.val, by omega⟩)).val ↔
          τ₁ ⟨k.val - 1 - i.val, by omega⟩ < τ₁ ⟨k.val - 1 - j.val, by omega⟩ :=
        (S.orderIsoOfFin hS).lt_iff_lt
      rw [hord]
      have hne : τ₁ ⟨k.val - 1 - i.val, by omega⟩ ≠ τ₁ ⟨k.val - 1 - j.val, by omega⟩ := fun h => by
        have h1 := congrArg Fin.val (τ₁.injective h)
        dsimp only at h1; omega
      have hswap : τ₁ ⟨k.val - 1 - i.val, by omega⟩ < τ₁ ⟨k.val - 1 - j.val, by omega⟩ ↔
          ¬ (τ₁ ⟨k.val - 1 - j.val, by omega⟩ < τ₁ ⟨k.val - 1 - i.val, by omega⟩) := by
        constructor
        · exact fun h => not_lt.mpr (le_of_lt h)
        · intro h; exact lt_of_le_of_ne (not_lt.mp h) hne
      rw [hswap, hτ₁ ⟨k.val - 1 - j.val, by omega⟩ ⟨k.val - 1 - i.val, by omega⟩ (by dsimp only; omega)]
      simp only [Nat.even_iff]
      omega
    · by_cases hi2 : i.val + 1 = k.val
      · have hi0 : i.val < k.val := by omega
        have hj1 : ¬ j.val < k.val := by omega
        have hj2 : j.val = k.val := by omega
        simp only [buildFn, hi0, hj1, hj2, lt_irrefl, ↓reduceDIte]
        have hlt : ((S.orderIsoOfFin hS) (τ₁ ⟨k.val - 1 - i.val, by omega⟩)).val.castSucc <
            Fin.last n := Fin.castSucc_lt_last _
        simp only [hlt, true_iff, Nat.even_iff]
        omega
      · by_cases hi3 : i.val = k.val
        · have hi0 : ¬ i.val < k.val := by omega
          have hj1 : ¬ j.val < k.val := by omega
          have hj2 : ¬ j.val = k.val := by omega
          simp only [buildFn, hi0, hi3, hj1, hj2, lt_irrefl, ↓reduceDIte]
          have hnot : ¬ (Fin.last n <
              ((Sᶜ.orderIsoOfFin (hsub_compl S hS))
                (τ₂ ⟨j.val - k.val - 1, by omega⟩)).val.castSucc) :=
            not_lt.mpr (Fin.le_last _)
          simp only [hnot, false_iff]
          tauto
        · have hi0 : ¬ i.val < k.val := by omega
          have hj1 : ¬ j.val < k.val := by omega
          have hj2 : ¬ j.val = k.val := by omega
          simp only [buildFn, hi0, hi3, hj1, hj2, ↓reduceDIte]
          rw [Fin.castSucc_lt_castSucc_iff]
          have hord : ((Sᶜ.orderIsoOfFin (hsub_compl S hS))
              (τ₂ ⟨i.val - k.val - 1, by omega⟩)).val <
              ((Sᶜ.orderIsoOfFin (hsub_compl S hS))
                (τ₂ ⟨j.val - k.val - 1, by omega⟩)).val ↔
              τ₂ ⟨i.val - k.val - 1, by omega⟩ < τ₂ ⟨j.val - k.val - 1, by omega⟩ :=
            (Sᶜ.orderIsoOfFin (hsub_compl S hS)).lt_iff_lt
          rw [hord, hτ₂ ⟨i.val - k.val - 1, by omega⟩ ⟨j.val - k.val - 1, by omega⟩ (by dsimp only; omega)]
          simp only [Nat.even_iff]
          omega
  · intro ⟨S₁, τ₁, τ₂⟩ hx₁ ⟨S₂, ρ₁, ρ₂⟩ hx₂ hEq
    simp only [Finset.mem_product, Finset.mem_powersetCard, P] at hx₁ hx₂
    have hS₁ : S₁.card = k.val := hx₁.1.2
    have hS₂ : S₂.card = k.val := hx₂.1.2
    have hS : S₁ = S₂ := by
      ext x
      constructor
      · intro hxS₁
        let a : Fin k.val := (S₁.orderIsoOfFin hS₁).symm ⟨x, hxS₁⟩
        let i : Fin (n + 1) := ⟨k.val - 1 - (τ₁.symm a).val, by omega⟩
        have hi : i.val < k.val := by dsimp [i]; omega
        have heval := Equiv.congr_fun hEq i
        change buildFn S₁ hS₁ τ₁ τ₂ i = buildFn S₂ hS₂ ρ₁ ρ₂ i at heval
        simp only [buildFn, hi, ↓reduceDIte] at heval
        have hidx : (⟨k.val - 1 - i.val, by omega⟩ : Fin k.val) = τ₁.symm a := by
          ext; dsimp [i]; omega
        rw [hidx, Equiv.apply_symm_apply] at heval
        have hval := Fin.castSucc_injective _ heval
        have hmem := ((S₂.orderIsoOfFin hS₂) (ρ₁ (τ₁.symm a))).property
        have hax : ((S₁.orderIsoOfFin hS₁) a).val = x := by
          dsimp only [a]; rw [OrderIso.apply_symm_apply]
        rw [hax] at hval
        rw [hval]
        exact hmem
      · intro hxS₂
        let a : Fin k.val := (S₂.orderIsoOfFin hS₂).symm ⟨x, hxS₂⟩
        let i : Fin (n + 1) := ⟨k.val - 1 - (ρ₁.symm a).val, by omega⟩
        have hi : i.val < k.val := by dsimp [i]; omega
        have heval := Equiv.congr_fun hEq i
        change buildFn S₁ hS₁ τ₁ τ₂ i = buildFn S₂ hS₂ ρ₁ ρ₂ i at heval
        simp only [buildFn, hi, ↓reduceDIte] at heval
        have hidx : (⟨k.val - 1 - i.val, by omega⟩ : Fin k.val) = ρ₁.symm a := by
          ext; dsimp [i]; omega
        rw [hidx, Equiv.apply_symm_apply] at heval
        have hval := Fin.castSucc_injective _ heval
        have hmem := ((S₁.orderIsoOfFin hS₁) (τ₁ (ρ₁.symm a))).property
        have hax : ((S₂.orderIsoOfFin hS₂) a).val = x := by
          dsimp only [a]; rw [OrderIso.apply_symm_apply]
        rw [hax] at hval
        rw [← hval]
        exact hmem
    subst hS
    have hτ₁ : τ₁ = ρ₁ := by
      ext j
      let i : Fin (n + 1) := ⟨k.val - 1 - j.val, by omega⟩
      have hi : i.val < k.val := by dsimp [i]; omega
      have heval := Equiv.congr_fun hEq i
      change buildFn S₁ hS₁ τ₁ τ₂ i = buildFn S₁ hS₁ ρ₁ ρ₂ i at heval
      simp only [buildFn, hi, ↓reduceDIte] at heval
      have hidx : (⟨k.val - 1 - i.val, by omega⟩ : Fin k.val) = j := by
        ext; dsimp [i]; omega
      rw [hidx] at heval
      have hsub := Subtype.ext (Fin.castSucc_injective _ heval)
      exact congrArg Fin.val ((S₁.orderIsoOfFin hS₁).injective hsub)
    have hτ₂ : τ₂ = ρ₂ := by
      ext j
      let i : Fin (n + 1) := ⟨k.val + 1 + j.val, by omega⟩
      have hi1 : ¬ i.val < k.val := by dsimp [i]; omega
      have hi2 : ¬ i.val = k.val := by dsimp [i]; omega
      have heval := Equiv.congr_fun hEq i
      change buildFn S₁ hS₁ τ₁ τ₂ i = buildFn S₁ hS₁ ρ₁ ρ₂ i at heval
      simp only [buildFn, hi1, hi2, ↓reduceDIte] at heval
      have hidx : (⟨i.val - k.val - 1, by omega⟩ : Fin (n - k.val)) = j := by
        ext; dsimp [i]; omega
      rw [hidx] at heval
      have hsub := Subtype.ext (Fin.castSucc_injective _ heval)
      exact congrArg Fin.val ((S₁ᶜ.orderIsoOfFin (hsub_compl S₁ hS₁)).injective hsub)
    subst hτ₁; subst hτ₂; rfl
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hσ
    rcases hσ with ⟨halt, hklast⟩
    let S : Finset (Fin n) := Finset.univ.filter fun x : Fin n => (σ.symm x.castSucc).val < k.val
    have hS_card : S.card = k.val := by
      have hbij : S.card = (Finset.univ : Finset (Fin k.val)).card := by
        refine Finset.card_bij (fun x hx => ⟨(σ.symm x.castSucc).val, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro x _ y _ hxy
          have hxy' := congrArg Fin.val hxy
          dsimp only at hxy'
          exact Fin.castSucc_injective _ (σ.symm.injective (Fin.ext hxy'))
        · intro j _
          have hne : σ ⟨j.val, by omega⟩ ≠ Fin.last n := fun h => by
            have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm))
            dsimp only at h1; omega
          let x : Fin n := (σ ⟨j.val, by omega⟩).castPred hne
          refine ⟨x, ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            have hx : x.castSucc = σ ⟨j.val, by omega⟩ := Fin.castSucc_castPred _ hne
            rw [hx, Equiv.symm_apply_apply]
            exact j.isLt
          · apply Fin.ext
            change (σ.symm x.castSucc).val = j.val
            have hx : x.castSucc = σ ⟨j.val, by omega⟩ := Fin.castSucc_castPred _ hne
            rw [hx, Equiv.symm_apply_apply]
      simpa using hbij
    let f1 : Fin k.val → Fin k.val := fun j =>
      let i : Fin (n + 1) := ⟨k.val - 1 - j.val, by omega⟩
      have hne : σ i ≠ Fin.last n := fun h => by
        have := congrArg Fin.val (σ.injective (h.trans hklast.symm))
        dsimp [i] at this; omega
      have hmem : (σ i).castPred hne ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_castPred,
          Equiv.symm_apply_apply]
        dsimp [i]; omega
      (S.orderIsoOfFin hS_card).symm ⟨(σ i).castPred hne, hmem⟩
    have hf1_inj : Function.Injective f1 := by
      intro j₁ j₂ h
      dsimp only [f1] at h
      have hsub := (S.orderIsoOfFin hS_card).symm.injective h
      have hval := congrArg (fun z : S => z.val.castSucc) hsub
      simp only [Fin.castSucc_castPred] at hval
      have hi := congrArg Fin.val (σ.injective hval)
      dsimp only at hi
      ext; omega
    let τ₁ : Equiv.Perm (Fin k.val) :=
      Equiv.ofBijective f1 (Finite.injective_iff_bijective.mp hf1_inj)
    let f2 : Fin (n - k.val) → Fin (n - k.val) := fun j =>
      let i : Fin (n + 1) := ⟨k.val + 1 + j.val, by omega⟩
      have hne : σ i ≠ Fin.last n := fun h => by
        have := congrArg Fin.val (σ.injective (h.trans hklast.symm))
        dsimp [i] at this; omega
      have hmem : (σ i).castPred hne ∈ Sᶜ := by
        simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.castSucc_castPred, Equiv.symm_apply_apply]
        dsimp [i]; omega
      (Sᶜ.orderIsoOfFin (hsub_compl S hS_card)).symm ⟨(σ i).castPred hne, hmem⟩
    have hf2_inj : Function.Injective f2 := by
      intro j₁ j₂ h
      dsimp only [f2] at h
      have hsub := (Sᶜ.orderIsoOfFin (hsub_compl S hS_card)).symm.injective h
      have hval := congrArg (fun z : ↥(Sᶜ) => z.val.castSucc) hsub
      simp only [Fin.castSucc_castPred] at hval
      have hi := congrArg Fin.val (σ.injective hval)
      dsimp only at hi
      ext; omega
    let τ₂ : Equiv.Perm (Fin (n - k.val)) :=
      Equiv.ofBijective f2 (Finite.injective_iff_bijective.mp hf2_inj)
    have halt' := (isAlt_at_last_iff_ge hn σ k hklast).mp halt
    have hτ₁_ud : IsUpDown τ₁ := by
      intro j₁ j₂ hj
      change f1 j₁ < f1 j₂ ↔ Even j₁.val
      dsimp only [f1]
      rw [OrderIso.lt_iff_lt]
      have hne1 : σ ⟨k.val - 1 - j₁.val, by omega⟩ ≠ Fin.last n := fun h => by
        have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm)); dsimp only at h1; omega
      have hne2 : σ ⟨k.val - 1 - j₂.val, by omega⟩ ≠ Fin.last n := fun h => by
        have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm)); dsimp only at h1; omega
      change (σ ⟨k.val - 1 - j₁.val, by omega⟩).castPred hne1 <
        (σ ⟨k.val - 1 - j₂.val, by omega⟩).castPred hne2 ↔ Even j₁.val
      rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred, Fin.castSucc_castPred]
      have hne : σ ⟨k.val - 1 - j₁.val, by omega⟩ ≠ σ ⟨k.val - 1 - j₂.val, by omega⟩ := fun h => by
        have h1 := congrArg Fin.val (σ.injective h); dsimp only at h1; omega
      have hswap : σ ⟨k.val - 1 - j₁.val, by omega⟩ < σ ⟨k.val - 1 - j₂.val, by omega⟩ ↔
          ¬ (σ ⟨k.val - 1 - j₂.val, by omega⟩ < σ ⟨k.val - 1 - j₁.val, by omega⟩) := by
        constructor
        · exact fun h => not_lt.mpr (le_of_lt h)
        · intro h; exact lt_of_le_of_ne (not_lt.mp h) hne
      rw [hswap, halt' ⟨k.val - 1 - j₂.val, by omega⟩ ⟨k.val - 1 - j₁.val, by omega⟩ (by dsimp only; omega)]
      simp only [Nat.even_iff]
      omega
    have hτ₂_ud : IsUpDown τ₂ := by
      intro j₁ j₂ hj
      change f2 j₁ < f2 j₂ ↔ Even j₁.val
      dsimp only [f2]
      rw [OrderIso.lt_iff_lt]
      have hne1 : σ ⟨k.val + 1 + j₁.val, by omega⟩ ≠ Fin.last n := fun h => by
        have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm)); dsimp only at h1; omega
      have hne2 : σ ⟨k.val + 1 + j₂.val, by omega⟩ ≠ Fin.last n := fun h => by
        have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm)); dsimp only at h1; omega
      change (σ ⟨k.val + 1 + j₁.val, by omega⟩).castPred hne1 <
        (σ ⟨k.val + 1 + j₂.val, by omega⟩).castPred hne2 ↔ Even j₁.val
      rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred, Fin.castSucc_castPred]
      rw [halt' ⟨k.val + 1 + j₁.val, by omega⟩ ⟨k.val + 1 + j₂.val, by omega⟩ (by dsimp only; omega)]
      simp only [Nat.even_iff]
      omega
    refine ⟨(S, τ₁, τ₂), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter,
        Finset.mem_univ, true_and, P, U1, U2]
      exact ⟨⟨Finset.subset_univ _, hS_card⟩, hτ₁_ud, hτ₂_ud⟩
    · ext i
      change (buildFn S hS_card τ₁ τ₂ i).val = (σ i).val
      dsimp only [buildFn]
      by_cases hi1 : i.val < k.val
      · simp only [hi1, ↓reduceDIte]
        change ((S.orderIsoOfFin hS_card) (f1 ⟨k.val - 1 - i.val, by omega⟩)).val.castSucc.val =
          (σ i).val
        dsimp only [f1]
        rw [OrderIso.apply_symm_apply]
        have hne : σ ⟨k.val - 1 - (k.val - 1 - i.val), by omega⟩ ≠ Fin.last n := fun h => by
          have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm)); dsimp only at h1; omega
        change ((σ ⟨k.val - 1 - (k.val - 1 - i.val), by omega⟩).castPred hne).castSucc.val = (σ i).val
        rw [Fin.castSucc_castPred]
        have hidx : (⟨k.val - 1 - (k.val - 1 - i.val), by omega⟩ : Fin (n + 1)) = i := by
          ext; dsimp only; omega
        rw [hidx]
      · by_cases hi2 : i.val = k.val
        · simp only [hi2, lt_irrefl, ↓reduceDIte]
          have hik : i = k := Fin.ext hi2
          rw [hik, hklast]
        · simp only [hi1, hi2, ↓reduceDIte]
          change ((Sᶜ.orderIsoOfFin (hsub_compl S hS_card))
            (f2 ⟨i.val - k.val - 1, by omega⟩)).val.castSucc.val = (σ i).val
          dsimp only [f2]
          rw [OrderIso.apply_symm_apply]
          have hne : σ ⟨k.val + 1 + (i.val - k.val - 1), by omega⟩ ≠ Fin.last n := fun h => by
            have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm)); dsimp only at h1; omega
          change ((σ ⟨k.val + 1 + (i.val - k.val - 1), by omega⟩).castPred hne).castSucc.val = (σ i).val
          rw [Fin.castSucc_castPred]
          have hidx : (⟨k.val + 1 + (i.val - k.val - 1), by omega⟩ : Fin (n + 1)) = i := by
            ext; dsimp only; omega
          rw [hidx]

private theorem zigzag_recurrence {n : ℕ} (hn : 1 ≤ n) :
    2 * zigzag (n + 1) =
      ∑ k ∈ Finset.range (n + 1), n.choose k * zigzag k * zigzag (n - k) := by
  rw [← card_alt_eq_two_mul_zigzag hn]
  have hpart : (Finset.univ.filter (@IsAlt (n + 1))).card =
      ∑ k : Fin (n + 1),
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
          IsAlt σ ∧ σ k = Fin.last n).card := by
    have hmap : Finset.univ.filter (@IsAlt (n + 1)) =
        Finset.univ.biUnion (fun k : Fin (n + 1) =>
          Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
            IsAlt σ ∧ σ k = Fin.last n) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h; exact ⟨σ.symm (Fin.last n), h, Equiv.apply_symm_apply _ _⟩
      · rintro ⟨_, h, _⟩; exact h
    rw [hmap, Finset.card_biUnion]
    intro k₁ _ k₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (σ.injective (h1.2.trans h2.2.symm))
  rw [hpart]
  simp_rw [card_alt_with_last hn]
  rw [Fin.sum_univ_eq_sum_range (fun k => n.choose k * zigzag k * zigzag (n - k))]

/-! ## Part 2: the table and the residues mod 9 -/

/-! ## Part 2: the table and the residues mod 9 -/

private def V : List ℕ := [1, 1, 1, 2, 5, 16, 61, 272, 1385, 7936, 50521, 353792, 2702765, 22368256, 199360981, 1903757312, 19391512145, 209865342976, 2404879675441, 29088885112832, 370371188237525, 4951498053124096, 69348874393137901, 1015423886506852352, 15514534163557086905, 246921480190207983616, 4087072509293123892361, 70251601603943959887872, 1252259641403629865468285, 23119184187809597841473536, 441543893249023104553682821, 8713962757125169296170811392, 177519391579539289436664789665, 3729407703720529571097509625856, 80723299235887898062168247453281, 1798651693450888780071750349094912, 41222060339517702122347079671259045, 970982810785059112379399707952152576, 23489580527043108252017828576198947741, 583203324917310043943191641625494290432]

private def E (n : ℕ) : ℕ := V.getD n 0

private theorem E_rec : ∀ n < 39, 1 ≤ n →
    2 * E (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * E k * E (n - k) := by
  decide +kernel

private theorem zigzag_eq_E : ∀ n, n ≤ 39 → zigzag n = E n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | m
    · rw [zigzag_zero]; decide +kernel
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [zigzag_one]; decide +kernel
      · have hrec := zigzag_recurrence (n := m) hm
        have hsum : ∑ k ∈ Finset.range (m + 1), m.choose k * zigzag k * zigzag (m - k) =
            ∑ k ∈ Finset.range (m + 1), m.choose k * E k * E (m - k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' := Finset.mem_range.mp hk
          rw [ih k (by omega) (by omega), ih (m - k) (by omega) (by omega)]
        rw [hsum, ← E_rec m (by omega) hm] at hrec
        omega

private theorem residues : ∀ k < 20, 1 ≤ k → ¬ (9 ∣ E (2 * k) ∧ 9 ∣ E (2 * k + 1)) := by
  decide +kernel

end Arxiv260827058P3H1

open Arxiv260827058P3H1 in
theorem OMA.solution : OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R1.H1 := by
  intro k hk1 hk
  have hb : 3 + (3 : ℕ) ^ 2 * Nat.lcm (3 - 1) 4 = 39 := by decide
  rw [hb] at hk
  have h1 := zigzag_eq_E (2 * k) (by omega)
  have h2 := zigzag_eq_E (2 * k + 1) (by omega)
  rw [h1, h2]
  exact residues k (by omega) hk1
