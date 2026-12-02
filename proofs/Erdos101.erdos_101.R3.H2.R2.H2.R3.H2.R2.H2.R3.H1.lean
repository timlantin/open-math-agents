import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3

-- Shortened from the merged proof by @dogaozden (unused declarations removed); the mathematics is @dogaozden's. AI-assisted (Claude Code).

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R3
-- Credit: @dogaozden


namespace ODStep_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical

private lemma od_line_eq_of_two {S : Set ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    {p q : ℝ²} (hpq : p ≠ q) (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

private lemma od_card_P {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) =
      ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.coe_filter, Finset.mem_coe,
      Set.mem_setOf_eq, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard

private lemma od_lm_coord (p q : ℝ²) (t : ℝ) (l : Fin 2) :
    (AffineMap.lineMap p q t) l = p l + t * (q l - p l) := by
  simp [AffineMap.lineMap_apply] <;> ring

private lemma od_dir_mem_y (k : ℝ) {p q r : ℝ²} (hpq : p ≠ q)
    (h1 : q 1 - k * q 0 = p 1 - k * p 0) (h2 : r 1 - k * r 0 = p 1 - k * p 0) :
    r ∈ line[ℝ, p, q] := by
  have hq1 : q 1 - p 1 = k * (q 0 - p 0) := by linarith
  have hr1 : r 1 - p 1 = k * (r 0 - p 0) := by linarith
  have hd0 : q 0 - p 0 ≠ 0 := by
    intro h
    apply hpq
    have e0 : p 0 = q 0 := by linarith
    have e1 : p 1 = q 1 := by rw [h, mul_zero] at hq1; linarith
    ext l; fin_cases l
    all_goals first | simpa using e0 | simpa using e1
  set t := (r 0 - p 0) / (q 0 - p 0) with ht
  have htd : t * (q 0 - p 0) = r 0 - p 0 := by rw [ht]; field_simp
  have c0 : p 0 + t * (q 0 - p 0) = r 0 := by linarith
  have c1 : p 1 + t * (q 1 - p 1) = r 1 := by
    rw [hq1]
    have : t * (k * (q 0 - p 0)) = k * (r 0 - p 0) := by rw [← htd]; ring
    linarith
  have key : AffineMap.lineMap p q t = r := by
    ext l; rw [od_lm_coord]; fin_cases l
    all_goals first | simpa using c0 | simpa using c1
  rw [← key]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

private lemma od_dir_val_y (k : ℝ) {p q r : ℝ²} (h1 : q 1 - k * q 0 = p 1 - k * p 0)
    (hr : r ∈ line[ℝ, p, q]) : r 1 - k * r 0 = p 1 - k * p 0 := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  rw [od_lm_coord, od_lm_coord]
  linear_combination t * h1

private lemma od_dir_count_y (k : ℝ) (S : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - k * p 0 = q 1 - k * q 0) :
    4 * F.card ≤ S.card := by
  
  have hval : ∀ L ∈ F, ∃ c : ℝ, (∀ r ∈ L, r 1 - k * r 0 = c) ∧ ∀ r ∈ S, r 1 - k * r 0 = c → r ∈ L := by
    intro L hL
    obtain ⟨h4, p, hp, q, hq, hpL, hqL, hpq, hpqv⟩ := hF L hL
    rcases h4.1 with ⟨x, _, y, _, _, hxy⟩
    have hLe : L = line[ℝ, p, q] := by
      rw [← hxy] at hpL hqL ⊢
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq).symm
    refine ⟨p 1 - k * p 0, ?_, ?_⟩
    · intro r hr; rw [hLe] at hr; exact od_dir_val_y k hpqv.symm hr
    · intro r _ hr; rw [hLe]; exact od_dir_mem_y k hpq hpqv.symm hr
  have hdisj : ∀ L ∈ F, ∀ L' ∈ F, L ≠ L' → Disjoint (S.filter (fun p => p ∈ L)) (S.filter (fun p => p ∈ L')) := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro s hs hs'
    rw [Finset.mem_filter] at hs hs'
    obtain ⟨c, hcL, hcS⟩ := hval L hL
    obtain ⟨c', hcL', _⟩ := hval L' hL'
    obtain ⟨h4', p, hp, q, hq, hpL', hqL', hpq, _⟩ := hF L' hL'
    have e1 : c = c' := by rw [← hcL s hs.2, hcL' s hs'.2]
    have hpL : p ∈ L := hcS p hp (by rw [hcL' p hpL', e1])
    have hqL : q ∈ L := hcS q hq (by rw [hcL' q hqL', e1])
    exact hne (od_line_eq_of_two (hF L hL).1 h4' hpq hpL hqL hpL' hqL')
  have hsum : ∑ L ∈ F, (S.filter (fun p => p ∈ L)).card = 4 * F.card := by
    rw [Finset.sum_congr rfl (fun L hL => od_card_P (hF L hL).1), Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard : (F.biUnion (fun L => S.filter (fun p => p ∈ L))).card
      = ∑ L ∈ F, (S.filter (fun p => p ∈ L)).card :=
    Finset.card_biUnion (fun L hL L' hL' hne => hdisj L hL L' hL' hne)
  have hsub : F.biUnion (fun L => S.filter (fun p => p ∈ L)) ⊆ S := by
    intro s hs
    obtain ⟨L, _, hsL⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.mem_filter.mp hsL).1
  rw [← hsum, ← hcard]
  exact Finset.card_le_card hsub

private lemma od_lm_coord_x (p q : ℝ²) (t : ℝ) (l : Fin 2) :
    (AffineMap.lineMap p q t) l = p l + t * (q l - p l) := by
  simp [AffineMap.lineMap_apply] <;> ring

private lemma od_dir_mem_x (k : ℝ) {p q r : ℝ²} (hpq : p ≠ q)
    (h1 : q 0 - k * q 1 = p 0 - k * p 1) (h2 : r 0 - k * r 1 = p 0 - k * p 1) :
    r ∈ line[ℝ, p, q] := by
  have hq1 : q 0 - p 0 = k * (q 1 - p 1) := by linarith
  have hr1 : r 0 - p 0 = k * (r 1 - p 1) := by linarith
  have hd0 : q 1 - p 1 ≠ 0 := by
    intro h
    apply hpq
    have e0 : p 1 = q 1 := by linarith
    have e1 : p 0 = q 0 := by rw [h, mul_zero] at hq1; linarith
    ext l; fin_cases l
    all_goals first | simpa using e0 | simpa using e1
  set t := (r 1 - p 1) / (q 1 - p 1) with ht
  have htd : t * (q 1 - p 1) = r 1 - p 1 := by rw [ht]; field_simp
  have c0 : p 1 + t * (q 1 - p 1) = r 1 := by linarith
  have c1 : p 0 + t * (q 0 - p 0) = r 0 := by
    rw [hq1]
    have : t * (k * (q 1 - p 1)) = k * (r 1 - p 1) := by rw [← htd]; ring
    linarith
  have key : AffineMap.lineMap p q t = r := by
    ext l; rw [od_lm_coord_x]; fin_cases l
    all_goals first | simpa using c0 | simpa using c1
  rw [← key]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

private lemma od_dir_val_x (k : ℝ) {p q r : ℝ²} (h1 : q 0 - k * q 1 = p 0 - k * p 1)
    (hr : r ∈ line[ℝ, p, q]) : r 0 - k * r 1 = p 0 - k * p 1 := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  rw [od_lm_coord_x, od_lm_coord_x]
  linear_combination t * h1

private lemma od_dir_count_x (k : ℝ) (S : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - k * p 1 = q 0 - k * q 1) :
    4 * F.card ≤ S.card := by
  
  have hval : ∀ L ∈ F, ∃ c : ℝ, (∀ r ∈ L, r 0 - k * r 1 = c) ∧ ∀ r ∈ S, r 0 - k * r 1 = c → r ∈ L := by
    intro L hL
    obtain ⟨h4, p, hp, q, hq, hpL, hqL, hpq, hpqv⟩ := hF L hL
    rcases h4.1 with ⟨x, _, y, _, _, hxy⟩
    have hLe : L = line[ℝ, p, q] := by
      rw [← hxy] at hpL hqL ⊢
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq).symm
    refine ⟨p 0 - k * p 1, ?_, ?_⟩
    · intro r hr; rw [hLe] at hr; exact od_dir_val_x k hpqv.symm hr
    · intro r _ hr; rw [hLe]; exact od_dir_mem_x k hpq hpqv.symm hr
  have hdisj : ∀ L ∈ F, ∀ L' ∈ F, L ≠ L' → Disjoint (S.filter (fun p => p ∈ L)) (S.filter (fun p => p ∈ L')) := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro s hs hs'
    rw [Finset.mem_filter] at hs hs'
    obtain ⟨c, hcL, hcS⟩ := hval L hL
    obtain ⟨c', hcL', _⟩ := hval L' hL'
    obtain ⟨h4', p, hp, q, hq, hpL', hqL', hpq, _⟩ := hF L' hL'
    have e1 : c = c' := by rw [← hcL s hs.2, hcL' s hs'.2]
    have hpL : p ∈ L := hcS p hp (by rw [hcL' p hpL', e1])
    have hqL : q ∈ L := hcS q hq (by rw [hcL' q hqL', e1])
    exact hne (od_line_eq_of_two (hF L hL).1 h4' hpq hpL hqL hpL' hqL')
  have hsum : ∑ L ∈ F, (S.filter (fun p => p ∈ L)).card = 4 * F.card := by
    rw [Finset.sum_congr rfl (fun L hL => od_card_P (hF L hL).1), Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard : (F.biUnion (fun L => S.filter (fun p => p ∈ L))).card
      = ∑ L ∈ F, (S.filter (fun p => p ∈ L)).card :=
    Finset.card_biUnion (fun L hL L' hL' hne => hdisj L hL L' hL' hne)
  have hsub : F.biUnion (fun L => S.filter (fun p => p ∈ L)) ⊆ S := by
    intro s hs
    obtain ⟨L, _, hsL⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.mem_filter.mp hsL).1
  rw [← hsum, ← hcard]
  exact Finset.card_le_card hsub

theorem leaf : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3.H1
  intro T A hA
  constructor
  · exact od_dir_count_x 0 T (A.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0))
      (fun L hL => by
        obtain ⟨hLA, p, hp, q, hq, hpL, hqL, hpq, he⟩ := Finset.mem_filter.mp hL
        exact ⟨hA L hLA, p, hp, q, hq, hpL, hqL, hpq, by rw [he]; ring⟩)
  · exact od_dir_count_y 0 T (A.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1))
      (fun L hL => by
        obtain ⟨hLA, p, hp, q, hq, hpL, hqL, hpq, he⟩ := Finset.mem_filter.mp hL
        exact ⟨hA L hLA, p, hp, q, hq, hpL, hqL, hpq, by rw [he]; ring⟩)

end ODStep_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3.H1 := ODStep_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3_H1.leaf
