import OMAReductions.R_Erdos393_erdos_393_R1_H1_R1
import Mathlib

/-!
# Erdos393.erdos_393.R1.H1.R1.H2: the coprime triple from `a (a + m) = n!`

Put `x = 2a + m`, so `x² = m² + 4·n!`. With `g = gcd(m², 4·n!)` write `m² = g A`, `4·n! = g B`,
`x² = g C`. Then `A + B = C`, `A` and `B` are coprime (division by the gcd), hence so are `A, C`
and `B, C`. Since `g ≤ m²`, `x² = g C ≤ m² C`. For the radical,
`rad(ABC) ≤ rad A · rad B · rad C ≤ rad(m²) · rad(4·n!) · rad(x²) ≤ m · (2 · primorial n) · x`,
and `primorial n ≤ 4ⁿ`. The edge cases `n ≤ 1` (`n! = 1`) need nothing special.

The radical helper lemmas follow our proof of step ABC.abc.R1.H2.R2.H2.
-/

namespace OMA.Erdos393_erdos_393_R1_H1_R1_H2

open scoped Nat

private lemma rad_pos (n : ℕ) : 0 < ABC.radical n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma rad_mul_le (x y : ℕ) : ABC.radical (x * y) ≤ ABC.radical x * ABC.radical y := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp only [zero_mul, ABC.radical, Nat.primeFactors_zero, Finset.prod_empty, one_mul]
    exact rad_pos y
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp only [mul_zero, ABC.radical, Nat.primeFactors_zero, Finset.prod_empty, mul_one]
    exact rad_pos x
  unfold ABC.radical
  rw [Nat.primeFactors_mul hx.ne' hy.ne', ← Finset.prod_union_inter]
  have : 0 < (x.primeFactors ∩ y.primeFactors).prod id :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos
  exact Nat.le_mul_of_pos_right _ this

private lemma rad_pow (x k : ℕ) (hk : k ≠ 0) : ABC.radical (x ^ k) = ABC.radical x := by
  simp only [ABC.radical, Nat.primeFactors_pow _ hk]

private lemma rad_le (x : ℕ) (hx : x ≠ 0) : ABC.radical x ≤ x :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (Nat.prod_primeFactors_dvd x)

private lemma rad_mono {x y : ℕ} (h : x ∣ y) (hy : y ≠ 0) :
    ABC.radical x ≤ ABC.radical y := by
  unfold ABC.radical
  exact Finset.prod_le_prod_of_subset_of_one_le' (Nat.primeFactors_mono h hy)
    (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)

private lemma rad_factorial (n : ℕ) : ABC.radical n ! ≤ 4 ^ n := by
  refine le_trans ?_ (primorial_le_four_pow n)
  have hsub : (n !).primeFactors ⊆ {p ∈ Finset.range (n + 1) | p.Prime} := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le ((Nat.Prime.dvd_factorial hpp).mp hd), hpp⟩
  have := Finset.prod_le_prod_of_subset_of_one_le' (f := id) hsub
    (fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le)
  simpa [ABC.radical, primorial] using this

private lemma rad_four : ABC.radical 4 = 2 := by
  have : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [this, rad_pow _ _ (by norm_num)]
  simp [ABC.radical, Nat.prime_two.primeFactors]

end OMA.Erdos393_erdos_393_R1_H1_R1_H2

open OMA.Erdos393_erdos_393_R1_H1_R1_H2 in
open scoped Nat in
theorem OMA.solution : OMA.R_Erdos393_erdos_393_R1_H1_R1.H2 := by
  intro m a n hm ha
  have hsq : (2 * a + m) ^ 2 = m ^ 2 + 4 * n ! := by rw [← ha]; ring
  set x := 2 * a + m with hx
  have hx0 : x ≠ 0 := by omega
  have hm2 : 0 < m ^ 2 := by positivity
  have hf : 0 < 4 * n ! := by positivity
  set g := Nat.gcd (m ^ 2) (4 * n !) with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hm2
  have hgm : g ∣ m ^ 2 := Nat.gcd_dvd_left _ _
  have hgf : g ∣ 4 * n ! := Nat.gcd_dvd_right _ _
  have hgx : g ∣ x ^ 2 := hsq ▸ dvd_add hgm hgf
  have hcop := Nat.coprime_div_gcd_div_gcd (m := m ^ 2) (n := 4 * n !) hg0
  obtain ⟨A, hA⟩ := hgm
  obtain ⟨B, hB⟩ := hgf
  obtain ⟨C, hC⟩ := hgx
  have hAB : A.Coprime B := by
    rw [← hg, hA, hB, Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at hcop
    exact hcop
  have hsum : A + B = C := by
    have : g * (A + B) = g * C := by rw [mul_add, ← hA, ← hB, ← hC, hsq]
    exact Nat.eq_of_mul_eq_mul_left hg0 this
  have hA0 : 0 < A := Nat.pos_of_mul_pos_left (hA ▸ hm2 : 0 < g * A)
  have hB0 : 0 < B := Nat.pos_of_mul_pos_left (hB ▸ hf : 0 < g * B)
  have hC0 : 0 < C := by omega
  have hAC : A.Coprime C := by
    rw [← hsum]; exact Nat.coprime_self_add_right.mpr hAB
  have hBC : B.Coprime C := by
    rw [← hsum]; exact Nat.coprime_add_self_right.mpr hAB.symm
  refine ⟨A, B, C, hA0, hB0, hC0, ?_, hsum, ?_, ?_⟩
  · intro u hu v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first
      | exact absurd rfl huv
      | exact hAB | exact hAB.symm | exact hAC | exact hAC.symm | exact hBC | exact hBC.symm
  · have hle : g ≤ m ^ 2 := Nat.le_of_dvd hm2 ⟨A, hA⟩
    rw [hC]; exact Nat.mul_le_mul_right _ hle
  · have hrA : ABC.radical A ≤ m := by
      calc ABC.radical A ≤ ABC.radical (m ^ 2) := rad_mono ⟨g, by rw [hA, mul_comm]⟩ hm2.ne'
        _ = ABC.radical m := rad_pow _ _ (by norm_num)
        _ ≤ m := rad_le _ (by omega)
    have hrB : ABC.radical B ≤ 2 * 4 ^ n := by
      calc ABC.radical B ≤ ABC.radical (4 * n !) := rad_mono ⟨g, by rw [hB, mul_comm]⟩ hf.ne'
        _ ≤ ABC.radical 4 * ABC.radical n ! := rad_mul_le _ _
        _ ≤ 2 * 4 ^ n := by rw [rad_four]; exact Nat.mul_le_mul_left _ (rad_factorial n)
    have hrC : ABC.radical C ≤ x := by
      calc ABC.radical C ≤ ABC.radical (x ^ 2) :=
            rad_mono ⟨g, by rw [hC, mul_comm]⟩ (pow_ne_zero 2 hx0)
        _ = ABC.radical x := rad_pow _ _ (by norm_num)
        _ ≤ x := rad_le _ hx0
    calc ABC.radical (A * B * C) ≤ ABC.radical (A * B) * ABC.radical C := rad_mul_le _ _
      _ ≤ ABC.radical A * ABC.radical B * ABC.radical C :=
          Nat.mul_le_mul_right _ (rad_mul_le _ _)
      _ ≤ m * (2 * 4 ^ n) * x := by gcongr
      _ = 2 * m * 4 ^ n * x := by ring
