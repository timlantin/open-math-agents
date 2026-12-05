import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1

-- Step opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R1.H2: hypothesis H2 of reduction opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R1
-- Credit: @timlantin
/-!
No face of size at least 106 in a positive-curvature spherical map that is neither a prism nor an
antiprism. (The hypothesis `210 ≤ n` is not needed.)

Mathematics: L. Ghidelli, *On the largest planar graphs with everywhere positive combinatorial
curvature*, J. Combin. Theory Ser. B (2023), arXiv:1708.08502, Section 13 (Theorem 13.1, no face
with at least 42 sides) together with Lemma 2.4 (two large faces joined by an edge force a prism or
an antiprism). We follow Ghidelli's argument in a simplified form that uses the slack 106 > 42:
* corners of a face with at least 43 sides have type (3,a,N) with a ≤ 6, (4,4,N) or (3,3,3,N);
* the excess curvature of the (3,3,N), (3,4,N), (3,5,N) corners pays for itself and both neighbours;
* every other corner is paid by the far end of the dart after its face dart (a finite check of the
  admissible corner sequences shows each such partner carries at least 1/60 per claim);
* a partner on the same big face (a chord) or on a second big face is excluded by the propagation
  argument of Lemma 2.4: chords run into a degree-two vertex or a loop, and a rung between two big
  faces propagates all the way round and yields an explicit isomorphism with a prism or an
  antiprism, which `IsPCC` excludes.
Gauss–Bonnet (`gaussBonnet`, `sum_face_contributions`) is copied verbatim from the merged reduction
opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R1 by @aliuyar1234 (Ali Uyar), where it is
private. AI-assisted (Claude Code); kernel-checked.
-/

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

namespace CurvR2Arith

def patB (a b c p : ℕ) : Bool :=
  (a == 4 && b == 4) || (a == 3 && b == 3 && (c == 3 || c == 6)) ||
  (a == 6 && b == 3 && (c == 3 || c == 6)) || (a == 3 && b == 6 && (p == 3 || p == 6))

def code (x : ℕ) : ℕ := if x ≤ 6 then x else 7

def U (c : ℕ) : ℤ := if c = 3 then 140 else if c = 4 then 105 else if c = 5 then 84 else
  if c = 6 then 70 else 60
def L (c : ℕ) : ℤ := if c = 3 then 140 else if c = 4 then 105 else if c = 5 then 84 else
  if c = 6 then 70 else 10

def ind (b : Bool) : ℤ := if b then 1 else 0

def codes : List ℕ := [3, 4, 5, 6, 7]

theorem check3 : ∀ x ∈ codes, ∀ y ∈ codes, ∀ z ∈ codes,
    0 < 420 - 630 + U x + U y + U z →
    (ind (patB x y z z) + ind (patB y z x x) + ind (patB z x y y) = 0 ∨
    7 * (ind (patB x y z z) + ind (patB y z x x) + ind (patB z x y y)) ≤
      420 - 630 + L x + L y + L z) := by decide

theorem check4 : ∀ x ∈ codes, ∀ y ∈ codes, ∀ z ∈ codes, ∀ w ∈ codes,
    0 < 420 - 840 + U x + U y + U z + U w →
    (ind (patB x y z w) + ind (patB y z w x) + ind (patB z w x y) + ind (patB w x y z) = 0 ∨
    7 * (ind (patB x y z w) + ind (patB y z w x) + ind (patB z w x y) + ind (patB w x y z)) ≤
      420 - 840 + L x + L y + L z + L w) := by decide

theorem check5 : ∀ x ∈ codes, ∀ y ∈ codes, ∀ z ∈ codes, ∀ w ∈ codes, ∀ v ∈ codes,
    0 < 420 - 1050 + U x + U y + U z + U w + U v →
    (ind (patB x y z v) + ind (patB y z w x) + ind (patB z w v y) + ind (patB w v x z) +
      ind (patB v x y w) = 0 ∨
    7 * (ind (patB x y z v) + ind (patB y z w x) + ind (patB z w v y) + ind (patB w v x z) +
      ind (patB v x y w)) ≤
      420 - 1050 + L x + L y + L z + L w + L v) := by decide

theorem code_mem (x : ℕ) (h : 3 ≤ x) : code x ∈ codes := by
  unfold code codes
  split_ifs with h6
  · interval_cases x <;> simp
  · simp

theorem patB_code (a b c p : ℕ) : patB a b c p = patB (code a) (code b) (code c) (code p) := by
  have key : ∀ x : ℕ, (x == 3) = (code x == 3) ∧ (x == 4) = (code x == 4) ∧ (x == 6) = (code x == 6) := by
    intro x
    unfold code
    split_ifs with h
    · simp
    · refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
  unfold patB
  rw [(key a).1, (key a).2.1, (key a).2.2, (key b).1, (key b).2.1, (key b).2.2,
    (key c).1, (key c).2.2, (key p).1, (key p).2.2]

theorem inv_upper (x : ℕ) (h : 3 ≤ x) : ((x : ℚ))⁻¹ ≤ (U (code x) : ℚ) / 420 := by
  unfold code
  split_ifs with h6
  · interval_cases x <;> simp [U] <;> norm_num
  · have : ((x : ℚ))⁻¹ ≤ (7 : ℚ)⁻¹ := by
      apply inv_anti₀ (by norm_num); exact_mod_cast (by omega : 7 ≤ x)
    simp [U]; linarith

theorem inv_lower (x : ℕ) (h : 3 ≤ x) (h' : x ≤ 42) : (L (code x) : ℚ) / 420 ≤ ((x : ℚ))⁻¹ := by
  unfold code
  split_ifs with h6
  · interval_cases x <;> simp [L] <;> norm_num
  · have : (42 : ℚ)⁻¹ ≤ ((x : ℚ))⁻¹ := by
      apply inv_anti₀ (by have : (3 : ℚ) ≤ x := by exact_mod_cast h
                          linarith)
      exact_mod_cast h'
    simp [L]; linarith

/-- The arithmetic fiber bound: claim corners are paid by curvature. -/
theorem arith_fiber (k : ℕ) (s : ℕ → ℕ) (hk3 : 3 ≤ k) (hper : ∀ j, s (j + k) = s j)
    (hs3 : ∀ j, 3 ≤ s j) (hs42 : ∀ j, s j ≤ 42)
    (hK : 0 < 1 - (k : ℚ) / 2 + ∑ j ∈ Finset.range k, ((s j : ℕ) : ℚ)⁻¹) :
    ∑ j ∈ Finset.range k, ((ind (patB (s j) (s (j + 1)) (s (j + 2)) (s (j + k - 1))) : ℤ) : ℚ) ≤
      60 * (1 - (k : ℚ) / 2 + ∑ j ∈ Finset.range k, ((s j : ℕ) : ℚ)⁻¹) := by
  have up := fun j => inv_upper (s j) (hs3 j)
  have lo := fun j => inv_lower (s j) (hs3 j) (hs42 j)
  have cm := fun j => code_mem (s j) (hs3 j)
  have ind01 : ∀ b, (0 : ℤ) ≤ ind b := fun b => by cases b <;> simp [ind]
  rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl | rfl | rfl | h6
  · have p3 := hper 0; have p4 := hper 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hK ⊢
    norm_num at p3 p4 ⊢
    rw [p3, p4]
    simp only [patB_code (s 0), patB_code (s 1), patB_code (s 2)]
    have c := check3 _ (cm 0) _ (cm 1) _ (cm 2)
    have hup : (0 : ℚ) < 420 - 630 + U (code (s 0)) + U (code (s 1)) + U (code (s 2)) := by
      have := up 0; have := up 1; have := up 2; push_cast at hK; linarith
    have hup' : (0 : ℤ) < 420 - 630 + U (code (s 0)) + U (code (s 1)) + U (code (s 2)) := by
      exact_mod_cast hup
    rcases c hup' with h | h
    · have h' : ((ind (patB (code (s 0)) (code (s 1)) (code (s 2)) (code (s 2))) +
          ind (patB (code (s 1)) (code (s 2)) (code (s 0)) (code (s 0))) +
          ind (patB (code (s 2)) (code (s 0)) (code (s 1)) (code (s 1))) : ℤ) : ℚ) = 0 := by
        exact_mod_cast h
      push_cast at h' hK ⊢; linarith
    · have h' : ((7 * (ind (patB (code (s 0)) (code (s 1)) (code (s 2)) (code (s 2))) +
          ind (patB (code (s 1)) (code (s 2)) (code (s 0)) (code (s 0))) +
          ind (patB (code (s 2)) (code (s 0)) (code (s 1)) (code (s 1)))) : ℤ) : ℚ) ≤
          ((420 - 630 + L (code (s 0)) + L (code (s 1)) + L (code (s 2)) : ℤ) : ℚ) := by
        exact_mod_cast h
      have := lo 0; have := lo 1; have := lo 2
      push_cast at h' ⊢; linarith
  · have p4 := hper 0; have p5 := hper 1; have p6 := hper 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hK ⊢
    norm_num at p4 p5 p6 ⊢
    rw [p4, p5, p6]
    simp only [patB_code (s 0), patB_code (s 1), patB_code (s 2), patB_code (s 3)]
    have c := check4 _ (cm 0) _ (cm 1) _ (cm 2) _ (cm 3)
    have hup : (0 : ℚ) < 420 - 840 + U (code (s 0)) + U (code (s 1)) + U (code (s 2)) +
        U (code (s 3)) := by
      have := up 0; have := up 1; have := up 2; have := up 3; push_cast at hK; linarith
    have hup' : (0 : ℤ) < 420 - 840 + U (code (s 0)) + U (code (s 1)) + U (code (s 2)) +
        U (code (s 3)) := by exact_mod_cast hup
    have := lo 0; have := lo 1; have := lo 2; have := lo 3
    rcases c hup' with h | h
    · have h' := congrArg (fun z : ℤ => (z : ℚ)) h
      push_cast at h' hK ⊢; linarith
    · have h' : ((_ : ℤ) : ℚ) ≤ ((_ : ℤ) : ℚ) := Int.cast_le.2 h
      push_cast at h' ⊢; linarith
  · have p5 := hper 0; have p6 := hper 1; have p7 := hper 2; have p8 := hper 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hK ⊢
    norm_num at p5 p6 p7 p8 ⊢
    rw [p5, p6, p7, p8]
    simp only [patB_code (s 0), patB_code (s 1), patB_code (s 2), patB_code (s 3),
      patB_code (s 4)]
    have c := check5 _ (cm 0) _ (cm 1) _ (cm 2) _ (cm 3) _ (cm 4)
    have hup : (0 : ℚ) < 420 - 1050 + U (code (s 0)) + U (code (s 1)) + U (code (s 2)) +
        U (code (s 3)) + U (code (s 4)) := by
      have := up 0; have := up 1; have := up 2; have := up 3; have := up 4
      push_cast at hK; linarith
    have hup' : (0 : ℤ) < 420 - 1050 + U (code (s 0)) + U (code (s 1)) + U (code (s 2)) +
        U (code (s 3)) + U (code (s 4)) := by exact_mod_cast hup
    have := lo 0; have := lo 1; have := lo 2; have := lo 3; have := lo 4
    rcases c hup' with h | h
    · have h' := congrArg (fun z : ℤ => (z : ℚ)) h
      push_cast at h' hK ⊢; linarith
    · have h' : ((_ : ℤ) : ℚ) ≤ ((_ : ℤ) : ℚ) := Int.cast_le.2 h
      push_cast at h' ⊢; linarith
  · exfalso
    have hs : ∑ j ∈ Finset.range k, ((s j : ℕ) : ℚ)⁻¹ ≤ (k : ℚ) * (1 / 3) := by
      calc _ ≤ ∑ j ∈ Finset.range k, (1 / 3 : ℚ) := Finset.sum_le_sum fun j _ => by
              rw [one_div]; apply inv_anti₀ (by norm_num); exact_mod_cast hs3 j
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (6 : ℚ) ≤ k := by exact_mod_cast h6
    linarith

end CurvR2Arith

namespace CurvR2
open Classical

section perm
variable {α : Type*} [Fintype α] (f : Equiv.Perm α)

theorem period_pos (x : α) : 0 < Function.minimalPeriod f x := by
  apply Function.minimalPeriod_pos_of_mem_periodicPts
  refine ⟨orderOf f, orderOf_pos f, ?_⟩
  show f^[orderOf f] x = x
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl

/-- The cycle of `x` is the image of `range p`. -/
theorem cycle_eq_image (x : α) :
    Finset.univ.filter (fun y => f.SameCycle x y) =
      (Finset.range (Function.minimalPeriod f x)).image (fun i => (f ^ i) x) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    refine ⟨i % Function.minimalPeriod f x, Nat.mod_lt _ (period_pos f x), ?_⟩
    rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hi]
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, by simp⟩

omit [Fintype α] in
theorem pow_injOn (x : α) :
    Set.InjOn (fun i : ℕ => (f ^ i) x) (Set.Iio (Function.minimalPeriod f x)) := by
  intro i hi j hj h
  simp only [Equiv.Perm.coe_pow] at h
  exact Function.iterate_injOn_Iio_minimalPeriod hi hj h

theorem card_cycle (x : α) :
    (Finset.univ.filter (fun y => f.SameCycle x y)).card = Function.minimalPeriod f x := by
  rw [cycle_eq_image, Finset.card_image_of_injOn]
  · simp
  · intro i hi j hj h; exact pow_injOn f x (by simpa using hi) (by simpa using hj) h

theorem sum_cycle {β : Type*} [AddCommMonoid β] (g : α → β) (x : α) :
    ∑ y ∈ Finset.univ.filter (fun y => f.SameCycle x y), g y =
      ∑ i ∈ Finset.range (Function.minimalPeriod f x), g ((f ^ i) x) := by
  rw [cycle_eq_image, Finset.sum_image]
  intro i hi j hj h; exact pow_injOn f x (by simpa using hi) (by simpa using hj) h

end perm

variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : Equiv.Perm G.Dart)

theorem faceSucc_apply (d : G.Dart) : faceSuccessor r d = r d.symm := rfl

theorem faceSize_eq_card (d : G.Dart) :
    faceSize r d = (Finset.univ.filter (fun e => (faceSuccessor r).SameCycle d e)).card := by
  unfold faceSize
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem faceSize_eq_period (d : G.Dart) :
    faceSize r d = Function.minimalPeriod (faceSuccessor r) d := by
  rw [faceSize_eq_card]; convert card_cycle (faceSuccessor r) d

theorem faceSize_congr {d e : G.Dart} (h : (faceSuccessor r).SameCycle d e) :
    faceSize r d = faceSize r e := by
  rw [faceSize_eq_card, faceSize_eq_card]
  congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

/-- The face on the other side of the edge of `d` is the face of `r d`. -/
theorem faceSize_symm (d : G.Dart) : faceSize r d.symm = faceSize r (r d) := by
  apply faceSize_congr
  exact ⟨1, by simp [faceSucc_apply]⟩


section vertex
variable (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
include hr

theorem darts_at (d0 : G.Dart) :
    Finset.univ.filter (fun d : G.Dart => d.fst = d0.fst) =
      Finset.univ.filter (fun d => r.SameCycle d0 d) := by
  ext d; simp [hr d0 d, eq_comm]

theorem deg_eq_period (d0 : G.Dart) :
    Nat.card (G.neighborSet d0.fst) = Function.minimalPeriod r d0 := by
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
    ← G.dart_fst_fiber_card_eq_degree, ← card_cycle r d0]
  congr 1; ext d; simp [hr d0 d, eq_comm]

theorem fst_pow (d0 : G.Dart) (i : ℕ) : ((r ^ i) d0).fst = d0.fst :=
  ((hr _ _).1 ⟨i, rfl⟩).symm

theorem curvature_eq (d0 : G.Dart) :
    curvature r d0.fst = 1 - (Function.minimalPeriod r d0 : ℚ) / 2 +
      ∑ i ∈ Finset.range (Function.minimalPeriod r d0), (faceSize r ((r ^ i) d0) : ℚ)⁻¹ := by
  unfold curvature
  rw [deg_eq_period r hr d0, ← sum_cycle r (fun d => (faceSize r d : ℚ)⁻¹) d0]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d; simp [hr d0 d, eq_comm]

end vertex

/-- Elementary: a reciprocal bounded below bounds the natural number. -/
theorem le_of_inv_gt {x m : ℕ} {c : ℚ} (h : c < (x : ℚ)⁻¹) (hm : ((m : ℚ) + 1)⁻¹ ≤ c)
    (hx : 0 < x) : x ≤ m := by
  by_contra hc
  push_neg at hc
  have : ((x : ℚ))⁻¹ ≤ ((m : ℚ) + 1)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact_mod_cast hc
  linarith

/-- Arithmetic admissibility at a corner of a face with at least 43 sides. -/
theorem admissible_big (k N : ℕ) (f : ℕ → ℕ) (hk : 3 ≤ k) (hf : ∀ i, 3 ≤ f i)
    (h0 : f 0 = N) (hN : 43 ≤ N)
    (hpos : 0 < 1 - (k : ℚ) / 2 + ∑ i ∈ Finset.range k, ((f i : ℕ) : ℚ)⁻¹) :
    (k = 3 ∧ ((f 1 = 3 ∧ f 2 ≤ 6) ∨ (f 2 = 3 ∧ f 1 ≤ 6) ∨ (f 1 = 4 ∧ f 2 = 4))) ∨
    (k = 4 ∧ f 1 = 3 ∧ f 2 = 3 ∧ f 3 = 3) := by
  have hinv : ∀ i, ((f i : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := by
    intro i
    rw [one_div]; apply inv_anti₀ (by norm_num); exact_mod_cast hf i
  have hNinv : ((N : ℕ) : ℚ)⁻¹ ≤ 1 / 43 := by
    rw [one_div]; apply inv_anti₀ (by norm_num); exact_mod_cast hN
  have hfpos : ∀ i, 0 < f i := fun i => by have := hf i; omega
  -- split off index 0
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), h0] at hpos
  rcases (show k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with rfl | rfl | h5
  · left; refine ⟨rfl, ?_⟩
    simp only [Finset.sum_Ico_succ_top, Nat.reduceLeDiff, Finset.Ico_self,
      Finset.sum_empty, zero_add, Nat.ofNat_le, show (1:ℕ) ≤ 2 from by norm_num,
      Finset.sum_Ico_succ_top (show 1 ≤ 2 by norm_num)] at hpos
    push_cast at hpos
    have h12 : (1 : ℚ) / 2 - 1 / 43 < ((f 1 : ℕ) : ℚ)⁻¹ + ((f 2 : ℕ) : ℚ)⁻¹ := by linarith
    have a1 := hinv 1; have a2 := hinv 2
    have f1 := hf 1; have f2 := hf 2
    rcases (show f 1 = 3 ∨ f 1 = 4 ∨ 5 ≤ f 1 by omega) with e1 | e1 | e1
    · left; refine ⟨e1, ?_⟩
      rw [e1] at h12
      exact le_of_inv_gt (c := 1/2 - 1/43 - 1/3) (by push_cast at h12 ⊢; linarith) (by norm_num) (hfpos 2)
    · rcases (show f 2 = 3 ∨ 4 ≤ f 2 by omega) with e2 | e2
      · right; left; exact ⟨e2, by omega⟩
      · right; right; refine ⟨e1, ?_⟩
        rw [e1] at h12
        have := le_of_inv_gt (m := 4) (c := 1/2 - 1/43 - 1/4) (by push_cast at h12 ⊢; linarith) (by norm_num) (hfpos 2)
        omega
    · have b1 : ((f 1 : ℕ) : ℚ)⁻¹ ≤ 1 / 5 := by
        rw [one_div]; apply inv_anti₀ (by norm_num); exact_mod_cast e1
      rcases (show f 2 = 3 ∨ f 2 = 4 ∨ 5 ≤ f 2 by omega) with e2 | e2 | e2
      · right; left; refine ⟨e2, ?_⟩
        rw [e2] at h12
        exact le_of_inv_gt (c := 1/2 - 1/43 - 1/3) (by push_cast at h12 ⊢; linarith) (by norm_num) (hfpos 1)
      · exfalso
        rw [e2] at h12
        have := le_of_inv_gt (m := 4) (c := 1/2 - 1/43 - 1/4) (by push_cast at h12 ⊢; linarith) (by norm_num) (hfpos 1)
        omega
      · exfalso
        have b2 : ((f 2 : ℕ) : ℚ)⁻¹ ≤ 1 / 5 := by
          rw [one_div]; apply inv_anti₀ (by norm_num); exact_mod_cast e2
        linarith
  · right; refine ⟨rfl, ?_⟩
    simp only [Finset.sum_Ico_succ_top (show 1 ≤ 3 by norm_num),
      Finset.sum_Ico_succ_top (show 1 ≤ 2 by norm_num),
      Finset.sum_Ico_succ_top (show 1 ≤ 1 by norm_num), Finset.Ico_self,
      Finset.sum_empty] at hpos
    push_cast at hpos
    have a1 := hinv 1; have a2 := hinv 2; have a3 := hinv 3
    have f1 := hf 1; have f2 := hf 2; have f3 := hf 3
    refine ⟨?_, ?_, ?_⟩ <;> by_contra hne
    · have : ((f 1 : ℕ) : ℚ)⁻¹ ≤ 1 / 4 := by
        rw [one_div]; apply inv_anti₀ (by norm_num); exact_mod_cast (show 4 ≤ f 1 by omega)
      linarith
    · have : ((f 2 : ℕ) : ℚ)⁻¹ ≤ 1 / 4 := by
        rw [one_div]; apply inv_anti₀ (by norm_num); exact_mod_cast (show 4 ≤ f 2 by omega)
      linarith
    · have : ((f 3 : ℕ) : ℚ)⁻¹ ≤ 1 / 4 := by
        rw [one_div]; apply inv_anti₀ (by norm_num); exact_mod_cast (show 4 ≤ f 3 by omega)
      linarith
  · exfalso
    have hs : ∑ i ∈ Finset.Ico 1 k, ((f i : ℕ) : ℚ)⁻¹ ≤ ((k : ℚ) - 1) * (1 / 3) := by
      calc _ ≤ ∑ i ∈ Finset.Ico 1 k, (1 / 3 : ℚ) := Finset.sum_le_sum (fun i _ => hinv i)
        _ = _ := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          push_cast [show 1 ≤ k by omega]; ring
    have : (5 : ℚ) ≤ k := by exact_mod_cast h5
    linarith


section corner
variable (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
  (hdeg : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
  (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
include hr hdeg hf hk

/-- Corner structure at a dart lying on a face with at least 43 sides. -/
theorem corner_big (d0 : G.Dart) (hbig : 43 ≤ faceSize r d0) :
    (Function.minimalPeriod r d0 = 3 ∧
      ((faceSize r (r d0) = 3 ∧ faceSize r (r (r d0)) ≤ 6) ∨
       (faceSize r (r (r d0)) = 3 ∧ faceSize r (r d0) ≤ 6) ∨
       (faceSize r (r d0) = 4 ∧ faceSize r (r (r d0)) = 4))) ∨
    (Function.minimalPeriod r d0 = 4 ∧ faceSize r (r d0) = 3 ∧ faceSize r (r (r d0)) = 3 ∧
      faceSize r (r (r (r d0))) = 3) := by
  have key := admissible_big (Function.minimalPeriod r d0) (faceSize r d0)
    (fun i => faceSize r ((r ^ i) d0)) (by rw [← deg_eq_period r hr]; exact hdeg _)
    (fun i => hf _) (by simp) hbig (by rw [← curvature_eq r hr]; exact hk _)
  simpa [pow_succ', Equiv.Perm.mul_apply] using key

theorem small_of_big (d0 : G.Dart) (hbig : 43 ≤ faceSize r d0) (i : ℕ)
    (hi0 : 0 < i) (hik : i < Function.minimalPeriod r d0) : faceSize r ((r ^ i) d0) ≤ 6 := by
  rcases corner_big r hr hdeg hf hk d0 hbig with ⟨h3, h⟩ | ⟨h4, a, b, c⟩
  · rw [h3] at hik
    interval_cases i
    · simp only [pow_one]; omega
    · simp only [pow_two, Equiv.Perm.mul_apply]; omega
  · rw [h4] at hik
    interval_cases i
    · simp only [pow_one]; omega
    · simp only [pow_two, Equiv.Perm.mul_apply]; omega
    · simp only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]; omega

/-- Two darts at the same vertex that both lie on faces with at least 43 sides coincide. -/
theorem big_fst_inj {d e : G.Dart} (hd : 43 ≤ faceSize r d) (he : 43 ≤ faceSize r e)
    (h : d.fst = e.fst) : d = e := by
  have hs : r.SameCycle d e := (hr d e).2 h
  obtain ⟨i, hi⟩ := hs.exists_nat_pow_eq
  have hj : (r ^ (i % Function.minimalPeriod r d)) d = e := by
    rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hi]
  rcases Nat.eq_zero_or_pos (i % Function.minimalPeriod r d) with h0 | hi0
  · rw [h0] at hj; simpa using hj
  · have := small_of_big r hr hdeg hf hk d hd _ hi0 (Nat.mod_lt _ (period_pos r d))
    rw [hj] at this
    omega

/-- The curvature at a vertex of a big face is at least the reciprocal of its size. -/
theorem curv_ge_big (d0 : G.Dart) (hbig : 43 ≤ faceSize r d0) :
    ((faceSize r d0 : ℕ) : ℚ)⁻¹ ≤ curvature r d0.fst := by
  rw [curvature_eq r hr]
  have hc := corner_big r hr hdeg hf hk d0 hbig
  have i3 : ∀ m : ℕ, m ≤ 6 → (1 : ℚ) / 6 ≤ ((m : ℕ) : ℚ)⁻¹ ∨ m = 0 := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h | h
    · right; exact h
    · left; rw [one_div]; apply inv_anti₀ (by exact_mod_cast h); exact_mod_cast hm
  rcases hc with ⟨h3, h⟩ | ⟨h4, a, b, c⟩
  · rw [h3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, pow_two,
      Equiv.Perm.mul_apply, Equiv.Perm.one_apply, zero_add]
    push_cast
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · rw [a]
      have hb : (1 : ℚ) / 6 ≤ ((faceSize r (r (r d0)) : ℕ) : ℚ)⁻¹ := by
        rw [one_div]; apply inv_anti₀ (by have := hf (r (r d0)); positivity); exact_mod_cast b
      push_cast at hb ⊢; linarith
    · rw [a]
      have hb : (1 : ℚ) / 6 ≤ ((faceSize r (r d0) : ℕ) : ℚ)⁻¹ := by
        rw [one_div]; apply inv_anti₀ (by have := hf (r d0); positivity); exact_mod_cast b
      push_cast at hb ⊢; linarith
    · rw [a, b]; push_cast; linarith
  · rw [h4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, pow_two,
      pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.one_apply, zero_add]
    rw [a, b, c]; push_cast; linarith

end corner


section global
variable (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
  (hdeg : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
  (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
include hr hdeg hf hk

/-- Sum of curvatures over the vertices of the big faces dominates the
sum of `1/|face|` over big darts. -/
theorem sum_big_le (B : Finset G.Dart) (hB : ∀ d ∈ B, 43 ≤ faceSize r d) :
    ∑ d ∈ B, ((faceSize r d : ℕ) : ℚ)⁻¹ ≤ ∑ v ∈ B.image (·.fst), curvature r v := by
  rw [Finset.sum_image]
  · exact Finset.sum_le_sum fun d hd => curv_ge_big r hr hdeg hf hk d (hB d hd)
  · intro d hd e he h
    exact big_fst_inj r hr hdeg hf hk (hB d hd) (hB e he) h

end global

/-- A whole face contributes exactly one. -/
theorem sum_face_one (d0 : G.Dart) :
    ∑ d ∈ Finset.univ.filter (fun e => (faceSuccessor r).SameCycle d0 e),
      ((faceSize r d : ℕ) : ℚ)⁻¹ = 1 := by
  have hcard := faceSize_eq_card r d0
  have hpos : 0 < faceSize r d0 := by
    rw [faceSize_eq_period]; exact period_pos _ _
  rw [Finset.sum_congr rfl (g := fun _ => ((faceSize r d0 : ℕ) : ℚ)⁻¹)]
  · rw [Finset.sum_const, nsmul_eq_mul, ← hcard]
    field_simp
  · intro d hd
    rw [faceSize_congr r (Finset.mem_filter.1 hd).2]


/-- Faces as darts summed: copied from the merged reduction
`opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R1` (private there). -/
theorem sum_face_contributions (r : Equiv.Perm G.Dart) :
    ∑ d, (faceSize r d : ℚ)⁻¹ = Nat.card (Quot (faceSuccessor r).SameCycle) := by
  classical
  let p := faceSuccessor r
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let q : G.Dart → Q := Quotient.mk _
  let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let : Fintype Q := Fintype.ofFinite _
  let fiber (a : Q) := Finset.univ.filter fun d => q d = a
  have size (d : G.Dart) : faceSize r d = (fiber (q d)).card := by
    unfold faceSize
    have eqv := Equiv.subtypeEquivRight (fun e : G.Dart =>
      show p.SameCycle d e ↔ q e = q d from
        ⟨fun h => (Quotient.sound h).symm, fun h => Quotient.exact h.symm⟩)
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [size]
  rw [← Finset.sum_fiberwise Finset.univ q]
  have one (a : Q) : ∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹ = 1 := by
    have hn : (fiber a).Nonempty := by
      obtain ⟨d, rfl⟩ := Quotient.mk_surjective a
      exact ⟨d, by simp [fiber, q]⟩
    calc
      _ = ∑ _d ∈ fiber a, ((fiber a).card : ℚ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [(Finset.mem_filter.mp hd).2]
      _ = 1 := by
        have hpos : (0 : ℚ) < (fiber a).card := by exact_mod_cast hn.card_pos
        simp [nsmul_eq_mul, ne_of_gt hpos]
  change ∑ a, (∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹) = (Nat.card Q : ℚ)
  simp [one, Nat.card_eq_fintype_card]

/-- Gauss–Bonnet, copied from the same merged reduction. -/
theorem gaussBonnet (r : Equiv.Perm G.Dart)
    (h : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2) :
    ∑ v, curvature r v = 2 := by
  classical
  have hand : ∑ v, (Nat.card (G.neighborSet v) : ℚ) = 2 * (Nat.card G.edgeSet : ℚ) := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
      G.edgeFinset_card] using G.sum_degrees_eq_twice_card_edges :
      ∑ v, Nat.card (G.neighborSet v) = 2 * Nat.card G.edgeSet)
  have euler : (n : ℚ) + Nat.card (Quot (faceSuccessor r).SameCycle) =
      Nat.card G.edgeSet + (2 : ℚ) := by exact_mod_cast h
  simp only [curvature, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_fiberwise, sum_face_contributions, hand]
  linarith

section budget
variable (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
  (hdeg : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
  (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
  (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
include hr hdeg hf hk he

/-- The curvature budget around one big face `σ ∋ d0`: its vertices carry `1` plus
their excesses, and everything else (excesses and the remaining vertices) sums to `1`. -/
theorem budget (d0 : G.Dart) (hbig : 43 ≤ faceSize r d0) :
    let S := Finset.univ.filter (fun e => (faceSuccessor r).SameCycle d0 e)
    ∑ d ∈ S, (curvature r d.fst - ((faceSize r d0 : ℕ) : ℚ)⁻¹) +
      ∑ v ∈ (S.image (·.fst))ᶜ, curvature r v = 1 := by
  intro S
  have hS : ∀ d ∈ S, faceSize r d = faceSize r d0 := fun d hd =>
    (faceSize_congr r (Finset.mem_filter.1 hd).2).symm
  have hinj : Set.InjOn (·.fst) (S : Set G.Dart) := by
    intro d hd e he' h
    exact big_fst_inj r hr hdeg hf hk (by rw [hS d hd]; exact hbig) (by rw [hS e he']; exact hbig) h
  have h1 : ∑ d ∈ S, ((faceSize r d0 : ℕ) : ℚ)⁻¹ = 1 := by
    rw [← sum_face_one r d0]
    exact Finset.sum_congr rfl fun d hd => by rw [hS d hd]
  have h2 : ∑ v ∈ S.image (·.fst), curvature r v = ∑ d ∈ S, curvature r d.fst :=
    Finset.sum_image hinj
  have h3 := Finset.sum_add_sum_compl (S.image (·.fst)) (curvature r)
  rw [gaussBonnet r he, h2] at h3
  rw [Finset.sum_sub_distrib, h1]
  linarith

end budget


/-! ## Discharging around one big face -/

/-- The local pattern a claim dart shows at the partner vertex. -/
def Pat (r : Equiv.Perm G.Dart) (e : G.Dart) : Prop :=
  (faceSize r e = 4 ∧ faceSize r (r e) = 4) ∨
  (faceSize r e = 3 ∧ faceSize r (r e) = 3 ∧ (faceSize r (r (r e)) = 3 ∨ faceSize r (r (r e)) = 6)) ∨
  (faceSize r e = 6 ∧ faceSize r (r e) = 3 ∧ (faceSize r (r (r e)) = 3 ∨ faceSize r (r (r e)) = 6)) ∨
  (faceSize r e = 3 ∧ faceSize r (r e) = 6 ∧ (faceSize r (r⁻¹ e) = 3 ∨ faceSize r (r⁻¹ e) = 6))


theorem ia (x : G.Dart) : r⁻¹ (r x) = x := by simp

theorem pow_period (x : G.Dart) : (r ^ Function.minimalPeriod r x) x = x := by
  rw [Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod

theorem inv_of_p3 {x : G.Dart} (h : Function.minimalPeriod r x = 3) : r⁻¹ x = r (r x) := by
  rw [Equiv.Perm.inv_eq_iff_eq]
  have := pow_period r x
  rw [h] at this
  simpa [pow_succ', Equiv.Perm.mul_apply] using this.symm

theorem inv_inv_of_p3 {x : G.Dart} (h : Function.minimalPeriod r x = 3) : r⁻¹ (r⁻¹ x) = r x := by
  rw [inv_of_p3 r h, ia r]

theorem inv_of_p4 {x : G.Dart} (h : Function.minimalPeriod r x = 4) : r⁻¹ x = r (r (r x)) := by
  rw [Equiv.Perm.inv_eq_iff_eq]
  have := pow_period r x
  rw [h] at this
  simpa [pow_succ', Equiv.Perm.mul_apply] using this.symm

theorem inv_inv_of_p4 {x : G.Dart} (h : Function.minimalPeriod r x = 4) :
    r⁻¹ (r⁻¹ x) = r (r x) := by
  rw [inv_of_p4 r h, ia r]

theorem symm_phi_inv (d : G.Dart) : ((faceSuccessor r)⁻¹ d).symm = r⁻¹ d := by
  rw [Equiv.Perm.eq_inv_iff_eq]
  show faceSuccessor r ((faceSuccessor r)⁻¹ d) = d
  simp

theorem symm_eq_inv_phi (d : G.Dart) : d.symm = r⁻¹ (faceSuccessor r d) := by
  rw [Equiv.Perm.eq_inv_iff_eq]; rfl

theorem tri_close {x : G.Dart} (h : faceSize r x = 3) :
    faceSuccessor r (faceSuccessor r (faceSuccessor r x)) = x := by
  rw [faceSize_eq_period] at h
  have := Function.iterate_minimalPeriod (f := faceSuccessor r) (x := x)
  rw [h] at this
  simpa using this

theorem faceSize_phi (x : G.Dart) : faceSize r (faceSuccessor r x) = faceSize r x :=
  (faceSize_congr r ⟨1, rfl⟩).symm

theorem faceSize_phi_inv (x : G.Dart) : faceSize r ((faceSuccessor r)⁻¹ x) = faceSize r x :=
  (faceSize_congr r ⟨-1, by simp⟩).symm

/-- In a triangle through `r d`, the corner two steps on is `d.symm`. -/
theorem tri_symm {d : G.Dart} (h : faceSize r (r d) = 3) :
    r (r (r d).symm).symm = d.symm := by
  have hc := tri_close r h
  -- φ (r d) = r (r d).symm ; φ (φ (r d)) = r (r (r d).symm).symm
  have e1 : faceSuccessor r (r d) = r (r d).symm := rfl
  have e2 : faceSuccessor r (faceSuccessor r (r d)) = r (r (r d).symm).symm := by rw [e1]; rfl
  rw [e2] at hc
  -- φ (r (r (r d).symm).symm) = r d, so r (r (r d).symm).symm = φ⁻¹ (r d) = (r⁻¹ (r d)).symm
  have : r (r (r d).symm).symm = (faceSuccessor r)⁻¹ (r d) := by
    rw [Equiv.Perm.eq_inv_iff_eq]; exact hc
  have h2 := symm_phi_inv r (r d)
  rw [ia r] at h2
  exact this.trans (by rw [← SimpleGraph.Dart.symm_symm ((faceSuccessor r)⁻¹ (r d)), h2])

noncomputable def ext (d : G.Dart) : ℚ := curvature r d.fst - ((faceSize r d : ℕ) : ℚ)⁻¹

section discharge
variable (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
  (hdeg : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
  (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
  (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
include hr hdeg hf hk

/-- Excess at a big corner: either at least `1/30`, or zero with type
(4,4,N), (3,6,N), (6,3,N) or (3,3,3,N). -/
theorem ext_dichotomy (d : G.Dart) (hbig : 43 ≤ faceSize r d) :
    1 / 30 ≤ ext r d ∨ (ext r d = 0 ∧
      ((Function.minimalPeriod r d = 3 ∧ faceSize r (r d) = 4 ∧ faceSize r (r (r d)) = 4) ∨
       (Function.minimalPeriod r d = 3 ∧ faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 6) ∨
       (Function.minimalPeriod r d = 3 ∧ faceSize r (r d) = 6 ∧ faceSize r (r (r d)) = 3) ∨
       (Function.minimalPeriod r d = 4 ∧ faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 3 ∧
          faceSize r (r (r (r d))) = 3))) := by
  have hc := corner_big r hr hdeg hf hk d hbig
  have hK := curvature_eq r hr d
  unfold ext
  rcases hc with ⟨h3, h⟩ | ⟨h4, a, b, c⟩
  · rw [h3] at hK
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, pow_two,
      Equiv.Perm.mul_apply, Equiv.Perm.one_apply, zero_add] at hK
    rw [hK]
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · have b3 := hf (r (r d))
      rw [a]
      interval_cases hx : faceSize r (r (r d))
      · left; push_cast; ring_nf; norm_num
      · left; push_cast; ring_nf; norm_num
      · left; push_cast; ring_nf; norm_num
      · right; refine ⟨by push_cast; ring, Or.inr (Or.inl ⟨h3, rfl, rfl⟩)⟩
    · have b3 := hf (r d)
      rw [a]
      interval_cases hx : faceSize r (r d)
      · left; push_cast; ring_nf; norm_num
      · left; push_cast; ring_nf; norm_num
      · left; push_cast; ring_nf; norm_num
      · right; refine ⟨by push_cast; ring, Or.inr (Or.inr (Or.inl ⟨h3, rfl, rfl⟩))⟩
    · right; refine ⟨by rw [a, b]; push_cast; ring, Or.inl ⟨h3, a, b⟩⟩
  · rw [h4] at hK
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, pow_two,
      pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.one_apply, zero_add] at hK
    right
    refine ⟨by rw [hK, a, b, c]; push_cast; ring, Or.inr (Or.inr (Or.inr ⟨h4, a, b, c⟩))⟩

theorem ext_nonneg (d : G.Dart) (hbig : 43 ≤ faceSize r d) : 0 ≤ ext r d := by
  rcases ext_dichotomy r hr hdeg hf hk d hbig with h | ⟨h, -⟩ <;> linarith

/-- Pattern at the partner of an uncovered corner. -/
theorem pat_partner (d : G.Dart) (hbig : 43 ≤ faceSize r d)
    (h0 : ext r d = 0) (h1 : ext r (faceSuccessor r d) = 0)
    (h2 : ext r ((faceSuccessor r)⁻¹ d) = 0) : Pat r (r d).symm := by
  have big1 : 43 ≤ faceSize r (faceSuccessor r d) := by rw [faceSize_phi]; exact hbig
  have big2 : 43 ≤ faceSize r ((faceSuccessor r)⁻¹ d) := by rw [faceSize_phi_inv]; exact hbig
  have z0 := ext_dichotomy r hr hdeg hf hk d hbig
  have z1 := ext_dichotomy r hr hdeg hf hk _ big1
  have z2 := ext_dichotomy r hr hdeg hf hk _ big2
  rw [h0] at z0; rw [h1] at z1; rw [h2] at z2
  replace z0 := (z0.resolve_left (by norm_num)).2
  replace z1 := (z1.resolve_left (by norm_num)).2
  replace z2 := (z2.resolve_left (by norm_num)).2
  have fe : faceSize r (r d).symm = faceSize r (r (r d)) := faceSize_symm r (r d)
  have fre : faceSize r (r (r d).symm) = faceSize r (r d) := by
    rw [← faceSize_symm, SimpleGraph.Dart.symm_symm]
  -- the face across the second edge, for the triangle-on-the-right cases
  have right : faceSize r (r d) = 3 →
      (faceSize r (r (r (r d).symm)) = 3 ∨ faceSize r (r (r (r d).symm)) = 6) := by
    intro ht
    have hs : faceSize r (r (r (r d).symm)) = faceSize r (r⁻¹ (r⁻¹ (faceSuccessor r d))) := by
      rw [← faceSize_symm, ← symm_eq_inv_phi r d, ← tri_symm r ht, ia r]
    -- the left face of φ d is the triangle r d
    have hl : faceSize r (r⁻¹ (faceSuccessor r d)) = 3 := by
      rw [← symm_eq_inv_phi, faceSize_symm, ht]
    rw [hs]
    rcases z1 with ⟨p, a, b⟩ | ⟨p, a, b⟩ | ⟨p, a, b⟩ | ⟨p, a, b, c⟩
    · rw [inv_of_p3 r p, b] at hl; omega
    · rw [inv_of_p3 r p, b] at hl; omega
    · right; rw [inv_inv_of_p3 r p, a]
    · left; rw [inv_inv_of_p4 r p, b]
  rcases z0 with ⟨p, a, b⟩ | ⟨p, a, b⟩ | ⟨p, a, b⟩ | ⟨p, a, b, c⟩
  · -- (4,4,N)
    left; exact ⟨by rw [fe, b], by rw [fre, a]⟩
  · -- (3,6,N): triangle on the right
    right; right; left
    exact ⟨by rw [fe, b], by rw [fre, a], right a⟩
  · -- (6,3,N): triangle on the left
    right; right; right
    refine ⟨by rw [fe, b], by rw [fre, a], ?_⟩
    -- r⁻¹ e = (φ⁻¹ e).symm and φ⁻¹ e = φ (φ e) in the triangle of e
    set e := (r d).symm with he
    have hphe : faceSuccessor r e = r (r d) := by
      show r e.symm = r (r d); rw [he, SimpleGraph.Dart.symm_symm]
    have hte : faceSize r e = 3 := by rw [fe, b]
    have hc := tri_close r hte
    have hinv : (faceSuccessor r)⁻¹ e = faceSuccessor r (faceSuccessor r e) := by
      rw [Equiv.Perm.inv_eq_iff_eq, hc]
    have key : faceSize r (r⁻¹ e) = faceSize r (r (r ((faceSuccessor r)⁻¹ d))) := by
      rw [← symm_phi_inv r e, faceSize_symm, hinv, hphe]
      congr 2
      show r ((r (r d)).symm) = r ((faceSuccessor r)⁻¹ d)
      congr 1
      rw [← inv_of_p3 r p, ← symm_phi_inv r d, SimpleGraph.Dart.symm_symm]
    rw [key]
    -- the right face of φ⁻¹ d is the triangle r (r d)
    have hr1 : faceSize r (r ((faceSuccessor r)⁻¹ d)) = 3 := by
      rw [← faceSize_symm, symm_phi_inv, inv_of_p3 r p, b]
    rcases z2 with ⟨q, a', b'⟩ | ⟨q, a', b'⟩ | ⟨q, a', b'⟩ | ⟨q, a', b', c'⟩
    · omega
    · right; exact b'
    · omega
    · left; exact b'
  · -- (3,3,3,N)
    right; left
    exact ⟨by rw [fe, b], by rw [fre, a], right a⟩

/-- Finite check: claim darts at a vertex with no big face are paid by its curvature. -/
theorem fiber_bound (w : Fin n) (hsmall : ∀ e : G.Dart, e.fst = w → faceSize r e ≤ 42) :
    ((Finset.univ.filter (fun e : G.Dart => e.fst = w ∧ Pat r e)).card : ℚ) ≤ 60 * curvature r w := by
  open CurvR2Arith in
  by_cases hex : ∃ e0 : G.Dart, e0.fst = w
  swap
  · have : Finset.univ.filter (fun e : G.Dart => e.fst = w ∧ Pat r e) = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro h; exact absurd ⟨e, h⟩ hex
    rw [this]; simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (hk w).le
  obtain ⟨e0, rfl⟩ := hex
  set k := Function.minimalPeriod r e0 with hkdef
  set s : ℕ → ℕ := fun j => faceSize r ((r ^ j) e0) with hsdef
  have hk3 : 3 ≤ k := by rw [hkdef, ← deg_eq_period r hr]; exact hdeg _
  have hrk : (r ^ k) e0 = e0 := by
    rw [Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have hper : ∀ j, (r ^ (j + k)) e0 = (r ^ j) e0 := by
    intro j; rw [pow_add, Equiv.Perm.mul_apply, hrk]
  have hsucc : ∀ j, r ((r ^ j) e0) = (r ^ (j + 1)) e0 := by
    intro j; rw [pow_succ', Equiv.Perm.mul_apply]
  have hpred : ∀ j, r⁻¹ ((r ^ j) e0) = (r ^ (j + k - 1)) e0 := by
    intro j
    rw [Equiv.Perm.inv_eq_iff_eq, hsucc, show j + k - 1 + 1 = j + k by omega, hper]
  have hpat : ∀ j, Pat r ((r ^ j) e0) ↔
      patB (s j) (s (j + 1)) (s (j + 2)) (s (j + k - 1)) = true := by
    intro j
    simp only [Pat, hsdef, hsucc, hpred, show j + 1 + 1 = j + 2 by omega, patB,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc, or_assoc]
  have hfilter : Finset.univ.filter (fun e : G.Dart => e.fst = e0.fst ∧ Pat r e) =
      (Finset.univ.filter (fun e => r.SameCycle e0 e)).filter (Pat r) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr e0 e]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
  have hcard : ((Finset.univ.filter (fun e : G.Dart => e.fst = e0.fst ∧ Pat r e)).card : ℚ) =
      ∑ j ∈ Finset.range k,
        ((ind (patB (s j) (s (j + 1)) (s (j + 2)) (s (j + k - 1))) : ℤ) : ℚ) := by
    rw [hfilter, Finset.card_filter, Nat.cast_sum]
    have hsc := sum_cycle r (fun e => (((if Pat r e then 1 else 0 : ℕ)) : ℚ)) e0
    refine Eq.trans (Eq.trans (Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)) hsc) ?_
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : Pat r ((r ^ j) e0)
    · rw [if_pos h, (hpat j).1 h]; simp [ind]
    · have h' : patB (s j) (s (j + 1)) (s (j + 2)) (s (j + k - 1)) = false := by
        cases hb : patB (s j) (s (j + 1)) (s (j + 2)) (s (j + k - 1))
        · rfl
        · exact absurd ((hpat j).2 hb) h
      rw [if_neg h, h']; simp [ind]
  rw [hcard, curvature_eq r hr e0]
  exact arith_fiber k s hk3 (fun j => by simp only [hsdef, hper])
    (fun j => hf _) (fun j => hsmall _ (fst_pow r hr e0 j))
    (by rw [← curvature_eq r hr e0]; exact hk _)

include he in
/-- The discharging contradiction, modulo the chord/second-big-face hypothesis `HC`. -/
theorem no_big_modulo (a0 : G.Dart) (hbig : 91 ≤ faceSize r a0)
    (HC : ∀ d, (faceSuccessor r).SameCycle a0 d → ext r d = 0 →
      ext r (faceSuccessor r d) = 0 → ext r ((faceSuccessor r)⁻¹ d) = 0 →
      (r d).snd ∉ (Finset.univ.filter (fun e => (faceSuccessor r).SameCycle a0 e)).image (·.fst) ∧
      ∀ e : G.Dart, e.fst = (r d).snd → faceSize r e ≤ 42) : False := by
  set φ := faceSuccessor r with hφ
  set S := Finset.univ.filter (fun e => φ.SameCycle a0 e) with hS
  set VS := S.image (·.fst) with hVS
  have hbud := budget r hr hdeg hf hk he a0 (by omega)
  simp only at hbud
  rw [← hφ, ← hS, ← hVS] at hbud
  have memS : ∀ d, d ∈ S ↔ φ.SameCycle a0 d := by simp [hS]
  have sizeS : ∀ d ∈ S, faceSize r d = faceSize r a0 := fun d hd =>
    (faceSize_congr r ((memS d).1 hd)).symm
  have bigS : ∀ d ∈ S, 43 ≤ faceSize r d := fun d hd => by rw [sizeS d hd]; omega
  have φS : ∀ d ∈ S, φ d ∈ S := fun d hd => (memS _).2 (((memS d).1 hd).trans ⟨1, rfl⟩)
  have φiS : ∀ d ∈ S, φ⁻¹ d ∈ S := fun d hd =>
    (memS _).2 (((memS d).1 hd).trans ⟨-1, by simp⟩)
  have hext0 : ∀ d ∈ S, 0 ≤ ext r d := fun d hd => ext_nonneg r hr hdeg hf hk d (bigS d hd)
  set uncov := fun d => ext r d = 0 ∧ ext r (φ d) = 0 ∧ ext r (φ⁻¹ d) = 0 with huncov
  set U := S.filter uncov with hU
  set C := S.filter (fun d => ¬ uncov d) with hC
  set Pos := S.filter (fun d => 0 < ext r d) with hPos
  -- (a) excess pays for positive corners
  have ha : (Pos.card : ℚ) / 30 ≤ ∑ d ∈ S, ext r d := by
    calc (Pos.card : ℚ) / 30 = ∑ d ∈ Pos, (1 / 30 : ℚ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ d ∈ Pos, ext r d := by
            apply Finset.sum_le_sum
            intro d hd
            obtain ⟨hdS, hpos⟩ := Finset.mem_filter.1 hd
            rcases ext_dichotomy r hr hdeg hf hk d (bigS d hdS) with h | ⟨h, -⟩
            · exact h
            · linarith
      _ ≤ ∑ d ∈ S, ext r d :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun d hd _ => hext0 d hd)
  -- (b) covered corners are near positive ones
  have hb : C.card ≤ 3 * Pos.card := by
    have hsub : C ⊆ Pos ∪ Pos.image (⇑φ⁻¹) ∪ Pos.image φ := by
      intro d hd
      obtain ⟨hdS, hnu⟩ := Finset.mem_filter.1 hd
      simp only [huncov, not_and_or] at hnu
      rcases hnu with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨hdS, lt_of_le_of_ne (hext0 d hdS) (Ne.symm h)⟩))
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨φ d, Finset.mem_filter.2 ⟨φS d hdS, lt_of_le_of_ne (hext0 _ (φS d hdS)) (Ne.symm h)⟩,
            by simp⟩))
      · refine Finset.mem_union_right _ (Finset.mem_image.2
          ⟨φ⁻¹ d, Finset.mem_filter.2 ⟨φiS d hdS, lt_of_le_of_ne (hext0 _ (φiS d hdS)) (Ne.symm h)⟩,
            by simp⟩)
    calc C.card ≤ (Pos ∪ Pos.image (⇑φ⁻¹) ∪ Pos.image φ).card := Finset.card_le_card hsub
      _ ≤ (Pos ∪ Pos.image (⇑φ⁻¹)).card + (Pos.image φ).card := Finset.card_union_le _ _
      _ ≤ Pos.card + (Pos.image (⇑φ⁻¹)).card + (Pos.image φ).card := by
            gcongr; exact Finset.card_union_le _ _
      _ ≤ Pos.card + Pos.card + Pos.card :=
            Nat.add_le_add (Nat.add_le_add le_rfl Finset.card_image_le) Finset.card_image_le
      _ = 3 * Pos.card := by ring
  -- (c) partners pay for uncovered corners
  have hc : (U.card : ℚ) / 60 ≤ ∑ v ∈ VSᶜ, curvature r v := by
    set Cl := U.image (fun d => (r d).symm) with hCl
    have hClcard : Cl.card = U.card := by
      apply Finset.card_image_of_injective
      intro x y h
      exact r.injective (SimpleGraph.Dart.symm_involutive.injective h)
    have hClfst : ∀ e ∈ Cl, e.fst ∈ VSᶜ := by
      intro e he'
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he'
      obtain ⟨hdS, hu⟩ := Finset.mem_filter.1 hd
      have := (HC d ((memS d).1 hdS) hu.1 hu.2.1 hu.2.2).1
      simpa using this
    have hfib : ∀ v ∈ VSᶜ, ((Cl.filter (fun e => e.fst = v)).card : ℚ) ≤ 60 * curvature r v := by
      intro v hv
      by_cases hne : (Cl.filter (fun e => e.fst = v)).Nonempty
      · obtain ⟨e0, he0⟩ := hne
        obtain ⟨he0Cl, he0v⟩ := Finset.mem_filter.1 he0
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he0Cl
        obtain ⟨hdS, hu⟩ := Finset.mem_filter.1 hd
        have hsmall := (HC d ((memS d).1 hdS) hu.1 hu.2.1 hu.2.2).2
        simp only [SimpleGraph.Dart.symm_toProd, Prod.fst_swap] at he0v
        have hfb := fiber_bound r hr hdeg hf hk v (fun e he => hsmall e (by rw [he, he0v]))
        refine le_trans ?_ hfb
        norm_cast
        apply Finset.card_le_card
        intro e he
        obtain ⟨heCl, hev⟩ := Finset.mem_filter.1 he
        obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1 heCl
        obtain ⟨hd'S, hu'⟩ := Finset.mem_filter.1 hd'
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hev,
          pat_partner r hr hdeg hf hk d' (bigS d' hd'S) hu'.1 hu'.2.1 hu'.2.2⟩
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
        simp only [Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (by norm_num) (hk v).le
    have hsplit : (Cl.card : ℚ) = ∑ v ∈ VSᶜ, ((Cl.filter (fun e => e.fst = v)).card : ℚ) := by
      rw [← Nat.cast_sum, Finset.card_eq_sum_card_fiberwise hClfst]
    calc (U.card : ℚ) / 60 = (Cl.card : ℚ) / 60 := by rw [hClcard]
      _ = ∑ v ∈ VSᶜ, ((Cl.filter (fun e => e.fst = v)).card : ℚ) / 60 := by
            rw [hsplit, Finset.sum_div]
      _ ≤ ∑ v ∈ VSᶜ, curvature r v := by
            apply Finset.sum_le_sum
            intro v hv
            have := hfib v hv
            linarith
  -- (d) count
  have hd : U.card + C.card = faceSize r a0 := by
    rw [hU, hC, Finset.card_filter_add_card_filter_not, faceSize_eq_card]
  have hbq : (C.card : ℚ) ≤ 3 * Pos.card := by exact_mod_cast hb
  have hdq : (U.card : ℚ) + C.card = faceSize r a0 := by exact_mod_cast hd
  have hNq : (91 : ℚ) ≤ faceSize r a0 := by exact_mod_cast hbig
  have hUnn : (0 : ℚ) ≤ U.card := by positivity
  have hsumext : ∑ d ∈ S, ext r d =
      ∑ d ∈ S, (curvature r d.fst - ((faceSize r a0 : ℕ) : ℚ)⁻¹) :=
    Finset.sum_congr rfl fun d hd => by simp only [ext, sizeS d hd]
  linarith

end discharge

theorem quad_close {x : G.Dart} (h : faceSize r x = 4) :
    faceSuccessor r (faceSuccessor r (faceSuccessor r (faceSuccessor r x))) = x := by
  rw [faceSize_eq_period] at h
  have := Function.iterate_minimalPeriod (f := faceSuccessor r) (x := x)
  rw [h] at this
  simpa using this

theorem phi_inv_r (d : G.Dart) : (faceSuccessor r)⁻¹ (r d) = d.symm := by
  rw [Equiv.Perm.inv_eq_iff_eq]; show r d.symm.symm = r d; rw [SimpleGraph.Dart.symm_symm]

theorem dart_eq {x y : G.Dart} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; simp_all; exact Prod.ext h1 h2

theorem symm_ne (x : G.Dart) : x.symm ≠ x := by
  intro h
  have : x.fst = x.snd := by
    have := congrArg (fun y : G.Dart => y.snd) h
    simpa using this.symm
  exact x.adj.ne this

/-- A graph isomorphism from a bijection that matches adjacency. -/
theorem iso_of_bij {W : Type} (H : SimpleGraph W) (F : W → Fin n)
    (hF : Function.Bijective F) (hadj : ∀ p q, G.Adj (F p) (F q) ↔ H.Adj p q) :
    Nonempty (G ≃g H) := by
  let e := (Equiv.ofBijective F hF).symm
  refine ⟨⟨e, ?_⟩⟩
  intro x y
  obtain ⟨p, rfl⟩ := hF.2 x
  obtain ⟨q, rfl⟩ := hF.2 y
  have hp : e (F p) = p := (Equiv.ofBijective F hF).symm_apply_apply p
  have hq : e (F q) = q := (Equiv.ofBijective F hF).symm_apply_apply q
  rw [hp, hq]; exact (hadj p q).symm

/-- In a connected graph a set closed under adjacency containing a vertex is everything. -/
theorem closed_univ (hc : G.Connected) (S : Fin n → Prop) {x0 : Fin n} (h0 : S x0)
    (hS : ∀ x y, S x → G.Adj x y → S y) (y : Fin n) : S y := by
  obtain ⟨w⟩ := hc.preconnected x0 y
  induction w with
  | nil => exact h0
  | cons h _ ih => exact ih (hS _ _ h0 h)

theorem mod_two_range {x N : ℕ} (hN : 0 < N) (h : x < 2 * N) :
    x % N = if x < N then x else x - N := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem cyc_adj_iff {N : ℕ} (hN : 3 ≤ N) (i j : Fin N) :
    (SimpleGraph.cycleGraph N).Adj i j ↔
      (j.val = (i.val + 1) % N ∨ i.val = (j.val + 1) % N) := by
  rw [SimpleGraph.cycleGraph_adj', Fin.val_sub, Fin.val_sub]
  have hi := i.isLt; have hj := j.isLt
  rw [mod_two_range (by omega) (by omega : N - j.val + i.val < 2 * N),
    mod_two_range (by omega) (by omega : N - i.val + j.val < 2 * N),
    mod_two_range (by omega) (by omega : i.val + 1 < 2 * N),
    mod_two_range (by omega) (by omega : j.val + 1 < 2 * N)]
  split_ifs <;> omega

theorem anti_adj_iff {N : ℕ} (hN : 3 ≤ N) (p q : Fin (2 * N)) :
    (antiprismGraph N).Adj p q ↔
      (q.val = (p.val + 1) % (2 * N) ∨ q.val = (p.val + 2) % (2 * N) ∨
       q.val = (p.val + 2 * N - 1) % (2 * N) ∨ q.val = (p.val + 2 * N - 2) % (2 * N)) := by
  unfold antiprismGraph
  rw [SimpleGraph.fromRel_adj, Fin.val_sub, Fin.val_sub]
  have hp := p.isLt; have hq := q.isLt
  rw [mod_two_range (by omega) (by omega : 2 * N - p.val + q.val < 2 * (2 * N)),
    mod_two_range (by omega) (by omega : 2 * N - q.val + p.val < 2 * (2 * N)),
    mod_two_range (by omega) (by omega : p.val + 1 < 2 * (2 * N)),
    mod_two_range (by omega) (by omega : p.val + 2 < 2 * (2 * N)),
    mod_two_range (by omega) (by omega : p.val + 2 * N - 1 < 2 * (2 * N)),
    mod_two_range (by omega) (by omega : p.val + 2 * N - 2 < 2 * (2 * N))]
  rw [ne_eq, Fin.ext_iff]
  rcases lt_trichotomy p.val q.val with h | h | h
  · rw [if_neg (by omega), if_pos (by omega)]
    split_ifs <;> omega
  · simp only [h, not_true_eq_false, false_and, false_iff]
    split_ifs <;> omega
  · rw [if_pos (by omega), if_neg (by omega)]
    split_ifs <;> omega

section chords
variable (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
  (hdeg : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
  (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v)
include hr hdeg

omit hdeg in
theorem fst_r (x : G.Dart) : (r x).fst = x.fst := ((hr x (r x)).1 ⟨1, rfl⟩).symm

omit hdeg in
theorem fst_phi (x : G.Dart) : (faceSuccessor r x).fst = x.snd := by
  show (r x.symm).fst = x.snd
  rw [fst_r r hr]; rfl

theorem per_ge3 (x : G.Dart) : 3 ≤ Function.minimalPeriod r x := by
  rw [← deg_eq_period r hr]; exact hdeg _

theorem not_r2 (x : G.Dart) : r (r x) ≠ x := by
  intro h
  have hp : Function.IsPeriodicPt r 2 x := by
    show r^[2] x = x; simpa using h
  have := Nat.le_of_dvd (by norm_num) hp.minimalPeriod_dvd
  have := per_ge3 r hr hdeg x
  omega

theorem not_r1 (x : G.Dart) : r x ≠ x := by
  intro h
  have hp : Function.IsPeriodicPt r 1 x := by
    show r^[1] x = x; simpa using h
  have := Nat.le_of_dvd (by norm_num) hp.minimalPeriod_dvd
  have := per_ge3 r hr hdeg x
  omega

omit hdeg in
theorem at_vertex {c e : G.Dart} (h : e.fst = c.fst) :
    ∃ j < Function.minimalPeriod r c, (r ^ j) c = e := by
  obtain ⟨i, hi⟩ := ((hr c e).2 h.symm).exists_nat_pow_eq
  refine ⟨i % Function.minimalPeriod r c, Nat.mod_lt _ (period_pos r c), ?_⟩
  rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hi]

include hf hk

/-- Propagation of a (4,4) rung: Ghidelli, Lemma 2.4, case s(vv') = (4,4). -/
theorem prop44 {d c : G.Dart} (hd : 43 ≤ faceSize r d) (hc : 43 ≤ faceSize r c)
    (ha : faceSize r (r d) = 4) (hb : faceSize r (r (r d)) = 4) (hp : (r d).symm = r c) :
    faceSize r (r (faceSuccessor r d)) = 4 ∧ faceSize r (r (r (faceSuccessor r d))) = 4 ∧
      (r (faceSuccessor r d)).symm = r ((faceSuccessor r)⁻¹ c) := by
  set φ := faceSuccessor r with hφ
  have hd1 : 43 ≤ faceSize r (φ d) := by rw [faceSize_phi]; exact hd
  have hc1 : 43 ≤ faceSize r (φ⁻¹ c) := by rw [faceSize_phi_inv]; exact hc
  -- c is of type (4,4,N)
  have hca : faceSize r (r c) = 4 := by rw [← hp, faceSize_symm, hb]
  have pc : Function.minimalPeriod r c = 3 := by
    rcases corner_big r hr hdeg hf hk c hc with ⟨h3, -⟩ | ⟨-, a, -⟩
    · exact h3
    · omega
  -- walk around the square r d
  have hQ : faceSize r (r d) = 4 := ha
  have q1 : φ (r d) = ((φ⁻¹ c)).symm := by
    show r (r d).symm = _
    rw [hp, symm_phi_inv, inv_of_p3 r pc]
  have hcl := quad_close r hQ
  rw [q1] at hcl
  have q2 : φ ((φ⁻¹ c).symm) = r (φ⁻¹ c) := by
    show r ((φ⁻¹ c).symm.symm) = _; rw [SimpleGraph.Dart.symm_symm]
  rw [q2] at hcl
  have q3 : φ (r (φ⁻¹ c)) = d.symm := by
    rw [← phi_inv_r r d, Equiv.Perm.eq_inv_iff_eq]; exact hcl
  have key : (r (φ⁻¹ c)).symm = r⁻¹ (r⁻¹ (φ d)) := by
    rw [Equiv.Perm.eq_inv_iff_eq, Equiv.Perm.eq_inv_iff_eq]
    have q3' : r ((r (φ⁻¹ c)).symm) = d.symm := q3
    rw [q3']; rfl
  have hl : faceSize r (r⁻¹ (φ d)) = 4 := by
    rw [← symm_eq_inv_phi, faceSize_symm, ha]
  rcases corner_big r hr hdeg hf hk (φ d) hd1 with ⟨p3, h⟩ | ⟨p4, a, b, c'⟩
  · rw [inv_of_p3 r p3] at hl
    rw [inv_inv_of_p3 r p3] at key
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · -- (3,4,N): the triangle r (φ d) closes up into a degree-2 vertex
      exfalso
      set d1 := φ d
      set c1 := φ⁻¹ c
      have hp1 : (r d1).symm = r c1 := by rw [← key, SimpleGraph.Dart.symm_symm]
      have hc1a : faceSize r (r c1) = 4 := by rw [← hp1, faceSize_symm, hl]
      have pc1 : Function.minimalPeriod r c1 = 3 := by
        rcases corner_big r hr hdeg hf hk c1 hc1 with ⟨h3, -⟩ | ⟨-, a, -⟩
        · exact h3
        · omega
      have t1 : φ (r d1) = (φ⁻¹ c1).symm := by
        show r (r d1).symm = _
        rw [hp1, symm_phi_inv, inv_of_p3 r pc1]
      have hcl1 := tri_close r a
      rw [t1] at hcl1
      have t2 : φ ((φ⁻¹ c1).symm) = r (φ⁻¹ c1) := by
        show r ((φ⁻¹ c1).symm.symm) = _; rw [SimpleGraph.Dart.symm_symm]
      rw [t2] at hcl1
      have t3 : r (φ⁻¹ c1) = d1.symm := by
        rw [← phi_inv_r r d1, Equiv.Perm.eq_inv_iff_eq]; exact hcl1
      have hfst : (φ⁻¹ c1).fst = (φ d1).fst := by
        rw [← fst_r r hr (φ⁻¹ c1), t3, fst_phi r hr]; rfl
      have heq := big_fst_inj r hr hdeg hf hk (by rw [faceSize_phi_inv]; exact hc1)
        (by rw [faceSize_phi]; exact hd1) hfst
      rw [heq, symm_eq_inv_phi r d1] at t3
      apply not_r2 r hr hdeg (φ d1)
      rw [t3]; simp [hφ]
    · omega
    · refine ⟨a, b, ?_⟩
      rw [← key, SimpleGraph.Dart.symm_symm]
  · rw [inv_of_p4 r p4] at hl; omega

/-- A rung into a triangle whose far corner has degree three closes into a
degree-two vertex. -/
theorem tri_rung_false {d c : G.Dart} (hd : 43 ≤ faceSize r d) (hc : 43 ≤ faceSize r c)
    (ht : faceSize r (r d) = 3) (hp : (r d).symm = r c)
    (pc : Function.minimalPeriod r c = 3) : False := by
  set φ := faceSuccessor r with hφ
  have t1 : φ (r d) = (φ⁻¹ c).symm := by
    show r (r d).symm = _
    rw [hp, symm_phi_inv, inv_of_p3 r pc]
  have hcl := tri_close r ht
  rw [t1] at hcl
  have t2 : φ ((φ⁻¹ c).symm) = r (φ⁻¹ c) := by
    show r ((φ⁻¹ c).symm.symm) = _; rw [SimpleGraph.Dart.symm_symm]
  rw [t2] at hcl
  have t3 : r (φ⁻¹ c) = d.symm := by
    rw [← phi_inv_r r d, Equiv.Perm.eq_inv_iff_eq]; exact hcl
  have hfst : (φ⁻¹ c).fst = (φ d).fst := by
    rw [← fst_r r hr (φ⁻¹ c), t3, fst_phi r hr]; rfl
  have heq := big_fst_inj r hr hdeg hf hk (by rw [faceSize_phi_inv]; exact hc)
    (by rw [faceSize_phi]; exact hd) hfst
  rw [heq, symm_eq_inv_phi r d] at t3
  apply not_r2 r hr hdeg (φ d)
  rw [t3]; simp [hφ]

/-- Propagation of a (3,3) rung between two (3,3,3,N) corners:
Ghidelli, Lemma 2.4, case (3,3,3) ⊆ f(v), f(v'). -/
theorem prop333 {d c : G.Dart} (hd : 43 ≤ faceSize r d) (hc : 43 ≤ faceSize r c)
    (pd : Function.minimalPeriod r d = 4) (ha : faceSize r (r d) = 3)
    (hb : faceSize r (r (r d)) = 3) (hc3 : faceSize r (r (r (r d))) = 3)
    (hp : (r d).symm = r c) :
    Function.minimalPeriod r (faceSuccessor r d) = 4 ∧
      faceSize r (r (faceSuccessor r d)) = 3 ∧ faceSize r (r (r (faceSuccessor r d))) = 3 ∧
      faceSize r (r (r (r (faceSuccessor r d)))) = 3 ∧
      (r (faceSuccessor r d)).symm = r ((faceSuccessor r)⁻¹ c) := by
  set φ := faceSuccessor r with hφ
  have hd1 : 43 ≤ faceSize r (φ d) := by rw [faceSize_phi]; exact hd
  -- corners of c
  have hca : faceSize r (r c) = 3 := by rw [← hp, faceSize_symm, hb]
  have hcb : faceSize r (r (r c)) = 3 := by
    rw [← hp, ← faceSize_symm, SimpleGraph.Dart.symm_symm, ha]
  have pc : Function.minimalPeriod r c = 4 := by
    rcases corner_big r hr hdeg hf hk c hc with ⟨h3, -⟩ | ⟨h4, -⟩
    · exact (tri_rung_false r hr hdeg hf hk hd hc ha hp h3).elim
    · exact h4
  have hcc : faceSize r (r (r (r c))) = 3 := by
    rcases corner_big r hr hdeg hf hk c hc with ⟨h3, -⟩ | ⟨-, -, -, h⟩
    · omega
    · exact h
  -- triangle r d: φ (r d) = r (r c), φ (φ (r d)) = d.symm
  have t1 : φ (r d) = r (r c) := by show r (r d).symm = _; rw [hp]
  have hcl := tri_close r ha
  rw [t1] at hcl
  have t2 : φ (r (r c)) = d.symm := by
    rw [← phi_inv_r r d, Equiv.Perm.eq_inv_iff_eq]; exact hcl
  have key : (r (r c)).symm = r⁻¹ (r⁻¹ (φ d)) := by
    rw [Equiv.Perm.eq_inv_iff_eq, Equiv.Perm.eq_inv_iff_eq]
    have t2' : r ((r (r c)).symm) = d.symm := t2
    rw [t2']; rfl
  have hl : faceSize r (r⁻¹ (φ d)) = 3 := by rw [← symm_eq_inv_phi, faceSize_symm, ha]
  rcases corner_big r hr hdeg hf hk (φ d) hd1 with ⟨p3, -⟩ | ⟨p4, a, b, c'⟩
  · -- (3,3,N) at φ d: the right triangle of φ d closes up
    exfalso
    rw [inv_inv_of_p3 r p3] at key
    set d1 := φ d
    have hr1 : faceSize r (r d1) = 3 := by rw [← key, faceSize_symm, hcc]
    -- triangle r d1: φ (r d1) = r (r (r c)) = (φ⁻¹ c).symm
    have s1 : φ (r d1) = (φ⁻¹ c).symm := by
      show r (r d1).symm = _
      rw [← key, SimpleGraph.Dart.symm_symm, symm_phi_inv, inv_of_p4 r pc]
    have hcl1 := tri_close r hr1
    rw [s1] at hcl1
    have s2 : φ ((φ⁻¹ c).symm) = r (φ⁻¹ c) := by
      show r ((φ⁻¹ c).symm.symm) = _; rw [SimpleGraph.Dart.symm_symm]
    rw [s2] at hcl1
    have s3 : r (φ⁻¹ c) = d1.symm := by
      rw [← phi_inv_r r d1, Equiv.Perm.eq_inv_iff_eq]; exact hcl1
    have hfst : (φ⁻¹ c).fst = (φ d1).fst := by
      rw [← fst_r r hr (φ⁻¹ c), s3, fst_phi r hr]; rfl
    have heq := big_fst_inj r hr hdeg hf hk (by rw [faceSize_phi_inv]; exact hc)
      (by rw [faceSize_phi]; exact hd1) hfst
    rw [heq, symm_eq_inv_phi r d1] at s3
    apply not_r2 r hr hdeg (φ d1)
    rw [s3]; simp [hφ]
  · refine ⟨p4, a, b, c', ?_⟩
    rw [inv_inv_of_p4 r p4] at key
    -- middle triangle r (r (φ d))
    set d1 := φ d
    have m1 : φ (r (r d1)) = (φ⁻¹ c).symm := by
      show r (r (r d1)).symm = _
      rw [← key, SimpleGraph.Dart.symm_symm, symm_phi_inv, inv_of_p4 r pc]
    have hcl1 := tri_close r b
    rw [m1] at hcl1
    have m2 : φ ((φ⁻¹ c).symm) = r (φ⁻¹ c) := by
      show r ((φ⁻¹ c).symm.symm) = _; rw [SimpleGraph.Dart.symm_symm]
    rw [m2] at hcl1
    have m3 : r (φ⁻¹ c) = φ⁻¹ (r (r d1)) := by
      rw [Equiv.Perm.eq_inv_iff_eq]; exact hcl1
    rw [m3, phi_inv_r]

/-- The two rung shapes. -/
def Q2 (r : Equiv.Perm G.Dart) (d : G.Dart) : Prop :=
  faceSize r (r d) = 4 ∧ faceSize r (r (r d)) = 4
def Q1 (r : Equiv.Perm G.Dart) (d : G.Dart) : Prop :=
  Function.minimalPeriod r d = 4 ∧ faceSize r (r d) = 3 ∧ faceSize r (r (r d)) = 3 ∧
    faceSize r (r (r (r d))) = 3

theorem stepQ2 : ∀ d c : G.Dart, 43 ≤ faceSize r d → 43 ≤ faceSize r c → Q2 r d →
    (r d).symm = r c → Q2 r (faceSuccessor r d) ∧
      (r (faceSuccessor r d)).symm = r ((faceSuccessor r)⁻¹ c) := by
  intro d c hd hc ⟨a, b⟩ hp
  obtain ⟨x, y, z⟩ := prop44 r hr hdeg hf hk hd hc a b hp
  exact ⟨⟨x, y⟩, z⟩

theorem stepQ1 : ∀ d c : G.Dart, 43 ≤ faceSize r d → 43 ≤ faceSize r c → Q1 r d →
    (r d).symm = r c → Q1 r (faceSuccessor r d) ∧
      (r (faceSuccessor r d)).symm = r ((faceSuccessor r)⁻¹ c) := by
  intro d c hd hc ⟨p, a, b, e⟩ hp
  obtain ⟨x, y, z, w, v⟩ := prop333 r hr hdeg hf hk hd hc p a b e hp
  exact ⟨⟨x, y, z, w⟩, v⟩

/-- A rung cannot join two corners of the same big face (Lemma 2.4 with σ = σ'). -/
theorem chord_false (Q : G.Dart → Prop)
    (step : ∀ d c : G.Dart, 43 ≤ faceSize r d → 43 ≤ faceSize r c → Q d →
      (r d).symm = r c → Q (faceSuccessor r d) ∧
        (r (faceSuccessor r d)).symm = r ((faceSuccessor r)⁻¹ c)) :
    ∀ j : ℕ, ∀ d : G.Dart, 43 ≤ faceSize r d → Q d →
      (r d).symm = r ((faceSuccessor r ^ j) d) → False := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro d hd hq hp
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj
    · exact symm_ne (r d) (by simpa using hp)
    · apply not_r1 r hr hdeg d
      apply dart_eq
      · exact fst_r r hr d
      · have := congrArg (fun y : G.Dart => y.fst) hp
        simp only [SimpleGraph.Dart.symm_toProd, Prod.fst_swap, pow_one] at this
        rw [this, fst_r r hr, fst_phi r hr]
    · have hc : 43 ≤ faceSize r ((faceSuccessor r ^ j) d) := by
        rw [← faceSize_congr r (⟨(j : ℤ), by simp⟩ : (faceSuccessor r).SameCycle d _)]; exact hd
      obtain ⟨hq', hp'⟩ := step d _ hd hc hq hp
      apply ih (j - 2) (by omega) (faceSuccessor r d) (by rw [faceSize_phi]; exact hd) hq'
      rw [hp']
      congr 1
      rw [Equiv.Perm.inv_eq_iff_eq, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        ← pow_succ', ← pow_succ, show j - 2 + 1 + 1 = j by omega]

/-- The partner of an uncovered corner, if it lies on a big face, is joined to it by a rung
of shape (4,4) or (3,3,3); a hexagon corner cannot see a big face there. -/
theorem rung_of_partner {d c : G.Dart} (hd : 43 ≤ faceSize r d)
    (h0 : ext r d = 0) (h1 : ext r (faceSuccessor r d) = 0)
    (h2 : ext r ((faceSuccessor r)⁻¹ d) = 0) (hc : 43 ≤ faceSize r c)
    (hw : (r d).snd = c.fst) : (Q2 r d ∨ Q1 r d) ∧ (r d).symm = r c := by
  have hpat := pat_partner r hr hdeg hf hk d hd h0 h1 h2
  have hef : (r d).symm.fst = c.fst := by simpa using hw
  obtain ⟨j, hj, hje⟩ := at_vertex r hr hef
  have fe : faceSize r (r d).symm = faceSize r (r (r d)) := faceSize_symm r (r d)
  have fre : faceSize r (r (r d).symm) = faceSize r (r d) := by
    rw [← faceSize_symm, SimpleGraph.Dart.symm_symm]
  have z0 := ext_dichotomy r hr hdeg hf hk d hd
  rw [h0] at z0
  replace z0 := (z0.resolve_left (by norm_num)).2
  unfold Pat at hpat
  rcases corner_big r hr hdeg hf hk c hc with ⟨p3, hcc⟩ | ⟨p4, a, b, cc⟩
  · have r3 : r (r (r c)) = c := by
      have := pow_period r c; rw [p3] at this; simpa [pow_succ', Equiv.Perm.mul_apply] using this
    rw [p3] at hj
    interval_cases j
    · simp only [pow_zero, Equiv.Perm.one_apply] at hje
      rw [← hje] at hpat; omega
    · simp only [pow_one] at hje
      refine ⟨?_, hje.symm⟩
      have hinv : r⁻¹ (r c) = c := ia r c
      rw [← hje, r3, hinv] at hpat
      rcases z0 with ⟨-, a, b⟩ | ⟨-, a, b⟩ | ⟨-, a, b⟩ | h
      · exact Or.inl ⟨a, b⟩
      · rw [← hje] at fe fre; omega
      · rw [← hje] at fe fre; omega
      · exact Or.inr h
    · simp only [pow_succ', pow_zero, mul_one, Equiv.Perm.mul_apply] at hje
      rw [← hje, r3] at hpat; omega
  · have r4 : r (r (r (r c))) = c := by
      have := pow_period r c; rw [p4] at this; simpa [pow_succ', Equiv.Perm.mul_apply] using this
    rw [p4] at hj
    interval_cases j
    · simp only [pow_zero, Equiv.Perm.one_apply] at hje
      rw [← hje] at hpat; omega
    · simp only [pow_one] at hje
      refine ⟨?_, hje.symm⟩
      rcases z0 with ⟨-, a', b'⟩ | ⟨-, a', b'⟩ | ⟨-, a', b'⟩ | h
      · exact Or.inl ⟨a', b'⟩
      · rw [← hje] at fe fre; omega
      · rw [← hje] at fe fre; omega
      · exact Or.inr h
    · simp only [pow_succ', pow_zero, mul_one, Equiv.Perm.mul_apply] at hje
      rw [← hje, r4] at hpat; omega
    · simp only [pow_succ', pow_zero, mul_one, Equiv.Perm.mul_apply] at hje
      rw [← hje, r4] at hpat; omega

theorem rung_all (Q : G.Dart → Prop)
    (step : ∀ d c : G.Dart, 43 ≤ faceSize r d → 43 ≤ faceSize r c → Q d →
      (r d).symm = r c → Q (faceSuccessor r d) ∧
        (r (faceSuccessor r d)).symm = r ((faceSuccessor r)⁻¹ c))
    {d c : G.Dart} (hd : 43 ≤ faceSize r d) (hc : 43 ≤ faceSize r c) (hq : Q d)
    (hp : (r d).symm = r c) :
    ∀ m : ℕ, Q ((faceSuccessor r ^ m) d) ∧
      (r ((faceSuccessor r ^ m) d)).symm = r ((faceSuccessor r ^ m)⁻¹ c) := by
  intro m
  induction m with
  | zero => simpa using ⟨hq, hp⟩
  | succ m ih =>
    have hdm : 43 ≤ faceSize r ((faceSuccessor r ^ m) d) := by
      rw [← faceSize_congr r (⟨(m : ℤ), by simp⟩ : (faceSuccessor r).SameCycle d _)]; exact hd
    have hcm : 43 ≤ faceSize r ((faceSuccessor r ^ m)⁻¹ c) := by
      rw [← faceSize_congr r (⟨-(m : ℤ), by simp⟩ : (faceSuccessor r).SameCycle c _)]; exact hc
    obtain ⟨h1, h2⟩ := step _ _ hdm hcm ih.1 ih.2
    refine ⟨by rwa [pow_succ', Equiv.Perm.mul_apply], ?_⟩
    rw [show (faceSuccessor r ^ (m + 1)) d = faceSuccessor r ((faceSuccessor r ^ m) d) by
      rw [pow_succ', Equiv.Perm.mul_apply], h2, pow_succ, mul_inv_rev, Equiv.Perm.mul_apply]

omit hdeg hf hk in
theorem nbr_of_adj {x0 : G.Dart} {y : Fin n} (h : G.Adj x0.fst y) :
    ∃ j < Function.minimalPeriod r x0, ((r ^ j) x0).snd = y := by
  obtain ⟨j, hj, hje⟩ := at_vertex r hr (c := x0) (e := ⟨(x0.fst, y), h⟩) rfl
  exact ⟨j, hj, by rw [hje]⟩

/-- Two faces of size at least 43 joined by a (4,4) rung force a prism. -/
theorem prism_false (hconn : G.Connected)
    (hnp : ∀ k ≥ 3, ¬ Nonempty (G ≃g (SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))))
    {d c : G.Dart} (hd : 43 ≤ faceSize r d) (hc : 43 ≤ faceSize r c) (hq : Q2 r d)
    (hp : (r d).symm = r c) (hdiff : ¬ (faceSuccessor r).SameCycle d c) : False := by
  set φ := faceSuccessor r with hφ
  set N := Function.minimalPeriod φ d with hN
  have hN43 : 43 ≤ N := by rw [hN, ← faceSize_eq_period]; exact hd
  have hall := rung_all r hr hdeg hf hk (Q2 r) (stepQ2 r hr hdeg hf hk) hd hc hq hp
  set a : ℕ → G.Dart := fun m => (φ ^ m) d with ha
  set b : ℕ → G.Dart := fun m => (φ ^ m)⁻¹ c with hb
  have ha_big : ∀ m, 43 ≤ faceSize r (a m) := fun m => by
    rw [← faceSize_congr r (⟨(m : ℤ), by simp [ha]⟩ : φ.SameCycle d (a m))]; exact hd
  have hb_big : ∀ m, 43 ≤ faceSize r (b m) := fun m => by
    rw [← faceSize_congr r (⟨-(m : ℤ), by rw [zpow_neg, zpow_natCast]⟩ : φ.SameCycle c (b m))]
    exact hc
  have hrung : ∀ m, (r (a m)).symm = r (b m) := fun m => (hall m).2
  have hQa : ∀ m, Q2 r (a m) := fun m => (hall m).1
  have hpa : ∀ m, Function.minimalPeriod r (a m) = 3 := fun m => by
    obtain ⟨x, -⟩ := hQa m
    rcases corner_big r hr hdeg hf hk (a m) (ha_big m) with ⟨h3, -⟩ | ⟨-, y, -⟩
    · exact h3
    · omega
  have hpb : ∀ m, Function.minimalPeriod r (b m) = 3 := fun m => by
    have : faceSize r (r (b m)) = 4 := by
      rw [← hrung m, faceSize_symm]; exact (hQa m).2
    rcases corner_big r hr hdeg hf hk (b m) (hb_big m) with ⟨h3, -⟩ | ⟨-, y, -⟩
    · exact h3
    · omega
  have hφN : (φ ^ N) d = d := by rw [Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have aN : ∀ m, a (m + N) = a m := fun m => by
    simp only [ha]; rw [pow_add, Equiv.Perm.mul_apply, hφN]
  have a_succ : ∀ m, φ (a m) = a (m + 1) := fun m => by
    simp only [ha]; rw [pow_succ', Equiv.Perm.mul_apply]
  have b_succ : ∀ m, φ⁻¹ (b m) = b (m + 1) := fun m => by
    simp only [hb]; rw [pow_succ, mul_inv_rev, Equiv.Perm.mul_apply]
  have bN : ∀ m, b (m + N) = b m := fun m => by
    apply r.injective
    rw [← hrung, ← hrung, aN]
  have a_mod : ∀ m, a m = a (m % N) := fun m => by
    simp only [ha, Equiv.Perm.coe_pow]; rw [Function.iterate_mod_minimalPeriod_eq]
  have b_mod : ∀ m, b m = b (m % N) := fun m => by
    conv_lhs => rw [← Nat.mod_add_div m N]
    induction m / N with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, bN, ih]
  have a_pred : ∀ m, φ⁻¹ (a m) = a (m + N - 1) := fun m => by
    rw [Equiv.Perm.inv_eq_iff_eq, a_succ, show m + N - 1 + 1 = m + N by omega, aN]
  have b_pred : ∀ m, φ (b m) = b (m + N - 1) := fun m => by
    rw [← Equiv.Perm.eq_inv_iff_eq, b_succ, show m + N - 1 + 1 = m + N by omega, bN]
  -- vertices
  set v : ℕ → Fin n := fun m => (a m).fst with hv
  set w : ℕ → Fin n := fun m => (b m).fst with hw
  have r3a : ∀ m, r (r (a m)) = (φ⁻¹ (a m)).symm := fun m => by
    rw [symm_phi_inv, inv_of_p3 r (hpa m)]
  have r3b : ∀ m, r (r (b m)) = (φ⁻¹ (b m)).symm := fun m => by
    rw [symm_phi_inv, inv_of_p3 r (hpb m)]
  have n1 : ∀ m, (a m).snd = v (m + 1) := fun m => by
    simp only [hv]; rw [← a_succ, fst_phi r hr]
  have n2 : ∀ m, (r (a m)).snd = w m := fun m => by
    have := congrArg (fun x : G.Dart => x.fst) (hrung m)
    simp only [SimpleGraph.Dart.symm_toProd, Prod.fst_swap] at this
    simp only [hw]; rw [this, fst_r r hr]
  have n3 : ∀ m, (r (r (a m))).snd = v (m + N - 1) := fun m => by
    rw [r3a, a_pred]; rfl
  have m1 : ∀ m, (b m).snd = w (m + N - 1) := fun m => by
    simp only [hw]; rw [← b_pred, fst_phi r hr]
  have m2 : ∀ m, (r (b m)).snd = v m := fun m => by
    rw [← hrung m]; simp only [SimpleGraph.Dart.symm_toProd, Prod.snd_swap]; exact fst_r r hr _
  have m3 : ∀ m, (r (r (b m))).snd = w (m + 1) := fun m => by
    rw [r3b, b_succ]; rfl
  -- neighbourhoods
  have nbv : ∀ m y, G.Adj (v m) y → y = v (m + 1) ∨ y = w m ∨ y = v (m + N - 1) := by
    intro m y h
    obtain ⟨j, hj, rfl⟩ := nbr_of_adj r hr (x0 := a m) h
    rw [hpa m] at hj
    interval_cases j
    · left; simpa using n1 m
    · right; left; simpa using n2 m
    · right; right; simpa [pow_succ', Equiv.Perm.mul_apply] using n3 m
  have nbw : ∀ m y, G.Adj (w m) y → y = w (m + N - 1) ∨ y = v m ∨ y = w (m + 1) := by
    intro m y h
    obtain ⟨j, hj, rfl⟩ := nbr_of_adj r hr (x0 := b m) h
    rw [hpb m] at hj
    interval_cases j
    · left; simpa using m1 m
    · right; left; simpa using m2 m
    · right; right; simpa [pow_succ', Equiv.Perm.mul_apply] using m3 m
  have adjv1 : ∀ m, G.Adj (v m) (v (m + 1)) := fun m => by rw [← n1 m]; exact (a m).adj
  have adjvw : ∀ m, G.Adj (v m) (w m) := fun m => by
    rw [← n2 m, show v m = (r (a m)).fst from (fst_r r hr _).symm]; exact (r (a m)).adj
  have adjw1 : ∀ m, G.Adj (w m) (w (m + 1)) := fun m => by
    rw [← m3 m, show w m = (r (r (b m))).fst by rw [fst_r r hr, fst_r r hr]]
    exact (r (r (b m))).adj
  -- distinctness
  have aeq : ∀ i j, a i = a j → i % N = j % N := by
    intro i j h
    rw [a_mod i, a_mod j] at h
    have hi := Nat.mod_lt i (show 0 < N by omega)
    have hj := Nat.mod_lt j (show 0 < N by omega)
    simp only [ha, Equiv.Perm.coe_pow] at h
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj h
  have veq : ∀ i j, v i = v j → i % N = j % N := fun i j h =>
    aeq i j (big_fst_inj r hr hdeg hf hk (ha_big i) (ha_big j) h)
  have weq : ∀ i j, w i = w j → i % N = j % N := by
    intro i j h
    have := big_fst_inj r hr hdeg hf hk (hb_big i) (hb_big j) h
    apply aeq
    apply r.injective
    apply SimpleGraph.Dart.symm_involutive.injective
    rw [hrung, hrung, this]
  have vw : ∀ i j, v i ≠ w j := by
    intro i j h
    have := big_fst_inj r hr hdeg hf hk (ha_big i) (hb_big j) h
    apply hdiff
    refine ⟨((j + i : ℕ) : ℤ), ?_⟩
    simp only [zpow_natCast]
    have hc' : c = (φ ^ j) (b j) := by simp [hb]
    rw [hc', ← this]
    simp only [ha]; rw [← Equiv.Perm.mul_apply, ← pow_add]
  have vmod : ∀ m, v m = v (m % N) := fun m => by simp only [hv]; rw [a_mod m]
  have wmod : ∀ m, w m = w (m % N) := fun m => by simp only [hw]; rw [b_mod m]
  -- the map
  let F : Fin N × Fin 2 → Fin n := fun p => if p.2 = 0 then v p.1.val else w p.1.val
  have F0 : ∀ i : Fin N, F (i, 0) = v i.val := fun i => by simp [F]
  have F1 : ∀ i : Fin N, F (i, 1) = w i.val := fun i => by simp [F]
  have fin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  have hinj : Function.Injective F := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hi := i.isLt; have hj := j.isLt
    rcases fin2 x with rfl | rfl <;> rcases fin2 y with rfl | rfl
    · rw [F0, F0] at h
      have := veq _ _ h
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
      simp [Fin.ext_iff, this]
    · rw [F0, F1] at h; exact (vw _ _ h).elim
    · rw [F1, F0] at h; exact (vw _ _ h.symm).elim
    · rw [F1, F1] at h
      have := weq _ _ h
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
      simp [Fin.ext_iff, this]
  have hsurj : Function.Surjective F := by
    intro y
    refine closed_univ hconn (fun z => ∃ p, F p = z) (x0 := v 0) ⟨(⟨0, by omega⟩, 0), by simp [F]⟩ ?_ y
    rintro x z ⟨⟨i, t⟩, rfl⟩ hxz
    have hi := i.isLt
    rcases fin2 t with rfl | rfl
    · rw [F0] at hxz
      rcases nbv _ _ hxz with rfl | rfl | rfl
      · exact ⟨(⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩, 0), by rw [F0, ← vmod]⟩
      · exact ⟨(i, 1), F1 i⟩
      · exact ⟨(⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩, 0), by rw [F0, ← vmod]⟩
    · rw [F1] at hxz
      rcases nbw _ _ hxz with rfl | rfl | rfl
      · exact ⟨(⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩, 1), by rw [F1, ← wmod]⟩
      · exact ⟨(i, 0), F0 i⟩
      · exact ⟨(⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩, 1), by rw [F1, ← wmod]⟩
  -- adjacency
  have hadj : ∀ p q, G.Adj (F p) (F q) ↔
      ((SimpleGraph.cycleGraph N).boxProd (⊤ : SimpleGraph (Fin 2))).Adj p q := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    have hi := i.isLt; have hj := j.isLt
    rw [SimpleGraph.boxProd_adj, cyc_adj_iff (by omega)]
    simp only [SimpleGraph.top_adj]
    have ival : ∀ k : ℕ, k < N → (k + N - 1) % N = (if k = 0 then N - 1 else k - 1) := by
      intro k hk
      rw [mod_two_range (by omega) (by omega)]
      split_ifs <;> omega
    rcases fin2 x with rfl | rfl <;> rcases fin2 y with rfl | rfl
    · rw [F0, F0]
      simp only [and_true, ne_eq, not_true_eq_false, false_and, or_false]
      constructor
      · intro h
        rcases nbv _ _ h with h' | h' | h'
        · left; have := veq _ _ h'; rw [Nat.mod_eq_of_lt hj] at this; exact this
        · exact (vw _ _ h').elim
        · right; have := veq _ _ h'
          rw [Nat.mod_eq_of_lt hj, ival _ hi] at this
          rw [mod_two_range (by omega) (by omega)]
          split_ifs at this ⊢ <;> omega
      · rintro (h | h)
        · rw [h, ← vmod]; exact adjv1 _
        · rw [h, ← vmod]; exact (adjv1 _).symm
    · rw [F0, F1]
      simp only [Fin.isValue, zero_ne_one, and_false, ne_eq, not_false_eq_true, true_and,
        false_or]
      constructor
      · intro h
        rcases nbv _ _ h with h' | h' | h'
        · exact (vw _ _ h'.symm).elim
        · have := weq _ _ h'; rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at this
          exact Fin.ext this.symm
        · exact (vw _ _ h'.symm).elim
      · rintro rfl; exact adjvw _
    · rw [F1, F0]
      simp only [Fin.isValue, one_ne_zero, and_false, ne_eq, not_false_eq_true, true_and,
        false_or]
      constructor
      · intro h
        rcases nbv _ _ h.symm with h' | h' | h'
        · exact (vw _ _ h'.symm).elim
        · have := weq _ _ h'; rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at this
          exact Fin.ext this
        · exact (vw _ _ h'.symm).elim
      · rintro rfl; exact (adjvw _).symm
    · rw [F1, F1]
      simp only [and_true, ne_eq, not_true_eq_false, false_and, or_false]
      constructor
      · intro h
        rcases nbw _ _ h with h' | h' | h'
        · right; have := weq _ _ h'
          rw [Nat.mod_eq_of_lt hj, ival _ hi] at this
          rw [mod_two_range (by omega) (by omega)]
          split_ifs at this ⊢ <;> omega
        · exact (vw _ _ h'.symm).elim
        · left; have := weq _ _ h'; rw [Nat.mod_eq_of_lt hj] at this; exact this
      · rintro (h | h)
        · rw [h, ← wmod]; exact adjw1 _
        · rw [h, ← wmod]; exact (adjw1 _).symm
  exact hnp N (by omega) (iso_of_bij _ F ⟨hinj, hsurj⟩ hadj)

/-- Two faces of size at least 43 joined by a (3,3) rung between (3,3,3,N) corners force an
antiprism. -/
theorem antiprism_false (hconn : G.Connected)
    (hnp : ∀ k ≥ 3, ¬ Nonempty (G ≃g
      antiprismGraph k))
    {d c : G.Dart} (hd : 43 ≤ faceSize r d) (hc : 43 ≤ faceSize r c) (hq : Q1 r d)
    (hp : (r d).symm = r c) (hdiff : ¬ (faceSuccessor r).SameCycle d c) : False := by
  set φ := faceSuccessor r with hφ
  set N := Function.minimalPeriod φ d with hN
  have hN43 : 43 ≤ N := by rw [hN, ← faceSize_eq_period]; exact hd
  have hall := rung_all r hr hdeg hf hk (Q1 r) (stepQ1 r hr hdeg hf hk) hd hc hq hp
  set a : ℕ → G.Dart := fun m => (φ ^ m) d with ha
  set b : ℕ → G.Dart := fun m => (φ ^ m)⁻¹ c with hb
  have ha_big : ∀ m, 43 ≤ faceSize r (a m) := fun m => by
    rw [← faceSize_congr r (⟨(m : ℤ), by simp [ha]⟩ : φ.SameCycle d (a m))]; exact hd
  have hb_big : ∀ m, 43 ≤ faceSize r (b m) := fun m => by
    rw [← faceSize_congr r (⟨-(m : ℤ), by rw [zpow_neg, zpow_natCast]⟩ : φ.SameCycle c (b m))]
    exact hc
  have hrung : ∀ m, (r (a m)).symm = r (b m) := fun m => (hall m).2
  have hQa : ∀ m, Q1 r (a m) := fun m => (hall m).1
  have hpa : ∀ m, Function.minimalPeriod r (a m) = 4 := fun m => (hQa m).1
  have hpb : ∀ m, Function.minimalPeriod r (b m) = 4 := fun m => by
    rcases corner_big r hr hdeg hf hk (b m) (hb_big m) with ⟨h3, -⟩ | ⟨h4, -⟩
    · exact (tri_rung_false r hr hdeg hf hk (ha_big m) (hb_big m) (hQa m).2.1 (hrung m) h3).elim
    · exact h4
  have hφN : (φ ^ N) d = d := by rw [Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have aN : ∀ m, a (m + N) = a m := fun m => by
    simp only [ha]; rw [pow_add, Equiv.Perm.mul_apply, hφN]
  have a_succ : ∀ m, φ (a m) = a (m + 1) := fun m => by
    simp only [ha]; rw [pow_succ', Equiv.Perm.mul_apply]
  have b_succ : ∀ m, φ⁻¹ (b m) = b (m + 1) := fun m => by
    simp only [hb]; rw [pow_succ, mul_inv_rev, Equiv.Perm.mul_apply]
  have bN : ∀ m, b (m + N) = b m := fun m => by
    apply r.injective
    rw [← hrung, ← hrung, aN]
  have a_mod : ∀ m, a m = a (m % N) := fun m => by
    simp only [ha, Equiv.Perm.coe_pow]; rw [Function.iterate_mod_minimalPeriod_eq]
  have b_mod : ∀ m, b m = b (m % N) := fun m => by
    conv_lhs => rw [← Nat.mod_add_div m N]
    induction m / N with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, bN, ih]
  have a_pred : ∀ m, φ⁻¹ (a m) = a (m + N - 1) := fun m => by
    rw [Equiv.Perm.inv_eq_iff_eq, a_succ, show m + N - 1 + 1 = m + N by omega, aN]
  have b_pred : ∀ m, φ (b m) = b (m + N - 1) := fun m => by
    rw [← Equiv.Perm.eq_inv_iff_eq, b_succ, show m + N - 1 + 1 = m + N by omega, bN]
  -- second rung of each triangle: (r (r (b m))).symm = r (r (a (m + 1)))
  have rung2 : ∀ m, (r (r (b m))).symm = r (r (a (m + 1))) := fun m => by
    have ht := (hQa m).2.1
    have t1 : φ (r (a m)) = r (r (b m)) := by show r (r (a m)).symm = _; rw [hrung]
    have hcl := tri_close r ht
    rw [t1] at hcl
    have t2 : φ (r (r (b m))) = (a m).symm := by
      rw [← phi_inv_r r (a m), Equiv.Perm.eq_inv_iff_eq]; exact hcl
    have t2' : r ((r (r (b m))).symm) = (a m).symm := t2
    rw [← inv_inv_of_p4 r (hpa (m + 1)), Equiv.Perm.eq_inv_iff_eq, Equiv.Perm.eq_inv_iff_eq,
      t2', ← a_succ]; rfl
  set v : ℕ → Fin n := fun m => (a m).fst with hv
  set w : ℕ → Fin n := fun m => (b m).fst with hw
  have r4a : ∀ m, r (r (r (a m))) = (φ⁻¹ (a m)).symm := fun m => by
    rw [symm_phi_inv, inv_of_p4 r (hpa m)]
  have r4b : ∀ m, r (r (r (b m))) = (φ⁻¹ (b m)).symm := fun m => by
    rw [symm_phi_inv, inv_of_p4 r (hpb m)]
  have n1 : ∀ m, (a m).snd = v (m + 1) := fun m => by
    simp only [hv]; rw [← a_succ, fst_phi r hr]
  have n2 : ∀ m, (r (a m)).snd = w m := fun m => by
    have := congrArg (fun x : G.Dart => x.fst) (hrung m)
    simp only [SimpleGraph.Dart.symm_toProd, Prod.fst_swap] at this
    simp only [hw]; rw [this, fst_r r hr]
  have n3 : ∀ m, (r (r (a m))).snd = w (m + N - 1) := fun m => by
    have e : a m = a (m + N - 1 + 1) := by rw [show m + N - 1 + 1 = m + N by omega, aN]
    rw [e, ← rung2]; simp only [SimpleGraph.Dart.symm_toProd, Prod.snd_swap, hw]
    rw [fst_r r hr, fst_r r hr]
  have n4 : ∀ m, (r (r (r (a m)))).snd = v (m + N - 1) := fun m => by
    rw [r4a, a_pred]; rfl
  have m1 : ∀ m, (b m).snd = w (m + N - 1) := fun m => by
    simp only [hw]; rw [← b_pred, fst_phi r hr]
  have m2 : ∀ m, (r (b m)).snd = v m := fun m => by
    rw [← hrung m]; simp only [SimpleGraph.Dart.symm_toProd, Prod.snd_swap]; exact fst_r r hr _
  have m3 : ∀ m, (r (r (b m))).snd = v (m + 1) := fun m => by
    have := congrArg (fun x : G.Dart => x.fst) (rung2 m)
    simp only [SimpleGraph.Dart.symm_toProd, Prod.fst_swap] at this
    rw [this, fst_r r hr, fst_r r hr]
  have m4 : ∀ m, (r (r (r (b m)))).snd = w (m + 1) := fun m => by
    rw [r4b, b_succ]; rfl
  -- distinctness
  have aeq : ∀ i j, a i = a j → i % N = j % N := by
    intro i j h
    rw [a_mod i, a_mod j] at h
    have hi := Nat.mod_lt i (show 0 < N by omega)
    have hj := Nat.mod_lt j (show 0 < N by omega)
    simp only [ha, Equiv.Perm.coe_pow] at h
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj h
  have veq : ∀ i j, v i = v j → i % N = j % N := fun i j h =>
    aeq i j (big_fst_inj r hr hdeg hf hk (ha_big i) (ha_big j) h)
  have weq : ∀ i j, w i = w j → i % N = j % N := by
    intro i j h
    have := big_fst_inj r hr hdeg hf hk (hb_big i) (hb_big j) h
    apply aeq
    apply r.injective
    apply SimpleGraph.Dart.symm_involutive.injective
    rw [hrung, hrung, this]
  have vw : ∀ i j, v i ≠ w j := by
    intro i j h
    have := big_fst_inj r hr hdeg hf hk (ha_big i) (hb_big j) h
    apply hdiff
    refine ⟨((j + i : ℕ) : ℤ), ?_⟩
    simp only [zpow_natCast]
    have hc' : c = (φ ^ j) (b j) := by simp [hb]
    rw [hc', ← this]
    simp only [ha]; rw [← Equiv.Perm.mul_apply, ← pow_add]
  have vmod : ∀ m, v m = v (m % N) := fun m => by simp only [hv]; rw [a_mod m]
  have wmod : ∀ m, w m = w (m % N) := fun m => by simp only [hw]; rw [b_mod m]
  -- the zigzag labelling
  set U : ℕ → Fin n := fun k => if k % 2 = 0 then v (k / 2) else w (k / 2) with hU
  have Ue : ∀ i, U (2 * i) = v i := fun i => by simp [hU]
  have Uo : ∀ i, U (2 * i + 1) = w i := fun i => by
    simp only [hU]; rw [if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
  have Umod : ∀ k, U k = U (k % (2 * N)) := by
    intro k
    simp only [hU, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self]
    split_ifs
    · exact vmod _
    · exact wmod _
  have par : ∀ k, (∃ i, k = 2 * i) ∨ (∃ i, k = 2 * i + 1) := fun k => by
    rcases Nat.even_or_odd' k with ⟨i, h | h⟩
    · exact Or.inl ⟨i, h⟩
    · exact Or.inr ⟨i, h⟩
  have adj1 : ∀ k, G.Adj (U k) (U (k + 1)) := by
    intro k
    rcases par k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [Ue, Uo, ← n2 i, show v i = (r (a i)).fst from (fst_r r hr _).symm]
      exact (r (a i)).adj
    · rw [Uo, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, Ue, ← m3 i,
        show w i = (r (r (b i))).fst by rw [fst_r r hr, fst_r r hr]]
      exact (r (r (b i))).adj
  have adj2 : ∀ k, G.Adj (U k) (U (k + 2)) := by
    intro k
    rcases par k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [Ue, show 2 * i + 2 = 2 * (i + 1) by ring, Ue, ← n1 i]
      exact (a i).adj
    · rw [Uo, show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring, Uo, ← m4 i,
        show w i = (r (r (r (b i)))).fst by rw [fst_r r hr, fst_r r hr, fst_r r hr]]
      exact (r (r (r (b i)))).adj
  have nbU : ∀ k y, G.Adj (U k) y →
      y = U (k + 1) ∨ y = U (k + 2) ∨ y = U (k + 2 * N - 1) ∨ y = U (k + 2 * N - 2) := by
    intro k y h
    rcases par k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [Ue] at h
      obtain ⟨j, hj, rfl⟩ := nbr_of_adj r hr (x0 := a i) h
      rw [hpa i] at hj
      interval_cases j
      · right; left; simp only [pow_zero, Equiv.Perm.one_apply]
        rw [n1, show 2 * i + 2 = 2 * (i + 1) by ring, Ue]
      · left; simp only [pow_one]; rw [n2, Uo]
      · right; right; left
        simp only [pow_succ', pow_zero, mul_one, Equiv.Perm.mul_apply]
        rw [n3, show 2 * i + 2 * N - 1 = 2 * (i + N - 1) + 1 by omega, Uo]
      · right; right; right
        simp only [pow_succ', pow_zero, mul_one, Equiv.Perm.mul_apply]
        rw [n4, show 2 * i + 2 * N - 2 = 2 * (i + N - 1) by omega, Ue]
    · rw [Uo] at h
      obtain ⟨j, hj, rfl⟩ := nbr_of_adj r hr (x0 := b i) h
      rw [hpb i] at hj
      interval_cases j
      · right; right; right; simp only [pow_zero, Equiv.Perm.one_apply]
        rw [m1, show 2 * i + 1 + 2 * N - 2 = 2 * (i + N - 1) + 1 by omega, Uo]
      · right; right; left; simp only [pow_one]
        rw [m2, show 2 * i + 1 + 2 * N - 1 = 2 * (i + N) by omega, Ue]
        simp only [hv, aN]
      · left
        simp only [pow_succ', pow_zero, mul_one, Equiv.Perm.mul_apply]
        rw [m3, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, Ue]
      · right; left
        simp only [pow_succ', pow_zero, mul_one, Equiv.Perm.mul_apply]
        rw [m4, show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring, Uo]
  have Ueq : ∀ k l, k < 2 * N → l < 2 * N → U k = U l → k = l := by
    intro k l hk hl h
    rcases par k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases par l with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [Ue, Ue] at h
      have := veq _ _ h
      rw [Nat.mod_eq_of_lt (show i < N by omega), Nat.mod_eq_of_lt (show j < N by omega)] at this
      omega
    · rw [Ue, Uo] at h; exact (vw _ _ h).elim
    · rw [Uo, Ue] at h; exact (vw _ _ h.symm).elim
    · rw [Uo, Uo] at h
      have := weq _ _ h
      rw [Nat.mod_eq_of_lt (show i < N by omega), Nat.mod_eq_of_lt (show j < N by omega)] at this
      omega
  -- the map
  let F : Fin (2 * N) → Fin n := fun p => U p.val
  have hinj : Function.Injective F := fun p q h => Fin.ext (Ueq _ _ p.isLt q.isLt h)
  have hsurj : Function.Surjective F := by
    intro y
    refine closed_univ hconn (fun z => ∃ p, F p = z) (x0 := U 0)
      ⟨⟨0, by omega⟩, rfl⟩ ?_ y
    rintro x z ⟨p, rfl⟩ hxz
    have hpos : 0 < 2 * N := by omega
    rcases nbU _ _ hxz with rfl | rfl | rfl | rfl
    · exact ⟨⟨_, Nat.mod_lt _ hpos⟩, (Umod _).symm⟩
    · exact ⟨⟨_, Nat.mod_lt _ hpos⟩, (Umod _).symm⟩
    · exact ⟨⟨_, Nat.mod_lt _ hpos⟩, (Umod _).symm⟩
    · exact ⟨⟨_, Nat.mod_lt _ hpos⟩, (Umod _).symm⟩
  have hadj : ∀ p q, G.Adj (F p) (F q) ↔
      (antiprismGraph N).Adj p q := by
    intro p q
    rw [anti_adj_iff (by omega)]
    have hp' := p.isLt; have hq' := q.isLt
    have back : ∀ k, k < 2 * N → (q.val = k % (2 * N) ↔ U q.val = U k) := by
      intro k _
      constructor
      · intro h; rw [Umod k, ← h]
      · intro h; rw [Umod k] at h
        exact Ueq _ _ hq' (Nat.mod_lt _ (by omega)) h
    constructor
    · intro h
      rcases nbU _ _ h with h' | h' | h' | h'
      · left; rw [Umod (p.val + 1)] at h'
        exact Ueq _ _ hq' (Nat.mod_lt _ (show 0 < 2 * N by omega)) h'
      · right; left; rw [Umod (p.val + 2)] at h'
        exact Ueq _ _ hq' (Nat.mod_lt _ (show 0 < 2 * N by omega)) h'
      · right; right; left; rw [Umod (p.val + 2 * N - 1)] at h'
        exact Ueq _ _ hq' (Nat.mod_lt _ (show 0 < 2 * N by omega)) h'
      · right; right; right; rw [Umod (p.val + 2 * N - 2)] at h'
        exact Ueq _ _ hq' (Nat.mod_lt _ (show 0 < 2 * N by omega)) h'
    · rintro (h | h | h | h)
      · show G.Adj (U p.val) (U q.val)
        rw [h, ← Umod]; exact adj1 _
      · show G.Adj (U p.val) (U q.val)
        rw [h, ← Umod]; exact adj2 _
      · show G.Adj (U p.val) (U q.val)
        rw [h, ← Umod]
        have := adj1 (p.val + 2 * N - 1)
        rw [show p.val + 2 * N - 1 + 1 = p.val + 2 * N by omega, Umod (p.val + 2 * N),
          Nat.add_mod_right, ← Umod] at this
        exact this.symm
      · show G.Adj (U p.val) (U q.val)
        rw [h, ← Umod]
        have := adj2 (p.val + 2 * N - 2)
        rw [show p.val + 2 * N - 2 + 2 = p.val + 2 * N by omega, Umod (p.val + 2 * N),
          Nat.add_mod_right, ← Umod] at this
        exact this.symm
  exact hnp N (by omega) (iso_of_bij _ F ⟨hinj, hsurj⟩ hadj)

end chords

/-- The leaf: no face of size at least 106 (Ghidelli, Theorem 13.1, in a weaker form). -/
theorem leaf {G : SimpleGraph (Fin n)} (hp : IsPCC G) (r : Equiv.Perm G.Dart)
    (hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hf : ∀ d, 3 ≤ faceSize r d) (hk : ∀ v, 0 < curvature r v) :
    ¬ ∃ a : G.Dart, 106 ≤ faceSize r a := by
  rintro ⟨a0, hbig⟩
  have hdeg := hp.2.1
  have hconn := hp.1
  refine no_big_modulo r hr hdeg hf hk he a0 (by omega) ?_
  intro d hd0 h0 h1 h2
  have hdbig : 43 ≤ faceSize r d := by rw [← faceSize_congr r hd0]; omega
  have nochord : ∀ c : G.Dart, (faceSuccessor r).SameCycle d c → 43 ≤ faceSize r c →
      (r d).snd = c.fst → False := by
    intro c hsc hc hw
    obtain ⟨hq, hrung⟩ := rung_of_partner r hr hdeg hf hk hdbig h0 h1 h2 hc hw
    obtain ⟨j, hj⟩ := hsc.exists_nat_pow_eq
    rw [← hj] at hrung
    rcases hq with hq | hq
    · exact chord_false r hr hdeg hf hk (Q2 r) (stepQ2 r hr hdeg hf hk) j d hdbig hq hrung
    · exact chord_false r hr hdeg hf hk (Q1 r) (stepQ1 r hr hdeg hf hk) j d hdbig hq hrung
  constructor
  · intro hmem
    obtain ⟨c, hcS, hcw⟩ := Finset.mem_image.1 hmem
    have hcS' := (Finset.mem_filter.1 hcS).2
    exact nochord c (hd0.symm.trans hcS') (by rw [← faceSize_congr r hcS']; omega) hcw.symm
  · intro e he'
    by_contra hgt
    have hebig : 43 ≤ faceSize r e := by omega
    by_cases hsc : (faceSuccessor r).SameCycle d e
    · exact nochord e hsc hebig he'.symm
    · obtain ⟨hq, hrung⟩ := rung_of_partner r hr hdeg hf hk hdbig h0 h1 h2 hebig he'.symm
      rcases hq with hq | hq
      · exact prism_false r hr hdeg hf hk hconn (fun k hk3 => (hp.2.2.1 k hk3).1)
          hdbig hebig hq hrung hsc
      · exact antiprism_false r hr hdeg hf hk hconn (fun k hk3 => (hp.2.2.1 k hk3).2)
          hdbig hebig hq hrung hsc

end CurvR2

theorem OMA.solution :
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R1.H2 := by
  intro n G hp _ r hr he hf hk
  exact CurvR2.leaf hp r hr he hf hk
