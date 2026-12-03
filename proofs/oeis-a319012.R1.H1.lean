import OMAReductions.R_oeis_a319012_R1

-- Step oeis-a319012.R1.H1: hypothesis H1 of reduction oeis-a319012.R1
-- Credit: @timlantin
-- AI-assisted (Claude Code). Reduction oeis-a319012.R1 by @perturbedmuffin.
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 16 → (IsSquare (OMA.S_oeis_a319012.a n) ↔ n = 2 ∨ n = 3)

/-!
The first 256 primes (up to `1619`) are walked in order: each listed prime is certified by trial
division and every number strictly between consecutive listed primes gets a divisor `d` with
`d * d ≤ m`. Counting primes along the walk gives `Nat.count Nat.Prime p = k`, hence
`Nat.nth Nat.Prime k = p` by `Nat.nth_count`. For `n ≤ 16` every index `n * (i - 1) + i - 1` is
below `256`, so `a n` is a sum over the table, evaluated by the kernel together with `IsSquare`.
-/

namespace OMA.A319012H1

/-- Trial division by `d, d+1, ...` while `d * d ≤ p`, with fuel. -/
def trial (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 => Nat.blt p (d * d) || (!Nat.beq (p % d) 0 && trial p (d + 1) f)

theorem trial_spec (p : ℕ) : ∀ f d, trial p d f = true →
    ∀ m, d ≤ m → m < d + f → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d _ m h1 h2; omega
  | succ f ih =>
    intro d h m h1 h2 h3 hdvd
    simp only [trial, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq,
      Bool.not_eq_true'] at h
    rcases h with h | ⟨hd, ht⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul h1 h1
      omega
    · rcases Nat.eq_or_lt_of_le h1 with h1 | h1
      · subst h1; rw [Nat.mod_eq_zero_of_dvd hdvd] at hd; exact absurd hd (by decide)
      · exact ih (d + 1) ht m h1 (by omega) h3 hdvd

def isT (p : ℕ) : Bool := Nat.ble 2 p && trial p 2 p

theorem prime_of_isT {p : ℕ} (h : isT p = true) : p.Prime := by
  simp only [isT, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, ht⟩ := h
  have hm := trial_spec p p 2 ht
  by_contra hnp
  have hmf := Nat.minFac_sq_le_self (by omega) hnp
  have hmin2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hle : p.minFac ≤ p := Nat.minFac_le (by omega)
  exact hm _ hmin2 (by omega) (by nlinarith) (Nat.minFac_dvd p)

/-- Search for a divisor `d` with `d * d ≤ m`, starting at `d`, with fuel. -/
def cf (m : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, f + 1 => (Nat.ble (d * d) m && Nat.beq (m % d) 0) || cf m (d + 1) f

theorem cf_spec (m : ℕ) : ∀ f d, 2 ≤ d → cf m d f = true → ¬ m.Prime := by
  intro f
  induction f with
  | zero => intro d _ h; simp [cf] at h
  | succ f ih =>
    intro d hd h
    simp only [cf, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · intro hp
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h2) with h3 | h3
      · omega
      · have h4 : 2 ≤ m := h3 ▸ hd
        rw [h3] at h1
        have h5 := Nat.mul_le_mul_right m h4
        omega
    · exact ih (d + 1) (by omega) h

/-- `m, m+1, …, m+n-1` are all composite. -/
def comps : ℕ → ℕ → Bool
  | _, 0 => true
  | m, n + 1 => cf m 2 50 && comps (m + 1) n

theorem comps_spec : ∀ n m, comps m n = true → ∀ x, m ≤ x → x < m + n → ¬ x.Prime := by
  intro n
  induction n with
  | zero => intro m _ x h1 h2; omega
  | succ n ih =>
    intro m h x h1 h2
    simp only [comps, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1
    · subst h1; exact cf_spec _ _ _ le_rfl h.1
    · exact ih (m + 1) h.2 x h1 (by omega)

theorem count_next {p q : ℕ} (hp : p.Prime) (hpq : p < q)
    (hc : ∀ x, p + 1 ≤ x → x < q → ¬ x.Prime) :
    Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, q = p + 1 + n := ⟨q - (p + 1), by omega⟩
  induction n with
  | zero => rw [Nat.add_zero, Nat.count_succ, if_pos hp]
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega) (fun x h1 h2 => hc x h1 (by omega)),
      if_neg (hc _ (by omega) (by omega))]

/-- Walk from prime `p` through the list: each next entry is prime and the gap is composite. -/
def walk : ℕ → List ℕ → Bool
  | _, [] => true
  | p, q :: rest =>
    Nat.blt p q && comps (p + 1) (q - p - 1) && isT q && walk q rest

theorem walk_spec : ∀ (L : List ℕ) (p k : ℕ), Nat.count Nat.Prime p = k → p.Prime →
    walk p L = true → ∀ j (hj : j < L.length), Nat.nth Nat.Prime (k + 1 + j) = L[j] := by
  intro L
  induction L with
  | nil => intro p k _ _ _ j hj; simp at hj
  | cons q rest ih =>
    intro p k hc hp h j hj
    simp only [walk, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨hpq, hcs⟩, hq⟩, hrest⟩ := h
    have hqp := prime_of_isT hq
    have hcq : Nat.count Nat.Prime q = k + 1 := by
      rw [count_next hp hpq ?_, hc]
      intro x h1 h2
      exact comps_spec _ _ hcs x h1 (by omega)
    rcases j with _ | j
    · simp only [List.getElem_cons_zero, Nat.add_zero]
      rw [← hcq]; exact Nat.nth_count hqp
    · simp only [List.getElem_cons_succ]
      have e : k + 1 + (j + 1) = (k + 1) + 1 + j := by omega
      rw [e]
      exact ih q (k + 1) hcq hqp hrest j (by simp at hj; omega)

/-- The first 256 primes. -/
def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619]

theorem walk_ok : walk 2 PL.tail = true := by decide +kernel

theorem PL_len : PL.length = 256 := by decide +kernel

theorem nth_eq (k : ℕ) (hk : k < 256) : Nat.nth Nat.Prime k = PL.getD k 0 := by
  rcases k with _ | k
  · rw [Nat.nth_prime_zero_eq_two]; rfl
  · have h := walk_spec PL.tail 2 0 (by decide) Nat.prime_two walk_ok k
      (by rw [List.length_tail, PL_len]; omega)
    rw [show 0 + 1 + k = k + 1 by omega] at h
    rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [PL_len]; omega)]
    exact List.getElem_tail ..

theorem a_eq (n : ℕ) (hn : n ≤ 16) :
    OMA.S_oeis_a319012.a n = ∑ i ∈ Finset.Icc 1 n, PL.getD (n * (i - 1) + i - 1) 0 := by
  unfold OMA.S_oeis_a319012.a
  refine Finset.sum_congr rfl fun i hi => nth_eq _ ?_
  rw [Finset.mem_Icc] at hi
  have h1 : n * (i - 1) ≤ 16 * 15 := Nat.mul_le_mul hn (by omega)
  omega

end OMA.A319012H1

open OMA.A319012H1 in
theorem OMA.solution : OMA.R_oeis_a319012_R1.H1 := by
  intro n h1 h16
  rw [a_eq n h16]
  interval_cases n <;> decide +kernel
