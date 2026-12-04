import OMAReductions.R_Erdos1113_erdos_1113_R1_H2_R1
import Mathlib

/-! Hypothesis H1 of reduction Erdos1113.erdos_1113.R1.H2.R1 (by @Alewawa).

`N = 44745755 ^ 4 * 2 ^ 214 + 1 = 4 x ^ 4 + 1` with `x = 2 ^ 53 * 44745755`, so
`N = (2x² + 2x + 1)(2x² - 2x + 1)` (Sophie Germain). The first factor is the prime `q1`; the
second is `q2 * q3`. Each `qᵢ` is certified prime by a Pratt (Lucas) certificate checked with
`decide +kernel` on a fuel-bounded modular exponentiation. For each `qᵢ` a divisor `r` of the
sieve modulus divides `O = qᵢ - 1`, `16 ^ O ≡ 1` and `16 ^ (O / r) ≢ 1 (mod qᵢ)`, so `r` cannot be
coprime to `orderOf 16`. -/

namespace OMA.E1113H1

/-- `powModAux fuel b e m = b ^ e % m`; the fuel only bounds the recursion. -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, b, e, m => b ^ e % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m else
      if e % 2 = 1 then powModAux fuel (b * b % m) (e / 2) m * b % m
      else powModAux fuel (b * b % m) (e / 2) m

def powMod (b e m : ℕ) : ℕ := powModAux 256 b e m

theorem powModAux_eq : ∀ fuel b e m, powModAux fuel b e m = b ^ e % m
  | 0, b, e, m => rfl
  | fuel + 1, b, e, m => by
    simp only [powModAux]
    rw [powModAux_eq fuel]
    have hd := Nat.div_add_mod e 2
    split_ifs with h0 h1
    · subst h0; simp
    · have hb : b ^ e = (b * b) ^ (e / 2) * b := by
        conv_lhs => rw [← hd, h1, pow_succ, pow_mul, sq]
      rw [hb, Nat.mul_mod ((b * b) ^ (e / 2)), Nat.pow_mod (b * b),
        Nat.mul_mod ((b * b % m) ^ (e / 2) % m), Nat.mod_mod]
    · have h1' : e % 2 = 0 := by omega
      have hb : b ^ e = (b * b) ^ (e / 2) := by
        conv_lhs => rw [← hd, h1', Nat.add_zero, pow_mul, sq]
      rw [hb, Nat.pow_mod (b * b)]

theorem powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := powModAux_eq _ _ _ _

theorem cast_pow_eq_one (a k p : ℕ) (hp : 1 < p) :
    ((a : ZMod p) ^ k = 1) ↔ a ^ k % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

theorem prime_dvd_prodpow (q : ℕ) (hq : q.Prime) : ∀ L : List (ℕ × ℕ), (∀ x ∈ L, x.1.Prime) →
    q ∣ (L.map fun x => x.1 ^ x.2).prod → ∃ x ∈ L, x.1 = q
  | [], _, h => by
    simp only [List.map_nil, List.prod_nil, Nat.dvd_one] at h
    exact absurd h hq.ne_one
  | x :: L, hL, h => by
    rw [List.map_cons, List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).1 h with h1 | h1
    · refine ⟨x, by simp, ?_⟩
      exact ((Nat.prime_dvd_prime_iff_eq hq (hL x (by simp))).1 (hq.dvd_of_dvd_pow h1)).symm
    · obtain ⟨y, hy, e⟩ := prime_dvd_prodpow q hq L (fun y hy => hL y (by simp [hy])) h1
      exact ⟨y, by simp [hy], e⟩

theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hp : 1 < p) (hL : ∀ x ∈ L, x.1.Prime)
    (hprod : (L.map fun x => x.1 ^ x.2).prod = p - 1)
    (hpow : powMod a (p - 1) p = 1)
    (hnot : ∀ x ∈ L, powMod a ((p - 1) / x.1) p ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [cast_pow_eq_one a _ p hp, ← powMod_eq]; exact hpow
  · intro q hq hdvd
    rw [← hprod] at hdvd
    obtain ⟨x, hx, rfl⟩ := prime_dvd_prodpow q hq L hL hdvd
    rw [Ne, cast_pow_eq_one a _ p hp, ← powMod_eq]
    exact hnot x hx

theorem ord_not_coprime (q O r S : ℕ) (hq : 1 < q) (hr : 0 < r) (hrS : r ∣ S) (hrO : r ∣ O)
    (h1 : powMod 16 O q = 1) (h2 : powMod 16 (O / r) q ≠ 1) :
    ¬ (orderOf (16 : ZMod q)).Coprime S := by
  intro hc
  have hcr : (orderOf (16 : ZMod q)).Coprime r := Nat.Coprime.coprime_dvd_right hrS hc
  have h16 : ((16 : ℕ) : ZMod q) = 16 := by norm_num
  have hO : orderOf (16 : ZMod q) ∣ O := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← h16, cast_pow_eq_one 16 O q hq, ← powMod_eq]; exact h1
  obtain ⟨k, rfl⟩ := hrO
  have hk : orderOf (16 : ZMod q) ∣ k := hcr.dvd_of_dvd_mul_left hO
  apply h2
  rw [Nat.mul_div_cancel_left k hr, powMod_eq, ← cast_pow_eq_one 16 k q hq, h16]
  exact orderOf_dvd_iff_pow_eq_one.mp hk

set_option maxRecDepth 100000 in
theorem p8949151 : Nat.Prime 8949151 :=
  pratt 8949151 23 [(2, 1), (3, 3), (5, 2), (7, 1), (947, 1)] (by norm_num)
    (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), fun _ h => by simp at h⟩⟩⟩⟩⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p338347 : Nat.Prime 338347 :=
  pratt 338347 2 [(2, 1), (3, 2), (18797, 1)] (by norm_num)
    (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), fun _ h => by simp at h⟩⟩⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p624191 : Nat.Prime 624191 :=
  pratt 624191 7 [(2, 1), (5, 1), (7, 1), (37, 1), (241, 1)] (by norm_num)
    (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), fun _ h => by simp at h⟩⟩⟩⟩⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p1248383 : Nat.Prime 1248383 :=
  pratt 1248383 5 [(2, 1), (624191, 1)] (by norm_num)
    (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨p624191, fun _ h => by simp at h⟩⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p752189 : Nat.Prime 752189 :=
  pratt 752189 2 [(2, 2), (47, 1), (4001, 1)] (by norm_num)
    (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), fun _ h => by simp at h⟩⟩⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p1504379 : Nat.Prime 1504379 :=
  pratt 1504379 2 [(2, 1), (752189, 1)] (by norm_num)
    (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨p752189, fun _ h => by simp at h⟩⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p255744431 : Nat.Prime 255744431 :=
  pratt 255744431 13 [(2, 1), (5, 1), (17, 1), (1504379, 1)] (by norm_num)
    (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨p1504379, fun _ h => by simp at h⟩⟩⟩⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p324872699217820280011073330191298297737636741121 : Nat.Prime 324872699217820280011073330191298297737636741121 :=
  pratt 324872699217820280011073330191298297737636741121 3 [(2, 54), (5, 1), (7, 1), (13, 1), (41, 1), (338347, 1), (1248383, 1), (8949151, 1), (255744431, 1)] (by norm_num)
    (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨p338347, List.forall_mem_cons.2 ⟨p1248383, List.forall_mem_cons.2 ⟨p8949151, List.forall_mem_cons.2 ⟨p255744431, fun _ h => by simp at h⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p139871 : Nat.Prime 139871 :=
  pratt 139871 7 [(2, 1), (5, 1), (71, 1), (197, 1)] (by norm_num)
    (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), fun _ h => by simp at h⟩⟩⟩⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p511171 : Nat.Prime 511171 :=
  pratt 511171 13 [(2, 1), (3, 1), (5, 1), (11, 1), (1549, 1)] (by norm_num)
    (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), fun _ h => by simp at h⟩⟩⟩⟩⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p28175030690878621283 : Nat.Prime 28175030690878621283 :=
  pratt 28175030690878621283 2 [(2, 1), (53, 1), (277, 1), (13421, 1), (139871, 1), (511171, 1)] (by norm_num)
    (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨p139871, List.forall_mem_cons.2 ⟨p511171, fun _ h => by simp at h⟩⟩⟩⟩⟩⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p338100368290543455397 : Nat.Prime 338100368290543455397 :=
  pratt 338100368290543455397 5 [(2, 2), (3, 1), (28175030690878621283, 1)] (by norm_num)
    (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨p28175030690878621283, fun _ h => by simp at h⟩⟩⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p360973 : Nat.Prime 360973 :=
  pratt 360973 2 [(2, 2), (3, 2), (37, 1), (271, 1)] (by norm_num)
    (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), fun _ h => by simp at h⟩⟩⟩⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p125963 : Nat.Prime 125963 :=
  pratt 125963 2 [(2, 1), (62981, 1)] (by norm_num)
    (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), fun _ h => by simp at h⟩⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p27208009 : Nat.Prime 27208009 :=
  pratt 27208009 7 [(2, 3), (3, 3), (125963, 1)] (by norm_num)
    (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨p125963, fun _ h => by simp at h⟩⟩⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p1510812110108891689109077 : Nat.Prime 1510812110108891689109077 :=
  pratt 1510812110108891689109077 2 [(2, 2), (3, 1), (11, 1), (101, 1), (131, 1), (88079, 1), (360973, 1), (27208009, 1)] (by norm_num)
    (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨p360973, List.forall_mem_cons.2 ⟨p27208009, fun _ h => by simp at h⟩⟩⟩⟩⟩⟩⟩⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p960876502029255114273372973 : Nat.Prime 960876502029255114273372973 :=
  pratt 960876502029255114273372973 2 [(2, 2), (3, 1), (53, 1), (1510812110108891689109077, 1)] (by norm_num)
    (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨p1510812110108891689109077, fun _ h => by simp at h⟩⟩⟩⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem o324872699217820280011073330191298297737636741121 : ¬ (orderOf (16 : ZMod 324872699217820280011073330191298297737636741121)).Coprime
    (28175030690878621283 * 1510812110108891689109077 * 2857168592362399043023) :=
  ord_not_coprime 324872699217820280011073330191298297737636741121 324872699217820280011073330191298297737636741120 1248383 _ (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem o338100368290543455397 : ¬ (orderOf (16 : ZMod 338100368290543455397)).Coprime
    (28175030690878621283 * 1510812110108891689109077 * 2857168592362399043023) :=
  ord_not_coprime 338100368290543455397 338100368290543455396 28175030690878621283 _ (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem o960876502029255114273372973 : ¬ (orderOf (16 : ZMod 960876502029255114273372973)).Coprime
    (28175030690878621283 * 1510812110108891689109077 * 2857168592362399043023) :=
  ord_not_coprime 960876502029255114273372973 960876502029255114273372972 1510812110108891689109077 _ (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.E1113H1

open OMA.E1113H1 in
theorem OMA.solution : OMA.R_Erdos1113_erdos_1113_R1_H2_R1.H1 := by
  intro p hp hdvd
  change p ∣ 44745755 ^ 4 * 2 ^ 214 + 1 at hdvd
  show ¬ (orderOf (16 : ZMod p)).Coprime
    (28175030690878621283 * 1510812110108891689109077 * 2857168592362399043023)
  have hN : (44745755 : ℕ) ^ 4 * 2 ^ 214 + 1 = 324872699217820280011073330191298297737636741121 * (338100368290543455397 * 960876502029255114273372973) := by norm_num
  rw [hN] at hdvd
  rcases (Nat.Prime.dvd_mul hp).1 hdvd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hp p324872699217820280011073330191298297737636741121).1 h]; exact o324872699217820280011073330191298297737636741121
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hp p338100368290543455397).1 h]; exact o338100368290543455397
  · rw [(Nat.prime_dvd_prime_iff_eq hp p960876502029255114273372973).1 h]; exact o960876502029255114273372973
