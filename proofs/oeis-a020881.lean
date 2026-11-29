import OMAStatements.S_oeis_a020881

-- Problem: A020881: Number of strong restricted edge-subgraphs in Moebius ladder M_n.
-- Upstream: statements/oeis-a020881.lean (declaration OMA.S_oeis_a020881.main)
-- Statement by @kaceymon (statements/oeis-a020881.lean, PR 53881); this file proves it as stated.
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- Proof sketch (transfer matrix). Let n >= 2 and Z = ZMod (2n).
-- 1. An edge-subgraph H of M_n is the same as a pair (c, r) of 0/1 functions on Z with
--    r (v + n) = r v: c v says that the cycle edge v - (v+1) is in H and r v that the rung
--    v - (v+n) is. The three neighbours v+1, v-1, v+n of v are distinct, so the degree of v is
--    c v + c (v-1) + r v, and it is 1 or 2 iff not all three and not none of them are present.
-- 2. Cut the ladder at the n rungs: Z = {k, k + n : k < n}. Put s k = (c k, c (k+n)), a state in
--    Bool x Bool. The conditions at the two ends k, k+n of rung k only involve s (k-1), s k and
--    r k, where s (-1) is s (n-1) with its two entries swapped (the Moebius twist).
-- 3. Summing over r k gives the 4 x 4 matrix Tm, and summing over the states gives
--    a(n) = sum over y of (Tm^n) (swap y) y = trace (Tm^n P), P the swap permutation.
-- 4. Tm^4 = 2 Tm^3 + 11 Tm^2 + 4 Tm - 4 (Cayley-Hamilton, checked by evaluation), which is the
--    recurrence; with a(2..5) = 18, 102, 418, 2006 it gives the generating function.

namespace OMA.P020881
open OMA.S_oeis_a020881 SimpleGraph

/-! ### Arithmetic in ZMod (2n) -/

theorem n_add_n (n : ℕ) : ((n : ZMod (2 * n)) + n) = 0 := by
  have h := ZMod.natCast_self (2 * n)
  push_cast at h
  linear_combination h

theorem cast_inj {n a b : ℕ} (ha : a < 2 * n) (hb : b < 2 * n)
    (e : (a : ZMod (2 * n)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
  exact e

theorem one_ne {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod (2 * n)) ≠ 0 := by
  intro e
  have := cast_inj (n := n) (a := 1) (b := 0) (by omega) (by omega) (by simpa using e)
  omega

theorem two_ne {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod (2 * n)) + 1 ≠ 0 := by
  intro e
  have := cast_inj (n := n) (a := 2) (b := 0) (by omega) (by omega) (by
    push_cast; rw [← e]; norm_num)
  omega

theorem n_ne {n : ℕ} (hn : 2 ≤ n) : (n : ZMod (2 * n)) ≠ 0 := by
  intro e
  have := cast_inj (n := n) (a := n) (b := 0) (by omega) (by omega) (by simpa using e)
  omega

theorem n_ne_one {n : ℕ} (hn : 2 ≤ n) : (n : ZMod (2 * n)) ≠ 1 := by
  intro e
  have := cast_inj (n := n) (a := n) (b := 1) (by omega) (by omega) (by simpa using e)
  omega

theorem n_add_one_ne {n : ℕ} (hn : 2 ≤ n) : (n : ZMod (2 * n)) + 1 ≠ 0 := by
  intro e
  have := cast_inj (n := n) (a := n + 1) (b := 0) (by omega) (by omega) (by simpa using e)
  omega

theorem adj_iff {n : ℕ} {u v : ZMod (2 * n)} : (moebius n).Adj u v ↔
    u ≠ v ∧ (u - v = 1 ∨ u - v = n ∨ v - u = 1 ∨ v - u = n) := by
  simp [moebius, circulantGraph, or_assoc]

/-! ### Stage 1: edge-subgraphs as pairs of 0/1 functions -/

/-- Not none and not all of three. -/
def ok (q p r : Bool) : Bool := (q || p || r) && !(q && p && r)

open Classical in
/-- The cycle edges and the rungs of `H`. -/
noncomputable def enc {n : ℕ} (H : SimpleGraph (ZMod (2 * n))) :
    (ZMod (2 * n) → Bool) × (ZMod (2 * n) → Bool) :=
  (fun v => decide (H.Adj v (v + 1)), fun v => decide (H.Adj v (v + n)))

/-- The graph with the given cycle edges and rungs. -/
def dec {n : ℕ} (p : (ZMod (2 * n) → Bool) × (ZMod (2 * n) → Bool)) :
    SimpleGraph (ZMod (2 * n)) :=
  SimpleGraph.fromRel fun u v => (v = u + 1 ∧ p.1 u = true) ∨ (v = u + n ∧ p.2 u = true)

def good {n : ℕ} (p : (ZMod (2 * n) → Bool) × (ZMod (2 * n) → Bool)) : Prop :=
  (∀ v, p.2 (v + n) = p.2 v) ∧ ∀ v, ok (p.1 v) (p.1 (v - 1)) (p.2 v) = true

theorem dec_le {n : ℕ} (p : (ZMod (2 * n) → Bool) × (ZMod (2 * n) → Bool)) :
    dec p ≤ moebius n := by
  intro u v h
  simp only [dec, fromRel_adj] at h
  rw [adj_iff]
  refine ⟨h.1, ?_⟩
  rcases h.2 with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp

theorem dec_enc {n : ℕ} {H : SimpleGraph (ZMod (2 * n))} (hH : H ≤ moebius n) :
    dec (enc H) = H := by
  ext u v
  simp only [dec, enc, fromRel_adj, decide_eq_true_eq]
  constructor
  · rintro ⟨_, (⟨rfl, h⟩ | ⟨rfl, h⟩) | (⟨rfl, h⟩ | ⟨rfl, h⟩)⟩
    · exact h
    · exact h
    · exact h.symm
    · exact h.symm
  · intro h
    have hM := adj_iff.1 (hH h)
    refine ⟨hM.1, ?_⟩
    rcases hM.2 with e | e | e | e
    · obtain rfl : u = v + 1 := by rw [← e]; ring
      exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
    · obtain rfl : u = v + n := by rw [← e]; ring
      exact Or.inr (Or.inr ⟨rfl, h.symm⟩)
    · obtain rfl : v = u + 1 := by rw [← e]; ring
      exact Or.inl (Or.inl ⟨rfl, h⟩)
    · obtain rfl : v = u + n := by rw [← e]; ring
      exact Or.inl (Or.inr ⟨rfl, h⟩)

theorem enc_dec {n : ℕ} (hn : 2 ≤ n) {p : (ZMod (2 * n) → Bool) × (ZMod (2 * n) → Bool)}
    (hp : ∀ v, p.2 (v + n) = p.2 v) : enc (dec p) = p := by
  have h1 := one_ne hn
  have h2 := two_ne hn
  have h3 := n_ne hn
  have h4 := n_ne_one hn
  have h5 := n_add_one_ne hn
  have h4' : (1 : ZMod (2 * n)) ≠ n := fun e => h4 e.symm
  have h5' : (1 : ZMod (2 * n)) + n ≠ 0 := by rw [add_comm]; exact h5
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · have : (dec p).Adj v (v + 1) ↔ p.1 v = true := by
      simp only [dec, fromRel_adj, add_assoc, add_right_inj, left_eq_add, ne_eq]
      simp [h1, h2, h4', h5']
    simp only [enc, this]
    simp
  · have : (dec p).Adj v (v + n) ↔ p.2 v = true := by
      simp only [dec, fromRel_adj, add_assoc, add_right_inj, left_eq_add, ne_eq, hp, n_add_n]
      simp [h3, h4, h5]
    simp only [enc, this]
    simp

theorem deg_iff {n : ℕ} (hn : 2 ≤ n) {H : SimpleGraph (ZMod (2 * n))} (hH : H ≤ moebius n)
    (v : ZMod (2 * n)) :
    (1 ≤ deg H v ∧ deg H v ≤ 2) ↔
      ok ((enc H).1 v) ((enc H).1 (v - 1)) ((enc H).2 v) = true := by
  classical
  have h1 := one_ne hn
  have h2 := two_ne hn
  have h4 := n_ne_one hn
  have h5 := n_add_one_ne hn
  have d12 : v + 1 ≠ v - 1 := by
    intro e; apply h2; linear_combination e
  have d13 : v + 1 ≠ v + n := by
    intro e; apply h4; linear_combination -e
  have d23 : v - 1 ≠ v + n := by
    intro e; apply h5; linear_combination -e
  have hs : H.neighborSet v =
      ↑((({v + 1, v - 1, v + n} : Finset (ZMod (2 * n)))).filter fun w => H.Adj v w) := by
    ext w
    simp only [mem_neighborSet, Finset.coe_filter, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_ofPred_eq, iff_and_self]
    intro h
    rcases (adj_iff.1 (hH h)).2 with e | e | e | e
    · right; left; rw [← e]; ring
    · right; right; linear_combination (-1 : ZMod (2 * n)) * e - n_add_n n
    · left; rw [← e]; ring
    · right; right; rw [← e]; ring
  have e2 : H.Adj (v - 1) (v - 1 + 1) ↔ H.Adj v (v - 1) := by
    rw [sub_add_cancel]; exact adj_comm _ _ _
  simp only [deg, hs, Set.ncard_coe_finset, enc, e2, ok]
  by_cases a1 : H.Adj v (v + 1) <;> by_cases a2 : H.Adj v (v - 1) <;>
    by_cases a3 : H.Adj v (v + n) <;>
    simp [Finset.filter_insert, Finset.filter_singleton, a1, a2, a3, d12, d13, d23]

theorem stage1 {n : ℕ} (hn : 2 ≤ n) :
    a n = Set.ncard {p : (ZMod (2 * n) → Bool) × (ZMod (2 * n) → Bool) | good p} := by
  unfold a
  refine Set.ncard_congr (fun H _ => enc H) ?_ ?_ ?_
  · rintro H ⟨hH, hd⟩
    refine ⟨fun v => ?_, fun v => (deg_iff hn hH v).1 (hd v)⟩
    have : H.Adj (v + n) (v + n + n) ↔ H.Adj v (v + n) := by
      rw [add_assoc, n_add_n, add_zero]; exact adj_comm _ _ _
    simp [enc, this]
  · rintro H H' ⟨hH, _⟩ ⟨hH', _⟩ e
    rw [← dec_enc hH, ← dec_enc hH', e]
  · rintro p ⟨hp, hd⟩
    refine ⟨dec p, ⟨dec_le p, fun v => (deg_iff hn (dec_le p) v).2 ?_⟩, enc_dec hn hp⟩
    rw [enc_dec hn hp]; exact hd v

/-! ### Stage 2: cutting the ladder at the rungs -/

/-- The vertex k (second entry false) or k + n (second entry true). -/
def phiFun (n : ℕ) (p : Fin n × Bool) : ZMod (2 * n) :=
  (p.1.val : ZMod (2 * n)) + bif p.2 then (n : ZMod (2 * n)) else 0

theorem phi_inj (n : ℕ) : Function.Injective (phiFun n) := by
  rintro ⟨k, b⟩ ⟨k', b'⟩ e
  have hk := k.isLt
  have hk' := k'.isLt
  have e' : ((k.val + (bif b then n else 0) : ℕ) : ZMod (2 * n)) =
      ((k'.val + (bif b' then n else 0) : ℕ) : ZMod (2 * n)) := by
    cases b <;> cases b' <;> simpa [phiFun] using e
  have h := cast_inj (by cases b <;> simp <;> omega) (by cases b' <;> simp <;> omega) e'
  cases b <;> cases b' <;> simp only [cond_true, cond_false, add_zero] at h <;>
    first
    | (exfalso; omega)
    | rw [Fin.ext (show k.val = k'.val by omega)]

/-- The vertices of M_n are the k and the k + n with k < n. -/
noncomputable def phi (n : ℕ) [NeZero (2 * n)] : Fin n × Bool ≃ ZMod (2 * n) :=
  Equiv.ofBijective (phiFun n) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨phi_inj n, by simp [ZMod.card, mul_comm]⟩)

/-- The vertex before a given one on the cycle. -/
def P {n : ℕ} (p : Fin n × Bool) : Fin n × Bool :=
  if p.1.val = 0 then (⟨n - 1, by have := p.1.isLt; omega⟩, !p.2)
  else (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2)

theorem phi_P {n : ℕ} (p : Fin n × Bool) : phiFun n (P p) = phiFun n p - 1 := by
  obtain ⟨k, b⟩ := p
  have hk := k.isLt
  unfold P
  split_ifs with h
  · dsimp only at h
    have h0 : ((k.val : ℕ) : ZMod (2 * n)) = 0 := by simp [h]
    have hc : ((n - 1 : ℕ) : ZMod (2 * n)) = n - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    cases b <;>
      simp only [phiFun, Bool.not_false, Bool.not_true, cond_true, cond_false, hc, h0]
    · linear_combination n_add_n n
    · ring
  · dsimp only at h
    have hc : ((k.val - 1 : ℕ) : ZMod (2 * n)) = k.val - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    cases b <;> simp only [phiFun, cond_true, cond_false, hc] <;> ring

theorem phi_add_n {n : ℕ} (k : Fin n) (b : Bool) :
    phiFun n (k, !b) = phiFun n (k, b) + n := by
  cases b <;> simp only [phiFun, Bool.not_false, Bool.not_true, cond_true, cond_false]
  · ring
  · linear_combination -(n_add_n n)

/-- Entry of a family of states at a vertex. -/
def get {n : ℕ} (s : Fin n → Bool × Bool) (p : Fin n × Bool) : Bool :=
  bif p.2 then (s p.1).2 else (s p.1).1

def goodY {n : ℕ} (y : (Fin n → Bool × Bool) × (Fin n → Bool)) : Prop :=
  ∀ p : Fin n × Bool, ok (get y.1 p) (get y.1 (P p)) (y.2 p.1) = true

def F {n : ℕ} (cr : (ZMod (2 * n) → Bool) × (ZMod (2 * n) → Bool)) :
    (Fin n → Bool × Bool) × (Fin n → Bool) :=
  (fun k => (cr.1 (phiFun n (k, false)), cr.1 (phiFun n (k, true))),
    fun k => cr.2 (phiFun n (k, false)))

theorem get_F {n : ℕ} (cr : (ZMod (2 * n) → Bool) × (ZMod (2 * n) → Bool))
    (p : Fin n × Bool) : get (F cr).1 p = cr.1 (phiFun n p) := by
  obtain ⟨k, b⟩ := p
  cases b <;> rfl

theorem snd_F {n : ℕ} (cr : (ZMod (2 * n) → Bool) × (ZMod (2 * n) → Bool))
    (h : ∀ v, cr.2 (v + n) = cr.2 v) (p : Fin n × Bool) :
    (F cr).2 p.1 = cr.2 (phiFun n p) := by
  obtain ⟨k, b⟩ := p
  cases b
  · rfl
  · show cr.2 (phiFun n (k, false)) = cr.2 (phiFun n (k, true))
    rw [← h]
    simp [phiFun]

theorem stage2 {n : ℕ} [NeZero (2 * n)] :
    Set.ncard {p : (ZMod (2 * n) → Bool) × (ZMod (2 * n) → Bool) | good p} =
      Set.ncard {y : (Fin n → Bool × Bool) × (Fin n → Bool) | goodY y} := by
  refine Set.ncard_congr (fun cr _ => F cr) ?_ ?_ ?_
  · rintro cr ⟨hs, hd⟩ p
    rw [get_F, get_F, phi_P, snd_F cr hs]
    exact hd _
  · rintro cr cr' ⟨hs, _⟩ ⟨hs', _⟩ e
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · obtain ⟨p, rfl⟩ := (phi n).surjective v
      show cr.1 (phiFun n p) = cr'.1 (phiFun n p)
      rw [← get_F, ← get_F, e]
    · obtain ⟨p, rfl⟩ := (phi n).surjective v
      show cr.2 (phiFun n p) = cr'.2 (phiFun n p)
      rw [← snd_F cr hs, ← snd_F cr' hs', e]
  · rintro y hy
    have hv : ∀ v, phiFun n ((phi n).symm v) = v := fun v => (phi n).apply_symm_apply v
    have hsymm : ∀ v, (phi n).symm (v + n) =
        (((phi n).symm v).1, !((phi n).symm v).2) := by
      intro v
      rw [Equiv.symm_apply_eq]
      show v + n = phiFun n (_, !_)
      rw [phi_add_n]
      exact congrArg (· + (n : ZMod (2 * n))) (hv v).symm
    have hP : ∀ v, (phi n).symm (v - 1) = P ((phi n).symm v) := by
      intro v
      rw [Equiv.symm_apply_eq]
      show v - 1 = phiFun n (P _)
      rw [phi_P, hv]
    refine ⟨(fun v => get y.1 ((phi n).symm v), fun v => y.2 ((phi n).symm v).1),
      ⟨fun v => ?_, fun v => ?_⟩, ?_⟩
    · show y.2 ((phi n).symm (v + n)).1 = y.2 ((phi n).symm v).1
      rw [hsymm]
    · show ok (get y.1 ((phi n).symm v)) (get y.1 ((phi n).symm (v - 1)))
        (y.2 ((phi n).symm v).1) = true
      rw [hP]
      exact hy _
    · have e1 : ∀ p, (phi n).symm (phiFun n p) = p := fun p => (phi n).symm_apply_apply p
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
      · show (get y.1 ((phi n).symm (phiFun n (k, false))),
          get y.1 ((phi n).symm (phiFun n (k, true)))) = y.1 k
        rw [e1, e1]
        rfl
      · show y.2 ((phi n).symm (phiFun n (k, false))).1 = y.2 k
        rw [e1]

/-! ### Stage 3: the transfer matrix -/

/-- The state before position `k`: the previous state, or the swapped last state at 0. -/
def prd {n : ℕ} (s : Fin n → Bool × Bool) (k : Fin n) : Bool × Bool :=
  (get s (P (k, false)), get s (P (k, true)))

/-- The transfer matrix: the number of choices of the rung between two states. -/
def Tm : Matrix (Bool × Bool) (Bool × Bool) ℤ := fun p q =>
  ∑ b : Bool, if (ok q.1 p.1 b && ok q.2 p.2 b) = true then 1 else 0

/-- trace (Tm^n P), P the swap. -/
def B (n : ℕ) : ℤ := ∑ y : Bool × Bool, (Tm ^ n) y.swap y

theorem walk (M : Matrix (Bool × Bool) (Bool × Bool) ℤ) (m : ℕ) :
    ∀ K : Bool × Bool → Bool × Bool → ℤ,
      ∑ s : Fin (m + 1) → Bool × Bool,
          (∏ k : Fin m, M (s k.castSucc) (s k.succ)) * K (s 0) (s (Fin.last m)) =
        ∑ x, ∑ y, (M ^ m) x y * K x y := by
  induction m with
  | zero =>
    intro K
    rw [← (Equiv.funUnique (Fin 1) (Bool × Bool)).symm.sum_comp]
    simp [Matrix.one_apply]
  | succ m ih =>
    intro K
    rw [← (Fin.consEquiv fun _ => Bool × Bool).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hL : ∀ s' : Fin (m + 1) → Bool × Bool,
        (∏ k : Fin (m + 1), M ((Fin.cons z s' : Fin (m + 2) → Bool × Bool) k.castSucc)
            ((Fin.cons z s' : Fin (m + 2) → Bool × Bool) k.succ)) *
          K ((Fin.cons z s' : Fin (m + 2) → Bool × Bool) 0)
            ((Fin.cons z s' : Fin (m + 2) → Bool × Bool) (Fin.last (m + 1))) =
        (∏ k : Fin m, M (s' k.castSucc) (s' k.succ)) *
          (M z (s' 0) * K z (s' (Fin.last m))) := by
      intro s'
      rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_last,
        ← Fin.succ_castSucc]
      ring
    calc _ = ∑ s' : Fin (m + 1) → Bool × Bool, (∏ k : Fin m, M (s' k.castSucc) (s' k.succ)) *
          (M z (s' 0) * K z (s' (Fin.last m))) := Finset.sum_congr rfl fun s' _ => hL s'
      _ = ∑ x, ∑ y, (M ^ m) x y * (M z x * K z y) := ih (fun x y => M z x * K z y)
      _ = _ := by
        rw [pow_succ', Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring

theorem prd_zero (m : ℕ) (s : Fin (m + 1) → Bool × Bool) :
    prd s 0 = (s (Fin.last m)).swap := by
  simp [prd, P, get]
  rfl

theorem prd_succ (m : ℕ) (s : Fin (m + 1) → Bool × Bool) (k : Fin m) :
    prd s k.succ = s k.castSucc := by
  simp [prd, P, get]
  rfl

theorem stage3 (m : ℕ) :
    ((Set.ncard {y : (Fin (m + 1) → Bool × Bool) × (Fin (m + 1) → Bool) | goodY y} : ℕ) : ℤ) =
      B (m + 1) := by
  classical
  have h0 : {y : (Fin (m + 1) → Bool × Bool) × (Fin (m + 1) → Bool) | goodY y} =
      ↑(Finset.univ.filter fun y : (Fin (m + 1) → Bool × Bool) × (Fin (m + 1) → Bool) =>
        goodY y) := by
    ext; simp
  rw [h0, Set.ncard_coe_finset, Finset.natCast_card_filter, Fintype.sum_prod_type]
  have h1 : ∀ s : Fin (m + 1) → Bool × Bool,
      (∑ r : Fin (m + 1) → Bool, if goodY (s, r) then (1 : ℤ) else 0) =
        ∏ k, Tm (prd s k) (s k) := by
    intro s
    simp only [Tm]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.prod_boole, Finset.mem_univ, true_implies]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h k
      rw [Bool.and_eq_true]
      exact ⟨h (k, false), h (k, true)⟩
    · rintro h ⟨k, b⟩
      have hk := h k
      rw [Bool.and_eq_true] at hk
      cases b
      · exact hk.1
      · exact hk.2
  have h2 : ∀ s : Fin (m + 1) → Bool × Bool, ∏ k, Tm (prd s k) (s k) =
      (∏ k : Fin m, Tm (s k.castSucc) (s k.succ)) * Tm (s (Fin.last m)).swap (s 0) := by
    intro s
    rw [Fin.prod_univ_succ, prd_zero, mul_comm]
    simp only [prd_succ]
  rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_congr rfl fun s _ => h2 s,
    walk Tm m (fun x y => Tm y.swap x)]
  unfold B
  rw [pow_succ', Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem a_eq {n : ℕ} (hn : 2 ≤ n) : (a n : ℤ) = B n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : NeZero (2 * (m + 1)) := ⟨by omega⟩
  rw [stage1 hn, stage2, stage3]

/-! ### Stage 4: Cayley-Hamilton and the generating function -/

theorem Tm_four :
    Tm ^ 4 = (2 : ℤ) • Tm ^ 3 + (11 : ℤ) • Tm ^ 2 + (4 : ℤ) • Tm - (4 : ℤ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℤ) := by
  decide

theorem B_rec (k : ℕ) :
    B (k + 4) = 2 * B (k + 3) + 11 * B (k + 2) + 4 * B (k + 1) - 4 * B k := by
  have h : Tm ^ (k + 4) = (2 : ℤ) • Tm ^ (k + 3) + (11 : ℤ) • Tm ^ (k + 2) + (4 : ℤ) • Tm ^ (k + 1) -
        (4 : ℤ) • Tm ^ k := by
    simp only [pow_add, Tm_four, pow_one, mul_sub, mul_add, mul_smul_comm, mul_one]
  simp only [B, h, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, smul_eq_mul]
  ring

theorem B_two : B 2 = 18 := by decide
theorem B_three : B 3 = 102 := by decide
theorem B_four : B 4 = 418 := by decide
theorem B_five : B 5 = 2006 := by decide

end OMA.P020881

open OMA.S_oeis_a020881 OMA.P020881 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a020881.main := by
  have hrec : ∀ k : ℕ, (a (k + 6) : ℤ) =
      2 * a (k + 5) + 11 * a (k + 4) + 4 * a (k + 3) - 4 * a (k + 2) := by
    intro k
    rw [a_eq (show 2 ≤ k + 6 by omega), a_eq (show 2 ≤ k + 5 by omega),
      a_eq (show 2 ≤ k + 4 by omega), a_eq (show 2 ≤ k + 3 by omega),
      a_eq (show 2 ≤ k + 2 by omega)]
    exact B_rec (k + 2)
  have a2 : a 2 = 18 := by exact_mod_cast (a_eq (le_refl 2)).trans B_two
  have a3 : a 3 = 102 := by exact_mod_cast (a_eq (show 2 ≤ 3 by omega)).trans B_three
  have a4 : a 4 = 418 := by exact_mod_cast (a_eq (show 2 ≤ 4 by omega)).trans B_four
  have a5 : a 5 = 2006 := by exact_mod_cast (a_eq (show 2 ≤ 5 by omega)).trans B_five
  refine ⟨?_, ?_⟩
  · have hL : A * ((1 + X) * (1 + 2 * X) * (1 - 5 * X + 2 * X ^ 2)) =
        A - C (2 : ℚ) * (X ^ 1 * A) - C (11 : ℚ) * (X ^ 2 * A) - C (4 : ℚ) * (X ^ 3 * A) +
          C (4 : ℚ) * (X ^ 4 * A) := by
      simp only [map_ofNat]; ring
    have hR : (2 * X ^ 2 * (9 + 33 * X + 8 * X ^ 2 - 12 * X ^ 3) : PowerSeries ℚ) =
        C (18 : ℚ) * X ^ 2 + C (66 : ℚ) * X ^ 3 + C (16 : ℚ) * X ^ 4 - C (24 : ℚ) * X ^ 5 := by
      simp only [map_ofNat]; ring
    rw [hL, hR]
    ext k
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, A, coeff_mk]
    have hq := fun j : ℕ => congrArg (fun z : ℤ => (z : ℚ)) (hrec j)
    obtain _ | _ | _ | _ | _ | _ | k := k
    · simp
    · simp
    · simp [a2]
    · simp [a2, a3]; norm_num
    · simp [a2, a3, a4]; norm_num
    · simp [a2, a3, a4, a5]; norm_num
    · have h := hq k
      push_cast at h
      simp [h]
      ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    exact hrec k
