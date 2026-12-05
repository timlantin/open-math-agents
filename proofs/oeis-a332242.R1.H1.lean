import OMAReductions.R_oeis_a332242_R1

-- Step oeis-a332242.R1.H1: hypothesis H1 of reduction oeis-a332242.R1
-- Credit: @timlantin (AI-assisted: Claude Code, claude-opus-5-5)
-- H1 := ∀ k : ℕ, 60 < k → k ≤ 10000 → nonzeroDigits k.factorial ≠ k

/-! Certified computation (no `native_decide`).

`k !` (at most `35660` decimal digits for `k ≤ 10 ^ 4`) is held as a single natural number `X` whose
base-`2 ^ 64` limbs ("fields") are its decimal digits, so that every per-step operation is one
GMP-backed kernel operation on the whole number (SWAR style), never a per-digit loop.

* `ev n X` reads the first `n` fields of `X` as decimal digits; `Bnd t n X` says those fields are
  `< t`; `cnt n X` counts the nonzero ones, and `nz_ev` shows `nonzeroDigits (ev n X) = cnt n X`
  when every field is a decimal digit.
* One step `k - 1 ↦ k` is certified by `stepOK k Xp X C`: the fields of `X` are digits and those
  of the carry vector `C` are `< 2 ^ 59` (both checked with the bit masks of `maskB`), and the
  single identity `k * Xp + 2 ^ 64 * C = X + 10 * C` holds; `eqstep` turns this into
  `ev N X = k * ev N Xp`. The count of nonzero fields is read off in two more whole-number
  operations (`cntmask`, `ind_mod`) and compared with `k`.
* `X` and `C` themselves are produced by untrusted code (`normR`: SWAR carry propagation; `enc`:
  SWAR decimal encoding at chunk boundaries); only the checks above enter the proof.
* `k = 61, …, 10 ^ 4` is split into 497 chunks of 20 steps, each a `decide +kernel` on `run`
  (run one after another inside `inv_all`, so the kernel caches of the chunks never coexist);
  consecutive chunks meet at the closed term `E a` (the encoding of `a !`), and the first one
  starts from `E 60`, checked directly. -/

namespace OMA.A332242_R1_H1

open OMA.S_oeis_a332242

/-! ### Fields -/

def B : ℕ := 2 ^ 64
def H : ℕ := 2 ^ 63
def N : ℕ := 35664

def ev : ℕ → ℕ → ℕ := Nat.rec (fun _ => 0) (fun _ ih Y => Y % B + 10 * ih (Y / B))

def Bnd (t : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | n + 1, Y => Y % B < t ∧ Bnd t n (Y / B)

def cnt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, Y => (if Y % B = 0 then 0 else 1) + cnt n (Y / B)

def IND : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, Y => (if Y % B = 0 then 0 else 1) + B * IND n (Y / B)

def ONES : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + B * ONES n

/-! ### Kernel-side constants and checks -/

def BN : ℕ := B ^ N
def ON : ℕ := (B ^ N - 1) / (B - 1)
def HM : ℕ := H * ON
def c10 : ℕ := (H - 10) * ON
def c59 : ℕ := (H - 576460752303423488) * ON
def c1 : ℕ := (H - 1) * ON

def stepOK (k Xp X C : ℕ) : Bool :=
  Nat.blt X BN && Nat.blt C BN && Nat.beq (X &&& HM) 0 && Nat.beq ((X + c10) &&& HM) 0 &&
  Nat.beq (C &&& HM) 0 && Nat.beq ((C + c59) &&& HM) 0 &&
  Nat.beq (k * Xp + B * C) (X + 10 * C) &&
  !(Nat.beq ((((X + c1) &&& HM) >>> 63) % (B - 1)) k)

/-! ### Untrusted producers -/

/-- Fieldwise carry propagation in base 10 (untrusted). -/
def LM : ℕ := ON * (2 ^ 24 - 1)

def normR : ℕ → ℕ → ℕ :=
  Nat.rec (fun P => P) (fun _ ih P =>
    let Q := ((P * 109951162778) >>> 40) &&& LM
    bif Nat.beq Q 0 then P else ih (P - 10 * Q + (Q <<< 64)))

/-- Product of `lo, …, hi - 1` by binary splitting (untrusted). -/
def pr : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun lo hi => bif Nat.blt lo hi then lo else 1)
    (fun _ ih lo hi => ih lo ((lo + hi) / 2) * ih ((lo + hi) / 2) hi)

/-- One SWAR splitting stage: fields of width `2 * 64 * 2 ^ (j - 1)` holding values `< 10 ^ (2 h)`
become fields of half the width holding the low and high halves in base `10 ^ h` (untrusted). -/
def encStage (j Y : ℕ) : ℕ :=
  let h := 2 ^ (j - 1)
  let Wd := 64 * h
  let TW := 2 * Wd
  let p := 10 ^ h
  let s := 10 * h + 1
  let m := (2 ^ s + p - 1) / p
  let MW := (2 ^ (TW * 2 ^ (16 - j)) - 1) / (2 ^ TW - 1) * (2 ^ Wd - 1)
  let HQ := ((Y * m) >>> s) &&& MW
  (Y - p * HQ) + (HQ <<< Wd)

def enc (n : ℕ) : ℕ := Nat.rec n (fun i ih => encStage (16 - i) ih) 16

/-- The field encoding of `a !` (untrusted; only used as a meeting point between chunks). -/
def E (a : ℕ) : ℕ := enc (pr 14 1 (a + 1))

def run (T : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ Xp => Nat.beq Xp T)
    (fun _ ih k Xp =>
      let P := k * Xp
      let X := normR 40 P
      stepOK k Xp X ((X - P) / (B - 10)) && ih (k + 1) X)

/-! ### Soundness -/

theorem B_eq : B = 18446744073709551616 := by unfold B; norm_num
theorem H_eq : H = 9223372036854775808 := by unfold H; norm_num

theorem land_split (i x y a b : ℕ) (ha : a < 2 ^ i) (hb : b < 2 ^ i) :
    (2 ^ i * x + a) &&& (2 ^ i * y + b) = 2 ^ i * (x &&& y) + (a &&& b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hb)]
  split_ifs <;> simp [Nat.testBit_and]

theorem land_H (z : ℕ) (hz : z < B) : z &&& H = if z < H then 0 else H := by
  rw [B_eq] at hz
  have e1 : z = 2 ^ 63 * (z / 2 ^ 63) + z % 2 ^ 63 := (Nat.div_add_mod z _).symm
  have e2 : H = 2 ^ 63 * 1 + 0 := by unfold H; norm_num
  have hr : z % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by positivity)
  rw [e1, e2, land_split 63 _ _ _ _ hr (by positivity)]
  have hq : z / 2 ^ 63 < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num; omega
  interval_cases hz2 : z / 2 ^ 63
  · simp; omega
  · simp

theorem split_B (Y : ℕ) : Y = 2 ^ 64 * (Y / B) + Y % B := by
  have := Nat.div_add_mod Y B; rw [B] at this ⊢; omega

theorem Bnd_mono {s t : ℕ} (hst : s ≤ t) : ∀ n Y, Bnd s n Y → Bnd t n Y
  | 0, _, _ => trivial
  | n + 1, Y, ⟨h1, h2⟩ => ⟨by omega, Bnd_mono hst n _ h2⟩

theorem Bnd_B : ∀ n Y, Bnd B n Y
  | 0, _ => trivial
  | n + 1, Y => ⟨Nat.mod_lt _ (by unfold B; positivity), Bnd_B n _⟩

theorem div_lt_pow {Y n : ℕ} (h : Y < B ^ (n + 1)) : Y / B < B ^ n := by
  rw [Nat.div_lt_iff_lt_mul (by unfold B; positivity), ← pow_succ]; exact h

theorem maskB : ∀ n Y t, t ≤ H → Bnd (B - t) n Y →
    (Y + t * ONES n) &&& (H * ONES n) = 0 → Bnd (H - t) n Y
  | 0, _, _, _, _, _ => trivial
  | n + 1, Y, t, ht, ⟨h1, h2⟩, hm => by
    have e1 : Y + t * ONES (n + 1) = 2 ^ 64 * (Y / B + t * ONES n) + (Y % B + t) := by
      rw [ONES]; conv_lhs => rw [split_B Y]
      rw [B]; ring
    have e2 : H * ONES (n + 1) = 2 ^ 64 * (H * ONES n) + H := by rw [ONES, B]; ring
    have hb1 : Y % B + t < 2 ^ 64 := by rw [← B]; omega
    have hb2 : H < 2 ^ 64 := by rw [H]; norm_num
    rw [e1, e2, land_split 64 _ _ _ _ hb1 hb2] at hm
    have hm1 : (Y / B + t * ONES n) &&& (H * ONES n) = 0 := by
      have := Nat.eq_zero_of_add_eq_zero_right hm
      simpa using this
    have hm2 : (Y % B + t) &&& H = 0 := Nat.eq_zero_of_add_eq_zero_left hm
    rw [land_H _ (by rw [B]; exact hb1)] at hm2
    refine ⟨?_, maskB n _ t ht h2 hm1⟩
    split_ifs at hm2 with hh
    · omega
    · exact absurd hm2 (by rw [H]; norm_num)

theorem eqstep (k : ℕ) (hk : k ≤ 10000) : ∀ n Xp X C cin, Xp < B ^ n → X < B ^ n → C < B ^ n →
    Bnd 10 n Xp → Bnd 10 n X → Bnd (576460752303423488) n C → cin < 576460752303423488 →
    k * Xp + cin + B * C = X + 10 * C → ev n X = k * ev n Xp + cin
  | 0, Xp, X, C, cin, h1, h2, h3, _, _, _, _, he => by
    simp at h1 h2 h3; subst h1 h2 h3; simp at he; subst he; rfl
  | n + 1, Xp, X, C, cin, h1, h2, h3, ⟨b1, b1'⟩, ⟨b2, b2'⟩, ⟨b3, b3'⟩, hc, he => by
    have sXp := split_B Xp; have sX := split_B X; have sC := split_B C
    rw [← B] at sXp sX sC
    have hbig : 90000 + 576460752303423488 * 10 + 10 < B := by rw [B_eq]; norm_num
    have b3n : C % B < 576460752303423488 := b3
    have hcn : cin < 576460752303423488 := hc
    have hu : k * (Xp % B) + cin < B := by
      have : k * (Xp % B) ≤ 10000 * 9 := Nat.mul_le_mul hk (by omega)
      omega
    have hv : X % B + 10 * (C % B) < B := by omega
    have key : (k * (Xp % B) + cin) + B * (k * (Xp / B) + C % B + B * (C / B)) =
        (X % B + 10 * (C % B)) + B * (X / B + 10 * (C / B)) := by
      have : k * Xp + cin + B * C = X + 10 * C := he
      rw [sXp, sX, sC] at this; linarith
    have q1 := congrArg (· % B) key
    have q2 := congrArg (· / B) key
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at q1
    have hB : 0 < B := by rw [B_eq]; norm_num
    simp only [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv,
      zero_add] at q2
    have ih := eqstep k hk n (Xp / B) (X / B) (C / B) (C % B) (div_lt_pow h1) (div_lt_pow h2)
      (div_lt_pow h3) b1' b2' b3' b3 (by linarith)
    show X % B + 10 * ev n (X / B) = k * (Xp % B + 10 * ev n (Xp / B)) + cin
    rw [ih]; nlinarith

theorem cntmask : ∀ n Y, Bnd 10 n Y →
    (Y + (H - 1) * ONES n) &&& (H * ONES n) = H * IND n Y
  | 0, _, _ => by simp [ONES, IND]
  | n + 1, Y, ⟨h1, h2⟩ => by
    have e1 : Y + (H - 1) * ONES (n + 1) =
        2 ^ 64 * (Y / B + (H - 1) * ONES n) + (Y % B + (H - 1)) := by
      rw [ONES]; conv_lhs => rw [split_B Y]
      rw [B]; ring
    have e2 : H * ONES (n + 1) = 2 ^ 64 * (H * ONES n) + H := by rw [ONES, B]; ring
    have hb1 : Y % B + (H - 1) < 2 ^ 64 := by rw [H]; norm_num; omega
    have hb2 : H < 2 ^ 64 := by rw [H]; norm_num
    rw [e1, e2, land_split 64 _ _ _ _ hb1 hb2, cntmask n _ h2,
      land_H _ (by rw [B]; exact hb1), IND]
    have hB : (2:ℕ) ^ 64 = B := rfl
    by_cases hy : Y % B = 0
    · have : Y % B + (H - 1) < H := by rw [hy, H_eq]; norm_num
      rw [if_pos this, if_pos hy, hB]; ring
    · have : ¬ (Y % B + (H - 1) < H) := by rw [H_eq]; omega
      rw [if_neg this, if_neg hy, hB]; ring

theorem ind_mod : ∀ n Y, IND n Y % (B - 1) = cnt n Y % (B - 1)
  | 0, _ => rfl
  | n + 1, Y => by
    have ihn := ind_mod n (Y / B)
    rw [IND, cnt]
    generalize IND n (Y / B) = I at ihn ⊢
    generalize cnt n (Y / B) = c at ihn ⊢
    generalize (if Y % B = 0 then 0 else 1) = a
    obtain ⟨d, hd⟩ : ∃ d, B = d + 1 := ⟨B - 1, by rw [B_eq]⟩
    rw [hd, Nat.add_sub_cancel] at ihn ⊢
    rw [show a + (d + 1) * I = (a + I) + d * I by ring, Nat.add_mul_mod_self_left, Nat.add_mod,
      ihn, ← Nat.add_mod]

theorem cnt_le : ∀ n Y, cnt n Y ≤ n
  | 0, _ => le_rfl
  | n + 1, Y => by rw [cnt]; have := cnt_le n (Y / B); split_ifs <;> omega

theorem nzd (d m : ℕ) (hd : d < 10) :
    nonzeroDigits (d + 10 * m) = (if d = 0 then 0 else 1) + nonzeroDigits m := by
  by_cases h0 : d + 10 * m = 0
  · have hd0 : d = 0 := by omega
    have hm0 : m = 0 := by omega
    subst hd0 hm0; simp [nonzeroDigits]
  · unfold nonzeroDigits
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0)]
    have e1 : (d + 10 * m) % 10 = d := by omega
    have e2 : (d + 10 * m) / 10 = m := by omega
    rw [e1, e2, List.filter_cons]
    by_cases hd0 : d = 0 <;> simp [hd0]; omega

theorem nz_ev : ∀ n Y, Bnd 10 n Y → nonzeroDigits (ev n Y) = cnt n Y
  | 0, _, _ => by simp [ev, cnt, nonzeroDigits]
  | n + 1, Y, ⟨h1, h2⟩ => by
    show nonzeroDigits (Y % B + 10 * ev n (Y / B)) = _
    rw [nzd _ _ h1, nz_ev n _ h2, cnt]

theorem ONES_mul : ∀ n, ONES n * (B - 1) + 1 = B ^ n
  | 0 => rfl
  | n + 1 => by
    rw [ONES, pow_succ, ← ONES_mul n]
    generalize ONES n = O
    obtain ⟨d, hd⟩ : ∃ d, B = d + 1 := ⟨B - 1, by rw [B_eq]⟩
    rw [hd, Nat.add_sub_cancel]; ring

theorem ON_eq : ON = ONES N := by
  unfold ON
  rw [← ONES_mul N, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by rw [B_eq]; norm_num)]

/-- `X` encodes `F`: all `N` fields are decimal digits and they spell `F`. A structure (rather than
a conjunction) so that elaboration never unfolds `B ^ N`. -/
structure good (X F : ℕ) : Prop where
  lt : X < B ^ N
  bnd : Bnd 10 N X
  ev_eq : ev N X = F

theorem B_two_H : B = 2 * H := by rw [B_eq, H_eq]

theorem mask_two (X t : ℕ) (ht : t ≤ H) (h2 : X &&& HM = 0) (h3 : (X + (H - t) * ON) &&& HM = 0) :
    Bnd t N X := by
  have hH : Bnd H N X := by
    have := maskB N X 0 (Nat.zero_le _) (Bnd_B N X) (by rw [HM, ON_eq] at h2; simpa using h2)
    simpa using this
  have hle : H ≤ B - (H - t) := by rw [B_two_H]; omega
  have := maskB N X (H - t) (Nat.sub_le _ _) (Bnd_mono hle N X hH)
    (by rw [HM, ON_eq] at h3; exact h3)
  rwa [show H - (H - t) = t by omega] at this

theorem good_of (X F : ℕ) (h1 : X < BN) (h2 : X &&& HM = 0) (h3 : (X + c10) &&& HM = 0)
    (h4 : ev N X = F) : good X F :=
  ⟨h1, mask_two X 10 (by rw [H_eq]; norm_num) h2 h3, h4⟩

theorem step_sound (k Xp X C F : ℕ) (hk : k ≤ 10000) (h : stepOK k Xp X C = true)
    (hg : good Xp F) : good X (k * F) ∧ nonzeroDigits (k * F) ≠ k := by
  simp only [stepOK, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hX, hC⟩, m1⟩, m2⟩, m3⟩, m4⟩, he⟩, hcnt⟩ := h
  obtain ⟨hXp1, hXp2, hXp3⟩ := hg
  have hC2 : Bnd 576460752303423488 N C := mask_two C _ (by rw [H_eq]; norm_num) m3 m4
  have hXb : Bnd 10 N X := mask_two X 10 (by rw [H_eq]; norm_num) m1 m2
  have hev : ev N X = k * F := by
    rw [← hXp3]
    have := eqstep k hk N Xp X C 0 hXp1 hX hC hXp2 hXb hC2 (by norm_num) (by simpa using he)
    simpa using this
  refine ⟨⟨hX, hXb, hev⟩, ?_⟩
  rw [← hev, nz_ev N X hXb]
  rw [c1, HM, ON_eq, cntmask N X hXb, Nat.shiftRight_eq_div_pow,
    show (2 : ℕ) ^ 63 = H from rfl, Nat.mul_div_cancel_left _ (by rw [H]; positivity), ind_mod,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (cnt_le N X) (by rw [B_eq, N]; norm_num))] at hcnt
  intro heq; rw [heq] at hcnt; simp at hcnt

theorem run_sound (T n : ℕ) : ∀ k Xp, run T n k Xp = true → 1 ≤ k → k + n ≤ 10001 →
    good Xp (k - 1).factorial →
    good T (k - 1 + n).factorial ∧ ∀ j < n, nonzeroDigits (k + j).factorial ≠ k + j := by
  induction n with
  | zero =>
    intro k Xp h _ _ hg
    have h0 : Nat.beq Xp T = true := h
    have e : Xp = T := Nat.eq_of_beq_eq_true h0
    rw [← e, Nat.add_zero]
    exact ⟨hg, fun j hj => absurd hj (by omega)⟩
  | succ n ih =>
    intro k Xp h hk1 hkn hg
    have h0 : (stepOK k Xp (normR 40 (k * Xp)) ((normR 40 (k * Xp) - k * Xp) / (B - 10)) &&
        run T n (k + 1) (normR 40 (k * Xp))) = true := h
    rw [Bool.and_eq_true] at h0
    have hf : k * (k - 1).factorial = k.factorial := Nat.mul_factorial_pred (by omega)
    obtain ⟨g1, n1⟩ := step_sound k Xp _ _ _ (by omega) h0.1 hg
    rw [hf] at g1 n1
    have g1' : good (normR 40 (k * Xp)) (k + 1 - 1).factorial := by
      rw [Nat.add_sub_cancel]; exact g1
    have := ih (k + 1) _ h0.2 (by omega) (by omega) g1'
    refine ⟨by rw [show k - 1 + (n + 1) = k + 1 - 1 + n by omega]; exact this.1, ?_⟩
    intro j hj
    rcases j with _ | j
    · simpa using n1
    · have := this.2 j (by omega)
      rwa [show k + 1 + j = k + (j + 1) by omega] at this

theorem ev_zero : ∀ m, ev m 0 = 0
  | 0 => rfl
  | m + 1 => by
    show 0 % B + 10 * ev m (0 / B) = 0
    rw [Nat.zero_div, ev_zero m]; simp

theorem ev_ext : ∀ n m Y, Y < B ^ n → ev (n + m) Y = ev n Y
  | 0, m, Y, h => by
    have hY : Y = 0 := by simpa using h
    subst hY
    rw [ev_zero, ev_zero]
  | n + 1, m, Y, h => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    show Y % B + 10 * ev (n + m) (Y / B) = Y % B + 10 * ev n (Y / B)
    rw [ev_ext n m _ (div_lt_pow h)]

theorem N_eq : N = 100 + 35564 := by unfold N; rfl

theorem base_lt : E 60 < BN := by decide +kernel
theorem base_m1 : E 60 &&& HM = 0 := by decide +kernel
theorem base_m2 : (E 60 + c10) &&& HM = 0 := by decide +kernel
theorem base_lt100 : E 60 < B ^ 100 := by decide +kernel
theorem base_ev : ev 100 (E 60) = Nat.factorial 60 := by decide +kernel

theorem base : good (E 60) (Nat.factorial 60) := by
  refine good_of (E 60) (Nat.factorial 60) base_lt base_m1 base_m2 ?_
  rw [N_eq, ev_ext 100 35564 _ base_lt100]
  exact base_ev

def Inv (m : ℕ) : Prop :=
  good (E (60 + 20 * m)) (Nat.factorial (60 + 20 * m)) ∧
    ∀ k, 60 < k → k ≤ 60 + 20 * m → nonzeroDigits k.factorial ≠ k

abbrev CH (i : ℕ) : Prop := run (E (60 + 20 * (i + 1))) 20 (61 + 20 * i) (E (60 + 20 * i)) = true

theorem stepC (m : ℕ) (hI : Inv m) (hc : CH m) (hm : m < 497) : Inv (m + 1) := by
  obtain ⟨hg, hp⟩ := hI
  have hg' : good (E (60 + 20 * m)) (Nat.factorial (61 + 20 * m - 1)) := by
    rw [show 61 + 20 * m - 1 = 60 + 20 * m by omega]; exact hg
  have r := run_sound (E (60 + 20 * (m + 1))) 20 (61 + 20 * m) (E (60 + 20 * m)) hc (by omega)
    (by omega) hg'
  rw [show 61 + 20 * m - 1 + 20 = 60 + 20 * (m + 1) by omega] at r
  refine ⟨r.1, ?_⟩
  intro k hk1 hk2
  by_cases hkm : k ≤ 60 + 20 * m
  · exact hp k hk1 hkm
  · have := r.2 (k - (61 + 20 * m)) (by omega)
    rwa [show 61 + 20 * m + (k - (61 + 20 * m)) = k by omega] at this



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inv_all : Inv 497 := by
  have g0 : Inv 0 := ⟨base, fun k h1 h2 => absurd h2 (by omega)⟩
  have g1 := stepC 0 g0 (by decide +kernel) (by norm_num)
  have g2 := stepC 1 g1 (by decide +kernel) (by norm_num)
  have g3 := stepC 2 g2 (by decide +kernel) (by norm_num)
  have g4 := stepC 3 g3 (by decide +kernel) (by norm_num)
  have g5 := stepC 4 g4 (by decide +kernel) (by norm_num)
  have g6 := stepC 5 g5 (by decide +kernel) (by norm_num)
  have g7 := stepC 6 g6 (by decide +kernel) (by norm_num)
  have g8 := stepC 7 g7 (by decide +kernel) (by norm_num)
  have g9 := stepC 8 g8 (by decide +kernel) (by norm_num)
  have g10 := stepC 9 g9 (by decide +kernel) (by norm_num)
  have g11 := stepC 10 g10 (by decide +kernel) (by norm_num)
  have g12 := stepC 11 g11 (by decide +kernel) (by norm_num)
  have g13 := stepC 12 g12 (by decide +kernel) (by norm_num)
  have g14 := stepC 13 g13 (by decide +kernel) (by norm_num)
  have g15 := stepC 14 g14 (by decide +kernel) (by norm_num)
  have g16 := stepC 15 g15 (by decide +kernel) (by norm_num)
  have g17 := stepC 16 g16 (by decide +kernel) (by norm_num)
  have g18 := stepC 17 g17 (by decide +kernel) (by norm_num)
  have g19 := stepC 18 g18 (by decide +kernel) (by norm_num)
  have g20 := stepC 19 g19 (by decide +kernel) (by norm_num)
  have g21 := stepC 20 g20 (by decide +kernel) (by norm_num)
  have g22 := stepC 21 g21 (by decide +kernel) (by norm_num)
  have g23 := stepC 22 g22 (by decide +kernel) (by norm_num)
  have g24 := stepC 23 g23 (by decide +kernel) (by norm_num)
  have g25 := stepC 24 g24 (by decide +kernel) (by norm_num)
  have g26 := stepC 25 g25 (by decide +kernel) (by norm_num)
  have g27 := stepC 26 g26 (by decide +kernel) (by norm_num)
  have g28 := stepC 27 g27 (by decide +kernel) (by norm_num)
  have g29 := stepC 28 g28 (by decide +kernel) (by norm_num)
  have g30 := stepC 29 g29 (by decide +kernel) (by norm_num)
  have g31 := stepC 30 g30 (by decide +kernel) (by norm_num)
  have g32 := stepC 31 g31 (by decide +kernel) (by norm_num)
  have g33 := stepC 32 g32 (by decide +kernel) (by norm_num)
  have g34 := stepC 33 g33 (by decide +kernel) (by norm_num)
  have g35 := stepC 34 g34 (by decide +kernel) (by norm_num)
  have g36 := stepC 35 g35 (by decide +kernel) (by norm_num)
  have g37 := stepC 36 g36 (by decide +kernel) (by norm_num)
  have g38 := stepC 37 g37 (by decide +kernel) (by norm_num)
  have g39 := stepC 38 g38 (by decide +kernel) (by norm_num)
  have g40 := stepC 39 g39 (by decide +kernel) (by norm_num)
  have g41 := stepC 40 g40 (by decide +kernel) (by norm_num)
  have g42 := stepC 41 g41 (by decide +kernel) (by norm_num)
  have g43 := stepC 42 g42 (by decide +kernel) (by norm_num)
  have g44 := stepC 43 g43 (by decide +kernel) (by norm_num)
  have g45 := stepC 44 g44 (by decide +kernel) (by norm_num)
  have g46 := stepC 45 g45 (by decide +kernel) (by norm_num)
  have g47 := stepC 46 g46 (by decide +kernel) (by norm_num)
  have g48 := stepC 47 g47 (by decide +kernel) (by norm_num)
  have g49 := stepC 48 g48 (by decide +kernel) (by norm_num)
  have g50 := stepC 49 g49 (by decide +kernel) (by norm_num)
  have g51 := stepC 50 g50 (by decide +kernel) (by norm_num)
  have g52 := stepC 51 g51 (by decide +kernel) (by norm_num)
  have g53 := stepC 52 g52 (by decide +kernel) (by norm_num)
  have g54 := stepC 53 g53 (by decide +kernel) (by norm_num)
  have g55 := stepC 54 g54 (by decide +kernel) (by norm_num)
  have g56 := stepC 55 g55 (by decide +kernel) (by norm_num)
  have g57 := stepC 56 g56 (by decide +kernel) (by norm_num)
  have g58 := stepC 57 g57 (by decide +kernel) (by norm_num)
  have g59 := stepC 58 g58 (by decide +kernel) (by norm_num)
  have g60 := stepC 59 g59 (by decide +kernel) (by norm_num)
  have g61 := stepC 60 g60 (by decide +kernel) (by norm_num)
  have g62 := stepC 61 g61 (by decide +kernel) (by norm_num)
  have g63 := stepC 62 g62 (by decide +kernel) (by norm_num)
  have g64 := stepC 63 g63 (by decide +kernel) (by norm_num)
  have g65 := stepC 64 g64 (by decide +kernel) (by norm_num)
  have g66 := stepC 65 g65 (by decide +kernel) (by norm_num)
  have g67 := stepC 66 g66 (by decide +kernel) (by norm_num)
  have g68 := stepC 67 g67 (by decide +kernel) (by norm_num)
  have g69 := stepC 68 g68 (by decide +kernel) (by norm_num)
  have g70 := stepC 69 g69 (by decide +kernel) (by norm_num)
  have g71 := stepC 70 g70 (by decide +kernel) (by norm_num)
  have g72 := stepC 71 g71 (by decide +kernel) (by norm_num)
  have g73 := stepC 72 g72 (by decide +kernel) (by norm_num)
  have g74 := stepC 73 g73 (by decide +kernel) (by norm_num)
  have g75 := stepC 74 g74 (by decide +kernel) (by norm_num)
  have g76 := stepC 75 g75 (by decide +kernel) (by norm_num)
  have g77 := stepC 76 g76 (by decide +kernel) (by norm_num)
  have g78 := stepC 77 g77 (by decide +kernel) (by norm_num)
  have g79 := stepC 78 g78 (by decide +kernel) (by norm_num)
  have g80 := stepC 79 g79 (by decide +kernel) (by norm_num)
  have g81 := stepC 80 g80 (by decide +kernel) (by norm_num)
  have g82 := stepC 81 g81 (by decide +kernel) (by norm_num)
  have g83 := stepC 82 g82 (by decide +kernel) (by norm_num)
  have g84 := stepC 83 g83 (by decide +kernel) (by norm_num)
  have g85 := stepC 84 g84 (by decide +kernel) (by norm_num)
  have g86 := stepC 85 g85 (by decide +kernel) (by norm_num)
  have g87 := stepC 86 g86 (by decide +kernel) (by norm_num)
  have g88 := stepC 87 g87 (by decide +kernel) (by norm_num)
  have g89 := stepC 88 g88 (by decide +kernel) (by norm_num)
  have g90 := stepC 89 g89 (by decide +kernel) (by norm_num)
  have g91 := stepC 90 g90 (by decide +kernel) (by norm_num)
  have g92 := stepC 91 g91 (by decide +kernel) (by norm_num)
  have g93 := stepC 92 g92 (by decide +kernel) (by norm_num)
  have g94 := stepC 93 g93 (by decide +kernel) (by norm_num)
  have g95 := stepC 94 g94 (by decide +kernel) (by norm_num)
  have g96 := stepC 95 g95 (by decide +kernel) (by norm_num)
  have g97 := stepC 96 g96 (by decide +kernel) (by norm_num)
  have g98 := stepC 97 g97 (by decide +kernel) (by norm_num)
  have g99 := stepC 98 g98 (by decide +kernel) (by norm_num)
  have g100 := stepC 99 g99 (by decide +kernel) (by norm_num)
  have g101 := stepC 100 g100 (by decide +kernel) (by norm_num)
  have g102 := stepC 101 g101 (by decide +kernel) (by norm_num)
  have g103 := stepC 102 g102 (by decide +kernel) (by norm_num)
  have g104 := stepC 103 g103 (by decide +kernel) (by norm_num)
  have g105 := stepC 104 g104 (by decide +kernel) (by norm_num)
  have g106 := stepC 105 g105 (by decide +kernel) (by norm_num)
  have g107 := stepC 106 g106 (by decide +kernel) (by norm_num)
  have g108 := stepC 107 g107 (by decide +kernel) (by norm_num)
  have g109 := stepC 108 g108 (by decide +kernel) (by norm_num)
  have g110 := stepC 109 g109 (by decide +kernel) (by norm_num)
  have g111 := stepC 110 g110 (by decide +kernel) (by norm_num)
  have g112 := stepC 111 g111 (by decide +kernel) (by norm_num)
  have g113 := stepC 112 g112 (by decide +kernel) (by norm_num)
  have g114 := stepC 113 g113 (by decide +kernel) (by norm_num)
  have g115 := stepC 114 g114 (by decide +kernel) (by norm_num)
  have g116 := stepC 115 g115 (by decide +kernel) (by norm_num)
  have g117 := stepC 116 g116 (by decide +kernel) (by norm_num)
  have g118 := stepC 117 g117 (by decide +kernel) (by norm_num)
  have g119 := stepC 118 g118 (by decide +kernel) (by norm_num)
  have g120 := stepC 119 g119 (by decide +kernel) (by norm_num)
  have g121 := stepC 120 g120 (by decide +kernel) (by norm_num)
  have g122 := stepC 121 g121 (by decide +kernel) (by norm_num)
  have g123 := stepC 122 g122 (by decide +kernel) (by norm_num)
  have g124 := stepC 123 g123 (by decide +kernel) (by norm_num)
  have g125 := stepC 124 g124 (by decide +kernel) (by norm_num)
  have g126 := stepC 125 g125 (by decide +kernel) (by norm_num)
  have g127 := stepC 126 g126 (by decide +kernel) (by norm_num)
  have g128 := stepC 127 g127 (by decide +kernel) (by norm_num)
  have g129 := stepC 128 g128 (by decide +kernel) (by norm_num)
  have g130 := stepC 129 g129 (by decide +kernel) (by norm_num)
  have g131 := stepC 130 g130 (by decide +kernel) (by norm_num)
  have g132 := stepC 131 g131 (by decide +kernel) (by norm_num)
  have g133 := stepC 132 g132 (by decide +kernel) (by norm_num)
  have g134 := stepC 133 g133 (by decide +kernel) (by norm_num)
  have g135 := stepC 134 g134 (by decide +kernel) (by norm_num)
  have g136 := stepC 135 g135 (by decide +kernel) (by norm_num)
  have g137 := stepC 136 g136 (by decide +kernel) (by norm_num)
  have g138 := stepC 137 g137 (by decide +kernel) (by norm_num)
  have g139 := stepC 138 g138 (by decide +kernel) (by norm_num)
  have g140 := stepC 139 g139 (by decide +kernel) (by norm_num)
  have g141 := stepC 140 g140 (by decide +kernel) (by norm_num)
  have g142 := stepC 141 g141 (by decide +kernel) (by norm_num)
  have g143 := stepC 142 g142 (by decide +kernel) (by norm_num)
  have g144 := stepC 143 g143 (by decide +kernel) (by norm_num)
  have g145 := stepC 144 g144 (by decide +kernel) (by norm_num)
  have g146 := stepC 145 g145 (by decide +kernel) (by norm_num)
  have g147 := stepC 146 g146 (by decide +kernel) (by norm_num)
  have g148 := stepC 147 g147 (by decide +kernel) (by norm_num)
  have g149 := stepC 148 g148 (by decide +kernel) (by norm_num)
  have g150 := stepC 149 g149 (by decide +kernel) (by norm_num)
  have g151 := stepC 150 g150 (by decide +kernel) (by norm_num)
  have g152 := stepC 151 g151 (by decide +kernel) (by norm_num)
  have g153 := stepC 152 g152 (by decide +kernel) (by norm_num)
  have g154 := stepC 153 g153 (by decide +kernel) (by norm_num)
  have g155 := stepC 154 g154 (by decide +kernel) (by norm_num)
  have g156 := stepC 155 g155 (by decide +kernel) (by norm_num)
  have g157 := stepC 156 g156 (by decide +kernel) (by norm_num)
  have g158 := stepC 157 g157 (by decide +kernel) (by norm_num)
  have g159 := stepC 158 g158 (by decide +kernel) (by norm_num)
  have g160 := stepC 159 g159 (by decide +kernel) (by norm_num)
  have g161 := stepC 160 g160 (by decide +kernel) (by norm_num)
  have g162 := stepC 161 g161 (by decide +kernel) (by norm_num)
  have g163 := stepC 162 g162 (by decide +kernel) (by norm_num)
  have g164 := stepC 163 g163 (by decide +kernel) (by norm_num)
  have g165 := stepC 164 g164 (by decide +kernel) (by norm_num)
  have g166 := stepC 165 g165 (by decide +kernel) (by norm_num)
  have g167 := stepC 166 g166 (by decide +kernel) (by norm_num)
  have g168 := stepC 167 g167 (by decide +kernel) (by norm_num)
  have g169 := stepC 168 g168 (by decide +kernel) (by norm_num)
  have g170 := stepC 169 g169 (by decide +kernel) (by norm_num)
  have g171 := stepC 170 g170 (by decide +kernel) (by norm_num)
  have g172 := stepC 171 g171 (by decide +kernel) (by norm_num)
  have g173 := stepC 172 g172 (by decide +kernel) (by norm_num)
  have g174 := stepC 173 g173 (by decide +kernel) (by norm_num)
  have g175 := stepC 174 g174 (by decide +kernel) (by norm_num)
  have g176 := stepC 175 g175 (by decide +kernel) (by norm_num)
  have g177 := stepC 176 g176 (by decide +kernel) (by norm_num)
  have g178 := stepC 177 g177 (by decide +kernel) (by norm_num)
  have g179 := stepC 178 g178 (by decide +kernel) (by norm_num)
  have g180 := stepC 179 g179 (by decide +kernel) (by norm_num)
  have g181 := stepC 180 g180 (by decide +kernel) (by norm_num)
  have g182 := stepC 181 g181 (by decide +kernel) (by norm_num)
  have g183 := stepC 182 g182 (by decide +kernel) (by norm_num)
  have g184 := stepC 183 g183 (by decide +kernel) (by norm_num)
  have g185 := stepC 184 g184 (by decide +kernel) (by norm_num)
  have g186 := stepC 185 g185 (by decide +kernel) (by norm_num)
  have g187 := stepC 186 g186 (by decide +kernel) (by norm_num)
  have g188 := stepC 187 g187 (by decide +kernel) (by norm_num)
  have g189 := stepC 188 g188 (by decide +kernel) (by norm_num)
  have g190 := stepC 189 g189 (by decide +kernel) (by norm_num)
  have g191 := stepC 190 g190 (by decide +kernel) (by norm_num)
  have g192 := stepC 191 g191 (by decide +kernel) (by norm_num)
  have g193 := stepC 192 g192 (by decide +kernel) (by norm_num)
  have g194 := stepC 193 g193 (by decide +kernel) (by norm_num)
  have g195 := stepC 194 g194 (by decide +kernel) (by norm_num)
  have g196 := stepC 195 g195 (by decide +kernel) (by norm_num)
  have g197 := stepC 196 g196 (by decide +kernel) (by norm_num)
  have g198 := stepC 197 g197 (by decide +kernel) (by norm_num)
  have g199 := stepC 198 g198 (by decide +kernel) (by norm_num)
  have g200 := stepC 199 g199 (by decide +kernel) (by norm_num)
  have g201 := stepC 200 g200 (by decide +kernel) (by norm_num)
  have g202 := stepC 201 g201 (by decide +kernel) (by norm_num)
  have g203 := stepC 202 g202 (by decide +kernel) (by norm_num)
  have g204 := stepC 203 g203 (by decide +kernel) (by norm_num)
  have g205 := stepC 204 g204 (by decide +kernel) (by norm_num)
  have g206 := stepC 205 g205 (by decide +kernel) (by norm_num)
  have g207 := stepC 206 g206 (by decide +kernel) (by norm_num)
  have g208 := stepC 207 g207 (by decide +kernel) (by norm_num)
  have g209 := stepC 208 g208 (by decide +kernel) (by norm_num)
  have g210 := stepC 209 g209 (by decide +kernel) (by norm_num)
  have g211 := stepC 210 g210 (by decide +kernel) (by norm_num)
  have g212 := stepC 211 g211 (by decide +kernel) (by norm_num)
  have g213 := stepC 212 g212 (by decide +kernel) (by norm_num)
  have g214 := stepC 213 g213 (by decide +kernel) (by norm_num)
  have g215 := stepC 214 g214 (by decide +kernel) (by norm_num)
  have g216 := stepC 215 g215 (by decide +kernel) (by norm_num)
  have g217 := stepC 216 g216 (by decide +kernel) (by norm_num)
  have g218 := stepC 217 g217 (by decide +kernel) (by norm_num)
  have g219 := stepC 218 g218 (by decide +kernel) (by norm_num)
  have g220 := stepC 219 g219 (by decide +kernel) (by norm_num)
  have g221 := stepC 220 g220 (by decide +kernel) (by norm_num)
  have g222 := stepC 221 g221 (by decide +kernel) (by norm_num)
  have g223 := stepC 222 g222 (by decide +kernel) (by norm_num)
  have g224 := stepC 223 g223 (by decide +kernel) (by norm_num)
  have g225 := stepC 224 g224 (by decide +kernel) (by norm_num)
  have g226 := stepC 225 g225 (by decide +kernel) (by norm_num)
  have g227 := stepC 226 g226 (by decide +kernel) (by norm_num)
  have g228 := stepC 227 g227 (by decide +kernel) (by norm_num)
  have g229 := stepC 228 g228 (by decide +kernel) (by norm_num)
  have g230 := stepC 229 g229 (by decide +kernel) (by norm_num)
  have g231 := stepC 230 g230 (by decide +kernel) (by norm_num)
  have g232 := stepC 231 g231 (by decide +kernel) (by norm_num)
  have g233 := stepC 232 g232 (by decide +kernel) (by norm_num)
  have g234 := stepC 233 g233 (by decide +kernel) (by norm_num)
  have g235 := stepC 234 g234 (by decide +kernel) (by norm_num)
  have g236 := stepC 235 g235 (by decide +kernel) (by norm_num)
  have g237 := stepC 236 g236 (by decide +kernel) (by norm_num)
  have g238 := stepC 237 g237 (by decide +kernel) (by norm_num)
  have g239 := stepC 238 g238 (by decide +kernel) (by norm_num)
  have g240 := stepC 239 g239 (by decide +kernel) (by norm_num)
  have g241 := stepC 240 g240 (by decide +kernel) (by norm_num)
  have g242 := stepC 241 g241 (by decide +kernel) (by norm_num)
  have g243 := stepC 242 g242 (by decide +kernel) (by norm_num)
  have g244 := stepC 243 g243 (by decide +kernel) (by norm_num)
  have g245 := stepC 244 g244 (by decide +kernel) (by norm_num)
  have g246 := stepC 245 g245 (by decide +kernel) (by norm_num)
  have g247 := stepC 246 g246 (by decide +kernel) (by norm_num)
  have g248 := stepC 247 g247 (by decide +kernel) (by norm_num)
  have g249 := stepC 248 g248 (by decide +kernel) (by norm_num)
  have g250 := stepC 249 g249 (by decide +kernel) (by norm_num)
  have g251 := stepC 250 g250 (by decide +kernel) (by norm_num)
  have g252 := stepC 251 g251 (by decide +kernel) (by norm_num)
  have g253 := stepC 252 g252 (by decide +kernel) (by norm_num)
  have g254 := stepC 253 g253 (by decide +kernel) (by norm_num)
  have g255 := stepC 254 g254 (by decide +kernel) (by norm_num)
  have g256 := stepC 255 g255 (by decide +kernel) (by norm_num)
  have g257 := stepC 256 g256 (by decide +kernel) (by norm_num)
  have g258 := stepC 257 g257 (by decide +kernel) (by norm_num)
  have g259 := stepC 258 g258 (by decide +kernel) (by norm_num)
  have g260 := stepC 259 g259 (by decide +kernel) (by norm_num)
  have g261 := stepC 260 g260 (by decide +kernel) (by norm_num)
  have g262 := stepC 261 g261 (by decide +kernel) (by norm_num)
  have g263 := stepC 262 g262 (by decide +kernel) (by norm_num)
  have g264 := stepC 263 g263 (by decide +kernel) (by norm_num)
  have g265 := stepC 264 g264 (by decide +kernel) (by norm_num)
  have g266 := stepC 265 g265 (by decide +kernel) (by norm_num)
  have g267 := stepC 266 g266 (by decide +kernel) (by norm_num)
  have g268 := stepC 267 g267 (by decide +kernel) (by norm_num)
  have g269 := stepC 268 g268 (by decide +kernel) (by norm_num)
  have g270 := stepC 269 g269 (by decide +kernel) (by norm_num)
  have g271 := stepC 270 g270 (by decide +kernel) (by norm_num)
  have g272 := stepC 271 g271 (by decide +kernel) (by norm_num)
  have g273 := stepC 272 g272 (by decide +kernel) (by norm_num)
  have g274 := stepC 273 g273 (by decide +kernel) (by norm_num)
  have g275 := stepC 274 g274 (by decide +kernel) (by norm_num)
  have g276 := stepC 275 g275 (by decide +kernel) (by norm_num)
  have g277 := stepC 276 g276 (by decide +kernel) (by norm_num)
  have g278 := stepC 277 g277 (by decide +kernel) (by norm_num)
  have g279 := stepC 278 g278 (by decide +kernel) (by norm_num)
  have g280 := stepC 279 g279 (by decide +kernel) (by norm_num)
  have g281 := stepC 280 g280 (by decide +kernel) (by norm_num)
  have g282 := stepC 281 g281 (by decide +kernel) (by norm_num)
  have g283 := stepC 282 g282 (by decide +kernel) (by norm_num)
  have g284 := stepC 283 g283 (by decide +kernel) (by norm_num)
  have g285 := stepC 284 g284 (by decide +kernel) (by norm_num)
  have g286 := stepC 285 g285 (by decide +kernel) (by norm_num)
  have g287 := stepC 286 g286 (by decide +kernel) (by norm_num)
  have g288 := stepC 287 g287 (by decide +kernel) (by norm_num)
  have g289 := stepC 288 g288 (by decide +kernel) (by norm_num)
  have g290 := stepC 289 g289 (by decide +kernel) (by norm_num)
  have g291 := stepC 290 g290 (by decide +kernel) (by norm_num)
  have g292 := stepC 291 g291 (by decide +kernel) (by norm_num)
  have g293 := stepC 292 g292 (by decide +kernel) (by norm_num)
  have g294 := stepC 293 g293 (by decide +kernel) (by norm_num)
  have g295 := stepC 294 g294 (by decide +kernel) (by norm_num)
  have g296 := stepC 295 g295 (by decide +kernel) (by norm_num)
  have g297 := stepC 296 g296 (by decide +kernel) (by norm_num)
  have g298 := stepC 297 g297 (by decide +kernel) (by norm_num)
  have g299 := stepC 298 g298 (by decide +kernel) (by norm_num)
  have g300 := stepC 299 g299 (by decide +kernel) (by norm_num)
  have g301 := stepC 300 g300 (by decide +kernel) (by norm_num)
  have g302 := stepC 301 g301 (by decide +kernel) (by norm_num)
  have g303 := stepC 302 g302 (by decide +kernel) (by norm_num)
  have g304 := stepC 303 g303 (by decide +kernel) (by norm_num)
  have g305 := stepC 304 g304 (by decide +kernel) (by norm_num)
  have g306 := stepC 305 g305 (by decide +kernel) (by norm_num)
  have g307 := stepC 306 g306 (by decide +kernel) (by norm_num)
  have g308 := stepC 307 g307 (by decide +kernel) (by norm_num)
  have g309 := stepC 308 g308 (by decide +kernel) (by norm_num)
  have g310 := stepC 309 g309 (by decide +kernel) (by norm_num)
  have g311 := stepC 310 g310 (by decide +kernel) (by norm_num)
  have g312 := stepC 311 g311 (by decide +kernel) (by norm_num)
  have g313 := stepC 312 g312 (by decide +kernel) (by norm_num)
  have g314 := stepC 313 g313 (by decide +kernel) (by norm_num)
  have g315 := stepC 314 g314 (by decide +kernel) (by norm_num)
  have g316 := stepC 315 g315 (by decide +kernel) (by norm_num)
  have g317 := stepC 316 g316 (by decide +kernel) (by norm_num)
  have g318 := stepC 317 g317 (by decide +kernel) (by norm_num)
  have g319 := stepC 318 g318 (by decide +kernel) (by norm_num)
  have g320 := stepC 319 g319 (by decide +kernel) (by norm_num)
  have g321 := stepC 320 g320 (by decide +kernel) (by norm_num)
  have g322 := stepC 321 g321 (by decide +kernel) (by norm_num)
  have g323 := stepC 322 g322 (by decide +kernel) (by norm_num)
  have g324 := stepC 323 g323 (by decide +kernel) (by norm_num)
  have g325 := stepC 324 g324 (by decide +kernel) (by norm_num)
  have g326 := stepC 325 g325 (by decide +kernel) (by norm_num)
  have g327 := stepC 326 g326 (by decide +kernel) (by norm_num)
  have g328 := stepC 327 g327 (by decide +kernel) (by norm_num)
  have g329 := stepC 328 g328 (by decide +kernel) (by norm_num)
  have g330 := stepC 329 g329 (by decide +kernel) (by norm_num)
  have g331 := stepC 330 g330 (by decide +kernel) (by norm_num)
  have g332 := stepC 331 g331 (by decide +kernel) (by norm_num)
  have g333 := stepC 332 g332 (by decide +kernel) (by norm_num)
  have g334 := stepC 333 g333 (by decide +kernel) (by norm_num)
  have g335 := stepC 334 g334 (by decide +kernel) (by norm_num)
  have g336 := stepC 335 g335 (by decide +kernel) (by norm_num)
  have g337 := stepC 336 g336 (by decide +kernel) (by norm_num)
  have g338 := stepC 337 g337 (by decide +kernel) (by norm_num)
  have g339 := stepC 338 g338 (by decide +kernel) (by norm_num)
  have g340 := stepC 339 g339 (by decide +kernel) (by norm_num)
  have g341 := stepC 340 g340 (by decide +kernel) (by norm_num)
  have g342 := stepC 341 g341 (by decide +kernel) (by norm_num)
  have g343 := stepC 342 g342 (by decide +kernel) (by norm_num)
  have g344 := stepC 343 g343 (by decide +kernel) (by norm_num)
  have g345 := stepC 344 g344 (by decide +kernel) (by norm_num)
  have g346 := stepC 345 g345 (by decide +kernel) (by norm_num)
  have g347 := stepC 346 g346 (by decide +kernel) (by norm_num)
  have g348 := stepC 347 g347 (by decide +kernel) (by norm_num)
  have g349 := stepC 348 g348 (by decide +kernel) (by norm_num)
  have g350 := stepC 349 g349 (by decide +kernel) (by norm_num)
  have g351 := stepC 350 g350 (by decide +kernel) (by norm_num)
  have g352 := stepC 351 g351 (by decide +kernel) (by norm_num)
  have g353 := stepC 352 g352 (by decide +kernel) (by norm_num)
  have g354 := stepC 353 g353 (by decide +kernel) (by norm_num)
  have g355 := stepC 354 g354 (by decide +kernel) (by norm_num)
  have g356 := stepC 355 g355 (by decide +kernel) (by norm_num)
  have g357 := stepC 356 g356 (by decide +kernel) (by norm_num)
  have g358 := stepC 357 g357 (by decide +kernel) (by norm_num)
  have g359 := stepC 358 g358 (by decide +kernel) (by norm_num)
  have g360 := stepC 359 g359 (by decide +kernel) (by norm_num)
  have g361 := stepC 360 g360 (by decide +kernel) (by norm_num)
  have g362 := stepC 361 g361 (by decide +kernel) (by norm_num)
  have g363 := stepC 362 g362 (by decide +kernel) (by norm_num)
  have g364 := stepC 363 g363 (by decide +kernel) (by norm_num)
  have g365 := stepC 364 g364 (by decide +kernel) (by norm_num)
  have g366 := stepC 365 g365 (by decide +kernel) (by norm_num)
  have g367 := stepC 366 g366 (by decide +kernel) (by norm_num)
  have g368 := stepC 367 g367 (by decide +kernel) (by norm_num)
  have g369 := stepC 368 g368 (by decide +kernel) (by norm_num)
  have g370 := stepC 369 g369 (by decide +kernel) (by norm_num)
  have g371 := stepC 370 g370 (by decide +kernel) (by norm_num)
  have g372 := stepC 371 g371 (by decide +kernel) (by norm_num)
  have g373 := stepC 372 g372 (by decide +kernel) (by norm_num)
  have g374 := stepC 373 g373 (by decide +kernel) (by norm_num)
  have g375 := stepC 374 g374 (by decide +kernel) (by norm_num)
  have g376 := stepC 375 g375 (by decide +kernel) (by norm_num)
  have g377 := stepC 376 g376 (by decide +kernel) (by norm_num)
  have g378 := stepC 377 g377 (by decide +kernel) (by norm_num)
  have g379 := stepC 378 g378 (by decide +kernel) (by norm_num)
  have g380 := stepC 379 g379 (by decide +kernel) (by norm_num)
  have g381 := stepC 380 g380 (by decide +kernel) (by norm_num)
  have g382 := stepC 381 g381 (by decide +kernel) (by norm_num)
  have g383 := stepC 382 g382 (by decide +kernel) (by norm_num)
  have g384 := stepC 383 g383 (by decide +kernel) (by norm_num)
  have g385 := stepC 384 g384 (by decide +kernel) (by norm_num)
  have g386 := stepC 385 g385 (by decide +kernel) (by norm_num)
  have g387 := stepC 386 g386 (by decide +kernel) (by norm_num)
  have g388 := stepC 387 g387 (by decide +kernel) (by norm_num)
  have g389 := stepC 388 g388 (by decide +kernel) (by norm_num)
  have g390 := stepC 389 g389 (by decide +kernel) (by norm_num)
  have g391 := stepC 390 g390 (by decide +kernel) (by norm_num)
  have g392 := stepC 391 g391 (by decide +kernel) (by norm_num)
  have g393 := stepC 392 g392 (by decide +kernel) (by norm_num)
  have g394 := stepC 393 g393 (by decide +kernel) (by norm_num)
  have g395 := stepC 394 g394 (by decide +kernel) (by norm_num)
  have g396 := stepC 395 g395 (by decide +kernel) (by norm_num)
  have g397 := stepC 396 g396 (by decide +kernel) (by norm_num)
  have g398 := stepC 397 g397 (by decide +kernel) (by norm_num)
  have g399 := stepC 398 g398 (by decide +kernel) (by norm_num)
  have g400 := stepC 399 g399 (by decide +kernel) (by norm_num)
  have g401 := stepC 400 g400 (by decide +kernel) (by norm_num)
  have g402 := stepC 401 g401 (by decide +kernel) (by norm_num)
  have g403 := stepC 402 g402 (by decide +kernel) (by norm_num)
  have g404 := stepC 403 g403 (by decide +kernel) (by norm_num)
  have g405 := stepC 404 g404 (by decide +kernel) (by norm_num)
  have g406 := stepC 405 g405 (by decide +kernel) (by norm_num)
  have g407 := stepC 406 g406 (by decide +kernel) (by norm_num)
  have g408 := stepC 407 g407 (by decide +kernel) (by norm_num)
  have g409 := stepC 408 g408 (by decide +kernel) (by norm_num)
  have g410 := stepC 409 g409 (by decide +kernel) (by norm_num)
  have g411 := stepC 410 g410 (by decide +kernel) (by norm_num)
  have g412 := stepC 411 g411 (by decide +kernel) (by norm_num)
  have g413 := stepC 412 g412 (by decide +kernel) (by norm_num)
  have g414 := stepC 413 g413 (by decide +kernel) (by norm_num)
  have g415 := stepC 414 g414 (by decide +kernel) (by norm_num)
  have g416 := stepC 415 g415 (by decide +kernel) (by norm_num)
  have g417 := stepC 416 g416 (by decide +kernel) (by norm_num)
  have g418 := stepC 417 g417 (by decide +kernel) (by norm_num)
  have g419 := stepC 418 g418 (by decide +kernel) (by norm_num)
  have g420 := stepC 419 g419 (by decide +kernel) (by norm_num)
  have g421 := stepC 420 g420 (by decide +kernel) (by norm_num)
  have g422 := stepC 421 g421 (by decide +kernel) (by norm_num)
  have g423 := stepC 422 g422 (by decide +kernel) (by norm_num)
  have g424 := stepC 423 g423 (by decide +kernel) (by norm_num)
  have g425 := stepC 424 g424 (by decide +kernel) (by norm_num)
  have g426 := stepC 425 g425 (by decide +kernel) (by norm_num)
  have g427 := stepC 426 g426 (by decide +kernel) (by norm_num)
  have g428 := stepC 427 g427 (by decide +kernel) (by norm_num)
  have g429 := stepC 428 g428 (by decide +kernel) (by norm_num)
  have g430 := stepC 429 g429 (by decide +kernel) (by norm_num)
  have g431 := stepC 430 g430 (by decide +kernel) (by norm_num)
  have g432 := stepC 431 g431 (by decide +kernel) (by norm_num)
  have g433 := stepC 432 g432 (by decide +kernel) (by norm_num)
  have g434 := stepC 433 g433 (by decide +kernel) (by norm_num)
  have g435 := stepC 434 g434 (by decide +kernel) (by norm_num)
  have g436 := stepC 435 g435 (by decide +kernel) (by norm_num)
  have g437 := stepC 436 g436 (by decide +kernel) (by norm_num)
  have g438 := stepC 437 g437 (by decide +kernel) (by norm_num)
  have g439 := stepC 438 g438 (by decide +kernel) (by norm_num)
  have g440 := stepC 439 g439 (by decide +kernel) (by norm_num)
  have g441 := stepC 440 g440 (by decide +kernel) (by norm_num)
  have g442 := stepC 441 g441 (by decide +kernel) (by norm_num)
  have g443 := stepC 442 g442 (by decide +kernel) (by norm_num)
  have g444 := stepC 443 g443 (by decide +kernel) (by norm_num)
  have g445 := stepC 444 g444 (by decide +kernel) (by norm_num)
  have g446 := stepC 445 g445 (by decide +kernel) (by norm_num)
  have g447 := stepC 446 g446 (by decide +kernel) (by norm_num)
  have g448 := stepC 447 g447 (by decide +kernel) (by norm_num)
  have g449 := stepC 448 g448 (by decide +kernel) (by norm_num)
  have g450 := stepC 449 g449 (by decide +kernel) (by norm_num)
  have g451 := stepC 450 g450 (by decide +kernel) (by norm_num)
  have g452 := stepC 451 g451 (by decide +kernel) (by norm_num)
  have g453 := stepC 452 g452 (by decide +kernel) (by norm_num)
  have g454 := stepC 453 g453 (by decide +kernel) (by norm_num)
  have g455 := stepC 454 g454 (by decide +kernel) (by norm_num)
  have g456 := stepC 455 g455 (by decide +kernel) (by norm_num)
  have g457 := stepC 456 g456 (by decide +kernel) (by norm_num)
  have g458 := stepC 457 g457 (by decide +kernel) (by norm_num)
  have g459 := stepC 458 g458 (by decide +kernel) (by norm_num)
  have g460 := stepC 459 g459 (by decide +kernel) (by norm_num)
  have g461 := stepC 460 g460 (by decide +kernel) (by norm_num)
  have g462 := stepC 461 g461 (by decide +kernel) (by norm_num)
  have g463 := stepC 462 g462 (by decide +kernel) (by norm_num)
  have g464 := stepC 463 g463 (by decide +kernel) (by norm_num)
  have g465 := stepC 464 g464 (by decide +kernel) (by norm_num)
  have g466 := stepC 465 g465 (by decide +kernel) (by norm_num)
  have g467 := stepC 466 g466 (by decide +kernel) (by norm_num)
  have g468 := stepC 467 g467 (by decide +kernel) (by norm_num)
  have g469 := stepC 468 g468 (by decide +kernel) (by norm_num)
  have g470 := stepC 469 g469 (by decide +kernel) (by norm_num)
  have g471 := stepC 470 g470 (by decide +kernel) (by norm_num)
  have g472 := stepC 471 g471 (by decide +kernel) (by norm_num)
  have g473 := stepC 472 g472 (by decide +kernel) (by norm_num)
  have g474 := stepC 473 g473 (by decide +kernel) (by norm_num)
  have g475 := stepC 474 g474 (by decide +kernel) (by norm_num)
  have g476 := stepC 475 g475 (by decide +kernel) (by norm_num)
  have g477 := stepC 476 g476 (by decide +kernel) (by norm_num)
  have g478 := stepC 477 g477 (by decide +kernel) (by norm_num)
  have g479 := stepC 478 g478 (by decide +kernel) (by norm_num)
  have g480 := stepC 479 g479 (by decide +kernel) (by norm_num)
  have g481 := stepC 480 g480 (by decide +kernel) (by norm_num)
  have g482 := stepC 481 g481 (by decide +kernel) (by norm_num)
  have g483 := stepC 482 g482 (by decide +kernel) (by norm_num)
  have g484 := stepC 483 g483 (by decide +kernel) (by norm_num)
  have g485 := stepC 484 g484 (by decide +kernel) (by norm_num)
  have g486 := stepC 485 g485 (by decide +kernel) (by norm_num)
  have g487 := stepC 486 g486 (by decide +kernel) (by norm_num)
  have g488 := stepC 487 g487 (by decide +kernel) (by norm_num)
  have g489 := stepC 488 g488 (by decide +kernel) (by norm_num)
  have g490 := stepC 489 g489 (by decide +kernel) (by norm_num)
  have g491 := stepC 490 g490 (by decide +kernel) (by norm_num)
  have g492 := stepC 491 g491 (by decide +kernel) (by norm_num)
  have g493 := stepC 492 g492 (by decide +kernel) (by norm_num)
  have g494 := stepC 493 g493 (by decide +kernel) (by norm_num)
  have g495 := stepC 494 g494 (by decide +kernel) (by norm_num)
  have g496 := stepC 495 g495 (by decide +kernel) (by norm_num)
  have g497 := stepC 496 g496 (by decide +kernel) (by norm_num)
  exact g497

theorem solution_core : ∀ k : ℕ, 60 < k → k ≤ 10000 → nonzeroDigits k.factorial ≠ k :=
  fun k h1 h2 => inv_all.2 k h1 (by omega)

end OMA.A332242_R1_H1

theorem OMA.solution : OMA.R_oeis_a332242_R1.H1 :=
  OMA.A332242_R1_H1.solution_core
