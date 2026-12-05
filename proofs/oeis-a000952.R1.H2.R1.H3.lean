import OMAReductions.R_oeis_a000952_R1_H2_R1

/-!
# oeis-a000952.R1.H2.R1.H3: Mathon's conference matrices of order `q^2 (q + 2) + 1`

Source: R. Mathon, Symmetric conference matrices of order `pq^2 + 1`, Canad. J. Math. 30 (1978)
321-331, Theorem 4.1, with `p = q + 2` and the Paley graph of `GF(q + 2)` as the PC-graph. The
circulant skew-Latin square is replaced by any labelling `d ↦ lab d` of the nonzero differences of
`GF(q + 2)` that is a bijection onto the `q + 1` block types and sends `-d` to the transposed type.

The construction is formalized in its (±1)-form. Let `K = GF(q)`, `q ≡ 3 (mod 4)`, with quadratic
character `χ`, and `F = GF(q + 2)` with quadratic character `ψ`. Write `ee c z = c χ(z) - [z = 0]`.
On `K × K` the diagonal block is `D((u,x),(v,y)) = χ(v - u) χ(y - x) + [y = x] - [v = u]` (the
Seidel matrix of Mathon's `A_d`), and the `q + 1` off-diagonal block types are
* `Φ_m((u,x),(v,y)) = ee (χ m) (y - x - m (u + v))` for `m ≠ 0` (Mathon's `A_k` and `A_kᵀ`), and
* `ee 1 (y - u)` and its transpose `ee 1 (x - v)` (Mathon's `A_{2t}` and `A_{2t}ᵀ`).
The core of the conference matrix is indexed by `F × K × K`. It has block `D` in position `(i, i)`
and block `ψ(j - i) Φ_{lab (j - i)}` in position `(i, j)` for `i ≠ j`, and it is bordered by a row
and a column of ones. The proof checks `C Cᵀ = (n - 1) I` from character-sum identities over `K`
and `F`: `Φ_a Φ_bᵀ = J` for `a ≠ b`, `Σ_a Φ_a Φ_aᵀ = (q + 1) q^2 I`, `D Dᵀ = q^2 I - J` and
`D Φ_a + Φ_a D = 0`.

Credits: the bordering of the core via `Option` and the transfer to `Fin k` follow
`paley_conference` in `reductions/oeis-a000952.R1.H2.R1.lean` of this repository. No other formal
code is reused; in particular, no external Lean development of Paley or Mathon matrices is used.
-/

open Finset

namespace OMA.Proof_oeis_a000952_R1_H2_R1_H3

open OMA.S_oeis_a000952

/-! ## Generic sums -/

section Gen
variable {G : Type} [AddCommGroup G] [Fintype G]

theorem sum_sub_right (f : G → ℤ) (a : G) : ∑ y, f (y - a) = ∑ y, f y :=
  Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)

theorem sum_sub_left (f : G → ℤ) (a : G) : ∑ y, f (a - y) = ∑ y, f y :=
  Fintype.sum_equiv (Equiv.subLeft a) _ _ (fun _ => rfl)

theorem sum_add_right (f : G → ℤ) (a : G) : ∑ y, f (y + a) = ∑ y, f y :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

end Gen

theorem int_trichotomy_of_abs {z : ℤ} (h : |z| ≤ 1) : z = -1 ∨ z = 0 ∨ z = 1 := by
  rw [abs_le] at h; omega

/-! ## The field `K` of order `q ≡ 3 (mod 4)` -/

section Kside
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]


theorem sum_affine (f : K → ℤ) (a m : K) (hm : m ≠ 0) : ∑ v, f (a + m * v) = ∑ v, f v :=
  Fintype.sum_equiv ((Equiv.mulLeft₀ m hm).trans (Equiv.addLeft a)) _ _ (fun _ => rfl)

theorem affine_bijective (a m : K) (hm : m ≠ 0) : Function.Bijective (fun v : K => a + m * v) :=
  ((Equiv.mulLeft₀ m hm).trans (Equiv.addLeft a)).bijective

theorem chi_neg (hneg : (quadraticChar K) (-1) = -1) (z : K) : (quadraticChar K) (-z) = -(quadraticChar K) z := by
  rw [show -z = -1 * z by ring, map_mul, hneg]; ring

theorem chi_sq (z : K) (hz : z ≠ 0) : (quadraticChar K) z * (quadraticChar K) z = 1 := by
  rw [← sq]; exact quadraticChar_sq_one hz

theorem chi_abs (z : K) : |(quadraticChar K) z| ≤ 1 := by
  by_cases hz : z = 0
  · subst hz; simp
  · rcases quadraticChar_dichotomy hz with h | h <;> rw [h] <;> norm_num

theorem sum_chi_sub (hK : ringChar K ≠ 2) (a : K) : ∑ y, (quadraticChar K) (y - a) = 0 := by
  rw [sum_sub_right (fun y => (quadraticChar K) y) a]; exact quadraticChar_sum_zero hK

theorem sum_chi_sub' (hK : ringChar K ≠ 2) (a : K) : ∑ y, (quadraticChar K) (a - y) = 0 := by
  rw [sum_sub_left (fun y => (quadraticChar K) y) a]; exact quadraticChar_sum_zero hK

theorem sum_chi_mul_chi_add (hK : ringChar K ≠ 2) (d : K) (hd : d ≠ 0) :
    ∑ x, (quadraticChar K) x * (quadraticChar K) (x + d) = -1 := by
  have hJ : jacobiSum (quadraticChar K) (quadraticChar K)⁻¹ = -(quadraticChar K) (-1) := jacobiSum_nontrivial_inv (quadraticChar_ne_one hK)
  rw [(quadraticChar_isQuadratic K).inv] at hJ
  unfold jacobiSum at hJ
  have hnd : -d ≠ 0 := neg_ne_zero.mpr hd
  have hsub : ∑ x, (quadraticChar K) x * (quadraticChar K) (x + d) = ∑ t, (quadraticChar K) (-d * t) * (quadraticChar K) (-d * t + d) :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ (-d) hnd) _ _ (fun _ => rfl)).symm
  rw [hsub]
  have hd2 := chi_sq d hd
  have hm1 := chi_sq (-1 : K) (neg_ne_zero.mpr one_ne_zero)
  calc ∑ t, (quadraticChar K) (-d * t) * (quadraticChar K) (-d * t + d)
      = ∑ t, (quadraticChar K) (-1) * ((quadraticChar K) t * (quadraticChar K) (1 - t)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show -d * t + d = d * (1 - t) by ring, show -d * t = (-1) * d * t by ring, map_mul,
          map_mul, map_mul]
        linear_combination ((quadraticChar K) (-1) * (quadraticChar K) t * (quadraticChar K) (1 - t)) * hd2
    _ = (quadraticChar K) (-1) * ∑ t, (quadraticChar K) t * (quadraticChar K) (1 - t) := by rw [Finset.mul_sum]
    _ = -1 := by rw [hJ]; linear_combination -hm1

theorem sum_chi_corr (hK : ringChar K ≠ 2) (a b : K) :
    ∑ y, (quadraticChar K) (y - a) * (quadraticChar K) (y - b) = if a = b then (Fintype.card K : ℤ) - 1 else -1 := by
  split_ifs with h
  · subst h
    have : ∀ y, (quadraticChar K) (y - a) * (quadraticChar K) (y - a) = 1 - if y = a then 1 else 0 := by
      intro y
      split_ifs with hy
      · subst hy; simp
      · rw [chi_sq _ (sub_ne_zero.mpr hy)]; ring
    rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp
  · have hab : a - b ≠ 0 := sub_ne_zero.mpr h
    rw [← sum_chi_mul_chi_add hK (a - b) hab]
    exact Fintype.sum_equiv (Equiv.subRight a) _ _
      (fun y => by simp only [Equiv.subRight_apply]; congr 2; ring)

/-- Kronecker delta at zero. -/
def dl (z : K) : ℤ := if z = 0 then 1 else 0

/-- `e c z = c (quadraticChar K)(z) - [z = 0]`. -/
def ee (c : ℤ) (z : K) : ℤ := c * (quadraticChar K) z - dl z

theorem dl_neg (z : K) : dl (-z) = dl z := by simp [dl]

theorem dl_sub_comm (a b : K) : dl (a - b) = dl (b - a) := by
  rw [← dl_neg, neg_sub]

theorem sum_mul_dl (g : K → ℤ) (b : K) : ∑ y, g y * dl (y - b) = g b := by
  simp [dl, sub_eq_zero]

theorem sum_dl_mul (g : K → ℤ) (b : K) : ∑ y, dl (y - b) * g y = g b := by
  simp [dl, sub_eq_zero]

theorem sum_dl (b : K) : ∑ y, dl (y - b) = 1 := by
  simp [dl, sub_eq_zero]

theorem sum_dl' (b : K) : ∑ y, dl (b - y) = 1 := by
  simp [dl, sub_eq_zero, eq_comm]

theorem sum_ee0 (hK : ringChar K ≠ 2) (c : ℤ) : ∑ z : K, ee c z = -1 := by
  have h1 : ∑ z : K, dl z = 1 := by simp [dl]
  simp only [ee, Finset.sum_sub_distrib, ← Finset.mul_sum, quadraticChar_sum_zero hK, h1]
  ring

theorem sum_ee (hK : ringChar K ≠ 2) (c : ℤ) (a : K) : ∑ y, ee c (y - a) = -1 := by
  rw [sum_sub_right (ee c) a]; exact sum_ee0 hK c

theorem sum_ee' (hK : ringChar K ≠ 2) (c : ℤ) (a : K) : ∑ y, ee c (a - y) = -1 := by
  rw [sum_sub_left (ee c) a]; exact sum_ee0 hK c

theorem ee_neg (hneg : (quadraticChar K) (-1) = -1) (c : ℤ) (z : K) : ee (-c) (-z) = ee c z := by
  simp only [ee, dl_neg, chi_neg hneg]; ring

theorem ee_abs (c : ℤ) (hc : |c| ≤ 1) (z : K) : |ee c z| ≤ 1 := by
  by_cases hz : z = 0
  · simp [ee, dl, hz]
  · simp only [ee, dl, hz, if_false, sub_zero, abs_mul]
    exact mul_le_one₀ hc (abs_nonneg _) (chi_abs z)

theorem sum_ee_mul_ee (hK : ringChar K ≠ 2) (hneg : (quadraticChar K) (-1) = -1) (c : ℤ) (hc : c * c = 1)
    (a b : K) :
    ∑ y, ee c (y - a) * ee c (y - b) = if a = b then (Fintype.card K : ℤ) else -1 := by
  have key : ∀ y, ee c (y - a) * ee c (y - b) =
      c * c * ((quadraticChar K) (y - a) * (quadraticChar K) (y - b)) - c * ((quadraticChar K) (y - a) * dl (y - b))
        - c * (dl (y - a) * (quadraticChar K) (y - b)) + dl (y - a) * dl (y - b) := by
    intro y; simp only [ee]; ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_chi_corr hK, sum_mul_dl (fun y => (quadraticChar K) (y - a)), sum_dl_mul (fun y => (quadraticChar K) (y - b)),
    sum_dl_mul (fun y => dl (y - b)), hc]
  have h3 : (quadraticChar K) (a - b) = -(quadraticChar K) (b - a) := by rw [← chi_neg hneg, neg_sub]
  rw [h3]
  split_ifs with h
  · subst h; simp [dl]
  · have : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [dl, sub_eq_zero, h]

theorem ee_sub_swap (hneg : (quadraticChar K) (-1) = -1) (c : ℤ) (a y : K) : ee c (a - y) = ee (-c) (y - a) := by
  rw [← ee_neg hneg (-c), neg_neg, neg_sub]

end Kside

/-! ## Blocks indexed by `K × K` -/

section KK
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]


/-- Labels: a nonzero slope `m`, or one of the two vertical labels. -/
abbrev L (K : Type) [Field K] := {m : K // m ≠ 0} ⊕ Bool

def tau : L K → L K
  | Sum.inl m => Sum.inl ⟨-m.1, neg_ne_zero.mpr m.2⟩
  | Sum.inr b => Sum.inr (!b)

/-- The block `Φ_a`, an entry function of `(u, x)` (row) and `(v, y)` (column). -/
def Phi : L K → K → K → K → K → ℤ
  | Sum.inl m, u, x, v, y => ee ((quadraticChar K) m.1) (y - (x + m.1 * (u + v)))
  | Sum.inr false, u, _, _, y => ee 1 (y - u)
  | Sum.inr true, _, x, v, _ => ee 1 (x - v)

/-- The diagonal block (Seidel matrix of the Paley-product conference graph on `K × K`). -/
def Dm (u x v y : K) : ℤ := (quadraticChar K) (v - u) * (quadraticChar K) (y - x) + dl (y - x) - dl (v - u)

theorem sum_S1 (f g : K → ℤ) (α β : K → K) (hb : Function.Bijective (fun v => α v - β v)) :
    ∑ v, ∑ y, f (y - α v) * g (y - β v) = (∑ z, f z) * ∑ z, g z := by
  have step : ∀ v, ∑ y, f (y - α v) * g (y - β v) = ∑ z, f (z - (α v - β v)) * g z := fun v =>
    Fintype.sum_equiv (Equiv.subRight (β v)) _ _ (fun y => by
      simp only [Equiv.subRight_apply]; rw [show y - β v - (α v - β v) = y - α v by ring])
  rw [Finset.sum_congr rfl (fun v _ => step v), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  exact Fintype.sum_bijective (fun v => z - (α v - β v))
    ((Equiv.subLeft z).bijective.comp hb) _ _ (fun _ => rfl)

theorem sum_S2 (f h : K → ℤ) (α : K → K) :
    ∑ v, ∑ y, f (y - α v) * h v = (∑ z, f z) * ∑ v, h v := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_mul, sum_sub_right f]

theorem sum_S2' (f h : K → ℤ) (α : K → K) :
    ∑ v, ∑ y, h v * f (y - α v) = (∑ v, h v) * ∑ z, f z := by
  rw [mul_comm, ← sum_S2 f h α]
  simp only [mul_comm]

theorem G_ne (hK : ringChar K ≠ 2) (a b : L K) (hab : a ≠ b) (u x u' x' : K) :
    ∑ v, ∑ y, Phi a u x v y * Phi b u' x' v y = 1 := by
  rcases a with ⟨m, hm⟩ | (_ | _) <;> rcases b with ⟨m', hm'⟩ | (_ | _) <;> simp only [Phi]
  · have hmm : m - m' ≠ 0 := sub_ne_zero.mpr (fun h => hab (by subst h; rfl))
    refine (sum_S1 (ee ((quadraticChar K) m)) (ee ((quadraticChar K) m')) (fun v => x + m * (u + v))
      (fun v => x' + m' * (u' + v)) ?_).trans ?_
    · have : (fun v => (x + m * (u + v)) - (x' + m' * (u' + v))) =
          fun v => (x - x' + m * u - m' * u') + (m - m') * v := funext fun v => by ring
      rw [this]; exact affine_bijective _ _ hmm
    · rw [sum_ee0 hK, sum_ee0 hK]; norm_num
  · refine (sum_S1 (ee ((quadraticChar K) m)) (ee 1) (fun v => x + m * (u + v)) (fun _ => u') ?_).trans ?_
    · have : (fun v => (x + m * (u + v)) - u') = fun v => (x + m * u - u') + m * v :=
        funext fun v => by ring
      rw [this]; exact affine_bijective _ _ hm
    · rw [sum_ee0 hK, sum_ee0 hK]; norm_num
  · refine (sum_S2 (ee ((quadraticChar K) m)) (fun v => ee 1 (x' - v)) (fun v => x + m * (u + v))).trans ?_
    rw [sum_ee0 hK, sum_ee' hK]; norm_num
  · refine (sum_S1 (ee 1) (ee ((quadraticChar K) m')) (fun _ => u) (fun v => x' + m' * (u' + v)) ?_).trans ?_
    · have : (fun v => u - (x' + m' * (u' + v))) = fun v => (u - x' - m' * u') + (-m') * v :=
        funext fun v => by ring
      rw [this]; exact affine_bijective _ _ (neg_ne_zero.mpr hm')
    · rw [sum_ee0 hK, sum_ee0 hK]; norm_num
  · exact absurd rfl hab
  · refine (sum_S2 (ee 1) (fun v => ee 1 (x' - v)) (fun _ => u)).trans ?_
    rw [sum_ee0 hK, sum_ee' hK]; norm_num
  · refine (sum_S2' (ee ((quadraticChar K) m')) (fun v => ee 1 (x - v)) (fun v => x' + m' * (u' + v))).trans ?_
    rw [sum_ee0 hK, sum_ee' hK]; norm_num
  · refine (sum_S2' (ee 1) (fun v => ee 1 (x - v)) (fun _ => u')).trans ?_
    rw [sum_ee0 hK, sum_ee' hK]; norm_num
  · exact absurd rfl hab

theorem G_diag_inl (hK : ringChar K ≠ 2) (hneg : (quadraticChar K) (-1) = -1) (m : K) (hm : m ≠ 0)
    (u x u' x' : K) :
    ∑ v, ∑ y, Phi (Sum.inl ⟨m, hm⟩) u x v y * Phi (Sum.inl ⟨m, hm⟩) u' x' v y
      = (Fintype.card K : ℤ) * (if x + m * u = x' + m * u' then (Fintype.card K : ℤ) else -1) := by
  simp only [Phi]
  simp only [sum_ee_mul_ee hK hneg _ (chi_sq m hm)]
  have : ∀ v, (x + m * (u + v) = x' + m * (u' + v)) ↔ (x + m * u = x' + m * u') := by
    intro v; constructor <;> intro h <;> linear_combination h
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem G_diag_false (hK : ringChar K ≠ 2) (hneg : (quadraticChar K) (-1) = -1) (u x u' x' : K) :
    ∑ v, ∑ y, Phi (Sum.inr false) u x v y * Phi (Sum.inr false) u' x' v y
      = (Fintype.card K : ℤ) * (if u = u' then (Fintype.card K : ℤ) else -1) := by
  simp only [Phi]
  simp only [sum_ee_mul_ee hK hneg 1 (by norm_num), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

theorem G_diag_true (hK : ringChar K ≠ 2) (hneg : (quadraticChar K) (-1) = -1) (u x u' x' : K) :
    ∑ v, ∑ y, Phi (Sum.inr true) u x v y * Phi (Sum.inr true) u' x' v y
      = (Fintype.card K : ℤ) * (if x = x' then (Fintype.card K : ℤ) else -1) := by
  simp only [Phi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  simp only [ee_sub_swap hneg 1]
  exact sum_ee_mul_ee hK hneg (-1) (by norm_num) x x'

theorem sum_subtype_ne (g : K → ℤ) : ∑ m : {m : K // m ≠ 0}, g m.1 = ∑ m, g m - g 0 := by
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ (0 : K))]
  exact (Finset.sum_subtype (Finset.univ.erase 0) (fun m => by simp) g).symm

theorem sum_ite_single (m0 : K) (A B : ℤ) :
    ∑ m, (if m = m0 then A else B) = A + ((Fintype.card K : ℤ) - 1) * B := by
  have : ∀ m, (if m = m0 then A else B) = B + (if m = m0 then A - B else 0) := by
    intro m; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun m _ => this m), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp; ring

theorem G_sum (hK : ringChar K ≠ 2) (hneg : (quadraticChar K) (-1) = -1) (u x u' x' : K) :
    ∑ a : L K, ∑ v, ∑ y, Phi a u x v y * Phi a u' x' v y
      = if u = u' ∧ x = x' then ((Fintype.card K : ℤ) + 1) * (Fintype.card K : ℤ) ^ 2 else 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool, G_diag_true hK hneg, G_diag_false hK hneg]
  rw [Finset.sum_congr rfl (fun m _ => G_diag_inl hK hneg m.1 m.2 u x u' x')]
  rw [sum_subtype_ne (fun m => (Fintype.card K : ℤ) *
    (if x + m * u = x' + m * u' then (Fintype.card K : ℤ) else -1))]
  by_cases hu : u = u'
  · subst hu
    have hcond : ∀ m : K, (x + m * u = x' + m * u) ↔ x = x' := fun m => by
      constructor <;> intro h <;> linear_combination h
    simp only [hcond, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases hx : x = x' <;> simp [hx] <;> ring
  · have hcond : ∀ m : K, (x + m * u = x' + m * u') ↔ m = (x' - x) / (u - u') := by
      intro m
      rw [eq_div_iff (sub_ne_zero.mpr hu)]
      constructor <;> intro h <;> linear_combination h
    simp only [hcond, ← Finset.mul_sum, sum_ite_single]
    have h0 : ((0 : K) = (x' - x) / (u - u')) ↔ x = x' := by
      rw [eq_comm, div_eq_zero_iff, sub_eq_zero]
      constructor
      · rintro (h | h)
        · exact h.symm
        · exact absurd (sub_eq_zero.mp h) hu
      · intro h; exact Or.inl h.symm
    simp only [h0, hu, false_and, if_false]
    by_cases hx : x = x' <;> simp [hx] <;> ring

theorem DD (hK : ringChar K ≠ 2) (u x u' x' : K) :
    ∑ v, ∑ y, Dm u x v y * Dm u' x' v y
      = (if u = u' ∧ x = x' then (Fintype.card K : ℤ) ^ 2 else 0) - 1 := by
  have key : ∀ v y, Dm u x v y * Dm u' x' v y =
      ((quadraticChar K) (v - u) * (quadraticChar K) (v - u')) * ((quadraticChar K) (y - x) * (quadraticChar K) (y - x'))
      + (quadraticChar K) (v - u) * ((quadraticChar K) (y - x) * dl (y - x'))
      - ((quadraticChar K) (v - u) * dl (v - u')) * (quadraticChar K) (y - x)
      + (quadraticChar K) (v - u') * (dl (y - x) * (quadraticChar K) (y - x'))
      + 1 * (dl (y - x) * dl (y - x'))
      - dl (v - u') * dl (y - x)
      - (dl (v - u) * (quadraticChar K) (v - u')) * (quadraticChar K) (y - x')
      - dl (v - u) * dl (y - x')
      + (dl (v - u) * dl (v - u')) * 1 := by
    intro v y; simp only [Dm]; ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  simp only [sum_chi_corr hK, sum_chi_sub hK, sum_mul_dl, sum_dl_mul, sum_dl,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_zero, zero_mul, mul_one]
  by_cases hu : u = u' <;> by_cases hx : x = x'
  · subst hu; subst hx; simp [dl]; ring
  · subst hu; simp [hx, Ne.symm hx, dl, sub_eq_zero]; try ring
  · subst hx; simp [hu, Ne.symm hu, dl, sub_eq_zero]; try ring
  · simp [hu, hx, Ne.symm hu, Ne.symm hx, dl, sub_eq_zero]

theorem Dm_row (hK : ringChar K ≠ 2) (u x : K) : ∑ v, ∑ y, Dm u x v y = 0 := by
  have key : ∀ v y, Dm u x v y = (quadraticChar K) (v - u) * (quadraticChar K) (y - x) + 1 * dl (y - x) - dl (v - u) * 1 := by
    intro v y; simp only [Dm]; ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, sum_chi_sub hK, sum_dl]
  simp

theorem Phi_row (hK : ringChar K ≠ 2) (a : L K) (u x : K) :
    ∑ v, ∑ y, Phi a u x v y = -(Fintype.card K : ℤ) := by
  rcases a with ⟨m, hm⟩ | (_ | _) <;> simp only [Phi]
  · simp only [sum_ee hK, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · simp only [sum_ee hK, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, sum_ee' hK]
    ring

theorem Phi_tau (hneg : (quadraticChar K) (-1) = -1) (a : L K) (u x v y : K) :
    Phi (tau a) u x v y = Phi a v y u x := by
  rcases a with ⟨m, hm⟩ | (_ | _)
  · simp only [tau, Phi]
    rw [chi_neg hneg, ← ee_neg hneg ((quadraticChar K) m)]
    congr 1; ring
  · rfl
  · rfl

theorem tau_tau (a : L K) : tau (tau a) = a := by
  rcases a with ⟨m, hm⟩ | (_ | _) <;> simp [tau]

theorem tau_ne (hK : ringChar K ≠ 2) (a : L K) : tau a ≠ a := by
  rcases a with ⟨m, hm⟩ | (_ | _) <;> simp [tau]
  intro h
  have h2 : (2 : K) * m = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact Ring.two_ne_zero hK h3
  · exact hm h3

/-- Anticommutation `D Φ_a + Φ_a D = 0`, entrywise, for a slope label. -/
theorem AC_inl (hK : ringChar K ≠ 2) (hneg : (quadraticChar K) (-1) = -1) (m : K) (hm : m ≠ 0)
    (u x u' x' : K) :
    ∑ v, ∑ y, Dm u x v y * Phi (Sum.inl ⟨m, hm⟩) v y u' x' +
      ∑ v, ∑ y, Phi (Sum.inl ⟨m, hm⟩) u x v y * Dm u' x' v y = 0 := by
  simp only [Phi, Dm]
  set c := (quadraticChar K) m with hc
  have e1 : ∀ v y, ((quadraticChar K) (v - u) * (quadraticChar K) (y - x) + dl (y - x) - dl (v - u)) *
      ee c (x' - (y + m * (v + u'))) =
      (quadraticChar K) (v - u) * (quadraticChar K) (y - x) * ee c (x' - (y + m * (v + u')))
        + dl (y - x) * ee c (x' - (y + m * (v + u')))
        - dl (v - u) * ee c (x' - (y + m * (v + u'))) := by intros; ring
  have e2 : ∀ v y, ee c (y - (x + m * (u + v))) *
      ((quadraticChar K) (v - u') * (quadraticChar K) (y - x') + dl (y - x') - dl (v - u')) =
      ee c (y - (x + m * (u + v))) * ((quadraticChar K) (v - u') * (quadraticChar K) (y - x'))
        + dl (y - x') * ee c (y - (x + m * (u + v)))
        - dl (v - u') * ee c (y - (x + m * (u + v))) := by intros; ring
  simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hnm : -m ≠ 0 := neg_ne_zero.mpr hm
  have B1 : ∑ v, ∑ y, dl (y - x) * ee c (x' - (y + m * (v + u'))) = -1 := by
    simp only [sum_dl_mul]
    have : ∀ v, x' - (x + m * (v + u')) = (x' - x - m * u') + (-m) * v := fun v => by ring
    simp only [this]
    rw [sum_affine (ee c) _ _ hnm, sum_ee0 hK]
  have C1 : ∑ v, ∑ y, dl (v - u) * ee c (x' - (y + m * (v + u'))) = -1 := by
    simp only [← Finset.mul_sum]
    rw [sum_dl_mul (fun v => ∑ y, ee c (x' - (y + m * (v + u'))))]
    have : ∀ y, x' - (y + m * (u + u')) = (x' - m * (u + u')) - y := fun y => by ring
    simp only [this]
    exact sum_ee' hK c _
  have B2 : ∑ v, ∑ y, dl (y - x') * ee c (y - (x + m * (u + v))) = -1 := by
    simp only [sum_dl_mul]
    have : ∀ v, x' - (x + m * (u + v)) = (x' - x - m * u) + (-m) * v := fun v => by ring
    simp only [this]
    rw [sum_affine (ee c) _ _ hnm, sum_ee0 hK]
  have C2 : ∑ v, ∑ y, dl (v - u') * ee c (y - (x + m * (u + v))) = -1 := by
    simp only [← Finset.mul_sum]
    rw [sum_dl_mul (fun v => ∑ y, ee c (y - (x + m * (u + v))))]
    exact sum_ee hK c _
  have A : ∑ v, ∑ y, ee c (y - (x + m * (u + v))) * ((quadraticChar K) (v - u') * (quadraticChar K) (y - x')) =
      -∑ v, ∑ y, (quadraticChar K) (v - u) * (quadraticChar K) (y - x) * ee c (x' - (y + m * (v + u'))) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.subRight (u' - u)) _ _ (fun v => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.subLeft (x + x')) _ _ (fun y => ?_)
    simp only [Equiv.subRight_apply, Equiv.subLeft_apply]
    rw [show v - (u' - u) - u = v - u' by ring, show x + x' - y - x = -(y - x') by ring,
      show x' - (x + x' - y + m * (v - (u' - u) + u')) = y - (x + m * (u + v)) by ring,
      chi_neg hneg]
    ring
  rw [B1, C1, B2, C2, A]
  ring

theorem AC_false (hK : ringChar K ≠ 2) (u x u' x' : K) :
    ∑ v, ∑ y, Dm u x v y * Phi (Sum.inr false) v y u' x' +
      ∑ v, ∑ y, Phi (Sum.inr false) u x v y * Dm u' x' v y = 0 := by
  simp only [Phi, Dm]
  have e1 : ∀ v y, ((quadraticChar K) (v - u) * (quadraticChar K) (y - x) + dl (y - x) - dl (v - u)) * ee 1 (x' - v) =
      ((quadraticChar K) (v - u) * ee 1 (x' - v)) * (quadraticChar K) (y - x) + ee 1 (x' - v) * dl (y - x)
        - (dl (v - u) * ee 1 (x' - v)) * 1 := by intros; ring
  have e2 : ∀ v y, ee 1 (y - u) * ((quadraticChar K) (v - u') * (quadraticChar K) (y - x') + dl (y - x') - dl (v - u')) =
      (quadraticChar K) (v - u') * (ee 1 (y - u) * (quadraticChar K) (y - x')) + 1 * (dl (y - x') * ee 1 (y - u))
        - dl (v - u') * ee 1 (y - u) := by intros; ring
  simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  simp only [sum_chi_sub hK, sum_dl, sum_ee' hK, sum_ee hK, sum_dl_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

theorem AC_true (hK : ringChar K ≠ 2) (u x u' x' : K) :
    ∑ v, ∑ y, Dm u x v y * Phi (Sum.inr true) v y u' x' +
      ∑ v, ∑ y, Phi (Sum.inr true) u x v y * Dm u' x' v y = 0 := by
  have h := AC_false hK u' x' u x
  have h1 : ∑ v, ∑ y, Dm u x v y * Phi (Sum.inr true) v y u' x' =
      ∑ v, ∑ y, Phi (Sum.inr false) u' x' v y * Dm u x v y := by
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [Phi]; ring
  have h2 : ∑ v, ∑ y, Phi (Sum.inr true) u x v y * Dm u' x' v y =
      ∑ v, ∑ y, Dm u' x' v y * Phi (Sum.inr false) v y u x := by
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [Phi]; ring
  rw [h1, h2]; linarith

theorem AC (hK : ringChar K ≠ 2) (hneg : (quadraticChar K) (-1) = -1) (a : L K) (u x u' x' : K) :
    ∑ v, ∑ y, Dm u x v y * Phi a v y u' x' + ∑ v, ∑ y, Phi a u x v y * Dm u' x' v y = 0 := by
  rcases a with ⟨m, hm⟩ | (_ | _)
  · exact AC_inl hK hneg m hm u x u' x'
  · exact AC_false hK u x u' x'
  · exact AC_true hK u x u' x'

theorem Dm_abs (u x v y : K) : |Dm u x v y| ≤ 1 := by
  unfold Dm dl
  by_cases hv : v - u = 0 <;> by_cases hy : y - x = 0
  · simp [hv, hy]
  · simp [hv, hy]
  · simp [hv, hy]
  · simp only [hv, hy, if_false, add_zero, sub_zero, abs_mul]
    exact mul_le_one₀ (chi_abs _) (abs_nonneg _) (chi_abs _)

theorem Phi_abs (a : L K) (u x v y : K) : |Phi a u x v y| ≤ 1 := by
  rcases a with ⟨m, hm⟩ | (_ | _) <;> simp only [Phi]
  · exact ee_abs _ (chi_abs _) _
  · exact ee_abs _ (by norm_num) _
  · exact ee_abs _ (by norm_num) _

end KK

/-! ## An equivariant bijection between two sets with fixed-point-free involutions -/

theorem half_equiv {X : Type} [Fintype X] [DecidableEq X] (σ : X → X) (hσ : ∀ x, σ (σ x) = x)
    (hne : ∀ x, σ x ≠ x) :
    ∃ (H : Type) (_ : Fintype H) (e : X ≃ H ⊕ H), ∀ x, e (σ x) = (e x).swap := by
  classical
  let f := Fintype.equivFin X
  have hlt : ∀ x, ¬ f x < f (σ x) → f (σ x) < f (σ (σ x)) := by
    intro x h
    rw [hσ]
    rcases lt_trichotomy (f x) (f (σ x)) with h1 | h1 | h1
    · exact absurd h1 h
    · exact absurd (f.injective h1).symm (hne x)
    · exact h1
  have hnlt : ∀ x, f x < f (σ x) → ¬ f (σ x) < f (σ (σ x)) := by
    intro x h; rw [hσ]; exact not_lt.mpr h.le
  let H := {x : X // f x < f (σ x)}
  let toF : X → H ⊕ H := fun x =>
    if h : f x < f (σ x) then Sum.inl ⟨x, h⟩ else Sum.inr ⟨σ x, hlt x h⟩
  let invF : H ⊕ H → X := fun s => match s with
    | Sum.inl h => h.1
    | Sum.inr h => σ h.1
  have hto1 : ∀ x (h : f x < f (σ x)), toF x = Sum.inl ⟨x, h⟩ := fun x h => dif_pos h
  have hto2 : ∀ x (h : ¬ f x < f (σ x)), toF x = Sum.inr ⟨σ x, hlt x h⟩ := fun x h => dif_neg h
  let e : X ≃ H ⊕ H :=
    { toFun := toF
      invFun := invF
      left_inv := by
        intro x
        by_cases h : f x < f (σ x)
        · rw [hto1 x h]
        · rw [hto2 x h]; exact hσ x
      right_inv := by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · exact hto1 x hx
        · show toF (σ x) = _
          rw [hto2 (σ x) (hnlt x hx)]
          congr 1; exact Subtype.ext (hσ x) }
  refine ⟨H, inferInstance, e, fun x => ?_⟩
  show toF (σ x) = (toF x).swap
  by_cases h : f x < f (σ x)
  · rw [hto2 (σ x) (hnlt x h), hto1 x h]
    simp only [Sum.swap_inl]
    congr 1; exact Subtype.ext (hσ x)
  · rw [hto1 (σ x) (hlt x h), hto2 x h]
    rfl

theorem exists_equivariant {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (hσne : ∀ x, σ x ≠ x)
    (τ : Y → Y) (hτ : ∀ y, τ (τ y) = y) (hτne : ∀ y, τ y ≠ y)
    (hc : Fintype.card X = Fintype.card Y) : ∃ β : X ≃ Y, ∀ x, β (σ x) = τ (β x) := by
  classical
  obtain ⟨H1, i1, e1, he1⟩ := half_equiv σ hσ hσne
  obtain ⟨H2, i2, e2, he2⟩ := half_equiv τ hτ hτne
  have hc1 := Fintype.card_congr e1
  have hc2 := Fintype.card_congr e2
  rw [Fintype.card_sum] at hc1 hc2
  have h12 : Fintype.card H1 = Fintype.card H2 := by omega
  let g := Fintype.equivOfCardEq h12
  refine ⟨e1.trans ((Equiv.sumCongr g g).trans e2.symm), fun x => ?_⟩
  simp only [Equiv.trans_apply, he1]
  apply e2.injective
  rw [he2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rcases e1 x with h | h <;> rfl

/-! ## Assembly over `F × (K × K)` -/

section Fside
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The label of the block in position `d = j - i ≠ 0`. -/
def lab (β : {d : F // d ≠ 0} ≃ L K) (d : F) : L K :=
  if h : d = 0 then Sum.inr false else β ⟨d, h⟩

/-- The block in position `d = j - i`. -/
def W (β : {d : F // d ≠ 0} ≃ L K) (d : F) (u x v y : K) : ℤ :=
  if d = 0 then Dm u x v y else quadraticChar F d * Phi (lab β d) u x v y

/-- The core of the conference matrix, indexed by `F × (K × K)`. -/
def S (β : {d : F // d ≠ 0} ≃ L K) (r c : F × (K × K)) : ℤ :=
  W β (c.1 - r.1) r.2.1 r.2.2 c.2.1 c.2.2

theorem lab_of_ne (β : {d : F // d ≠ 0} ≃ L K) (d : F) (h : d ≠ 0) : lab β d = β ⟨d, h⟩ :=
  dif_neg h

theorem W_row (hK : ringChar K ≠ 2) (β : {d : F // d ≠ 0} ≃ L K) (d : F) (u x : K) :
    ∑ v, ∑ y, W β d u x v y = quadraticChar F d * (-(Fintype.card K : ℤ)) := by
  by_cases hd : d = 0
  · subst hd; simp only [W, if_true, Dm_row hK, quadraticChar_zero, zero_mul]
  · simp only [W, hd, if_false, ← Finset.mul_sum, Phi_row hK]

theorem W_diag (hK : ringChar K ≠ 2) (hneg : quadraticChar K (-1) = -1)
    (β : {d : F // d ≠ 0} ≃ L K) (u x u' x' : K) :
    ∑ d, ∑ v, ∑ y, W β d u x v y * W β d u' x' v y
      = (if u = u' ∧ x = x' then (Fintype.card K : ℤ) ^ 2 else 0) - 1 +
        (if u = u' ∧ x = x' then ((Fintype.card K : ℤ) + 1) * (Fintype.card K : ℤ) ^ 2 else 0) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  simp only [W, if_true]
  rw [DD hK, ← G_sum hK hneg u x u' x']
  congr 1
  have h1 : ∀ d ∈ (Finset.univ : Finset F).erase 0,
      ∑ v, ∑ y, (if d = 0 then Dm u x v y else quadraticChar F d * Phi (lab β d) u x v y) *
        (if d = 0 then Dm u' x' v y else quadraticChar F d * Phi (lab β d) u' x' v y)
      = ∑ v, ∑ y, Phi (lab β d) u x v y * Phi (lab β d) u' x' v y := by
    intro d hd
    have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
    have hsq := chi_sq d hd0
    simp only [hd0, if_false]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => ?_
    linear_combination (Phi (lab β d) u x v y * Phi (lab β d) u' x' v y) * hsq
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_subtype ((Finset.univ : Finset F).erase 0) (p := fun d => d ≠ 0)
    (fun d => by simp)]
  rw [← Equiv.sum_comp β]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [lab_of_ne β d.1 d.2]

theorem R0 (hK : ringChar K ≠ 2) (hF : ringChar F ≠ 2) (β : {d : F // d ≠ 0} ≃ L K)
    (r : F × (K × K)) : ∑ c, S β r c = 0 := by
  obtain ⟨i, u, x⟩ := r
  simp only [Fintype.sum_prod_type, S]
  simp only [W_row hK, ← Finset.sum_mul, sum_chi_sub hF, zero_mul]

theorem R1 (hK : ringChar K ≠ 2) (hneg : quadraticChar K (-1) = -1) (hF : ringChar F ≠ 2)
    (hFneg : quadraticChar F (-1) = 1) (hcard : Fintype.card F = Fintype.card K + 2)
    (β : {d : F // d ≠ 0} ≃ L K)
    (hβ : ∀ d : {d : F // d ≠ 0}, β ⟨-d.1, neg_ne_zero.mpr d.2⟩ = tau (β d))
    (r r' : F × (K × K)) :
    ∑ c, S β r c * S β r' c =
      (if r = r' then (Fintype.card F * (Fintype.card K * Fintype.card K) : ℤ) else 0) - 1 := by
  obtain ⟨i, u, x⟩ := r
  obtain ⟨i', u', x'⟩ := r'
  simp only [Fintype.sum_prod_type, S]
  by_cases hi : i = i'
  · subst hi
    refine (Fintype.sum_equiv (Equiv.subRight i) _
      (fun d => ∑ v, ∑ y, W β d u x v y * W β d u' x' v y) (fun _ => rfl)).trans ?_
    rw [W_diag hK hneg β u x u' x']
    simp only [Prod.mk.injEq, true_and, hcard]
    split_ifs <;> push_cast <;> ring
  · set δ := i' - i with hδ
    have hδ0 : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
    refine (Fintype.sum_equiv (Equiv.subRight i) _
      (fun d => ∑ v, ∑ y, W β d u x v y * W β (d - δ) u' x' v y)
      (fun j => by simp only [Equiv.subRight_apply, hδ, sub_sub_sub_cancel_right])).trans ?_
    have hne : (i, u, x) ≠ (i', u', x') := fun h => hi (Prod.mk.inj h).1
    rw [if_neg hne, zero_sub]
    set H := fun d => ∑ v, ∑ y, W β d u x v y * W β (d - δ) u' x' v y with hH
    have hgen : ∀ d, d ≠ 0 → d ≠ δ → H d = quadraticChar F d * quadraticChar F (d - δ) := by
      intro d hd0 hdδ
      have hd' : d - δ ≠ 0 := sub_ne_zero.mpr hdδ
      have hlab : lab β d ≠ lab β (d - δ) := by
        rw [lab_of_ne β d hd0, lab_of_ne β _ hd']
        intro h
        have := congrArg Subtype.val (β.injective h)
        simp only at this
        exact hδ0 (by linear_combination this)
      simp only [hH, W, hd0, hd', if_false]
      have : ∀ v y, quadraticChar F d * Phi (lab β d) u x v y *
          (quadraticChar F (d - δ) * Phi (lab β (d - δ)) u' x' v y) =
          (quadraticChar F d * quadraticChar F (d - δ)) *
            (Phi (lab β d) u x v y * Phi (lab β (d - δ)) u' x' v y) := by intros; ring
      simp only [this, ← Finset.mul_sum, G_ne hK _ _ hlab, mul_one]
    have hsplit : ∑ d, H d = ∑ d, quadraticChar F d * quadraticChar F (d - δ) +
        ∑ d, (H d - quadraticChar F d * quadraticChar F (d - δ)) := by
      rw [← Finset.sum_add_distrib]; congr 1; funext d; ring
    have h2 : ∑ d, (H d - quadraticChar F d * quadraticChar F (d - δ)) =
        (H 0 - quadraticChar F 0 * quadraticChar F (0 - δ)) +
          (H δ - quadraticChar F δ * quadraticChar F (δ - δ)) :=
      Fintype.sum_eq_add 0 δ (Ne.symm hδ0) (fun d hd => by rw [hgen d hd.1 hd.2, sub_self])
    have hauto : ∑ d, quadraticChar F d * quadraticChar F (d - δ) = -1 := by
      have := sum_chi_mul_chi_add hF (-δ) (neg_ne_zero.mpr hδ0)
      simpa [sub_eq_add_neg] using this
    have hlabneg : lab β (-δ) = tau (lab β δ) := by
      rw [lab_of_ne β _ (neg_ne_zero.mpr hδ0), lab_of_ne β δ hδ0]; exact hβ ⟨δ, hδ0⟩
    have hψneg : quadraticChar F (-δ) = quadraticChar F δ := by
      rw [show -δ = -1 * δ by ring, map_mul, hFneg, one_mul]
    have hH0 : H 0 = quadraticChar F δ * ∑ v, ∑ y, Dm u x v y * Phi (lab β δ) v y u' x' := by
      simp only [hH, W, ↓reduceIte, zero_sub, neg_eq_zero, hδ0, hlabneg, Phi_tau hneg, hψneg,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    have hHδ : H δ = quadraticChar F δ * ∑ v, ∑ y, Phi (lab β δ) u x v y * Dm u' x' v y := by
      simp only [hH, W, sub_self, ↓reduceIte, hδ0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [hsplit, h2, hauto, sub_self, quadraticChar_zero, zero_mul, mul_zero, sub_zero, sub_zero,
      hH0, hHδ, ← mul_add, AC hK hneg, mul_zero, add_zero]

end Fside

theorem mathon_conference (K F : Type) [Field K] [Fintype K] [DecidableEq K]
    [Field F] [Fintype F] [DecidableEq F]
    (hK : ringChar K ≠ 2) (hKneg : quadraticChar K (-1) = -1)
    (hF : ringChar F ≠ 2) (hFneg : quadraticChar F (-1) = 1)
    (hcard : Fintype.card F = Fintype.card K + 2) (k : ℕ)
    (hk : k = Fintype.card F * (Fintype.card K * Fintype.card K) + 1) :
    ∃ A : Matrix (Fin k) (Fin k) ℤ, IsConferenceMatrix k A := by
  classical
  -- an equivariant labelling of the nonzero differences
  have hcK : 0 < Fintype.card K := Fintype.card_pos
  have hcX : Fintype.card {d : F // d ≠ 0} = Fintype.card (L K) := by
    rw [Fintype.card_sum, Fintype.card_bool, ← Fintype.card_congr unitsEquivNeZero,
      ← Fintype.card_congr unitsEquivNeZero, Fintype.card_units, Fintype.card_units, hcard]
    omega
  have hσne : ∀ d : {d : F // d ≠ 0}, (⟨-d.1, neg_ne_zero.mpr d.2⟩ : {d : F // d ≠ 0}) ≠ d := by
    rintro ⟨d, hd⟩ h
    have h' : -d = d := congrArg Subtype.val h
    have h2 : (2 : F) * d = 0 := by linear_combination -h'
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Ring.two_ne_zero hF h3
    · exact hd h3
  obtain ⟨β, hβ⟩ := exists_equivariant (fun d : {d : F // d ≠ 0} => ⟨-d.1, neg_ne_zero.mpr d.2⟩)
    (fun d => Subtype.ext (neg_neg d.1)) hσne tau tau_tau (tau_ne hK) hcX
  -- the bordered matrix
  let Ω := F × (K × K)
  let M : Matrix (Option Ω) (Option Ω) ℤ := fun r c =>
    match r, c with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some r, some c => S β r c
  have hN : Fintype.card Ω = Fintype.card F * (Fintype.card K * Fintype.card K) := by
    simp [Ω, Fintype.card_prod]
  let e : Fin k ≃ Option Ω :=
    (finCongr (by rw [hk, hN] : k = Fintype.card Ω + 1)).trans ((finSuccEquiv (Fintype.card Ω)).trans
      (Equiv.optionCongr (Fintype.equivFin Ω).symm))
  have hMM : M * M.transpose = (Fintype.card Ω : ℤ) • (1 : Matrix (Option Ω) (Option Ω) ℤ) := by
    ext r c
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    rcases r with _ | r <;> rcases c with _ | c
    · show (0 : ℤ) * 0 + ∑ _z : Ω, (1 : ℤ) * 1 = _
      simp
    · show (0 : ℤ) * 1 + ∑ z : Ω, (1 : ℤ) * S β c z = _
      rw [Matrix.one_apply_ne (by simp), mul_zero, zero_mul, zero_add]
      simp only [one_mul]
      exact R0 hK hF β c
    · show (1 : ℤ) * 0 + ∑ z : Ω, S β r z * 1 = _
      rw [Matrix.one_apply_ne (by simp), mul_zero, mul_zero, zero_add]
      simp only [mul_one]
      exact R0 hK hF β r
    · show (1 : ℤ) * 1 + ∑ z : Ω, S β r z * S β c z = _
      rw [R1 hK hKneg hF hFneg hcard β hβ r c, hN]
      by_cases hrc : r = c
      · subst hrc
        rw [Matrix.one_apply_eq, if_pos rfl]
        push_cast; ring
      · rw [Matrix.one_apply_ne (by simpa using hrc), if_neg hrc]
        ring
  refine ⟨M.submatrix e e, ?_, ?_⟩
  · intro i j
    simp only [Matrix.submatrix_apply]
    rcases e i with _ | r <;> rcases e j with _ | c
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)
    · apply int_trichotomy_of_abs
      show |W β (c.1 - r.1) r.2.1 r.2.2 c.2.1 c.2.2| ≤ 1
      unfold W
      split_ifs
      · exact Dm_abs _ _ _ _
      · rw [abs_mul]
        exact mul_le_one₀ (chi_abs _) (abs_nonneg _) (Phi_abs _ _ _ _ _)
  · rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hMM]
    have hk1 : ((k : ℤ) - 1) = (Fintype.card Ω : ℤ) := by
      rw [hN, hk]; push_cast; ring
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, e.apply_eq_iff_eq,
      smul_eq_mul, hk1]

theorem H3 : ∀ q : ℕ, IsPrimePow q → q % 4 = 3 → IsPrimePow (q + 2) →
    ∃ A : Matrix (Fin (q ^ 2 * (q + 2) + 1)) (Fin (q ^ 2 * (q + 2) + 1)) ℤ,
      IsConferenceMatrix (q ^ 2 * (q + 2) + 1) A := by
  intro q hq hq4 hq2
  rw [isPrimePow_nat_iff] at hq hq2
  obtain ⟨r, a, hr, ha, rfl⟩ := hq
  obtain ⟨s, b, hs, hb, hsb⟩ := hq2
  have := Fact.mk hr
  have := Fact.mk hs
  classical
  let _ : Fintype (GaloisField r a) := Fintype.ofFinite _
  let _ : Fintype (GaloisField s b) := Fintype.ofFinite _
  have hcK : Fintype.card (GaloisField r a) = r ^ a := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card r a (by omega)
  have hcF : Fintype.card (GaloisField s b) = s ^ b := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card s b (by omega)
  have hchK : ringChar (GaloisField r a) = r := ringChar.eq (GaloisField r a) r
  have hchF : ringChar (GaloisField s b) = s := ringChar.eq (GaloisField s b) s
  have hr2 : r ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have hs2 : s ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
    omega
  have hK2 : ringChar (GaloisField r a) ≠ 2 := by rw [hchK]; exact hr2
  have hF2 : ringChar (GaloisField s b) ≠ 2 := by rw [hchF]; exact hs2
  have hKneg : quadraticChar (GaloisField r a) (-1) = -1 := by
    rw [quadraticChar_neg_one hK2, hcK]; exact ZMod.χ₄_nat_three_mod_four hq4
  have hFneg : quadraticChar (GaloisField s b) (-1) = 1 := by
    rw [quadraticChar_neg_one hF2, hcF]; exact ZMod.χ₄_nat_one_mod_four (by omega)
  exact mathon_conference (GaloisField r a) (GaloisField s b) hK2 hKneg hF2 hFneg
    (by rw [hcF, hcK, hsb]) _ (by rw [hcF, hcK, hsb]; ring)


end OMA.Proof_oeis_a000952_R1_H2_R1_H3

theorem OMA.solution : OMA.R_oeis_a000952_R1_H2_R1.H3 :=
  OMA.Proof_oeis_a000952_R1_H2_R1_H3.H3
