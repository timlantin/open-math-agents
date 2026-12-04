import OMAReductions.R_mo_344831_R1

open OMA.S_mo_344831
open MeasureTheory

/-! The square identity `bulk = alpha * ends + defect`: expanding the square in `defect`,
`bulk - defect` is the integral of `(tanh (x - L/2) * u x ^ 2)'`, which the fundamental
theorem of calculus evaluates to `tanh (L/2) * (u 0 ^ 2 + u L ^ 2)` by oddness of `tanh`. -/
theorem OMA.solution : OMA.R_mo_344831_R1.H1 := by
  intro L _ u hu
  have hd : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hu0 : Continuous u := hu.continuous
  have hdiff : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hcne : ∀ y : ℝ, Real.cosh (y - L / 2) ≠ 0 := fun y => (Real.cosh_pos _).ne'
  have htc : Continuous fun y : ℝ => Real.sinh (y - L / 2) / Real.cosh (y - L / 2) :=
    Continuous.div (by fun_prop) (by fun_prop) hcne
  -- the primitive
  have hF : ∀ x : ℝ, HasDerivAt (fun y => Real.sinh (y - L / 2) / Real.cosh (y - L / 2) * u y ^ 2)
      (u x ^ 2 - (Real.sinh (x - L / 2) / Real.cosh (x - L / 2)) ^ 2 * u x ^ 2
        + 2 * (Real.sinh (x - L / 2) / Real.cosh (x - L / 2)) * u x * deriv u x) x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ => y - L / 2) 1 x := (hasDerivAt_id x).sub_const (L / 2)
    have hs := hlin.sinh
    have hc := hlin.cosh
    have ht := hs.div hc (hcne x)
    have hu2 := (hdiff x).hasDerivAt.pow 2
    have h : HasDerivAt (fun y => Real.sinh (y - L / 2) / Real.cosh (y - L / 2) * u y ^ 2)
        ((Real.cosh (x - L / 2) * 1 * Real.cosh (x - L / 2)
            - Real.sinh (x - L / 2) * (Real.sinh (x - L / 2) * 1)) / Real.cosh (x - L / 2) ^ 2
            * u x ^ 2
          + Real.sinh (x - L / 2) / Real.cosh (x - L / 2) * (((2 : ℕ) : ℝ) * u x ^ (2 - 1) * deriv u x))
        x := ht.mul hu2
    refine h.congr_deriv ?_
    have hc0 := hcne x
    field_simp
    push_cast
    ring
  have hderiv_cont : Continuous fun x : ℝ =>
      u x ^ 2 - (Real.sinh (x - L / 2) / Real.cosh (x - L / 2)) ^ 2 * u x ^ 2
        + 2 * (Real.sinh (x - L / 2) / Real.cosh (x - L / 2)) * u x * deriv u x := by
    fun_prop
  have hb : IntervalIntegrable (fun x => (deriv u x) ^ 2 + (u x) ^ 2) volume 0 L :=
    (by fun_prop : Continuous fun x => (deriv u x) ^ 2 + (u x) ^ 2).intervalIntegrable _ _
  have hdf : IntervalIntegrable
      (fun x => (deriv u x - Real.sinh (x - L / 2) / Real.cosh (x - L / 2) * u x) ^ 2) volume 0 L :=
    (by fun_prop : Continuous fun x =>
      (deriv u x - Real.sinh (x - L / 2) / Real.cosh (x - L / 2) * u x) ^ 2).intervalIntegrable _ _
  have key : bulk L u - defect L u = Real.tanh (L / 2) * ((u 0) ^ 2 + (u L) ^ 2) := by
    unfold bulk defect
    simp only [Real.tanh_eq_sinh_div_cosh]
    rw [← intervalIntegral.integral_sub hb hdf]
    have hpt : ∀ x : ℝ, ((deriv u x) ^ 2 + (u x) ^ 2)
        - (deriv u x - Real.sinh (x - L / 2) / Real.cosh (x - L / 2) * u x) ^ 2
        = u x ^ 2 - (Real.sinh (x - L / 2) / Real.cosh (x - L / 2)) ^ 2 * u x ^ 2
          + 2 * (Real.sinh (x - L / 2) / Real.cosh (x - L / 2)) * u x * deriv u x := by
      intro x; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      (hderiv_cont.intervalIntegrable _ _)]
    have e1 : L - L / 2 = L / 2 := by ring
    have e2 : (0 : ℝ) - L / 2 = -(L / 2) := by ring
    rw [e1, e2, Real.sinh_neg, Real.cosh_neg]
    ring
  unfold alpha ends
  linarith
