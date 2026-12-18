module

public import LogTest.Comparison
public import LogTest.Exclusion

/-!
# The exponential cap in Table 1

The logarithm of the actual envelope, including the additive one, is
comparable to a square. Thus the test for a = 2 changes at dimension two.
-/

@[expose] public noncomputable section

open Real Asymptotics MeasureTheory Filter

namespace LogTest

/-- B for the envelope F(v) = exp(v²). -/
def quadraticLog (v : ℝ) : ℝ := log (1 + exp (v ^ 2))

lemma quadratic_bounds (v : ℝ) :
    v ^ 2 ≤ quadraticLog v ∧ quadraticLog v ≤ v ^ 2 + 1 := by
  have he : 1 ≤ exp (v ^ 2) := Real.one_le_exp_iff.mpr (sq_nonneg v)
  have he' := Real.exp_pos (v ^ 2)
  unfold quadraticLog
  constructor
  · have h := Real.log_le_log he' (show exp (v ^ 2) ≤ 1 + exp (v ^ 2) by linarith)
    rwa [Real.log_exp] at h
  · have h := Real.log_le_log (by positivity : 0 < 1 + exp (v ^ 2))
      (show 1 + exp (v ^ 2) ≤ 2 * exp (v ^ 2) by linarith)
    rw [Real.log_mul (by norm_num) he'.ne', Real.log_exp] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma quadratic_scale : quadraticLog =Θ[atTop] (fun v : ℝ => v ^ 2) := by
  constructor
  · apply IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
    have h := quadratic_bounds v
    rw [Real.norm_of_nonneg ((sq_nonneg v).trans h.1), Real.norm_of_nonneg (sq_nonneg v)]
    nlinarith [h.2]
  · apply IsBigO.of_bound 1
    filter_upwards with v
    have h := (quadratic_bounds v).1
    rw [Real.norm_of_nonneg ((sq_nonneg v).trans h), Real.norm_of_nonneg (sq_nonneg v), one_mul]
    exact h

/-- The integral in Table 1 diverges precisely in dimensions one and
two. The connection to the PDE is the separate growth theorem. -/
theorem exponential_cap (n : ℕ) (hn : 0 < n) :
    ¬ IntegrableAtFilter (density 2 ((n : ℝ) / 2) quadraticLog) atTop ↔
      n = 1 ∨ n = 2 := by
  have hm : Measurable quadraticLog := by
    unfold quadraticLog
    fun_prop
  have hp : ∀ᶠ v in atTop, 0 < quadraticLog v := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    exact (sq_pos_of_pos hv).trans_le (quadratic_bounds v).1
  have hc : quadraticLog =Θ[atTop] gauge (2 / (2 - 1)) 0 0 := by
    have hg : gauge (2 / (2 - 1)) 0 0 = (fun v : ℝ => v ^ 2) := by
      funext v
      norm_num [gauge, Real.rpow_two]
    rw [hg]
    exact quadratic_scale
  rw [first_cutoff (by norm_num : (1 : ℝ) < 2) _ 0 _ hm hp hc]
  have h : (n : ℝ) / 2 - 1 / (2 - 1) ≤ 0 ↔ (n : ℝ) ≤ 2 := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one, sub_nonpos,
      div_le_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul]
  rw [h, show (n : ℝ) ≤ 2 ↔ n ≤ 2 by norm_cast]
  omega

end LogTest
