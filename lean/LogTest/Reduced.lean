module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The two logarithmic cutoffs

Only behaviour on some tail matters. Integrability at the filter atTop
therefore avoids fixing an arbitrary lower limit for each logarithm.
-/

@[expose] public noncomputable section

open Real MeasureTheory Set Asymptotics Filter

namespace LogTest

/-- Substitution t = log x on a positive half-line. -/
theorem log_substitution (g : ℝ → ℝ) :
    IntegrableAtFilter (fun x : ℝ => x⁻¹ * g (log x)) atTop ↔
      IntegrableAtFilter g atTop := by
  have sub (b : ℝ) (hb : 0 < b) :
      IntegrableOn g (Ioi (log b)) ↔
        IntegrableOn (fun x : ℝ => x⁻¹ * g (log x)) (Ioi b) := by
    rw [← Real.image_log_Ioi hb]
    have hs : Ioi b ⊆ Ioi 0 := Ioi_subset_Ioi hb.le
    have hd : ∀ x ∈ Ioi b, HasDerivWithinAt log x⁻¹ (Ioi b) x :=
      fun x hx => (Real.hasDerivAt_log (ne_of_gt (hs hx))).hasDerivWithinAt
    exact integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      measurableSet_Ioi hd (Real.strictMonoOn_log.monotoneOn.mono hs) g
  constructor
  · intro h
    obtain ⟨b, hb⟩ := integrableAtFilter_atTop_iff.mp h
    have hp : 0 < max b 1 := zero_lt_one.trans_le (le_max_right b 1)
    refine ⟨_, Ioi_mem_atTop _, (sub _ hp).mpr ?_⟩
    exact hb.mono_set (fun _ hx => (le_max_left b 1).trans hx.le)
  · intro h
    obtain ⟨b, hb⟩ := integrableAtFilter_atTop_iff.mp h
    refine ⟨_, Ioi_mem_atTop _, (sub _ (exp_pos b)).mp ?_⟩
    rw [log_exp]
    exact hb.mono_set Ioi_subset_Ici_self

/-- A measurable function dominated on a tail inherits integrability there. -/
lemma dominated {f g : ℝ → ℝ} (hf : Measurable f) (h : f =O[atTop] g)
    (hg : IntegrableAtFilter g atTop) : IntegrableAtFilter f atTop :=
  h.integrableAtFilter ⟨univ, univ_mem, hf.aestronglyMeasurable⟩ hg

/-- A logarithmic factor changes integrability only at power -1. -/
theorem power_log (q r : ℝ) :
    IntegrableAtFilter (fun x : ℝ => x ^ q * (log x) ^ r) atTop ↔
      q < -1 ∨ (q = -1 ∧ r < -1) := by
  have slower (b d : ℝ) (hbd : b < d) (s : ℝ) :
      (fun x : ℝ => x ^ b * (log x) ^ s) =O[atTop] fun x => x ^ d := by
    have h := (isBigO_refl (fun x : ℝ => x ^ b) atTop).mul
      (isLittleO_log_rpow_rpow_atTop s (sub_pos.mpr hbd)).isBigO
    apply h.trans_eventuallyEq
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add hx, add_sub_cancel]
  rcases lt_trichotomy q (-1) with h | h | h
  · obtain ⟨d, hqd, hd⟩ := exists_between h
    exact iff_of_true (dominated (by fun_prop) (slower q d hqd r)
      (integrableAtFilter_rpow_atTop_iff.mpr hd)) (.inl h)
  · subst q
    simp only [Real.rpow_neg_one, log_substitution (fun x : ℝ => x ^ r),
      integrableAtFilter_rpow_atTop_iff, lt_self_iff_false, true_and, false_or]
  · obtain ⟨d, hd, hdq⟩ := exists_between h
    have cmp : (fun x : ℝ => x ^ d) =O[atTop] fun x => x ^ q * (log x) ^ r := by
      have hh := (slower d q hdq (-r)).mul (isBigO_refl (fun x : ℝ => (log x) ^ r) atTop)
      refine Filter.EventuallyEq.trans_isBigO ?_ hh
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      rw [mul_assoc, ← Real.rpow_add (Real.log_pos hx), neg_add_cancel, Real.rpow_zero, mul_one]
    refine iff_of_false (fun hi => ?_) (by grind)
    exact (not_lt.mpr hd.le) (integrableAtFilter_rpow_atTop_iff.mp
      (dominated (by fun_prop) cmp hi))

/-- The comparison integral after cancelling the critical power of v. -/
def reduced (a m p ν v : ℝ) : ℝ :=
  v⁻¹ * ((log v) ^ ((p - m) * (a - 1)) * (log (log v)) ^ (ν * (a - 1)))

/-- Both equality cases belong to the divergent side of their power tests. -/
theorem reduced_criterion {a : ℝ} (ha : 1 < a) (m p ν : ℝ) :
    ¬ IntegrableAtFilter (reduced a m p ν) atTop ↔
      m - 1 / (a - 1) < p ∨ (p = m - 1 / (a - 1) ∧ -1 / (a - 1) ≤ ν) := by
  have hp := sub_pos.mpr ha
  have he : (m - 1 / (a - 1) - m) * (a - 1) = -1 := by
    field_simp
    ring
  have h₁ : (p - m) * (a - 1) < -1 ↔ p < m - 1 / (a - 1) := by
    rw [← he, mul_lt_mul_iff_left₀ hp, sub_lt_sub_iff_right]
  have h₂ : (p - m) * (a - 1) = -1 ↔ p = m - 1 / (a - 1) := by
    rw [← he, mul_left_inj' hp.ne', sub_left_inj]
  have h₃ : ν * (a - 1) < -1 ↔ ν < -1 / (a - 1) := (lt_div_iff₀ hp).symm
  unfold reduced
  rw [log_substitution (fun x : ℝ =>
    x ^ ((p - m) * (a - 1)) * (log x) ^ (ν * (a - 1))), power_log, h₁, h₂, h₃]
  grind

end LogTest
