module

public import LogTest.Reduced

/-!
# Comparing a general envelope with the model integral

Two-sided bounds on B control log B on a tail. This is enough even
when B has jumps. No derivative of the envelope appears in the proof.
-/

@[expose] public noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace LogTest

/-- Critical power with an adjustment by two logarithmic factors. -/
def gauge (γ p ν v : ℝ) : ℝ :=
  v ^ γ / ((log v) ^ p * (log (log v)) ^ ν)

/-- The integrand in the growth criterion. -/
def density (a m : ℝ) (B : ℝ → ℝ) (v : ℝ) : ℝ :=
  (v / (B v * (log (B v)) ^ m)) ^ (a - 1)

lemma log_gauge_limit {γ : ℝ} (p ν c : ℝ) :
    Tendsto (fun v => (log (gauge γ p ν v) + c) / log v) atTop (𝓝 γ) := by
  have h₁ : Tendsto (fun x : ℝ => log (log x) / log x) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).tendsto_div_nhds_zero
  have h₂ : Tendsto (fun x : ℝ => log (log (log x)) / log x) atTop (𝓝 0) := by
    have hh := h₁.comp Real.tendsto_log_atTop
    have hh' := hh.mul h₁
    simp only [zero_mul] at hh'
    apply hh'.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_gt_atTop 1] with x hx hl
    dsimp
    field_simp [ne_of_gt (Real.log_pos hx), ne_of_gt (Real.log_pos hl)]
  have hc : Tendsto (fun x : ℝ => c / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hh := ((tendsto_const_nhds (x := γ)).sub
    ((h₁.const_mul p).add (h₂.const_mul ν))).add hc
  simp only [mul_zero, add_zero, sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop 1] with x hx hl
  have hx' : 0 < x := by linarith
  have hl' : 0 < log x := by linarith
  have hll : 0 < log (log x) := Real.log_pos hl
  dsimp [gauge]
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hx',
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hl', Real.log_rpow hll]
  field_simp

/-- A positive function comparable to the gauge has logarithm comparable to log v. -/
lemma log_comparable {γ : ℝ} (hγ : 0 < γ) (p ν : ℝ) (B : ℝ → ℝ)
    (hpos : ∀ᶠ v in atTop, 0 < B v) (hc : B =Θ[atTop] gauge γ p ν) :
    (∀ᶠ v in atTop, 0 ≤ log (B v)) ∧ (fun v => log (B v)) =Θ[atTop] log := by
  obtain ⟨C, hC, hC'⟩ := hc.1.exists_pos
  obtain ⟨D, hD, hD'⟩ := hc.2.exists_pos
  have bounds : ∀ᶠ v in atTop, γ / 2 * log v ≤ log (B v) ∧
        log (B v) ≤ 2 * γ * log v := by
    have hu := (log_gauge_limit (γ := γ) p ν (log C)).eventually_lt_const
      (show γ < 2 * γ by linarith)
    have hl := (log_gauge_limit (γ := γ) p ν (-log D)).eventually_const_lt
      (show γ / 2 < γ by linarith)
    filter_upwards [hpos, hC'.bound, hD'.bound, hu, hl,
      eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop 1]
      with v hv hcv hdv huv hlv hv1 hlog
    have hg : 0 < gauge γ p ν v := by
      unfold gauge
      have hvp : 0 < v := by linarith
      have hlp : 0 < log v := by linarith
      have hllp : 0 < log (log v) := Real.log_pos hlog
      positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hv, abs_of_pos hg] at hcv
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hg, abs_of_pos hv] at hdv
    have hu' := Real.log_le_log hv hcv
    rw [Real.log_mul hC.ne' hg.ne'] at hu'
    have hl' := Real.log_le_log hg hdv
    rw [Real.log_mul hD.ne' hv.ne'] at hl'
    have hu'' := (div_lt_iff₀ (Real.log_pos hv1)).mp huv
    have hl'' := (lt_div_iff₀ (Real.log_pos hv1)).mp hlv
    constructor <;> linarith
  refine ⟨?_, ?_⟩
  · filter_upwards [bounds, eventually_gt_atTop (1 : ℝ)] with v hv hv1
    exact (mul_nonneg (by linarith) (Real.log_pos hv1).le).trans hv.1
  constructor
  · apply IsBigO.of_bound (2 * γ)
    filter_upwards [bounds, eventually_gt_atTop (1 : ℝ)] with v hv hv1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
      (le_trans (mul_nonneg (by linarith) (Real.log_pos hv1).le) hv.1),
      abs_of_pos (Real.log_pos hv1)]
    exact hv.2
  · apply IsBigO.of_bound (2 / γ)
    filter_upwards [bounds, eventually_gt_atTop (1 : ℝ)] with v hv hv1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.log_pos hv1),
      abs_of_nonneg (le_trans (mul_nonneg (by linarith) (Real.log_pos hv1).le) hv.1)]
    calc
      log v = (2 / γ) * (γ / 2 * log v) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hv.1 (by positivity)

/-- The test integrand has the same tail size as the reduced integral. -/
lemma density_comparable {a : ℝ} (ha : 1 < a) (m p ν : ℝ) (B : ℝ → ℝ)
    (hpos : ∀ᶠ v in atTop, 0 < B v) (hc : B =Θ[atTop] gauge (a / (a - 1)) p ν) :
    density a m B =Θ[atTop] reduced a m p ν := by
  have ha' : 0 < a - 1 := sub_pos.mpr ha
  have hγ : 0 < a / (a - 1) := div_pos (by linarith) ha'
  have hg : ∀ᶠ v in atTop, 0 ≤ gauge (a / (a - 1)) p ν v := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_gt_atTop 1] with v hv hl
    unfold gauge
    have := Real.log_pos hl
    positivity
  obtain ⟨hlpos, hl⟩ := log_comparable hγ p ν B hpos hc
  have hp := hl.rpow (r := m) hlpos (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with v hv
    exact (Real.log_pos hv).le)
  have hd := ((isTheta_refl (fun x : ℝ => x) atTop).div (hc.mul hp)).rpow
    (r := a - 1) (by
      filter_upwards [eventually_gt_atTop (1 : ℝ), hpos, hlpos] with v hv hb hl
      positivity) (by
      filter_upwards [eventually_gt_atTop (1 : ℝ),
        Real.tendsto_log_atTop.eventually_gt_atTop 1] with v hv hl
      have := Real.log_pos hl
      unfold gauge
      positivity)
  apply hd.trans_eventuallyEq
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop 1] with v hv hl
  have hvp : 0 < v := by linarith
  have hlp : 0 < log v := by linarith
  have hllp : 0 < log (log v) := Real.log_pos hl
  have he : (1 - a / (a - 1)) * (a - 1) = -1 := by
    field_simp
    ring
  dsimp [density, reduced, gauge]
  rw [show v / (v ^ (a / (a - 1)) / ((log v) ^ p * (log (log v)) ^ ν) *
      (log v) ^ m) =
      v ^ (1 - a / (a - 1)) * ((log v) ^ (p - m) * (log (log v)) ^ ν) by
        rw [Real.rpow_sub hvp, Real.rpow_one, Real.rpow_sub hlp]
        field_simp]
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hvp.le, ← Real.rpow_mul hlp.le,
    ← Real.rpow_mul hllp.le, he, Real.rpow_neg_one]

/-- Divergence of the original growth test, including the second logarithm. -/
theorem test_criterion {a : ℝ} (ha : 1 < a) (m p ν : ℝ) (B : ℝ → ℝ)
    (hB : Measurable B) (hpos : ∀ᶠ v in atTop, 0 < B v)
    (hc : B =Θ[atTop] gauge (a / (a - 1)) p ν) :
    ¬ IntegrableAtFilter (density a m B) atTop ↔
      m - 1 / (a - 1) < p ∨ (p = m - 1 / (a - 1) ∧ -1 / (a - 1) ≤ ν) := by
  have hd := density_comparable ha m p ν B hpos hc
  have hm : Measurable (density a m B) := by
    unfold density
    fun_prop
  have hr : Measurable (reduced a m p ν) := by
    unfold reduced
    fun_prop
  have hi : IntegrableAtFilter (density a m B) atTop ↔
      IntegrableAtFilter (reduced a m p ν) atTop :=
    ⟨dominated hr hd.symm.isBigO, dominated hm hd.isBigO⟩
  rw [hi, reduced_criterion ha]

/-- At the first logarithmic cutoff equality is included. -/
theorem first_cutoff {a : ℝ} (ha : 1 < a) (m p : ℝ) (B : ℝ → ℝ)
    (hB : Measurable B) (hpos : ∀ᶠ v in atTop, 0 < B v)
    (hc : B =Θ[atTop] gauge (a / (a - 1)) p 0) :
    ¬ IntegrableAtFilter (density a m B) atTop ↔ m - 1 / (a - 1) ≤ p := by
  rw [test_criterion ha m p 0 B hB hpos hc]
  have h : -1 / (a - 1) ≤ 0 := by
    have := sub_pos.mpr ha
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) this.le
  grind

end LogTest
