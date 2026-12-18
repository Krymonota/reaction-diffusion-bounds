module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Excluding a large contribution from recent sources

In Section 2 the measure is the source restricted to the high region in
the largest cylinder. The kernel vanishes for nonpositive time lags.
The proof uses the energy estimate and the pointwise kernel bound on
each separated shell. The kernel need not be bounded at the target.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace LogTest

/-- Potential of the source restricted to a set of space-time points. -/
def potential {X : Type*} [MeasurableSpace X] (μ : Measure X) (K : X → X → ℝ)
    (Q : Set X) (z : X) : ℝ := ∫ y in Q, K z y ∂μ

/-- Local estimates for a target t and a high level L.
The older potential is W and E bounds the other discarded terms.
The kernel bound on shell i is C times D to the power i.
The product of C and the initial mass is at most R. -/
structure Cylinders {X : Type*} [MeasurableSpace X] (t : X) (V W L E R A D : ℝ) where
  μ : Measure X
  finite : IsFiniteMeasure μ
  Q : ℕ → Set X
  measurable : ∀ i, MeasurableSet (Q i)
  nested : Antitone Q
  center : ∀ i, t ∈ Q i
  K : X → X → ℝ
  nonneg : ∀ z y, 0 ≤ K z y
  integrable : ∀ z, Integrable (K z) μ
  C : ℝ
  coeff : 0 ≤ C
  mass : C * μ.real (Q 0) ≤ R
  shell : ∀ i, ∀ z ∈ Q (i + 2), ∀ y ∈ Q i \ Q (i + 1), K z y ≤ C * D ^ i
  energyFinite : ∀ i, IntegrableOn (potential μ K (Q i)) (Q i) μ
  energy : ∀ i, (∫ z in Q i, potential μ K (Q i) z ∂μ) ≤ A * μ.real (Q i)
  high : ∀ᵐ z ∂μ, z ∈ Q 1 → L ≤ W + E + potential μ K (Q 0) z
  target : V ≤ W + E + potential μ K (Q 0) t

end LogTest

namespace LogTest.Cylinders

variable {X : Type*} [MeasurableSpace X] {t : X} {V W L E R A D : ℝ}
    (h : Cylinders t V W L E R A D)

local notation "P" => fun i => potential h.μ h.K (h.Q i)
local notation "m" => fun i => h.μ.real (h.Q i)

private lemma shell_le (hD : 1 ≤ D) (i : ℕ) {z : X} (hz : z ∈ h.Q (i + 2)) :
    P i z - P (i + 1) z ≤ C h * D ^ i * m i := by
  let := h.finite
  have hd : 0 ≤ D := by linarith
  have hc := h.coeff
  have hs := h.nested (Nat.le_succ i)
  change (∫ y in h.Q i, h.K z y ∂h.μ) - (∫ y in h.Q (i + 1), h.K z y ∂h.μ) ≤ _
  rw [← setIntegral_sdiff (h.measurable _) (h.integrable z).integrableOn hs]
  apply le_trans (setIntegral_mono_on (h.integrable z).integrableOn
    (integrableOn_const (measure_ne_top h.μ _)) ((h.measurable i).diff (h.measurable _))
    (h.shell i z hz))
  rw [setIntegral_const, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (measureReal_mono sdiff_subset) (by positivity)

variable (hD : 1 ≤ D) (hL : 0 < L) (hA : 4 * D * A ≤ L)
    (hE : E + 2 * R ≤ L / 4) (hW : W ≤ L / 4)

include h hD hL hA hE hW

/-- The lower potential on the inner cylinder and the energy upper bound
force the weighted mass to decrease by a factor of at least two. -/
private lemma contract (i : ℕ)
    (ih : ∀ z ∈ h.Q (i + 1), P 0 z + 2 * (h.C * D ^ i * m i) ≤ P i z + 2 * R) :
    D * m (i + 1) ≤ m i / 2 := by
  let := h.finite
  have hd : 0 ≤ D := by linarith
  have hc := h.coeff
  have hm : 0 ≤ m i := measureReal_nonneg
  have hs := h.nested (Nat.le_succ i)
  have he : m (i + 1) * (L / 2) ≤ A * m i := by
    calc
      _ = ∫ _ in h.Q (i + 1), L / 2 ∂h.μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ z in h.Q (i + 1), P i z ∂h.μ := by
        apply setIntegral_mono_on_ae (integrableOn_const (measure_ne_top h.μ _))
          ((h.energyFinite i).mono_set hs) (h.measurable _)
        filter_upwards [h.high] with z hz
        intro hz'
        have hh := hz (h.nested (Nat.succ_le_succ (Nat.zero_le i)) hz')
        have hx := ih z hz'
        have hw : 0 ≤ h.C * D ^ i * m i := by positivity
        linarith only [hh, hx, hw, hW, hE]
      _ ≤ ∫ z in h.Q i, P i z ∂h.μ := by
        apply setIntegral_mono_set (h.energyFinite i)
        · exact ae_of_all _ fun z => integral_nonneg (h.nonneg z)
        · exact ae_of_all _ fun _ hz => hs hz
      _ ≤ _ := h.energy i
  apply le_of_mul_le_mul_left _ hL
  linarith only [mul_le_mul_of_nonneg_left he hd, mul_le_mul_of_nonneg_right hA hm]

/-- At each step twice the current weighted mass pays for all shells
that still have to be removed. -/
private lemma invariant (i : ℕ) :
    ∀ z ∈ h.Q (i + 1), P 0 z + 2 * (h.C * D ^ i * m i) ≤ P i z + 2 * R := by
  induction i with
  | zero =>
    intro z _
    rw [pow_zero, mul_one]
    linarith only [h.mass]
  | succ i ih =>
    intro z hz
    have old := ih z (h.nested (Nat.le_succ _) hz)
    have step := h.contract hD hL hA hE hW i ih
    have hd : 0 ≤ D := by linarith
    have hc := h.coeff
    have next := mul_le_mul_of_nonneg_left step (show 0 ≤ h.C * D ^ i by positivity)
    rw [pow_succ]
    linarith only [old, h.shell_le hD i hz, next]

/-- Section 2, exclusion lemma. The upper bound is independent of any
provisional bound on the source density or on the target kernel. -/
theorem exclude : V ≤ W + E + 2 * R := by
  let := h.finite
  have hd : 0 ≤ D := by linarith
  have hc := h.coeff
  have decay (i : ℕ) : m i ≤ (1 / 2 : ℝ) ^ i * m 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := h.contract hD hL hA hE hW i (h.invariant hD hL hA hE hW i)
      have hm : 0 ≤ m (i + 1) := measureReal_nonneg
      rw [pow_succ]
      linarith only [step, ih, mul_le_mul_of_nonneg_right hD hm]
  have hzero : Tendsto (fun i => m i) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => measureReal_nonneg) decay
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const (m 0)
  have hμ : Tendsto (h.μ ∘ h.Q) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_measureReal (measure_ne_top h.μ _),
      ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal hzero
  have htail := (h.integrable t).tendsto_setIntegral_nhds_zero hμ
  have hbound : V - (W + E + 2 * R) ≤ 0 := by
    apply ge_of_tendsto htail
    filter_upwards with i
    have hm : 0 ≤ m i := measureReal_nonneg
    have hw : 0 ≤ h.C * D ^ i * m i := by positivity
    change _ ≤ potential h.μ h.K (h.Q i) t
    linarith only [h.target, h.invariant hD hL hA hE hW i t (h.center _), hw]
  exact sub_nonpos.mp hbound

end LogTest.Cylinders
