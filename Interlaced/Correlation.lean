module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Tactic

@[expose] public section

/-!
# Correlation from a common approximation

This part of Section 5 of Wentao Li's *A uniformly mixing binary sequence with
maximal interlaced correlation* works on an arbitrary probability space.
We use standard deviations, so centering the two approximants is unnecessary.
-/

open MeasureTheory ProbabilityTheory
open scoped Real
noncomputable section

namespace Interlaced

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F G Z : Ω → ℝ}

def sd (P : Measure Ω) (F : Ω → ℝ) : ℝ := √(variance F P)

/-- Pearson correlation. The supremum below uses only positive standard deviations. -/
def corr (P : Measure Ω) (F G : Ω → ℝ) : ℝ :=
  covariance F G P / (sd P F * sd P G)

lemma sd_nonneg (P : Measure Ω) (F : Ω → ℝ) : 0 ≤ sd P F := Real.sqrt_nonneg _

lemma sd_sq (P : Measure Ω) (F : Ω → ℝ) : sd P F ^ 2 = variance F P :=
  Real.sq_sqrt (variance_nonneg _ _)

lemma sd_smul {r : ℝ} (hr : 0 ≤ r) : sd P (r • F) = r * sd P F := by
  rw [sd, variance_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr, sd]

lemma corr_smul {r : ℝ} (hr : 0 < r) : corr P (r • F) (r • G) = corr P F G := by
  rw [corr, covariance_smul_left, covariance_smul_right, sd_smul hr.le, sd_smul hr.le, corr,
    ← mul_assoc r, mul_mul_mul_comm r _ r, mul_div_mul_left _ _ (mul_ne_zero hr.ne' hr.ne')]

variable [IsProbabilityMeasure P]

lemma abs_covariance_le (hF : MemLp F 2 P) (hG : MemLp G 2 P) :
    |covariance F G P| ≤ sd P F * sd P G := by
  have h : ∀ x : ℝ, 0 ≤ variance F P * (x * x) + (-2 * covariance F G P) * x +
      variance G P := by
    intro x
    have hpos := variance_nonneg (x • F - G) P
    rw [variance_sub (hF.const_smul x) hG, variance_smul, covariance_smul_left] at hpos
    linarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  apply le_of_sq_le_sq _ (mul_nonneg (sd_nonneg _ _) (sd_nonneg _ _))
  rw [sq_abs, mul_pow, sd_sq, sd_sq]
  linarith

lemma abs_corr_le (hF : MemLp F 2 P) (hG : MemLp G 2 P)
    (pF : 0 < sd P F) (pG : 0 < sd P G) : |corr P F G| ≤ 1 := by
  rw [corr, abs_div, abs_of_pos (mul_pos pF pG)]
  exact (div_le_one (mul_pos pF pG)).mpr (abs_covariance_le hF hG)

lemma sd_sub_le (hF : MemLp F 2 P) (hG : MemLp G 2 P) :
    sd P (F - G) ≤ sd P F + sd P G := by
  apply le_of_sq_le_sq _ (add_nonneg (sd_nonneg _ _) (sd_nonneg _ _))
  rw [sd_sq, add_sq, sd_sq, sd_sq, variance_sub hF hG]
  linarith [(abs_le.mp (abs_covariance_le hF hG)).1]

lemma sd_le_of_mse (hF : MemLp F 2 P) {d : ℝ} (hd : 0 ≤ d)
    (h : (∫ ω, F ω ^ 2 ∂P) ≤ d ^ 2) : sd P F ≤ d := by
  exact le_of_sq_le_sq ((sd_sq P F).le.trans
    ((variance_le_expectation_sq hF.aestronglyMeasurable).trans h)) hd

/-- A quantitative form of the recovery argument. For errors below 1/2,
the *original* variables have positive standard deviations and the
correlation deficit is at most eight times the squared error. -/
theorem corr_recovery {d r : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hsmall : d ≤ 1/2)
    (hF : MemLp F 2 P) (hG : MemLp G 2 P) (hZ : MemLp Z 2 P) (hunit : sd P Z = 1)
    (eF : (∫ ω, (r * F ω - Z ω) ^ 2 ∂P) ≤ d ^ 2)
    (eG : (∫ ω, (r * G ω - Z ω) ^ 2 ∂P) ≤ d ^ 2) :
    0 < sd P F ∧ 0 < sd P G ∧ 1 - corr P F G ≤ 8 * d ^ 2 := by
  have a := hF.const_smul r
  have b := hG.const_smul r
  have ea := a.sub hZ
  have eb := b.sub hZ
  have da := sd_le_of_mse ea hd eF
  have db := sd_le_of_mse eb hd eG
  have fa := sd_sub_le a ea
  have fb := sd_sub_le b eb
  rw [sub_sub_cancel, hunit] at fa fb
  have la : 1/2 ≤ sd P (r • F) := by linarith
  have lb : 1/2 ≤ sd P (r • G) := by linarith
  have pos : 1/4 ≤ sd P (r • F) * sd P (r • G) := by
    nlinarith [mul_le_mul la lb (by norm_num) (sd_nonneg _ _)]
  have ab := sd_sub_le ea eb
  rw [sub_sub_sub_cancel_right] at ab
  have diff := pow_le_pow_left₀ (sd_nonneg _ _) (ab.trans (show _ ≤ 2*d by linarith)) 2
  rw [sd_sq, variance_sub a b] at diff
  refine ⟨?_, ?_, ?_⟩
  · rw [sd_smul hr.le] at la
    exact pos_of_mul_pos_right (by linarith : 0 < r * sd P F) hr.le
  · rw [sd_smul hr.le] at lb
    exact pos_of_mul_pos_right (by linarith : 0 < r * sd P G) hr.le
  · rw [← corr_smul hr, corr, sub_le_comm, le_div_iff₀ (by linarith)]
    rw [← sd_sq P (r • F), ← sd_sq P (r • G)] at diff
    nlinarith only [diff, sq_nonneg (sd P (r • F) - sd P (r • G)),
      mul_le_mul_of_nonneg_left pos (sq_nonneg d)]

end Interlaced
