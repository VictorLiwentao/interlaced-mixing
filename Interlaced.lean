module

public import Interlaced.Process
public import Interlaced.Consecutive
public import Interlaced.Source
public import Interlaced.Support

@[expose] public section

/-!
# A uniformly mixing binary sequence with maximal interlaced correlation

Theorem A of Wentao Li's paper. Every assertion is about the same explicit
process `Interlaced.Process.X` on the probability space `Interlaced.Process.P`.
-/

open MeasureTheory Filter
open scoped Real Topology

namespace Interlaced
open Process

/-- The common-term estimate for this process, uniform in sample length,
step and residue class. -/
theorem commonTerm_process : CommonTerm P X Cut.positiveHidden errorCost :=
  commonTerm Cut.hidden_signs Cut.observedReal_memLp Cut.observedReal_mean
    Cut.observedReal_noise

/-- Theorem A. The witness is explicit. A numerical upper bound for every
n ≥ 2 gives the stated big-O estimate. Stationarity is equality of laws on
the full two-sided path space. -/
theorem theoremA :
    (∀ t, Measurable (X t)) ∧
    (∀ t ω, X t ω = 1 ∨ X t ω = -1) ∧
    (∀ t, P.real {ω | X t ω = 1} = 1/2) ∧
    (∀ d : ℤ, P.map (fun ω t ↦ X (d+t) ω) = P.map (fun ω t ↦ X t ω)) ∧
    (∀ n : ℕ, 2 ≤ n → 0 ≤ phi P X n ∧ phi P X n ≤ √2 * Real.log n ^ (-(1/4) : ℝ)) ∧
    Tendsto (phi P X) atTop (𝓝 0) ∧
    ∀ h : ℕ, 0 < h →
      rhoStar P X h = 1 ∧ alphaStar P X h = 1/4 ∧
      Tendsto (fun n ↦ corr P (Y X h n) (W X h n)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ P.real (positive (Y X h n))) atTop (𝓝 (1/2)) ∧
      Tendsto (fun n ↦ P.real (positive (W X h n))) atTop (𝓝 (1/2)) ∧
      Tendsto (fun n ↦ P.real (positive (Y X h n) ∩ positive (W X h n))) atTop (𝓝 (1/2)) := by
  refine ⟨Cut.measurable_observedReal, signs, fun t ↦ fair_of_mean t (Cut.observedReal_mean t),
    stationary, ?_, ?_, ?_⟩
  · intro n hn
    rw [phi_eq]
    exact ⟨Cut.phi_nonneg n, Cut.phi_log hn⟩
  · exact Cut.phi_tendsto_zero.congr' (Eventually.of_forall fun n ↦ (phi_eq n).symm)
  · intro h hh
    exact interlaced_of_commonTerm Cut.hidden_innovations Cut.measurable_observedReal
      Cut.observedReal_memLp cost_nonneg commonTerm_process hh

/-- Variance growth and the central limit theorem in the last subsection. -/
theorem consecutive_process :
    Tendsto (fun n : ℕ ↦ ProbabilityTheory.variance (T X n) P /
      ((1/8 : ℝ)^2 * n * (Real.log (Real.log n))^2)) atTop (𝓝 1) ∧
    TendstoInDistribution (fun n ω ↦ T X n ω / sd P (T X n)) atTop id
      (fun _ ↦ P) (ProbabilityTheory.gaussianReal 0 1) :=
  ⟨consecutive_variance Cut.observedReal_memLp Cut.hidden_innovations
    cost_nonneg commonTerm_process,
   consecutive_clt Cut.observedReal_memLp Cut.hidden_innovations
    cost_nonneg commonTerm_process⟩

end Interlaced
