module

public import Interlaced.Observers
public import Mathlib.Probability.CentralLimitTheorem

@[expose] public section

/-!
# Agreement on the signs of the sums

We use one-dimensional weak convergence three times. Taking the minimum
handles the joint event without introducing a two-dimensional Gaussian.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
namespace Interlaced

lemma normal_null : gaussianReal 0 1 {0} = 0 :=
  gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton 0)

lemma normal_half : (gaussianReal 0 1).real (Ioi 0) = 1/2 := by
  let ν := gaussianReal 0 1
  have hs : ν.real (Iio 0) = ν.real (Ioi 0) := by
    have hr : ν.map (fun x ↦ -x) = ν := by simp [ν, gaussianReal_map_neg]
    have he : (fun x : ℝ ↦ -x) ⁻¹' Ioi 0 = Iio 0 := by ext; simp
    rw [Measure.real, Measure.real, ← he, ← Measure.map_apply (by fun_prop) measurableSet_Ioi,
      hr]
  have hz : ν.real {0} = 0 := by simp [Measure.real, ν, normal_null]
  have he : ν.real (Iic 0) = ν.real (Iio 0) := by
    apply le_antisymm
    · rw [← Iio_union_right]
      exact (measureReal_union_le _ _).trans (by simp [hz])
    · exact measureReal_mono Iio_subset_Iic_self
  have hc := probReal_compl_eq_one_sub (μ := ν) (measurableSet_Ioi (a := (0 : ℝ)))
  rw [compl_Ioi] at hc
  change ν.real (Ioi 0) = _
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F G Z : ℕ → Ω → ℝ}

/-- Markov applied to the squared error. -/
lemma inMeasure_of_mse {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hF : ∀ n, MemLp (F n) 2 P) (hZ : ∀ n, MemLp (Z n) 2 P)
    (h : ∀ᶠ n in atTop, (∫ ω, (F n ω - Z n ω) ^ 2 ∂P) ≤ d n ^ 2) :
    TendstoInMeasure P (F - Z) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have ht : Tendsto (fun n ↦ d n ^ 2 / ε ^ 2) atTop (𝓝 0) := by
    simpa using (hd.pow 2).div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [h] with n hn
  have hi := ((hF n).sub (hZ n)).integrable_sq
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hi (ε ^ 2)
  rw [le_div_iff₀ (sq_pos_of_pos hε), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _))
    (hm.trans hn)
  intro ω hω
  simp only [mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, Real.dist_eq, sub_zero] at hω ⊢
  simpa only [sq_abs] using pow_le_pow_left₀ hε.le hω 2

lemma min_inMeasure (hf : TendstoInMeasure P (F - Z) atTop 0)
    (hg : TendstoInMeasure P (G - Z) atTop 0) :
    TendstoInMeasure P ((fun n ω ↦ min (F n ω) (G n ω)) - Z) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hf hg ⊢
  intro ε hε
  have ht := (hf ε hε).add (hg ε hε)
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ measureReal_nonneg) ?_
  intro n
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro ω hω
  simp only [mem_ofPred_eq, mem_union, Pi.sub_apply] at hω ⊢
  rcases le_total (F n ω) (G n ω) with h|h
  · exact Or.inl (by rwa [min_eq_left h] at hω)
  · exact Or.inr (by rwa [min_eq_right h] at hω)

lemma positive_half
    (h : TendstoInDistribution F atTop id (fun _ ↦ P) (gaussianReal 0 1)) :
    Tendsto (fun n ↦ P.real (positive (F n))) atTop (𝓝 (1/2)) := by
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto
    (E := Ioi 0) (by
      change ((gaussianReal 0 1).map id) (frontier (Ioi 0)) = 0
      rw [Measure.map_id, frontier_Ioi, normal_null])
  change Tendsto (fun i ↦ P.map (F i) (Ioi 0)) _
    (𝓝 (((gaussianReal 0 1).map id) (Ioi 0))) at ht
  rw [Measure.map_id] at ht
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  rw [← normal_half]
  exact ht'.congr' (Eventually.of_forall fun n ↦ by
    simp only [Function.comp_apply, Measure.map_apply_of_aemeasurable
      (h.forall_aemeasurable n) measurableSet_Ioi]
    rfl)

lemma positive_limits (hz : TendstoInDistribution Z atTop id (fun _ ↦ P) (gaussianReal 0 1))
    (hf : TendstoInMeasure P (F - Z) atTop 0) (hg : TendstoInMeasure P (G - Z) atTop 0)
    (mf : ∀ n, AEMeasurable (F n) P) (mg : ∀ n, AEMeasurable (G n) P) :
    Tendsto (fun n ↦ P.real (positive (F n))) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n ↦ P.real (positive (G n))) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n ↦ P.real (positive (F n) ∩ positive (G n))) atTop (𝓝 (1/2)) := by
  refine ⟨positive_half (tendstoInDistribution_of_tendstoInMeasure_sub _ _ hz hf mf),
    positive_half (tendstoInDistribution_of_tendstoInMeasure_sub _ _ hz hg mg), ?_⟩
  have ht := positive_half (tendstoInDistribution_of_tendstoInMeasure_sub _ _ hz
    (min_inMeasure hf hg) (fun n ↦ (mf n).inf (mg n)))
  exact ht.congr' (Eventually.of_forall fun n ↦ by
    congr 1
    ext
    simp [positive, lt_min_iff])

end Interlaced
