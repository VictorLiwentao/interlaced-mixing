module

public import Interlaced.Scales

@[expose] public section

/-!
# A common leading term on every progression

For the actual clipped series, on any probability space with the indicated
input signs and output noise moments, we derive the uniform approximation
and hence the interlaced conclusions of Theorem A.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped Real Topology
noncomputable section
namespace Interlaced

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A X : ℤ → Ω → ℝ} {N b q : ℕ} {a : ℤ}

lemma sd_add_le {F G : Ω → ℝ} (hf : MemLp F 2 P) (hg : MemLp G 2 P) :
    sd P (F + G) ≤ sd P F + sd P G := by
  have e : sd P (-G) = sd P G := by rw [sd, variance_neg, sd]
  simpa only [sub_neg_eq_add, e] using sd_sub_le hf hg.neg

lemma sd_sum_le {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i, MemLp (f i) 2 P) :
    sd P (fun ω ↦ ∑ i ∈ s, f i ω) ≤ ∑ i ∈ s, sd P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    change sd P 0 ≤ 0
    rw [sd, variance_zero, Real.sqrt_zero]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (sd_add_le (hf i) (memLp_finsetSum s fun j _ ↦ hf j)).trans
      (add_le_add le_rfl ih)

lemma card_times (N b : ℕ) (a : ℤ) : #(times N b a) ≤ N := by
  unfold times
  refine (card_filter_le _ _).trans ?_
  rw [Int.card_Icc]; omega

def trend (A : ℤ → Ω → ℝ) (N b : ℕ) (a : ℤ) (j : ℕ) (ω : Ω) :=
  (√(width j : ℝ))⁻¹ * (∑ t ∈ times N b a, clip (height j) (avg A (width j) t ω)) -
    (1 / (b : ℝ)) * total A (Ioc (0 : ℤ) N) ω

lemma Signs.total_lp (h : Signs P A) (D : Finset ℤ) : MemLp (total A D) 2 P :=
  memLp_finsetSum _ fun i _ ↦ h.lp i

lemma Signs.trend_lp (h : Signs P A) (N b : ℕ) (a : ℤ) (j : ℕ) :
    MemLp (trend A N b a j) 2 P :=
  ((memLp_finsetSum (times N b a) fun t _ ↦ h.clip_lp (height_pos j).le (width j) t).const_smul
    (√(width j : ℝ))⁻¹).sub ((h.total_lp _).const_smul (1 / (b : ℝ)))

lemma Signs.trend_bound (h : Signs P A) (hb : 0 < b) (a : ℤ) (j : ℕ) (hj : width j ≤ N) :
    sd P (trend A N b a j) ≤ 4 * √(N : ℝ) / height j + 2 * √(width j : ℝ) := by
  let q := width j
  let K := height j
  let D := times N b a
  have hq : 0 < (q : ℝ) := by exact_mod_cast width_pos j
  have hk : 0 < K := height_pos j
  let E := fun ω ↦ (√(q : ℝ))⁻¹ * ∑ t ∈ D, err A q K t ω
  let L := fun ω ↦ (1 / (q : ℝ)) * (∑ t ∈ D, total A (win q t) ω) -
    (1 / (b : ℝ)) * total A (Ioc (0 : ℤ) N) ω
  have lpE : MemLp E 2 P :=
    (memLp_finsetSum D fun t _ ↦ h.err_lp hk.le q t).const_smul (√(q : ℝ))⁻¹
  have lpL : MemLp L 2 P :=
    ((memLp_finsetSum D fun t _ ↦ h.total_lp (win q t)).const_smul (1/(q:ℝ))).sub
      ((h.total_lp _).const_smul (1/(b:ℝ)))
  have hE : sd P E ≤ 3 * √(N : ℝ) / K := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sd_sq, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    refine (clipping_variance h (width_pos j) hk D).trans
      (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    have hc : (#D : ℝ) ≤ N := by exact_mod_cast card_times N b a
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hL : sd P L ≤ √(N : ℝ) / K + 2 * √(q : ℝ) := by
    apply sd_le_of_mse lpL (by positivity)
    refine (linear_boundary h.orthogonal hb (width_pos j) hj a).trans ?_
    change 2 * (q : ℝ) + _ ≤ _
    have hsmall : (N : ℝ) / (q : ℝ)^2 ≤ (N : ℝ) / K^2 := by
      have hx : K ≤ (q : ℝ) := height_le_width j
      gcongr
    rw [add_sq, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    change 2 * (q : ℝ) + N / (q : ℝ)^2 ≤ _
    linarith [show 0 ≤ 2 * (√(N : ℝ) / K) * (2 * √(q : ℝ)) by positivity]
  have e : trend A N b a j = E + L := by
    ext ω
    change (√(q : ℝ))⁻¹ * (∑ t ∈ D, clip K (avg A q t ω)) - _ = E ω + L ω
    simp only [E, L, err, sum_sub_distrib, avg, ← mul_sum]
    have hroot : (√(q : ℝ))⁻¹ * (√(q : ℝ))⁻¹ = 1 / (q : ℝ) := by
      rw [← pow_two, inv_pow, Real.sq_sqrt hq.le, one_div]
    rw [mul_sub, ← mul_assoc, hroot]
    ring
  rw [e]
  exact (sd_add_le lpE lpL).trans ((add_le_add hE hL).trans (le_of_eq (by
    change 3 * _ / K + (_ / K + 2 * √(q : ℝ)) = 4 * _ / K + 2 * √(q : ℝ)
    ring)))

def early (A : ℤ → Ω → ℝ) (N b : ℕ) (a : ℤ) (ω : Ω) :=
  ∑ j ∈ range (Nat.log 2 N), coeff j * trend A N b a j ω

lemma Signs.early_lp (h : Signs P A) (N b : ℕ) (a : ℤ) :
    MemLp (early A N b a) 2 P :=
  memLp_finsetSum _ (fun j _ ↦ show MemLp (fun ω ↦ coeff j * trend A N b a j ω) 2 P
    from (h.trend_lp N b a j).const_smul (coeff j))

lemma early_bound (h : Signs P A) (hb : 0 < b) (hn : 2 ≤ N) (a : ℤ) :
    sd P (early A N b a) ≤ scaleCost * √(N : ℝ) := by
  let f j := coeff j • trend A N b a j
  have hp (j : ℕ) : MemLp (f j) 2 P := (h.trend_lp N b a j).const_smul _
  refine (sd_sum_le (range (Nat.log 2 N)) hp).trans ((sum_le_sum ?_).trans (scale_sum hn))
  intro j hj
  have hw : width j ≤ N := by
    refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (mem_range.mp hj))
      (Nat.pow_log_le_self 2 (by omega))
  unfold f
  rw [sd_smul (coeff_pos j).le]
  exact mul_le_mul_of_nonneg_left (h.trend_bound hb a j hw) (coeff_pos j).le

def late (A : ℤ → Ω → ℝ) (N b : ℕ) (a : ℤ) (ω : Ω) :=
  ∑ t ∈ times N b a, (signal A t ω - ∑ j ∈ range (Nat.log 2 N), site A j t ω)

omit [MeasurableSpace Ω] in
lemma late_le (hn : 2 ≤ N) (a : ℤ) (ω : Ω) :
    |late A N b a ω| ≤ tailCost * √(N : ℝ) := by
  have p : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have pt := tailCost_nonneg
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := times N b a) (fun t _ ↦ site_tail (A := A) hn t ω)).trans
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (by exact_mod_cast card_times N b a :
    (#(times N b a) : ℝ) ≤ N) (by positivity)).trans (le_of_eq ?_)
  field_simp
  rw [Real.sq_sqrt p.le, mul_comm]

omit [IsProbabilityMeasure P] in
lemma Signs.site_meas (h : Signs P A) (j : ℕ) (t : ℤ) : Measurable (site A j t) := by
  have m := h.avg_meas (width j) t
  unfold site clip
  fun_prop

lemma late_bounds (h : Signs P A) (hn : 2 ≤ N) (a : ℤ) :
    MemLp (late A N b a) 2 P ∧ sd P (late A N b a) ≤ tailCost * √(N : ℝ) := by
  have m : Measurable (late A N b a) := Finset.measurable_fun_sum _ fun t _ ↦
    (Measurable.tsum (fun j ↦ h.site_meas j t)).sub
      (Finset.measurable_fun_sum _ fun j _ ↦ h.site_meas j t)
  have hp : MemLp (late A N b a) 2 P := MemLp.of_bound m.aestronglyMeasurable
    (tailCost * √(N : ℝ)) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact late_le hn _ _)
  refine ⟨hp, sd_le_of_mse hp (mul_nonneg tailCost_nonneg (Real.sqrt_nonneg _)) ?_⟩
  refine (integral_mono hp.integrable_sq (integrable_const ((tailCost * √(N : ℝ))^2))
    (fun ω ↦ ?_)).trans (by simp)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (late_le (A := A) (b := b) hn a ω) 2

def positiveHidden (A : ℤ → Ω → ℝ) (n : ℕ) := A ((n : ℤ) + 1)

omit [MeasurableSpace Ω] in
lemma hidden_eq (A : ℤ → Ω → ℝ) (N : ℕ) :
    hiddenSum (positiveHidden A) N = total A (Ioc (0 : ℤ) N) := by
  ext ω
  unfold hiddenSum total
  apply sum_bij (fun (n : ℕ) _ ↦ (n : ℤ) + 1)
  · simp only [mem_range, mem_Ioc]; intros; omega
  · intros; omega
  · intro i hi
    rw [mem_Ioc] at hi
    refine ⟨(i-1).toNat, mem_range.mpr ?_, ?_⟩ <;> omega
  · intros; rfl

lemma gain_eq (N b : ℕ) :
    gain b N = (∑ j ∈ range (Nat.log 2 N), coeff j) * (1 / (b : ℝ)) := by
  unfold gain harmonic coeff
  rw [← mul_sum]
  push_cast
  ring

def disturbance (X A : ℤ → Ω → ℝ) (D : Finset ℤ) (ω : Ω) :=
  ∑ t ∈ D, (X t ω - signal A t ω)

omit [MeasurableSpace Ω] in
/-- Exact decomposition of the error into readout noise, early-scale errors
and the long-window tail. -/
lemma decompose (X A : ℤ → Ω → ℝ) (N b : ℕ) (a : ℤ) :
    progression X N b a - gain b N • hiddenSum (positiveHidden A) N =
      disturbance X A (times N b a) + (early A N b a + late A N b a) := by
  rw [hidden_eq]
  ext ω
  have e : early A N b a ω =
      (∑ t ∈ times N b a, ∑ j ∈ range (Nat.log 2 N), site A j t ω) -
        gain b N * total A (Ioc (0 : ℤ) N) ω := by
    unfold early trend
    rw [sum_comm (s := times N b a)]
    simp only [mul_sub, sum_sub_distrib, gain_eq, site, ← mul_sum, ← sum_mul, mul_assoc]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, progression,
    disturbance, e, late, sum_sub_distrib]
  ring

def errorCost : ℝ := 1 + scaleCost + tailCost

lemma cost_nonneg : 0 ≤ errorCost :=
  add_nonneg (add_nonneg zero_le_one scaleCost_nonneg) tailCost_nonneg

/-- Lemma 4.1 for the clipped series. The only noise estimate required
is the variance bound for a sum of the readout residuals. -/
theorem commonTerm (h : Signs P A) (hx : ∀ t, MemLp (X t) 2 P)
    (h0 : ∀ t, (∫ ω, X t ω ∂P) = 0)
    (noise : ∀ D : Finset ℤ,
      variance (fun ω ↦ ∑ t ∈ D, (X t ω - signal A t ω)) P ≤ (D.card : ℝ)) :
    CommonTerm P X (positiveHidden A) errorCost := by
  intro N hn b hb a
  let D := times N b a
  let S := hiddenSum (positiveHidden A) N
  let R := progression X N b a - gain b N • S
  have hp : MemLp S 2 P := by rw [show S = _ from hidden_eq A N]; exact h.total_lp _
  have hr := (memLp_progression hx N b a).sub (hp.const_smul (gain b N))
  have hd : R = disturbance X A D + (early A N b a + late A N b a) :=
    decompose X A N b a
  have mean : (∫ ω, R ω ∂P) = 0 := by
    change (∫ ω, progression X N b a ω - gain b N * S ω ∂P) = 0
    rw [integral_sub ((memLp_progression hx N b a).integrable one_le_two)
        ((hp.integrable one_le_two).const_mul _), integral_const_mul]
    unfold progression
    rw [
      integral_finsetSum _ (fun i _ ↦ (hx i).integrable one_le_two),
      show S = _ from hidden_eq A N]
    unfold total
    rw [
      integral_finsetSum _ (fun i _ ↦ (h.lp i).integrable one_le_two)]
    simp [h0, h.mean]
  have bound : sd P R ≤ errorCost * √(N : ℝ) := by
    have hl := late_bounds (b := b) h hn a
    have he := h.early_lp N b a
    have hm : MemLp (disturbance X A D) 2 P := by
      rw [show disturbance X A D = R - (early A N b a + late A N b a) by
        rw [hd, add_sub_cancel_right]]
      exact hr.sub (he.add hl.1)
    have v : sd P (disturbance X A D) ≤ √(N : ℝ) :=
      Real.sqrt_le_sqrt ((noise D).trans (by exact_mod_cast card_times N b a))
    rw [hd]
    refine (sd_add_le hm (he.add hl.1)).trans ?_
    have bnd := (sd_add_le he hl.1).trans (add_le_add (early_bound h hb hn a) hl.2)
    exact (add_le_add v bnd).trans (le_of_eq (by unfold errorCost; ring))
  have f := pow_le_pow_left₀ (sd_nonneg _ _) bound 2
  rw [sd_sq, variance_of_integral_eq_zero hr.aemeasurable mean, mul_pow,
    Real.sq_sqrt (by positivity)] at f
  exact f

/-- Section 5 applied to the actual clipped signal and any centered readout
with the stated noise control. -/
theorem interlaced_of_signal (h : Signs P A) (ha : Innovations P (positiveHidden A))
    (hm : ∀ t, Measurable (X t)) (hx : ∀ t, MemLp (X t) 2 P)
    (h0 : ∀ t, (∫ ω, X t ω ∂P) = 0)
    (noise : ∀ D : Finset ℤ,
      variance (fun ω ↦ ∑ t ∈ D, (X t ω - signal A t ω)) P ≤ (D.card : ℝ))
    {k : ℕ} (hk : 0 < k) :
    rhoStar P X k = 1 ∧ alphaStar P X k = 1/4 ∧
    Filter.Tendsto (fun n ↦ corr P (Y X k n) (W X k n)) Filter.atTop (𝓝 1) ∧
    Filter.Tendsto (fun n ↦ P.real (positive (Y X k n))) Filter.atTop (𝓝 (1/2)) ∧
    Filter.Tendsto (fun n ↦ P.real (positive (W X k n))) Filter.atTop (𝓝 (1/2)) ∧
    Filter.Tendsto (fun n ↦ P.real (positive (Y X k n) ∩ positive (W X k n)))
      Filter.atTop (𝓝 (1/2)) :=
  interlaced_of_commonTerm ha hm hx cost_nonneg (commonTerm h hx h0 noise) hk

end Interlaced
