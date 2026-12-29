module

public import Interlaced.Hellinger
public import Interlaced.CommonTerm
public import Interlaced.Scales

@[expose] public section

/-!
# The concrete source and the progression estimates

Use the same two-sided source as in the proof of the forward bound.
Convert the scale numbering, prove centering by sign symmetry, and
integrate the conditional noise estimate over all hidden signs.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Real
noncomputable section
namespace Interlaced.Cut

def hiddenReal (i : ℤ) (ω : Source → ℝ) : ℝ := hidden ω i

theorem hidden_signs : Signs (fresh Source) hiddenReal where
  indep := by
    have h : iIndepFun (fun p (ω : Source → ℝ) => fairSign (ω p)) (fresh Source) :=
      iIndepFun_infinitePi (P := fun _ : Source => unitLaw) (X := fun _ => fairSign)
        (fun _ => measurable_fairSign)
    exact iIndepFun.precomp (g := fun i : ℤ => (false, i)) (by intro i j; simp) h
  meas i := measurable_fairSign.comp (measurable_pi_apply (false, i))
  mean i := by
    change ∫ ω, fairSign (ω (false, i)) ∂fresh Source = 0
    rw [← integral_map (measurable_pi_apply (false, i)).aemeasurable
      measurable_fairSign.aestronglyMeasurable, fresh, Measure.infinitePi_map_eval]
    exact fairSign_mean
  sq i ω := by unfold hiddenReal hidden fairSign; split <;> norm_num

theorem hidden_innovations :
    Innovations (fresh Source) (fun i : ℕ => hiddenReal ((i : ℤ) + 1)) :=
  ⟨positiveHidden_indep, positiveHidden_same, positiveHidden_mean 0, positiveHidden_second 0⟩

lemma site_eq (ω : Source → ℝ) (t : ℤ) (j : ℕ) :
    site hiddenReal j t ω = (1 / 8) * contribution (hidden ω) t (j+1) := by
  unfold site coeff avg
  rw [width_root]
  unfold clip height total win width hiddenReal contribution ratio base
  dsimp only
  push_cast
  rw [inv_pow]
  ring

theorem signal_eq (t : ℤ) (ω : Source → ℝ) :
    signal hiddenReal t ω = movingMean (hidden ω) t := by
  unfold signal movingMean
  simp_rw [site_eq]
  rw [tsum_mul_left, (sum_envelope (contribution_bound (hidden ω) t)).1.tsum_eq_zero_add]
  simp [contribution]

/-- Project the two channels into a pair of sequences. -/
def channels (ω : Source → ℝ) : (ℤ → ℝ) × (ℤ → ℝ) :=
  (fun i => ω (false, i), fun i => ω (true, i))

lemma measurable_channels : Measurable channels := by unfold channels; fun_prop

lemma channels_law :
    (fresh Source).map channels = (fresh ℤ).prod (fresh ℤ) := by
  let e := MeasurableEquiv.curry Bool ℤ ℝ
  let f (x : Bool → ℤ → ℝ) := (x false, x true)
  have he : channels = f ∘ e := rfl
  rw [he, ← Measure.map_map (by unfold f; fun_prop) e.measurable]
  have he' : (fresh Source).map e = Measure.infinitePi (fun _ : Bool => fresh ℤ) :=
    Measure.infinitePi_map_curry (fun _ _ => unitLaw)
  rw [he']
  exact Measure.infinitePi_map_eval_prod (by decide : false ≠ true)

def signOf (b : Bool) : ℝ := if b then 1 else -1

lemma measurable_signOf : Measurable signOf := measurable_of_countable _

lemma threshold_mean {m : ℝ} (hm : |m| ≤ 1 / 2) :
    ∫ u, signOf (threshold m u) ∂unitLaw = m := by
  rw [← integral_map (measurable_threshold m).aemeasurable measurable_signOf.aestronglyMeasurable,
    integral_fintype, Fintype.sum_bool, threshold_mass hm, threshold_mass hm]
  · simp [signMass, signOf]
    ring
  · exact Integrable.of_finite

lemma fairSign_symmetric :
    unitLaw.map fairSign = unitLaw.map (fun u => -fairSign u) := by
  let P := unitLaw.map (threshold 0)
  have heq : fairSign = signOf ∘ threshold 0 := by
    ext u
    simp [signOf, threshold, fairSign]
  have hflip : P.map Bool.not = P := by
    refine Measure.ext_of_singleton fun b => ?_
    have hpre : Bool.not ⁻¹' {b} = {!b} := by ext x; cases b <;> cases x <;> simp
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hpre]
    have h : P.real {!b} = P.real {b} := by
      have h0 : |(0 : ℝ)| ≤ 1 / 2 := by norm_num
      unfold P
      rw [threshold_mass h0, threshold_mass h0]
      cases b <;> norm_num [signMass]
    simpa [measureReal_def] using congrArg ENNReal.ofReal h
  have hneg : (fun u => -fairSign u) = signOf ∘ Bool.not ∘ threshold 0 := by
    ext u
    rw [heq]
    simp only [Function.comp_apply]
    cases threshold 0 u <;> simp [signOf]
  rw [hneg, heq, ← Measure.map_map measurable_signOf (measurable_threshold _),
    ← Measure.map_map measurable_signOf ((measurable_of_countable _).comp (measurable_threshold _)),
    ← Measure.map_map (measurable_of_countable _) (measurable_threshold _)]
  change P.map signOf = (P.map Bool.not).map signOf
  rw [hflip]

lemma movingMean_neg (a : ℤ → ℝ) (t : ℤ) :
    movingMean (fun i => -a i) t = -movingMean a t := by
  have hclip {K : ℝ} (hk : 0 ≤ K) (x : ℝ) :
      max (-K) (min (-x) K) = -max (-K) (min x K) := by
    simp only [max_def, min_def]
    split_ifs <;> linarith
  have heq : ∀ j, contribution (fun i => -a i) t j = -contribution a t j := by
    intro j
    unfold contribution
    dsimp only
    rw [sum_neg_distrib, mul_neg, hclip (by positivity), neg_div, neg_mul]
  unfold movingMean
  simp_rw [heq, tsum_neg, mul_neg]

def latent (a : ℤ → ℝ) (i : ℤ) := fairSign (a i)
def level (a : ℤ → ℝ) (t : ℤ) := movingMean (latent a) t

lemma latent_measurable : Measurable latent :=
  measurable_pi_iff.mpr fun i => measurable_fairSign.comp (measurable_pi_apply i)

lemma level_measurable (t : ℤ) : Measurable fun a => level a t :=
  (measurable_movingMean t).comp latent_measurable

lemma level_bound (a : ℤ → ℝ) (t : ℤ) : |level a t| ≤ 1 / 2 :=
  movingMean_bound _ _

lemma level_centered (t : ℤ) : ∫ a, level a t ∂fresh ℤ = 0 := by
  have hs : IdentDistrib latent (fun a i => -latent a i) (fresh ℤ) (fresh ℤ) := by
    refine ⟨latent_measurable.aemeasurable, latent_measurable.neg.aemeasurable, ?_⟩
    have h1 : (fresh ℤ).map latent = Measure.infinitePi
        (fun _ : ℤ => unitLaw.map fairSign) :=
      Measure.infinitePi_map_pi (fun _ => unitLaw) (fun _ => measurable_fairSign)
    have h2 : (fresh ℤ).map (fun a i => -latent a i) = Measure.infinitePi
        (fun _ : ℤ => unitLaw.map (fun u => -fairSign u)) :=
      Measure.infinitePi_map_pi (fun _ => unitLaw) (fun _ => measurable_fairSign.neg)
    rw [h1, h2, fairSign_symmetric]
  have h := (hs.comp (measurable_movingMean t)).integral_eq
  simp only [Function.comp_apply, movingMean_neg, integral_neg] at h
  unfold level
  linarith

/-- An individual numerical readout with a fixed vector of means. -/
def coin (m : ℤ → ℝ) (i : ℤ) (u : ℤ → ℝ) := signOf (threshold (m i) (u i))
def residual (m : ℤ → ℝ) (i : ℤ) (u : ℤ → ℝ) := coin m i u - m i

lemma coin_measurable (m : ℤ → ℝ) (i : ℤ) : Measurable (coin m i) :=
  measurable_signOf.comp ((measurable_threshold _).comp (measurable_pi_apply _))

lemma coin_square (m : ℤ → ℝ) (i : ℤ) (u : ℤ → ℝ) : coin m i u ^ 2 = 1 := by
  unfold coin signOf
  split <;> norm_num

lemma coin_lp (m : ℤ → ℝ) (i : ℤ) : MemLp (coin m i) 2 (fresh ℤ) :=
  (memLp_two_iff_integrable_sq (coin_measurable m i).aestronglyMeasurable).mpr
    (by simp [coin_square])

lemma coin_mean {m : ℤ → ℝ} (hm : ∀ i, |m i| ≤ 1 / 2) (i : ℤ) :
    ∫ u, coin m i u ∂fresh ℤ = m i := by
  have heval : (fresh ℤ).map (fun u => u i) = unitLaw :=
    Measure.infinitePi_map_eval (fun _ => unitLaw) i
  have h := threshold_mean (hm i)
  rw [← heval, integral_map (measurable_pi_apply i).aemeasurable
    (measurable_signOf.comp (measurable_threshold _)).aestronglyMeasurable] at h
  exact h

lemma residual_lp (m : ℤ → ℝ) (i : ℤ) : MemLp (residual m i) 2 (fresh ℤ) :=
  (coin_lp m i).sub (memLp_const _)

lemma residual_indep (m : ℤ → ℝ) : iIndepFun (residual m) (fresh ℤ) :=
  iIndepFun_infinitePi (P := fun _ : ℤ => unitLaw)
    (X := fun i u => signOf (threshold (m i) u) - m i)
    (fun _ => (measurable_signOf.comp (measurable_threshold _)).sub measurable_const)

lemma residual_mean {m : ℤ → ℝ} (hm : ∀ i, |m i| ≤ 1 / 2) (i : ℤ) :
    ∫ u, residual m i u ∂fresh ℤ = 0 := by
  unfold residual
  rw [integral_sub ((coin_lp m i).integrable one_le_two) (integrable_const _), coin_mean hm]
  simp

lemma residual_variance (m : ℤ → ℝ) (i : ℤ) :
    variance (residual m i) (fresh ℤ) ≤ 1 := by
  unfold residual
  rw [variance_sub_const (coin_measurable _ _).aestronglyMeasurable]
  refine (variance_le_expectation_sq (coin_measurable _ _).aestronglyMeasurable).trans ?_
  simp [Pi.pow_apply, coin_square]

/-- Conditional second-moment estimate at fixed means. -/
lemma residual_energy {m : ℤ → ℝ} (hm : ∀ i, |m i| ≤ 1 / 2) (D : Finset ℤ) :
    (∫ u, (∑ t ∈ D, residual m t u) ^ 2 ∂fresh ℤ) ≤ D.card := by
  have h0 : ∫ u, ∑ i ∈ D, residual m i u ∂fresh ℤ = 0 := by
    rw [integral_finsetSum _ fun i _ => (residual_lp m i).integrable one_le_two]
    simp [residual_mean hm]
  have hsum : (fun u => ∑ i ∈ D, residual m i u) = ∑ i ∈ D, residual m i := by
    ext u
    simp
  rw [← variance_of_integral_eq_zero (memLp_finsetSum D (fun i _ => residual_lp m i)).aemeasurable h0,
    hsum, IndepFun.variance_sum (fun i _ => residual_lp m i)
      (fun _ _ _ _ hij => (residual_indep m).indepFun hij)]
  calc
    _ ≤ ∑ _i ∈ D, (1 : ℝ) := sum_le_sum fun i _ => residual_variance m i
    _ = _ := by simp

abbrev Channels := (ℤ → ℝ) × (ℤ → ℝ)

def bothCoin (t : ℤ) (x : Channels) := coin (level x.1) t x.2
def bothNoise (t : ℤ) (x : Channels) := residual (level x.1) t x.2

lemma bothCoin_measurable (t : ℤ) : Measurable (bothCoin t) := by
  have h : Measurable (fun x : Channels => threshold (level x.1 t) (x.2 t)) :=
    Measurable.ite (measurableSet_le ((measurable_pi_apply t).comp measurable_snd)
      ((measurable_const.add ((level_measurable t).comp measurable_fst)).div_const 2))
      measurable_const measurable_const
  exact measurable_signOf.comp h

lemma bothCoin_lp (t : ℤ) : MemLp (bothCoin t) 2 ((fresh ℤ).prod (fresh ℤ)) := by
  refine (memLp_two_iff_integrable_sq (bothCoin_measurable t).aestronglyMeasurable).mpr ?_
  simp [bothCoin, coin_square]

lemma bothNoise_lp (t : ℤ) : MemLp (bothNoise t) 2 ((fresh ℤ).prod (fresh ℤ)) := by
  have hl : MemLp (fun x : Channels => level x.1 t) 2 ((fresh ℤ).prod (fresh ℤ)) := by
    refine MemLp.of_bound ((level_measurable t).comp measurable_fst).aestronglyMeasurable
      (1 / 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact level_bound x.1 t
  exact (bothCoin_lp t).sub hl

/-- Fairness of the observed signs, in mean form. -/
theorem observedReal_mean (t : ℤ) : ∫ ω, observedReal t ω ∂fresh Source = 0 := by
  change ∫ ω, bothCoin t (channels ω) ∂fresh Source = 0
  rw [← integral_map measurable_channels.aemeasurable (bothCoin_measurable t).aestronglyMeasurable,
    channels_law, integral_prod _ ((bothCoin_lp t).integrable one_le_two)]
  have h : ∀ a, ∫ u, bothCoin t (a, u) ∂fresh ℤ = level a t :=
    fun a => coin_mean (level_bound a) t
  simp_rw [h]
  exact level_centered t

/-- The conditional output noise contributes at most one unit of variance
per time, for every finite set. -/
theorem observedReal_noise (D : Finset ℤ) :
    variance (fun ω => ∑ t ∈ D, (observedReal t ω - signal hiddenReal t ω))
      (fresh Source) ≤ (D.card : ℝ) := by
  let Y := fun x : Channels => ∑ t ∈ D, bothNoise t x
  have hY : MemLp Y 2 ((fresh ℤ).prod (fresh ℤ)) :=
    memLp_finsetSum D (fun i _ => bothNoise_lp i)
  have hYm : AEMeasurable Y ((fresh Source).map channels) := by
    rw [channels_law]
    exact hY.aemeasurable
  simp_rw [signal_eq]
  change variance (Y ∘ channels) (fresh Source) ≤ _
  rw [← variance_map hYm measurable_channels.aemeasurable, channels_law]
  refine (variance_le_expectation_sq hY.aestronglyMeasurable).trans ?_
  change (∫ x, Y x ^ 2 ∂(fresh ℤ).prod (fresh ℤ)) ≤ _
  rw [integral_prod _ hY.integrable_sq]
  calc
    _ ≤ ∫ _a, (D.card : ℝ) ∂fresh ℤ :=
      integral_mono hY.integrable_sq.integral_prod_left (integrable_const _)
        (fun a => residual_energy (level_bound a) D)
    _ = _ := by simp

end Interlaced.Cut
