module

public import Interlaced.CommonTerm

@[expose] public section

/-!
# Consecutive sums

The final subsection of the paper concerns the usual sum over times 1 to n.
This file gives its variance asymptotic and convergence to a standard normal
after normalization by its own standard deviation.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Real Topology
noncomputable section
namespace Interlaced

lemma loglog_bounds {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Nat.log 2 n) + Real.log (Real.log 2) ≤ Real.log (Real.log n) ∧
    Real.log (Real.log n) ≤ Real.log (Nat.log 2 n) + Real.log (2 * Real.log 2) := by
  let j := Nat.log 2 n
  have hj : 1 ≤ j := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have p : 0 < (j : ℝ) := by positivity
  have q : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lo : (j : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  have hi : Real.log n ≤ (j : ℝ) * (2 * Real.log 2) := by
    have u : Real.log n ≤ Real.log ((2:ℝ)^(j+1)) := Real.log_le_log
      (by positivity) (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le)
    rw [Real.log_pow] at u
    push_cast at u
    nlinarith [(show (1 : ℝ) ≤ j by exact_mod_cast hj)]
  have v := Real.log_le_log (mul_pos p q) lo
  have w := Real.log_le_log ((mul_pos p q).trans_le lo) hi
  rw [Real.log_mul p.ne' q.ne'] at v
  rw [Real.log_mul p.ne' (by positivity)] at w
  exact ⟨v, w⟩

lemma harmonic_loglog :
    Tendsto (fun n : ℕ ↦ (harmonic (Nat.log 2 n) : ℝ) / Real.log (Real.log n))
      atTop (𝓝 1) := by
  let J := Nat.log 2
  let L (n : ℕ) := Real.log (Real.log n)
  have hl : Tendsto J atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [eventually_ge_atTop (2^n : ℕ)] with x hx
    exact Nat.le_log_of_pow_le (by decide) hx
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht (a : ℝ) : Tendsto
      (fun n ↦ 1 + ((harmonic (J n) : ℝ) - Real.log (J n) - a) / L n) atTop (𝓝 1) := by
    simpa only [add_zero, Function.comp_def] using
      (((Real.tendsto_harmonic_sub_log.comp hl).sub_const a).div_atTop hL).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht (Real.log (2 * Real.log 2)))
    (ht (Real.log (Real.log 2))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, hL.eventually (eventually_gt_atTop 0)] with n hn hp
    change 1 + _ / L n ≤ _ / L n
    rw [← le_sub_iff_add_le', div_sub_one hp.ne', div_le_div_iff_of_pos_right hp]
    exact sub_le_sub_left (loglog_bounds hn).2 _ |>.trans_eq' (by ring)
  · filter_upwards [eventually_ge_atTop 2, hL.eventually (eventually_gt_atTop 0)] with n hn hp
    change _ / L n ≤ 1 + _ / L n
    rw [← sub_le_iff_le_add', div_sub_one hp.ne', div_le_div_iff_of_pos_right hp]
    unfold L J
    linarith [(loglog_bounds hn).1]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → ℝ} {A : ℕ → Ω → ℝ} {C : ℝ}

def T (X : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.Icc 1 (n : ℤ), X i ω

omit [MeasurableSpace Ω] in
lemma T_eq (X : ℤ → Ω → ℝ) (n : ℕ) : T X n = progression X n 1 0 := by
  ext ω
  simp [T, progression, times]

lemma sd_close {F G : Ω → ℝ} (hf : MemLp F 2 P) (hg : MemLp G 2 P) :
    |sd P F - sd P G| ≤ sd P (F-G) := by
  have v := sd_sub_le hf (hf.sub hg)
  rw [sub_sub_cancel] at v
  have w := sd_sub_le hg (hg.sub hf)
  rw [sub_sub_cancel, ← neg_sub F G, show sd P (-(F-G)) = sd P (F-G) by
    rw [sd, variance_neg, sd]] at w
  rw [abs_le]
  constructor <;> linarith

/-- The scale is replaced by one for the finitely many indices at which
the harmonic normalization is undefined. -/
def multiplier (n : ℕ) := if 0 < scale 1 n then scale 1 n else 1

def normalized (X : ℤ → Ω → ℝ) (n : ℕ) : Ω → ℝ := multiplier n • T X n

lemma multiplier_pos (n : ℕ) : 0 < multiplier n := by
  unfold multiplier
  split <;> first | assumption | exact zero_lt_one

omit [IsProbabilityMeasure P] in
lemma normalized_lp (hx : ∀ i, MemLp (X i) 2 P) (n : ℕ) : MemLp (normalized X n) 2 P := by
  rw [normalized, T_eq]
  exact (memLp_progression hx _ _ _).const_smul _

omit [IsProbabilityMeasure P] in
lemma normalized_mse (he : CommonTerm P X A C) :
    ∀ᶠ n in atTop, (∫ ω, (normalized X n ω - Z A n ω)^2 ∂P) ≤ (C / gain 1 n)^2 := by
  filter_upwards [scale_pos (b := 1) one_pos, he.recovery (b := 1) one_pos 0] with n hp hn
  rw [normalized, multiplier, ite_eq_left hp, T_eq]
  exact hn

lemma normalized_sd (hx : ∀ i, MemLp (X i) 2 P) (ha : Innovations P A)
    (hc : 0 ≤ C) (he : CommonTerm P X A C) :
    Tendsto (fun n ↦ sd P (normalized X n)) atTop (𝓝 1) := by
  have hg := gain_tendsto (b := 1) one_pos
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ?_ ((tendsto_const_nhds (x := C)).div_atTop hg)
  filter_upwards [normalized_mse he, hg.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n en gn pn
  rw [Real.norm_eq_abs, ← ha.sdZ pn]
  exact (sd_close (normalized_lp hx n) (ha.lpZ n)).trans
    (sd_le_of_mse ((normalized_lp hx n).sub (ha.lpZ n)) (div_nonneg hc gn.le) en)

theorem consecutive_variance (hx : ∀ i, MemLp (X i) 2 P) (ha : Innovations P A)
    (hc : 0 ≤ C) (he : CommonTerm P X A C) :
    Tendsto (fun n : ℕ ↦ variance (T X n) P /
      ((1/8 : ℝ)^2 * n * (Real.log (Real.log n))^2)) atTop (𝓝 1) := by
  have h := ((normalized_sd hx ha hc he).mul harmonic_loglog).pow 2
  rw [one_mul, one_pow] at h
  apply h.congr'
  filter_upwards [scale_pos (b := 1) one_pos,
    (gain_tendsto (b := 1) one_pos).eventually (eventually_gt_atTop 0)]
    with n hn hg
  rw [normalized, multiplier, ite_eq_left hn, mul_pow, sd_sq, variance_smul, scale,
    inv_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow]
  simp only [gain, Nat.cast_one, div_one] at hg ⊢
  have hnz : (harmonic (Nat.log 2 n) : ℝ) ≠ 0 := by linarith
  simp only [div_eq_mul_inv, mul_pow, mul_inv_rev]
  field_simp

theorem consecutive_clt (hx : ∀ i, MemLp (X i) 2 P) (ha : Innovations P A)
    (hc : 0 ≤ C) (he : CommonTerm P X A C) :
    TendstoInDistribution (fun n ω ↦ T X n ω / sd P (T X n)) atTop id
      (fun _ ↦ P) (gaussianReal 0 1) := by
  have hm := inMeasure_of_mse
    ((tendsto_const_nhds (x := C)).div_atTop (gain_tendsto (b := 1) one_pos))
    (normalized_lp hx) ha.lpZ (normalized_mse he)
  have hz := tendstoInDistribution_of_tendstoInMeasure_sub _ _ ha.clt hm
    (fun i ↦ (normalized_lp hx i).aemeasurable)
  let f := fun n (_ : Ω) ↦ (sd P (normalized X n))⁻¹
  have hf : TendstoInMeasure P f atTop (fun _ ↦ (1 : ℝ)) := by
    apply tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
    exact Filter.Eventually.of_forall fun _ ↦ by
      simpa [f] using (normalized_sd hx ha hc he).inv₀ one_ne_zero
  have ht := hz.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ ↦ p.1 * p.2) (by fun_prop) hf (fun _ ↦ aemeasurable_const)
  apply ht.congr
  · intro n
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    change normalized X n ω * (sd P (normalized X n))⁻¹ = T X n ω / sd P (T X n)
    rw [normalized, sd_smul (multiplier_pos n).le, Pi.smul_apply, smul_eq_mul, mul_inv_rev,
      div_eq_mul_inv]
    have hp := multiplier_pos n
    field_simp
  · exact Filter.Eventually.of_forall fun ω ↦ mul_one ω

end Interlaced
