module

public import Interlaced.Events
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section

/-!
# Consequences of the common-term bound in Section 4

The hypothesis `CommonTerm` is the squared form of Lemma 4.1.
This file proves its consequences for both interlaced coefficients.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Real
noncomputable section
namespace Interlaced

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Lean index 0 is the paper's first positive hidden time.
The deduction works for any centered i.i.d. variables of variance one. -/
structure Innovations (P : Measure Ω) (A : ℕ → Ω → ℝ) : Prop where
  indep : iIndepFun A P
  same : ∀ i, IdentDistrib (A i) (A 0) P P
  mean : (∫ ω, A 0 ω ∂P) = 0
  second : (∫ ω, (A 0 ω) ^ 2 ∂P) = 1

def hiddenSum (A : ℕ → Ω → ℝ) (N : ℕ) : Ω → ℝ :=
  fun ω ↦ ∑ i ∈ Finset.range N, A i ω

def Z (A : ℕ → Ω → ℝ) (N : ℕ) : Ω → ℝ := (√(N : ℝ))⁻¹ • hiddenSum A N

def gain (b N : ℕ) : ℝ := (1/8) * (harmonic (Nat.log 2 N) : ℝ) / b

/-- Squaring the L² estimate gives this precise mean-square bound.
The separate square-integrability hypotheses in the theorem below ensure
that the integrals represent finite second moments. -/
def CommonTerm (P : Measure Ω) (X : ℤ → Ω → ℝ) (A : ℕ → Ω → ℝ) (C : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ b : ℕ, 0 < b → ∀ a : ℤ,
    (∫ ω, (progression X N b a ω - gain b N * hiddenSum A N ω)^2 ∂P) ≤ C^2 * N

lemma gain_tendsto {b : ℕ} (hb : 0 < b) : Tendsto (gain b) atTop atTop := by
  have hl : Tendsto (Nat.log 2) atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [eventually_ge_atTop (2^n : ℕ)] with x hx
    exact Nat.le_log_of_pow_le (by decide) hx
  have hh : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ)) atTop atTop := by
    simpa only [Function.comp_def, sub_add_cancel] using Real.tendsto_harmonic_sub_log.add_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact ((hh.comp hl).const_mul_atTop (show (0 : ℝ) < 1/8 by norm_num)).atTop_div_const
    (show 0 < (b : ℝ) by positivity)

def scale (b N : ℕ) : ℝ := (gain b N * √(N : ℝ))⁻¹

lemma scale_pos {b : ℕ} (hb : 0 < b) : ∀ᶠ N in atTop, 0 < scale b N := by
  filter_upwards [(gain_tendsto hb).eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0 : ℕ)] with n h hn
  unfold scale
  positivity

variable {A : ℕ → Ω → ℝ} {X : ℤ → Ω → ℝ} {C : ℝ}

lemma Innovations.memLp (ha : Innovations P A) (i : ℕ) : MemLp (A i) 2 P := by
  refine (ha.same i).memLp_iff.mpr
    ((memLp_two_iff_integrable_sq (ha.same 0).aemeasurable_fst.aestronglyMeasurable).mpr ?_)
  by_contra h
  have hs := ha.second
  rw [integral_undef h] at hs
  exact zero_ne_one hs

lemma Innovations.lpZ (ha : Innovations P A) (n : ℕ) : MemLp (Z A n) 2 P :=
  (memLp_finsetSum _ (fun i _ ↦ ha.memLp i)).const_smul _

/-- The recovery estimate at any fixed residue and step. -/
lemma CommonTerm.recovery (h : CommonTerm P X A C) {b : ℕ} (hb : 0 < b) (a : ℤ) :
    ∀ᶠ n in atTop,
    (∫ ω, (scale b n * progression X n b a ω - Z A n ω)^2 ∂P) ≤ (C / gain b n)^2 := by
  filter_upwards [(gain_tendsto hb).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop (2 : ℕ)] with n hg hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have eq (ω : Ω) : (scale b n * progression X n b a ω - Z A n ω)^2 =
      scale b n ^ 2 * (progression X n b a ω - gain b n * hiddenSum A n ω)^2 := by
    rw [← mul_pow]
    simp only [scale, Z, Pi.smul_apply, smul_eq_mul]
    field_simp
  simp_rw [eq, integral_const_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (h n hn b hb a) (sq_nonneg _)) (le_of_eq ?_)
  rw [scale, inv_pow, mul_pow, Real.sq_sqrt hp.le]
  field_simp

variable [IsProbabilityMeasure P]

lemma Innovations.sdZ (ha : Innovations P A) {n : ℕ} (hn : 0 < n) : sd P (Z A n) = 1 := by
  have v : variance (A 0) P = 1 := by
    rw [variance_eq_sub (ha.memLp 0), ha.mean]
    simpa using ha.second
  have vs : variance (hiddenSum A n) P = n := by
    have e : hiddenSum A n = ∑ i ∈ Finset.range n, A i := by
      ext; simp [hiddenSum]
    rw [e, IndepFun.variance_sum (fun i _ ↦ ha.memLp i)
      (fun _ _ _ _ h ↦ ha.indep.indepFun h)]
    simp [fun i ↦ (ha.same i).variance_eq, v]
  rw [sd, Z, variance_smul, vs, inv_pow, Real.sq_sqrt (by positivity),
    inv_mul_cancel₀ (by positivity), Real.sqrt_one]

lemma Innovations.clt (ha : Innovations P A) :
    TendstoInDistribution (Z A) atTop id (fun _ ↦ P) (gaussianReal 0 1) :=
  tendstoInDistribution_inv_sqrt_mul_sum HasLaw.id ha.mean ha.second ha.indep ha.same

/-- The separated-set conclusions of Theorem A, assuming the Section 4 estimate. -/
theorem interlaced_of_commonTerm (ha : Innovations P A) (hm : ∀ t, Measurable (X t))
    (hx : ∀ t, MemLp (X t) 2 P) (hc : 0 ≤ C) (he : CommonTerm P X A C)
    {h : ℕ} (hh : 0 < h) :
    rhoStar P X h = 1 ∧ alphaStar P X h = 1/4 ∧
    Tendsto (fun n ↦ corr P (Y X h n) (W X h n)) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ P.real (positive (Y X h n))) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n ↦ P.real (positive (W X h n))) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n ↦ P.real (positive (Y X h n) ∩ positive (W X h n))) atTop (𝓝 (1/2)) := by
  have hb : 0 < 2*h := by omega
  let r := scale (2*h)
  let d := fun n ↦ C / gain (2*h) n
  have hd : Tendsto d atTop (𝓝 0) := tendsto_const_nhds.div_atTop (gain_tendsto hb)
  have fy (n : ℕ) : MemLp (Y X h n) 2 P := memLp_progression hx _ _ _
  have fw (n : ℕ) : MemLp (W X h n) 2 P := memLp_progression hx _ _ _
  have ey := he.recovery hb 0
  have ew := he.recovery hb h
  have est : ∀ᶠ n in atTop, 0 < sd P (Y X h n) ∧ 0 < sd P (W X h n) ∧
      1 - corr P (Y X h n) (W X h n) ≤ 8 * d n ^ 2 := by
    filter_upwards [ey, ew, scale_pos hb, hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      (gain_tendsto hb).eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
      with n en fn hn dn gn pn
    exact corr_recovery hn (div_nonneg hc gn.le) dn.le (fy n) (fw n) (ha.lpZ n) (ha.sdZ pn) en fn
  have hcorr : Tendsto (fun n ↦ corr P (Y X h n) (W X h n)) atTop (𝓝 1) := by
    have low : Tendsto (fun n ↦ 1 - 8 * d n ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub ((hd.pow 2).const_mul 8)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
      (est.mono fun _ hn ↦ sub_le_comm.mp hn.2.2)
      (est.mono fun n hn ↦ (abs_le.mp (abs_corr_le (fy n) (fw n) hn.1 hn.2.1)).2)
  have ly (n : ℕ) := (fy n).const_smul (r n)
  have lw (n : ℕ) := (fw n).const_smul (r n)
  obtain ⟨ty, tw, tyw⟩ := positive_limits ha.clt
    (inMeasure_of_mse hd ly ha.lpZ ey) (inMeasure_of_mse hd lw ha.lpZ ew)
    (fun n ↦ (ly n).aemeasurable) (fun n ↦ (lw n).aemeasurable)
  have unscale (n : ℕ) (hn : 0 < r n) (F : Ω → ℝ) : positive (r n • F) = positive F := by
    ext ω
    simp [positive, mul_pos_iff_of_pos_left hn]
  have ay : Tendsto (fun n ↦ P.real (positive (Y X h n))) atTop (𝓝 (1/2)) :=
    ty.congr' ((scale_pos hb).mono fun n hn ↦ congrArg P.real (unscale n hn _))
  have aw : Tendsto (fun n ↦ P.real (positive (W X h n))) atTop (𝓝 (1/2)) :=
    tw.congr' ((scale_pos hb).mono fun n hn ↦ congrArg P.real (unscale n hn _))
  have joint : Tendsto (fun n ↦ P.real (positive (Y X h n) ∩ positive (W X h n)))
      atTop (𝓝 (1/2)) := by
    apply tyw.congr'
    filter_upwards [scale_pos hb] with n hn
    rw [unscale n hn, unscale n hn]
  exact ⟨rhoStar_eq hh hx (est.mono fun _ hn ↦ ⟨hn.1, hn.2.1⟩) hcorr,
    alphaStar_eq hh hm ay aw joint, hcorr, ay, aw, joint⟩

end Interlaced
