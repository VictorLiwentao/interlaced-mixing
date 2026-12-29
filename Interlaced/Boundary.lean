module

public import Interlaced.Observers
public import Mathlib.Data.Int.CardIntervalMod

@[expose] public section

/-!
# The linear part of Lemma 4.1

We count occurrences in integer intervals and then use orthogonality.
The mean-square bound below applies even when the interior is empty.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped Real
noncomputable section
namespace Interlaced

def occurrences (N b q : ℕ) (a i : ℤ) : ℕ :=
  ((times N b a).filter fun t ↦ i < t ∧ t ≤ i + q).card

/-- Coefficient of the input at time i in the error, on the support (-q, N]. -/
def weight (N b q : ℕ) (a i : ℤ) : ℝ :=
  (occurrences N b q a i : ℝ) / q - if 0 < i then (1 : ℝ)/b else 0

variable {N b q : ℕ} {a i : ℤ}

lemma weight_interior (hb : 0 < b) (hq : 0 < q) (hi : i ∈ Ioc (0 : ℤ) (N - (q : ℤ))) :
    |weight N b q a i| ≤ 1 / (q : ℝ) := by
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
  have he : occurrences N b q a i = #{t ∈ Ioc i (i + q) | t ≡ a [ZMOD (b : ℤ)]} := by
    unfold occurrences times
    apply congrArg Finset.card
    ext t
    rw [mem_filter, mem_filter, mem_filter, mem_Icc, mem_Ioc]
    unfold Int.ModEq
    omega
  let x : ℚ := ((i : ℚ) - a) / b
  let y : ℚ := ((i : ℚ) + q - a) / b
  have hxy : x ≤ y := by unfold x y; gcongr; linarith
  have hc : (occurrences N b q a i : ℤ) = ⌊y⌋ - ⌊x⌋ := by
    rw [he, Int.Ioc_filter_modEq_card _ _ (show 0 < (b : ℤ) by positivity), Int.cast_add,
      Int.cast_natCast, Int.cast_natCast, max_eq_left (sub_nonneg.mpr (Int.floor_mono hxy))]
  have heq : (occurrences N b q a i : ℚ) = (⌊y⌋ : ℚ) - ⌊x⌋ := by exact_mod_cast hc
  have hd : y - x = (q : ℚ) / b := by unfold x y; ring
  have hrat : |(occurrences N b q a i : ℚ) - q / (b : ℚ)| ≤ 1 := by
    rw [heq, ← hd]
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one y, Int.floor_le x],
      by linarith [Int.lt_floor_add_one x, Int.floor_le y]⟩
  have hr : |(occurrences N b q a i : ℝ) - q / (b : ℝ)| ≤ 1 := by
    simpa using (Rat.cast_le (K := ℝ)).2 hrat
  rw [weight, ite_eq_left hl,
    show (occurrences N b q a i : ℝ) / q - 1 / (b : ℝ) =
      ((occurrences N b q a i : ℝ) - q / (b : ℝ)) / q by field_simp,
    abs_div, abs_of_pos (show 0 < (q : ℝ) by positivity)]
  exact div_le_div_of_nonneg_right hr (by positivity)

lemma weight_le_one (hb : 0 < b) (hq : 0 < q) (N : ℕ) (a i : ℤ) :
    |weight N b q a i| ≤ 1 := by
  have hcard : occurrences N b q a i ≤ q := by
    have he : #(Ioc i (i + q)) = q := by simp [Int.card_Ioc]
    refine le_trans (card_le_card ?_) he.le
    exact fun _ h ↦ mem_Ioc.mpr (mem_filter.mp h).2
  have hle : (occurrences N b q a i : ℝ) / q ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hcard)
  have hle' : (1 : ℝ) / b ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hb)
  have hpos : 0 ≤ (occurrences N b q a i : ℝ) / q := by positivity
  have hpos' : 0 ≤ (1 : ℝ) / b := by positivity
  unfold weight
  split <;> rw [abs_le] <;> constructor <;> linarith

lemma sum_weight_sq (hb : 0 < b) (hq : 0 < q) (hN : q ≤ N) (a : ℤ) :
    ∑ i ∈ Ioc (-(q : ℤ)) (N : ℤ), weight N b q a i ^ 2 ≤
      2 * (q : ℝ) + N / (q : ℝ)^2 := by
  let I := Ioc (0 : ℤ) ((N : ℤ) - q)
  let D := Ioc (-(q : ℤ)) (N : ℤ)
  have hi : I ⊆ D := by
    intro i h
    simp only [I, D, mem_Ioc] at *
    omega
  have hc : #(D \ I) = 2*q := by
    rw [card_sdiff_of_subset hi]
    simp only [I, D, Int.card_Ioc]; omega
  have hc' : #I ≤ N := by simp only [I, Int.card_Ioc]; omega
  rw [← sum_sdiff hi]
  apply add_le_add
  · calc
      _ ≤ ∑ _i ∈ D \ I, (1 : ℝ) := by
        refine sum_le_sum fun i _ ↦ ?_
        simpa using pow_le_pow_left₀ (abs_nonneg _) (weight_le_one hb hq N a i) 2
      _ = _ := by simp [hc]
  · calc
      _ ≤ ∑ _i ∈ I, (1/(q : ℝ))^2 := by
        refine sum_le_sum fun i hi' ↦ ?_
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          (weight_interior (a := a) hb hq hi') 2
      _ = (#I : ℝ) / (q : ℝ)^2 := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hc') (sq_nonneg _)

/-- Switching the two finite sums identifies all coefficients, including the
negative times and both ends of the sample. -/
lemma linear_eq_sum (N b q : ℕ) (a : ℤ) (f : ℤ → ℝ) :
    (1 / (q : ℝ)) * (∑ t ∈ times N b a, ∑ i ∈ Ico (t - q) t, f i) -
      (1 / (b : ℝ)) * (∑ i ∈ Ioc (0 : ℤ) N, f i) =
      ∑ i ∈ Ioc (-(q : ℤ)) N, weight N b q a i * f i := by
  let D := Ioc (-(q : ℤ)) (N : ℤ)
  have hs : ∑ t ∈ times N b a, ∑ i ∈ Ico (t - q) t, f i =
      ∑ i ∈ D, (occurrences N b q a i : ℝ) * f i := by
    calc
      _ = ∑ t ∈ times N b a, ∑ i ∈ D, if i < t ∧ t ≤ i + q then f i else 0 := by
        refine sum_congr rfl fun t ht ↦ ?_
        have h := mem_Icc.mp (mem_filter.mp ht).1
        rw [← sum_filter]
        have e : Ico (t - q) t = D.filter (fun i ↦ i < t ∧ t ≤ i + q) := by
          ext i
          simp only [D, mem_filter, mem_Ico, mem_Ioc]
          omega
        rw [e]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, occurrences]
  have hd : ∑ i ∈ Ioc (0 : ℤ) N, f i = ∑ i ∈ D, if 0 < i then f i else 0 := by
    rw [← sum_filter]
    have e : Ioc (0 : ℤ) N = D.filter (fun i ↦ 0 < i) := by
      ext i
      simp only [D, mem_filter, mem_Ioc]
      omega
    rw [e]
  rw [hs, hd, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold weight
  split <;> ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℤ → Ω → ℝ}

/-- Sufficient input conditions for the linear estimate. -/
structure Orthogonal (P : Measure Ω) (A : ℤ → Ω → ℝ) : Prop where
  lp : ∀ i, MemLp (A i) 2 P
  mean : ∀ i, (∫ ω, A i ω ∂P) = 0
  var : ∀ i, variance (A i) P = 1
  orth : ∀ i j, i ≠ j → covariance (A i) (A j) P = 0

lemma Orthogonal.isometry (ha : Orthogonal P A) (D : Finset ℤ) (w : ℤ → ℝ) :
    (∫ ω, (∑ i ∈ D, w i * A i ω)^2 ∂P) = ∑ i ∈ D, (w i)^2 := by
  have hp (i : ℤ) (_ : i ∈ D) : MemLp (fun ω ↦ w i * A i ω) 2 P :=
    (ha.lp i).const_smul (w i)
  have hm : (∫ ω, ∑ i ∈ D, w i * A i ω ∂P) = 0 := by
    rw [integral_finsetSum D (fun i hi ↦ (hp i hi).integrable one_le_two)]
    simp [integral_const_mul, ha.mean]
  rw [← variance_of_integral_eq_zero (memLp_finsetSum D hp).aemeasurable hm,
    variance_fun_sum' hp]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_eq_single_of_mem i hi]
  · rw [covariance_self (hp i hi).aemeasurable, variance_const_mul, ha.var, mul_one]
  · intro j _ hji
    rw [covariance_const_mul_left, covariance_const_mul_right, ha.orth i j hji.symm]
    ring

/-- The Section 4 boundary estimate, in the stronger squared form before
using subadditivity of the square root. The variables need only be orthogonal. -/
theorem linear_boundary (ha : Orthogonal P A)
    (hb : 0 < b) (hq : 0 < q) (hN : q ≤ N) (a : ℤ) :
    (∫ ω, ((1 / (q : ℝ)) * (∑ t ∈ times N b a, ∑ i ∈ Ico (t - q) t, A i ω) -
      (1 / (b : ℝ)) * (∑ i ∈ Ioc (0 : ℤ) N, A i ω))^2 ∂P) ≤
      2 * (q : ℝ) + N / (q : ℝ)^2 := by
  simp_rw [linear_eq_sum N b q a (fun i ↦ A i _)]
  rw [ha.isometry]
  exact sum_weight_sq hb hq hN a

end Interlaced
