module

public import Interlaced.Windows
public import Interlaced.CommonTerm
public import Mathlib.Analysis.PSeries

@[expose] public section

/-! # Uniform bounds for the dyadic series -/

open MeasureTheory ProbabilityTheory Finset
open scoped Real
noncomputable section
namespace Interlaced

/-- Zero-based scale indices. Lean index j denotes scale j+1. -/
def width (j : ℕ) : ℕ := 2^(j+1)
def height (j : ℕ) := ((j+1 : ℕ) : ℝ) ^ (1/4 : ℝ)
def coeff (j : ℕ) : ℝ := (1/8) * ((j+1 : ℕ) : ℝ)⁻¹
def base : ℝ := √2

lemma base_gt : 1 < base := by
  unfold base
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

lemma base_pos : 0 < base := lt_trans zero_lt_one base_gt
lemma width_pos (j : ℕ) : 0 < width j := by unfold width; positivity
lemma height_pos (j : ℕ) : 0 < height j := by unfold height; positivity
lemma coeff_pos (j : ℕ) : 0 < coeff j := by unfold coeff; positivity
lemma coeff_le (j : ℕ) : coeff j ≤ 1 := by
  unfold coeff
  have : 1 ≤ ((j + 1 : ℕ) : ℝ) := by simp
  nlinarith [inv_le_one_of_one_le₀ this]

lemma height_le (j : ℕ) : height j ≤ ((j+1 : ℕ) : ℝ) := by
  unfold height
  exact (Real.rpow_le_rpow_of_exponent_le (by simp) (by norm_num : (1/4:ℝ) ≤ 1)).trans
    (Real.rpow_one _).le

lemma height_le_width (j : ℕ) : height j ≤ (width j : ℝ) :=
  (height_le j).trans (by unfold width; exact_mod_cast (Nat.lt_two_pow_self (n := j+1)).le)

lemma root_pow (n : ℕ) : √((2:ℝ)^n) = base^n := by
  rw [← Real.sqrt_sq (show 0 ≤ base^n from pow_nonneg base_pos.le _)]
  rw [← pow_mul, mul_comm n, pow_mul, base, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma width_root (j : ℕ) : √(width j : ℝ) = base^(j+1) := by
  simp [width, root_pow]

lemma root_bounds {N : ℕ} (hN : 2 ≤ N) :
    base^(Nat.log 2 N) ≤ √(N : ℝ) ∧ √(N : ℝ) ≤ base^(Nat.log 2 N) * base := by
  rw [← pow_succ, ← root_pow, ← root_pow]
  exact ⟨Real.sqrt_le_sqrt (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)),
    Real.sqrt_le_sqrt (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le)⟩

lemma coeff_summable : Summable fun j ↦ coeff j / height j := by
  have he (j : ℕ) : coeff j / height j =
      (1/8 : ℝ) * ((((j+1 : ℕ) : ℝ) ^ (5/4 : ℝ))⁻¹) := by
    rw [coeff, height, show (5/4:ℝ) = 1 + 1/4 by norm_num,
      Real.rpow_add (by positivity), Real.rpow_one]
    ring
  simp_rw [he]
  exact ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ) < 5/4))).mul_left _

def scaleCost : ℝ := 4 * (∑' j, coeff j / height j) + 2 * base / (base - 1)

lemma scaleCost_nonneg : 0 ≤ scaleCost := by
  have h : 0 ≤ ∑' j, coeff j / height j :=
    tsum_nonneg (fun j ↦ div_nonneg (coeff_pos j).le (height_pos j).le)
  have := base_pos
  have : 0 < base - 1 := by linarith [base_gt]
  unfold scaleCost
  positivity

lemma scale_sum {N : ℕ} (hN : 2 ≤ N) :
    ∑ j ∈ range (Nat.log 2 N),
      coeff j * (4 * √(N : ℝ) / height j + 2 * √(width j : ℝ)) ≤
      scaleCost * √(N : ℝ) := by
  let J := Nat.log 2 N
  calc
    _ ≤ ∑ j ∈ range J,
        (coeff j / height j * (4 * √(N : ℝ)) + base^j * (2 * base)) := by
      refine sum_le_sum fun j _ ↦ ?_
      rw [mul_add, width_root, pow_succ]
      have hu := mul_le_mul_of_nonneg_right (coeff_le j)
        (show 0 ≤ 2 * (base^j * base) from by have := base_pos; positivity)
      simp only [div_eq_mul_inv]
      linarith only [hu]
    _ = (∑ j ∈ range J, coeff j / height j) * (4 * √(N : ℝ)) +
        ((base^J - 1) / (base - 1)) * (2 * base) := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, geom_sum_eq base_gt.ne']
    _ ≤ (∑' j, coeff j / height j) * (4 * √(N : ℝ)) +
        (√(N : ℝ) / (base - 1)) * (2 * base) := by
      have p := base_pos
      have h : 0 < base - 1 := sub_pos.mpr base_gt
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (coeff_summable.sum_le_tsum _ fun j _ ↦
          div_nonneg (coeff_pos j).le (height_pos j).le) (by positivity)
      · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          ((sub_le_self _ zero_le_one).trans (root_bounds hN).1) h.le) (by positivity)
    _ = _ := by unfold scaleCost; ring

variable {Ω : Type*} {A : ℤ → Ω → ℝ}

def site (A : ℤ → Ω → ℝ) (j : ℕ) (t : ℤ) (ω : Ω) : ℝ :=
  coeff j * ((√(width j : ℝ))⁻¹ * clip (height j) (avg A (width j) t ω))

def signal (A : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ := ∑' j, site A j t ω

lemma site_norm (j : ℕ) (t : ℤ) (ω : Ω) : ‖site A j t ω‖ ≤ base⁻¹ ^ j := by
  have hp := base_pos
  have hk := height_pos j
  have hc : coeff j * height j ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (height_le j) (coeff_pos j).le).trans
    rw [coeff, mul_assoc, inv_mul_cancel₀ (by positivity)]
    norm_num
  have hb (x : ℝ) : |clip (height j) x| ≤ height j := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  rw [site, width_root, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (coeff_pos j),
    abs_of_pos (by positivity : 0 < (base^(j+1))⁻¹)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb _) (by positivity))
    (coeff_pos j).le).trans ?_
  rw [mul_left_comm, inv_pow]
  exact (mul_le_of_le_one_right (by positivity) hc).trans
    (one_div_le_one_div_of_le (by positivity : 0 < base^j)
      (pow_le_pow_right₀ base_gt.le (Nat.le_succ j)) |>.trans_eq (one_div _)
      |>.trans' (one_div _).symm.le)

lemma geo : Summable fun j : ℕ ↦ base⁻¹ ^ j :=
  summable_geometric_of_lt_one (inv_nonneg.mpr base_pos.le) (inv_lt_one_of_one_lt₀ base_gt)

lemma site_series (A : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : Summable fun j ↦ site A j t ω :=
  geo.of_norm_bounded (fun j ↦ site_norm j t ω)

def tailCost := (∑' j : ℕ, base⁻¹ ^ j) * base

lemma tailCost_nonneg : 0 ≤ tailCost :=
  mul_nonneg (tsum_nonneg fun _ ↦ pow_nonneg (inv_nonneg.mpr base_pos.le) _) base_pos.le

lemma site_tail {N : ℕ} (hN : 2 ≤ N) (t : ℤ) (ω : Ω) :
    |signal A t ω - ∑ j ∈ range (Nat.log 2 N), site A j t ω| ≤ tailCost / √(N : ℝ) := by
  let J := Nat.log 2 N
  let B := ∑' j : ℕ, base⁻¹ ^ j
  have p := base_pos
  have b : 0 ≤ B := tsum_nonneg fun _ ↦ pow_nonneg (by positivity) _
  have hn := ((summable_nat_add_iff J).mpr (site_series A t ω)).norm
  rw [signal, ← (site_series A t ω).sum_add_tsum_nat_add J, add_sub_cancel_left,
    ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hn).trans ?_
  have g := (summable_nat_add_iff J).mpr geo
  refine (hn.tsum_le_tsum (fun j ↦ site_norm (j+J) t ω) g).trans ?_
  simp_rw [pow_add]
  rw [tsum_mul_right, le_div_iff₀ (by have : 0 < N := (by omega); positivity)]
  refine (mul_le_mul_of_nonneg_left (root_bounds hN).2
    (show 0 ≤ B * base⁻¹ ^ J from by positivity)).trans (le_of_eq ?_)
  change B * base⁻¹^J * (base^J * base) = B * base
  rw [inv_pow]
  field_simp

end Interlaced
