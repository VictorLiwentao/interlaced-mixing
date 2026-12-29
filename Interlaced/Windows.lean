module

public import Mathlib.Probability.Independence.Integration
public import Interlaced.Boundary

@[expose] public section

/-!
# Fourth moments and clipping in Section 4

Inducting by one fresh independent input gives the exact fourth moment.
For the clipping estimate we work with variances, so a separate symmetry
argument for each clipped window is unnecessary.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped Real
noncomputable section
namespace Interlaced

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : ℤ → Ω → ℝ}

structure Signs (P : Measure Ω) (A : ℤ → Ω → ℝ) : Prop where
  indep : iIndepFun A P
  meas : ∀ i, Measurable (A i)
  mean : ∀ i, (∫ ω, A i ω ∂P) = 0
  sq : ∀ i ω, A i ω ^ 2 = 1

variable [IsProbabilityMeasure P]

lemma Signs.lp (h : Signs P A) (i : ℤ) : MemLp (A i) 2 P :=
  (memLp_two_iff_integrable_sq (h.meas i).aestronglyMeasurable).mpr (by simp [h.sq])

lemma Signs.orthogonal (h : Signs P A) : Orthogonal P A where
  lp := h.lp
  mean := h.mean
  var i := by
    rw [variance_of_integral_eq_zero (h.lp i).aemeasurable (h.mean i)]
    simp [h.sq]
  orth i j hij := (h.indep.indepFun hij).covariance_eq_zero (h.lp i) (h.lp j)

def total (A : ℤ → Ω → ℝ) (D : Finset ℤ) (ω : Ω) : ℝ := ∑ i ∈ D, A i ω

lemma Signs.second (h : Signs P A) (D : Finset ℤ) :
    (∫ ω, total A D ω ^ 2 ∂P) = #D := by
  simpa [total] using h.orthogonal.isometry D (fun _ ↦ 1)

lemma Signs.total_power (h : Signs P A) (D : Finset ℤ) (p : ℕ) :
    Integrable (fun ω ↦ total A D ω ^ p) P := by
  have m : Measurable (total A D) := Finset.measurable_fun_sum _ fun i _ ↦ h.meas i
  apply (integrable_const ((#D : ℝ)^p)).mono' (m.pow_const p).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [norm_pow, Real.norm_eq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  have e (i : ℤ) : |A i ω| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, h.sq, Real.sqrt_one]
  exact (abs_sum_le_sum_abs _ _).trans (by simp [e])

lemma Signs.fourth (h : Signs P A) (D : Finset ℤ) :
    (∫ ω, total A D ω ^ 4 ∂P) = 3 * (#D : ℝ)^2 - 2 * #D := by
  induction D using Finset.induction_on with
  | empty => simp [total]
  | @insert i D hi ih =>
    let g : ℝ → ℝ := fun z ↦ 4*z^3 + 4*z
    have hi' : IndepFun (g ∘ total A D) (A i) P := by
      have he : total A D = ∑ j ∈ D, A j := by ext; simp [total]
      rw [he]
      exact (h.indep.indepFun_finsetSum_of_notMem h.meas hi).comp
        (show Measurable g by unfold g; fun_prop) measurable_id
    have ig : Integrable (g ∘ total A D) P := by
      simpa [g, Function.comp_def, Pi.add_def] using ((h.total_power D 3).const_mul 4).add
        ((h.total_power D 1).const_mul 4)
    have ia := (h.lp i).integrable one_le_two
    have zero := hi'.integral_mul_eq_mul_integral ig.aestronglyMeasurable ia.aestronglyMeasurable
    rw [h.mean, mul_zero] at zero
    have eq (ω : Ω) : total A (insert i D) ω ^ 4 =
        total A D ω ^ 4 + 6 * (total A D ω)^2 + 1 + ((g ∘ total A D) * A i) ω := by
      rw [show total A (insert i D) ω = A i ω + total A D ω from sum_insert hi]
      simp only [Pi.mul_apply, Function.comp_apply, g]
      linear_combination (A i ω ^ 2 + 4 * A i ω * total A D ω + 6 * (total A D ω)^2 + 1) *
        h.sq i ω
    simp_rw [eq]
    have ii : Integrable (fun ω ↦ total A D ω ^ 4 + 6 * total A D ω ^ 2) P :=
       (h.total_power D 4).add ((h.total_power D 2).const_mul 6)
    have ij : Integrable (fun ω ↦ total A D ω ^ 4 + 6 * total A D ω ^ 2 + 1) P :=
      ii.add (integrable_const 1)
    rw [integral_add ij (hi'.integrable_mul ig ia), zero,
      integral_add ii (integrable_const 1), integral_add (h.total_power D 4)
        ((h.total_power D 2).const_mul 6), ih, integral_const_mul, h.second, card_insert_of_notMem hi]
    simp
    ring

def win (q : ℕ) (t : ℤ) := Ico (t - (q : ℤ)) t
def avg (A : ℤ → Ω → ℝ) (q : ℕ) (t : ℤ) (ω : Ω) :=
  (√(q : ℝ))⁻¹ * total A (win q t) ω
def clip (K x : ℝ) := max (-K) (min x K)
def err (A : ℤ → Ω → ℝ) (q : ℕ) (K : ℝ) (t : ℤ) (ω : Ω) :=
  clip K (avg A q t ω) - avg A q t ω

variable {q : ℕ} {K : ℝ}

lemma clip_sq (hk : 0 ≤ K) (x : ℝ) : clip K x ^ 2 ≤ x ^ 2 := by
  unfold clip
  rcases le_total x K with h|h
  · rw [min_eq_left h]
    rcases le_total (-K) x with h'|h'
    · rw [max_eq_right h']
    · rw [max_eq_left h']; nlinarith
  · rw [min_eq_right h, max_eq_right (by linarith)]; nlinarith

lemma err_sq (hk : 0 < K) (x : ℝ) : (clip K x - x) ^ 2 ≤ x ^ 4 / K ^ 2 := by
  rw [le_div_iff₀ (by positivity), show x^4 = x^2*x^2 by ring]
  unfold clip
  rcases le_total x K with h|h
  · rw [min_eq_left h]
    rcases le_total (-K) x with h'|h'
    · rw [max_eq_right h', sub_self]; simp [mul_self_nonneg]
    · rw [max_eq_left h']
      exact mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg _) (sq_nonneg _)
  · rw [min_eq_right h, max_eq_right (by linarith)]
    exact mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg _) (sq_nonneg _)

omit [IsProbabilityMeasure P] in
lemma Signs.avg_meas (h : Signs P A) (q : ℕ) (t : ℤ) : Measurable (avg A q t) :=
  measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ ↦ h.meas i))

lemma Signs.avg_lp (h : Signs P A) (q : ℕ) (t : ℤ) : MemLp (avg A q t) 2 P :=
  (memLp_finsetSum (win q t) (fun i _ ↦ h.lp i)).const_smul (√(q : ℝ))⁻¹

lemma Signs.clip_lp (h : Signs P A) (hk : 0 ≤ K) (q : ℕ) (t : ℤ) :
    MemLp (fun ω ↦ clip K (avg A q t ω)) 2 P := by
  have m := h.avg_meas q t
  refine (h.avg_lp q t).mono (by unfold clip; fun_prop) (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa [Real.norm_eq_abs, sq_abs] using
    (show |clip K (avg A q t ω)| ≤ |avg A q t ω| from le_of_sq_le_sq
      (by rw [sq_abs, sq_abs]; exact clip_sq hk _) (abs_nonneg _))

lemma Signs.err_lp (h : Signs P A) (hk : 0 ≤ K) (q : ℕ) (t : ℤ) :
    MemLp (err A q K t) 2 P :=
  (h.clip_lp hk q t).sub (h.avg_lp q t)

@[simp] lemma card_win (q : ℕ) (t : ℤ) : #(win q t) = q := by
  simp [win, Int.card_Ico]

lemma Signs.avg_second (h : Signs P A) (hq : 0 < q) (t : ℤ) :
    (∫ ω, avg A q t ω ^ 2 ∂P) = 1 := by
  simp only [avg, mul_pow, integral_const_mul, h.second, card_win]
  rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

lemma Signs.err_var (h : Signs P A) (hq : 0 < q) (hk : 0 < K) (t : ℤ) :
    variance (err A q K t) P ≤ 3 / K^2 := by
  have hf : Integrable (fun ω ↦ avg A q t ω ^ 4) P := by
    simp only [avg, mul_pow]
    exact (h.total_power _ 4).const_mul _
  have bound : (∫ ω, avg A q t ω ^ 4 ∂P) ≤ 3 := by
    simp only [avg, mul_pow, integral_const_mul, h.fourth, card_win]
    rw [inv_pow, show (√(q : ℝ))^4 = (q : ℝ)^2 by
      rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)]]
    field_simp
    linarith
  have hp := h.err_lp hk.le q t
  refine (variance_le_expectation_sq hp.aestronglyMeasurable).trans ?_
  refine (integral_mono hp.integrable_sq (hf.div_const (K^2)) (fun ω ↦ err_sq hk _)).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right bound (sq_nonneg _)

omit [IsProbabilityMeasure P] in
lemma Signs.err_indep (h : Signs P A) (K : ℝ) {s t : ℤ} (hst : (q : ℤ) ≤ |s-t|) :
    IndepFun (err A q K s) (err A q K t) P := by
  have hd : Disjoint (win q s) (win q t) := by
    rw [disjoint_left]
    intro i hi hj
    simp only [win, mem_Ico] at hi hj
    rw [le_abs] at hst
    omega
  let f : ℝ → ℝ := fun z ↦ clip K ((√(q : ℝ))⁻¹ * z) - (√(q : ℝ))⁻¹ * z
  have hf (D : Finset ℤ) : Measurable (fun y : D → ℝ ↦ f (∑ i, y i)) := by
    unfold f clip
    fun_prop
  have e := (h.indep.indepFun_finset _ _ hd h.meas).comp (hf _) (hf _)
  have eq (u : ℤ) :
      ((fun y : win q u → ℝ ↦ f (∑ i, y i)) ∘ (fun ω i ↦ A i.val ω)) = err A q K u := by
    ext ω
    change f (∑ i ∈ (win q u).attach, A i.val ω) = f (∑ i ∈ win q u, A i ω)
    rw [sum_attach (win q u) (fun i ↦ A i ω)]
  rwa [eq, eq] at e

/-- Only a band of width 2q can contribute to the covariance sum. -/
theorem clipping_variance (h : Signs P A) (hq : 0 < q) (hk : 0 < K) (D : Finset ℤ) :
    variance (fun ω ↦ (√(q : ℝ))⁻¹ * ∑ t ∈ D, err A q K t ω) P ≤
      6 * #D / K^2 := by
  have hp := h.err_lp hk.le q
  have hr (s : ℤ) : ∑ t ∈ D, covariance (err A q K s) (err A q K t) P ≤
      (2 * (q : ℝ)) * (3/K^2) := by
    let I := Ioc (s - q) (s + q)
    have hi : #(D ∩ I) ≤ 2*q := by
      refine (card_le_card inter_subset_right).trans ?_
      rw [Int.card_Ioc]; omega
    have he : ∑ t ∈ D ∩ I, covariance (err A q K s) (err A q K t) P =
        ∑ t ∈ D, covariance (err A q K s) (err A q K t) P := by
      refine sum_subset inter_subset_left fun t ht hn ↦ ?_
      have hh : (q : ℤ) ≤ |s-t| := by
        simp only [mem_inter, ht, true_and, I, mem_Ioc] at hn
        rw [le_abs]; omega
      exact (h.err_indep K hh).covariance_eq_zero (hp _) (hp _)
    rw [← he]
    calc
      _ ≤ ∑ _t ∈ D ∩ I, (3/K^2) := by
        refine sum_le_sum fun t _ ↦ ?_
        have x := variance_nonneg (err A q K s - err A q K t) P
        rw [variance_sub (hp s) (hp t)] at x
        linarith [h.err_var hq hk s, h.err_var hq hk t]
      _ = (#(D ∩ I) : ℝ) * (3/K^2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
  rw [variance_const_mul, variance_fun_sum' (fun t _ ↦ hp t), inv_pow, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := D) fun t _ ↦ hr t)
    (by positivity : 0 ≤ (q : ℝ)⁻¹)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  apply le_of_eq
  field_simp
  ring

end Interlaced
