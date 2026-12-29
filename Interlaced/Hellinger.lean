module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

/-!
# Comparing the laws on one side of a cut

Finite sign strings are functions into `Bool`, where `true` encodes +1.
The empty index set is allowed. All event discrepancies use the supremum
convention for total variation (without an extra factor of two).
-/

open Finset MeasureTheory

noncomputable section
namespace Interlaced.Cut

section FiniteLaws

variable {α : Type*} [Fintype α]

/-- Event probability under the mass function `p`. -/
def event (p : α → ℝ) (B : Set α) : ℝ := ∑ x, B.indicator p x

/-- Supremum over all events. -/
def tv (p q : α → ℝ) : ℝ := ⨆ B : Set α, |event p B - event q B|

def affinity (p q : α → ℝ) : ℝ := ∑ x, √(p x) * √(q x)

lemma hellinger_identity {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (sp : ∑ x, p x = 1) (sq : ∑ x, q x = 1) :
    ∑ x, (√(p x) - √(q x)) ^ 2 = 2 * (1 - affinity p q) := by
  simp_rw [sub_sq, Real.sq_sqrt (hp _), Real.sq_sqrt (hq _), mul_assoc]
  rw [sum_add_distrib, sum_sub_distrib, sp, sq, ← mul_sum]
  unfold affinity
  ring

/-- Cauchy–Schwarz with a signed indicator. Centering at one half accounts
for the factor of two without needing to select an extremizing event. -/
lemma event_sq_le_hellinger {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (sp : ∑ x, p x = 1) (sq : ∑ x, q x = 1) (B : Set α) :
    (event p B - event q B) ^ 2 ≤ 2 * (1 - affinity p q) := by
  classical
  let f x := √(p x) - √(q x)
  let g x := (if x ∈ B then (1 : ℝ) else -1) * (√(p x) + √(q x))
  have hfg : ∑ x, f x * g x = 2 * (event p B - event q B) := by
    calc
      _ = ∑ x, (2 * (B.indicator p x - B.indicator q x) - (p x - q x)) := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ B <;> simp [f, g, hx] <;>
          nlinarith only [Real.sq_sqrt (hp x), Real.sq_sqrt (hq x)]
      _ = _ := by simp [event, sum_sub_distrib, ← mul_sum, sp, sq]
  have hg : ∑ x, g x ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ x, (2 * (p x + q x)) := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ B <;> simp [g, hx] <;>
          nlinarith only [Real.sq_sqrt (hp x), Real.sq_sqrt (hq x),
            sq_nonneg (√(p x) - √(q x))]
      _ = _ := by rw [← mul_sum, sum_add_distrib, sp, sq]; norm_num
  have cs := (sum_mul_sq_le_sq_mul_sq univ f g).trans
    (mul_le_mul_of_nonneg_left hg (sum_nonneg fun _ _ => sq_nonneg _))
  rw [hfg] at cs
  rw [← hellinger_identity hp hq sp sq]
  change _ ≤ ∑ x, f x ^ 2
  nlinarith only [cs]

end FiniteLaws

/-- Masses of the two signs for a prescribed mean. -/
def signMass (m : ℝ) (x : Bool) : ℝ :=
  if x then (1 + m) / 2 else (1 - m) / 2

lemma signMass_sum (m : ℝ) : ∑ x, signMass m x = 1 := by
  rw [Fintype.sum_bool]
  simp [signMass]
  ring

lemma signMass_lower {m : ℝ} (hm : |m| ≤ 1 / 2) (x : Bool) :
    1 / 4 ≤ signMass m x := by
  obtain ⟨lo, hi⟩ := abs_le.mp hm
  cases x <;> simp [signMass] <;> linarith

lemma signMass_nonneg {m : ℝ} (hm : |m| ≤ 1 / 2) (x : Bool) :
    0 ≤ signMass m x := le_trans (by norm_num) (signMass_lower hm x)

lemma sqrt_diff_sq {p q : ℝ} (hp : 1 / 4 ≤ p) (hq : 1 / 4 ≤ q) :
    (√p - √q) ^ 2 ≤ (p - q) ^ 2 := by
  have hp' : 0 ≤ p := by linarith
  have hq' : 0 ≤ q := by linarith
  have h1 : 1 / 2 ≤ √p := (Real.le_sqrt (by norm_num) hp').mpr (by linarith)
  have h2 : 1 / 2 ≤ √q := (Real.le_sqrt (by norm_num) hq').mpr (by linarith)
  have hid : (√p - √q) * (√p + √q) = p - q := by
    nlinarith [Real.sq_sqrt hp', Real.sq_sqrt hq']
  rw [← hid, mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)

lemma single_site {m n : ℝ} (hm : |m| ≤ 1 / 2) (hn : |n| ≤ 1 / 2) :
    2 * (1 - affinity (signMass m) (signMass n)) ≤ (1 / 2) * (m - n) ^ 2 := by
  rw [← hellinger_identity (signMass_nonneg hm) (signMass_nonneg hn)
    (signMass_sum m) (signMass_sum n)]
  calc
    _ ≤ ∑ x, (signMass m x - signMass n x) ^ 2 :=
      sum_le_sum fun x _ => sqrt_diff_sq (signMass_lower hm x) (signMass_lower hn x)
    _ = _ := by rw [Fintype.sum_bool]; simp [signMass]; ring

variable {D : Type*}

lemma affinity_subadditive (s : Finset D) (a : D → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1) :
    1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have hb : ∏ j ∈ s, a j ≤ 1 :=
      prod_le_one₀ (fun j _ => ha j) (fun j _ => ha' j)
    nlinarith [ha' i]

lemma sqrt_prod (s : Finset D) (f : D → ℝ) (hf : ∀ i, 0 ≤ f i) :
    √(∏ i ∈ s, f i) = ∏ i ∈ s, √(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi, prod_insert hi, Real.sqrt_mul (hf i), ih]

variable [Fintype D] [DecidableEq D]

/-- Independent sign law with means `m`. -/
def productMass (m : D → ℝ) (x : D → Bool) : ℝ := ∏ i, signMass (m i) (x i)

lemma productMass_sum (m : D → ℝ) : ∑ x, productMass m x = 1 := by
  rw [show (∑ x, productMass m x) = ∏ i, ∑ b, signMass (m i) b from
    (Fintype.prod_sum (κ := fun _ => Bool) (fun i b => signMass (m i) b)).symm]
  simp only [signMass_sum, prod_const_one]

omit [DecidableEq D] in
lemma productMass_nonneg {m : D → ℝ} (hm : ∀ i, |m i| ≤ 1 / 2) (x : D → Bool) :
    0 ≤ productMass m x := prod_nonneg fun i _ => signMass_nonneg (hm i) (x i)

lemma product_affinity {m n : D → ℝ} (hm : ∀ i, |m i| ≤ 1 / 2)
    (hn : ∀ i, |n i| ≤ 1 / 2) :
    affinity (productMass m) (productMass n) =
      ∏ i, affinity (signMass (m i)) (signMass (n i)) := by
  unfold affinity productMass
  rw [Fintype.prod_sum (κ := fun _ => Bool)]
  refine sum_congr rfl fun x _ => ?_
  rw [sqrt_prod _ _ (fun i => signMass_nonneg (hm i) (x i)),
    sqrt_prod _ _ (fun i => signMass_nonneg (hn i) (x i)), prod_mul_distrib]

/-- Lemma 3.2, eventwise form. -/
theorem product_event_sq_le {m n : D → ℝ} (hm : ∀ i, |m i| ≤ 1 / 2)
    (hn : ∀ i, |n i| ≤ 1 / 2) (B : Set (D → Bool)) :
    (event (productMass m) B - event (productMass n) B) ^ 2 ≤
      (1 / 2) * ∑ i, (m i - n i) ^ 2 := by
  refine (event_sq_le_hellinger (productMass_nonneg hm) (productMass_nonneg hn)
    (productMass_sum m) (productMass_sum n) B).trans ?_
  rw [product_affinity hm hn]
  let a i := affinity (signMass (m i)) (signMass (n i))
  have ha : ∀ i, 0 ≤ a i := fun _ => sum_nonneg fun _ _ => by positivity
  have ha' : ∀ i, a i ≤ 1 := by
    intro i
    have h : 0 ≤ 2 * (1 - a i) := by
      unfold a
      rw [← hellinger_identity (signMass_nonneg (hm i)) (signMass_nonneg (hn i))
        (signMass_sum _) (signMass_sum _)]
      exact sum_nonneg fun _ _ => sq_nonneg _
    linarith
  refine (mul_le_mul_of_nonneg_left (affinity_subadditive univ a ha ha')
    (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun i _ => single_site (hm i) (hn i)

/-- Lemma 3.2, total variation in the supremum convention. -/
theorem product_tv_sq_le {m n : D → ℝ} (hm : ∀ i, |m i| ≤ 1 / 2)
    (hn : ∀ i, |n i| ≤ 1 / 2) :
    tv (productMass m) (productMass n) ^ 2 ≤ (1 / 2) * ∑ i, (m i - n i) ^ 2 := by
  let r := (1 / 2 : ℝ) * ∑ i, (m i - n i) ^ 2
  have h : tv (productMass m) (productMass n) ≤ √r := by
    apply ciSup_le
    intro B
    rw [Real.le_sqrt (abs_nonneg _) (by unfold r; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)), sq_abs]
    exact product_event_sq_le hm hn B
  have h0 : 0 ≤ tv (productMass m) (productMass n) :=
    Real.iSup_nonneg fun _ => abs_nonneg _
  exact (Real.le_sqrt h0 (by unfold r; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _) : 0 ≤ r)).mp h

section Uniforms

/-- The uniform probability measure on the unit interval, on the real line. -/
def unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure unitLaw where
  measure_univ := by simp [unitLaw, Real.volume_Icc]

def threshold (m u : ℝ) : Bool := if u ≤ (1 + m) / 2 then true else false

lemma measurable_threshold (m : ℝ) : Measurable (threshold m) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma threshold_mass {m : ℝ} (hm : |m| ≤ 1 / 2) (b : Bool) :
    (unitLaw.map (threshold m)).real {b} = signMass m b := by
  have hi := abs_le.mp hm
  have hp : 0 ≤ (1 + m) / 2 := by linarith
  have hq : (1 + m) / 2 ≤ 1 := by linarith
  have hT : (unitLaw.map (threshold m)).real {true} = (1 + m) / 2 := by
    have pre : threshold m ⁻¹' {true} = Set.Iic ((1 + m) / 2) := by
      ext u
      simp [threshold]
    have inter : Set.Iic ((1 + m) / 2) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 ((1 + m) / 2) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hq⟩⟩
    rw [measureReal_def, Measure.map_apply (measurable_threshold m) (measurableSet_singleton _),
      pre, unitLaw, Measure.restrict_apply measurableSet_Iic, inter, Real.volume_Icc,
      sub_zero, ENNReal.toReal_ofReal hp]
  cases b
  · have heq : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
    rw [heq, probReal_compl_eq_one_sub (measurableSet_singleton _), hT]
    simp [signMass]
    ring
  · exact hT

variable {T : Type*}

/-- Fresh independent uniforms for the output times. -/
def fresh (T : Type*) : Measure (T → ℝ) := Measure.infinitePi fun _ => unitLaw

instance : IsProbabilityMeasure (fresh T) := by unfold fresh; infer_instance

def readout (m u : T → ℝ) (i : T) := threshold (m i) (u i)

lemma measurable_readout (m : T → ℝ) : Measurable (readout m) :=
  measurable_pi_iff.mpr fun i => (measurable_threshold _).comp (measurable_pi_apply i)

/-- At fixed means the law on a finite cylinder is the explicit product mass. -/
lemma cylinder_probability [DecidableEq T] {m : T → ℝ} (hm : ∀ i, |m i| ≤ 1 / 2)
    (s : Finset T) {S : Set (s → Bool)} (hS : MeasurableSet S) :
    ((fresh T).map (readout m)).real (cylinder s S) =
      event (productMass fun i : s => m i) S := by
  let ν i := unitLaw.map (threshold (m i))
  have heq : (fresh T).map (readout m) = Measure.infinitePi ν :=
    Measure.infinitePi_map_pi (fun _ => unitLaw) (fun i => measurable_threshold (m i))
  rw [heq, measureReal_def, Measure.infinitePi_cylinder _ hS]
  change (Measure.pi (fun i : s => ν i)).real S = _
  rw [← integral_indicator_one hS, integral_fintype]
  swap
  · exact (integrable_const (1 : ℝ)).indicator hS
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply,
      smul_eq_mul, mul_one, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact prod_congr rfl fun i _ => threshold_mass (hm i) (x i)
  · simp [hx]

end Uniforms

section Extension

open scoped symmDiff

variable {T : Type*} {b : ℝ}

/-- Approximate a future event by a single cylinder in the sum of the two laws. -/
theorem cylinder_extension {P Q : Measure (T → Bool)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ (s : Finset T) (S : Set (s → Bool)), MeasurableSet S →
      |P.real (cylinder s S) - Q.real (cylinder s S)| ≤ b)
    {B : Set (T → Bool)} (hB : MeasurableSet B) :
    |P.real B - Q.real B| ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have dense := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (P + Q)
    (isSetAlgebra_measurableCylinders (α := fun _ : T => Bool))
    generateFrom_measurableCylinders.symm
  obtain ⟨C, hC, happrox⟩ := dense.approx B hB (measure_ne_top _ _) ε hε
  have hm := dense.measurable C hC
  have hC' : |P.real C - Q.real C| ≤ b := by
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).mp hC
    exact h s S hS
  have hsmall : P.real (B ∆ C) + Q.real (B ∆ C) < ε := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add
      (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_lt_of_lt_ofReal happrox
  have hp := abs_measureReal_sub_le_measureReal_symmDiff
    (hB.nullMeasurableSet (μ := P)) hm.nullMeasurableSet
  have hq := abs_measureReal_sub_le_measureReal_symmDiff
    (hB.nullMeasurableSet (μ := Q)) hm.nullMeasurableSet
  rw [abs_le] at hp hq hC' ⊢
  constructor <;> linarith

/-- Common fresh-uniform law, arbitrary future event. The energy hypothesis need
only hold over finite subsets of output times. -/
theorem readout_comparison {m n : T → ℝ} (hm : ∀ i, |m i| ≤ 1 / 2)
    (hn : ∀ i, |n i| ≤ 1 / 2) (hb : 0 ≤ b)
    (energy : ∀ s : Finset T, (1 / 2) * ∑ i ∈ s, (m i - n i) ^ 2 ≤ b ^ 2)
    {B : Set (T → Bool)} (hB : MeasurableSet B) :
    |(fresh T).real (readout m ⁻¹' B) - (fresh T).real (readout n ⁻¹' B)| ≤ b := by
  classical
  rw [measureReal_def, measureReal_def, ← Measure.map_apply (measurable_readout m) hB,
    ← Measure.map_apply (measurable_readout n) hB]
  refine cylinder_extension (P := (fresh T).map (readout m))
    (Q := (fresh T).map (readout n)) ?_ hB
  intro s S hS
  rw [cylinder_probability hm s hS, cylinder_probability hn s hS]
  have h := product_event_sq_le (fun i : s => hm i) (fun i : s => hn i) S
  have h' := energy s
  rw [← Finset.sum_attach] at h'
  exact le_of_sq_le_sq (by rw [sq_abs]; exact h.trans h') hb

end Extension

section Mixtures

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {b : ℝ}

lemma section_integral [IsFiniteMeasure μ] [IsFiniteMeasure ν] {E : Set (α × β)}
    (hE : MeasurableSet E) :
    Integrable (fun x => ν.real (Prod.mk x ⁻¹' E)) μ ∧
      (μ.prod ν).real E = ∫ x, ν.real (Prod.mk x ⁻¹' E) ∂μ := by
  have hint : Integrable (E.indicator (1 : α × β → ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hE
  have h : (fun x => ν.real (Prod.mk x ⁻¹' E)) =
      fun x => ∫ y, E.indicator (1 : α × β → ℝ) (x, y) ∂ν := by
    funext x
    rw [← integral_indicator_one (hE.preimage measurable_prodMk_left)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ =>
      Set.indicator_comp_right (Prod.mk x) (g := (1 : α × β → ℝ)))
  rw [h, ← integral_indicator_one hE, integral_prod _ hint]
  exact ⟨hint.integral_prod_left, rfl⟩

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma integral_difference {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ x, |f x - g x| ≤ b) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ b := by
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  have h' : ∀ᵐ x ∂μ, ‖f x - g x‖ ≤ b :=
    Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const h'

/-- The conditional probability on a positive-probability past event is a
normalized restricted integral. A common bound on all pairs of sections
survives conditioning, with no dependence on the event's probability. -/
theorem condition_on_past {E : Set (α × β)} (hE : MeasurableSet E)
    (osc : ∀ x y, |ν.real (Prod.mk x ⁻¹' E) - ν.real (Prod.mk y ⁻¹' E)| ≤ b)
    {A : Set α} (hA : MeasurableSet A) (hpos : 0 < μ.real A) :
    |(μ.prod ν).real (E ∩ (A ×ˢ Set.univ)) / μ.real A - (μ.prod ν).real E| ≤ b := by
  let Q x := ν.real (Prod.mk x ⁻¹' E)
  obtain ⟨hint, hun⟩ := section_integral (μ := μ) (ν := ν) hE
  have hcond : (μ.prod ν).real (E ∩ (A ×ˢ Set.univ)) = ∫ x in A, Q x ∂μ := by
    rw [← (section_integral (μ := μ.restrict A) (ν := ν) hE).2,
      Measure.restrict_prod_eq_prod_univ, measureReal_def, measureReal_def,
      Measure.restrict_apply' (hA.prod MeasurableSet.univ)]
  have hQ : ∀ x, |Q x - (∫ y, Q y ∂μ)| ≤ b := by
    intro x
    simpa only [integral_const, probReal_univ, one_smul] using
      (integral_difference (integrable_const (Q x)) hint (osc x))
  rw [hcond, hun, div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  let c := ∫ y, Q y ∂μ
  have hs := norm_setIntegral_le_of_norm_le_const (f := fun x => Q x - c)
    (measure_lt_top μ A) (C := b) (fun x _ => by rw [Real.norm_eq_abs]; exact hQ x)
  rw [integral_sub hint.integrableOn (integrable_const c), setIntegral_const,
    smul_eq_mul, Real.norm_eq_abs] at hs
  exact hs

variable {T : Type*}

/-- The first coordinate contains all past inputs, the second contains common
future hidden inputs and the third supplies independent uniform noise. -/
def output (m : α → β → T → ℝ) (ω : α × β × (T → ℝ)) : T → Bool :=
  readout (m ω.1 ω.2.1) ω.2.2

lemma measurable_output {m : α → β → T → ℝ}
    (hm : ∀ i, Measurable fun x : α × β => m x.1 x.2 i) :
    Measurable (output m) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have hm' : Measurable fun x : α × β × (T → ℝ) => m x.1 x.2.1 i :=
    (hm i).comp (measurable_fst.prodMk measurable_snd.fst)
  have hu : Measurable fun x : α × β × (T → ℝ) => x.2.2 i :=
    (measurable_pi_apply i).comp measurable_snd.snd
  exact Measurable.ite (measurableSet_le hu
    ((measurable_const.add hm').div_const 2)) measurable_const measurable_const

/-- Proposition 3.3, uniform transfer at one cut. The deterministic input is
a finite-subset version of the energy bound from Lemma 3.1. -/
theorem readout_mixing {m : α → β → T → ℝ}
    (hmeas : ∀ i, Measurable fun x : α × β => m x.1 x.2 i)
    (hm : ∀ a u i, |m a u i| ≤ 1 / 2) (hb : 0 ≤ b)
    (energy : ∀ a a' u (s : Finset T),
      (1 / 2) * ∑ i ∈ s, (m a u i - m a' u i) ^ 2 ≤ b ^ 2)
    {A : Set α} (hA : MeasurableSet A) (hpos : 0 < μ.real A)
    {B : Set (T → Bool)} (hB : MeasurableSet B) :
    let P := μ.prod (ν.prod (fresh T))
    let E := output m ⁻¹' B
    |P.real (E ∩ (A ×ˢ Set.univ)) / μ.real A - P.real E| ≤ b := by
  have hE := hB.preimage (measurable_output hmeas)
  refine condition_on_past (ν := ν.prod (fresh T)) hE ?_ hA hpos
  intro a a'
  obtain ⟨ha, h⟩ := section_integral (μ := ν) (ν := fresh T)
    (hE.preimage (measurable_prodMk_left (x := a)))
  obtain ⟨ha', h'⟩ := section_integral (μ := ν) (ν := fresh T)
    (hE.preimage (measurable_prodMk_left (x := a')))
  rw [h, h']
  exact integral_difference ha ha' fun u =>
    readout_comparison (hm a u) (hm a' u) hb (energy a a' u) hB

/-- Forward coefficient at a fixed cut. This permits conditioning on *all*
past inputs, including the hidden ones. -/
def cutPhi (μ : Measure α) (ν : Measure β) (m : α → β → T → ℝ) : ℝ :=
  let P := μ.prod (ν.prod (fresh T))
  sSup {r | ∃ (A : Set α) (B : Set (T → Bool)), MeasurableSet A ∧ 0 < μ.real A ∧
    MeasurableSet B ∧
    r = |P.real ((output m ⁻¹' B) ∩ (A ×ˢ Set.univ)) / μ.real A - P.real (output m ⁻¹' B)|}

theorem cutPhi_le {m : α → β → T → ℝ}
    (hmeas : ∀ i, Measurable fun x : α × β => m x.1 x.2 i)
    (hm : ∀ a u i, |m a u i| ≤ 1 / 2) (hb : 0 ≤ b)
    (energy : ∀ a a' u (s : Finset T),
      (1 / 2) * ∑ i ∈ s, (m a u i - m a' u i) ^ 2 ≤ b ^ 2) :
    cutPhi μ ν m ≤ b := by
  refine Real.sSup_le ?_ hb
  rintro _ ⟨A, B, hA, hpos, hB, rfl⟩
  exact readout_mixing hmeas hm hb energy hA hpos hB

/-- Logarithmic rate at one cut, assuming the deterministic estimate of
Lemma 3.1. The index type `T` enumerates the future starting at gap `n`. -/
theorem cutPhi_log {m : α → β → T → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hmeas : ∀ i, Measurable fun x : α × β => m x.1 x.2 i)
    (hm : ∀ a u i, |m a u i| ≤ 1 / 2)
    {C : ℝ} (hC : 0 ≤ C)
    (energy : ∀ a a' u (s : Finset T),
      ∑ i ∈ s, (m a u i - m a' u i) ^ 2 ≤ C * Real.log n ^ (-(1 / 2) : ℝ)) :
    cutPhi μ ν m ≤ √(C / 2) * Real.log n ^ (-(1 / 4) : ℝ) := by
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  refine cutPhi_le hmeas hm (by positivity) ?_
  intro a a' u s
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hl]
  norm_num
  linarith [energy a a' u s]

end Mixtures

/-- Ratio between consecutive dyadic normalizations. -/
def ratio : ℝ := (√2)⁻¹

lemma ratio_pos : 0 < ratio := by unfold ratio; positivity

lemma ratio_le : ratio ≤ 3 / 4 := by
  rw [ratio, inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

lemma ratio_lt : ratio < 1 := lt_of_le_of_lt ratio_le (by norm_num)

lemma geometric_sum_le : (∑' i : ℕ, ratio ^ i) ≤ 4 := by
  rw [tsum_geometric_of_lt_one ratio_pos.le ratio_lt,
    inv_le_iff_one_le_mul₀ (sub_pos.mpr ratio_lt)]
  linarith [ratio_le]

/-- Deterministic clipping envelope at scale `j`. Scale zero contributes zero. -/
def envelope (j : ℕ) := (j : ℝ) ^ (-(3 / 4) : ℝ) * ratio ^ j

lemma envelope_nonneg (j : ℕ) : 0 ≤ envelope j := by
  have := ratio_pos
  unfold envelope
  positivity

lemma envelope_le (j : ℕ) : envelope j ≤ ratio ^ j := by
  have hr := ratio_pos
  rcases j.eq_zero_or_pos with rfl | hj
  · norm_num [envelope, Real.zero_rpow]
  apply mul_le_of_le_one_left (by positivity)
  simpa using Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1)
    (show (1 : ℝ) ≤ j by exact_mod_cast hj) (by norm_num : -(3 / 4 : ℝ) ≤ 0)

lemma envelope_tail {k : ℕ} (hk : 0 < k) (i : ℕ) :
    envelope (i + k) ≤ envelope k * ratio ^ i := by
  have hr := ratio_pos
  rw [envelope, envelope, pow_add, mul_comm (ratio ^ i), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) i]

lemma sum_envelope {f : ℕ → ℝ} (hf : ∀ j, |f j| ≤ envelope j) :
    Summable f ∧ |∑' j, f j| ≤ 4 := by
  have h := summable_geometric_of_lt_one ratio_pos.le ratio_lt
  have hle : ∀ j, ‖f j‖ ≤ ratio ^ j :=
    fun j => by rw [Real.norm_eq_abs]; exact (hf j).trans (envelope_le _)
  have hs := h.of_norm_bounded hle
  rw [← Real.norm_eq_abs]
  exact ⟨hs, (norm_tsum_le_tsum_norm hs.norm).trans
    ((hs.norm.tsum_le_tsum hle h).trans geometric_sum_le)⟩

lemma tail_change {f g : ℕ → ℝ} (hf : ∀ j, |f j| ≤ envelope j)
    (hg : ∀ j, |g j| ≤ envelope j) {k : ℕ} (hk : 0 < k)
    (heq : ∀ j < k, f j = g j) :
    |(∑' j, f j) - ∑' j, g j| ≤ 8 * envelope k := by
  have hsum := ((sum_envelope hf).1.sub (sum_envelope hg).1)
  rw [← (sum_envelope hf).1.tsum_sub (sum_envelope hg).1,
    ← hsum.sum_add_tsum_nat_add k]
  have hzero : ∑ i ∈ range k, (f i - g i) = 0 :=
    sum_eq_zero fun i hi => sub_eq_zero.mpr (heq _ (mem_range.mp hi))
  rw [hzero, zero_add]
  have hgeom := (summable_geometric_of_lt_one ratio_pos.le ratio_lt).mul_left
    (2 * envelope k)
  have hle : ∀ i, ‖f (i+k) - g (i+k)‖ ≤ 2 * envelope k * ratio ^ i := by
    intro i
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by
      linarith [hf (i+k), hg (i+k), envelope_tail hk i])
  have hs := hgeom.of_norm_bounded hle
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ((hs.norm.tsum_le_tsum hle hgeom).trans ?_)
  rw [tsum_mul_left]
  nlinarith [envelope_nonneg k, geometric_sum_le]

/-- An elementary telescoping bound for the tail of the 3/2 series. -/
lemma series_step {k : ℕ} (hk : 0 < k) :
    (k : ℝ) ^ (-(3 / 2) : ℝ) ≤
      4 * ((√(k : ℝ))⁻¹ - (√((k : ℝ) + 1))⁻¹) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < √(k : ℝ) := by positivity
  have hb : 0 < √((k : ℝ) + 1) := by positivity
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ))
  have hsq' := Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + 1)
  have hab : √((k : ℝ) + 1) ≤ 2 * √(k : ℝ) := by nlinarith
  have hprod : √((k : ℝ) + 1) * (√(k : ℝ) + √((k : ℝ) + 1)) ≤ 4 * k := by
    nlinarith [mul_le_mul_of_nonneg_left hab ha.le]
  rw [Real.rpow_neg (by positivity),
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hid : (√(k : ℝ))⁻¹ - (√((k : ℝ) + 1))⁻¹ =
      (√(k : ℝ) * √((k : ℝ) + 1) * (√(k : ℝ) + √((k : ℝ) + 1)))⁻¹ := by
    field_simp
    nlinarith
  rw [hid]
  field_simp
  nlinarith

lemma envelope_square (k : ℕ) :
    (2 : ℝ) ^ k * envelope k ^ 2 = (k : ℝ) ^ (-(3 / 2) : ℝ) := by
  have hratio : 2 * ratio ^ 2 = 1 := by
    rw [ratio, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [envelope, mul_pow, ← Real.rpow_mul_natCast (by positivity), pow_right_comm ratio,
    mul_left_comm, ← mul_pow, hratio, one_pow, mul_one]
  norm_num

lemma dyadic_tail {n L : ℕ} (hn : 2 ≤ n) (hL : Nat.clog 2 n ≤ L) :
    ∑ k ∈ Ico (Nat.clog 2 n) L, (k : ℝ) ^ (-(3 / 2) : ℝ) ≤
      4 * Real.log n ^ (-(1 / 2) : ℝ) := by
  let j := Nat.clog 2 n
  have hj : 0 < j := Nat.clog_pos (by norm_num) hn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hle : Real.log n ≤ j := by
    have hp : (n : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) n
    have hh := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hh
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), Nat.cast_nonneg (α := ℝ) j]
  let f : ℕ → ℝ := fun k => -(√(k : ℝ))⁻¹
  calc
    _ ≤ ∑ k ∈ Ico j L, 4 * (f (k+1) - f k) := by
      refine sum_le_sum fun k hk => ?_
      simpa [f, sub_eq_add_neg, add_comm] using series_step (hj.trans_le (mem_Ico.mp hk).1)
    _ = 4 * (f L - f j) := by rw [← mul_sum, sum_Ico_sub f hL]
    _ ≤ 4 * (j : ℝ) ^ (-(1 / 2) : ℝ) := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      unfold f
      linarith [show 0 ≤ (√(L : ℝ))⁻¹ by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hlog hle (by norm_num)) (by norm_num)

/-- Group future times by their least covering dyadic scale. -/
lemma energy_from_envelope {n : ℕ} (hn : 2 ≤ n) {δ : ℕ → ℝ}
    (hd : ∀ i, |δ i| ≤ envelope (Nat.clog 2 (n + i))) (s : Finset ℕ) :
    ∑ i ∈ s, δ i ^ 2 ≤ 4 * Real.log n ^ (-(1 / 2) : ℝ) := by
  let d i := Nat.clog 2 (n + i)
  let L := Nat.clog 2 n + (s.sup d + 1)
  have hL : Nat.clog 2 n ≤ L := Nat.le_add_right _ _
  have hmap : ∀ i ∈ s, d i ∈ Ico (Nat.clog 2 n) L := by
    intro i hi
    refine mem_Ico.mpr ⟨Nat.clog_mono_right 2 (Nat.le_add_right _ _), ?_⟩
    have hi' : d i ≤ s.sup d := Finset.le_sup hi
    unfold L
    omega
  rw [← sum_fiberwise_of_maps_to hmap]
  refine le_trans (sum_le_sum ?_) (dyadic_tail hn hL)
  intro k _
  let F := s.filter (fun i => d i = k)
  have hF : F ⊆ range (2 ^ k) := by
    intro i hi
    obtain ⟨_, rfl⟩ := mem_filter.mp hi
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (n + i)
    apply mem_range.mpr
    unfold d
    omega
  have hc : (F.card : ℝ) ≤ (2 : ℝ) ^ k := by
    have := card_le_card hF
    rw [card_range] at this
    exact_mod_cast this
  calc
    _ ≤ ∑ _i ∈ F, envelope k ^ 2 := by
      refine sum_le_sum fun i hi => ?_
      have hk : d i = k := (mem_filter.mp hi).2
      rw [← hk, ← sq_abs (δ i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hd i) _
    _ = (F.card : ℝ) * envelope k ^ 2 := by simp
    _ ≤ (2 : ℝ) ^ k * envelope k ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = _ := envelope_square k

/-- The paper's clipped, normalized sum on `[t-2^j,t)`, before the outer
factor 1/8. We write the reciprocal square root of `2^j` as `ratio ^ j`. -/
def contribution (A : ℤ → ℝ) (t : ℤ) (j : ℕ) : ℝ :=
  let K := (j : ℝ) ^ (1 / 4 : ℝ)
  let Z := ratio ^ j * ∑ i ∈ Ico (t - 2 ^ j) t, A i
  max (-K) (min Z K) / j * ratio ^ j

def movingMean (A : ℤ → ℝ) (t : ℤ) : ℝ := (1 / 8) * ∑' j, contribution A t j

lemma contribution_bound (A : ℤ → ℝ) (t : ℤ) (j : ℕ) :
    |contribution A t j| ≤ envelope j := by
  have hr := ratio_pos
  rcases j.eq_zero_or_pos with rfl | hj
  · simp [contribution, envelope, Real.zero_rpow]
  have hj' : 0 < (j : ℝ) := by positivity
  unfold contribution envelope
  dsimp only
  rw [abs_mul, abs_of_pos (pow_pos hr _), abs_div, abs_of_pos hj']
  apply mul_le_mul_of_nonneg_right _ (pow_pos hr _).le
  rw [div_le_iff₀ hj', ← Real.rpow_add_one hj'.ne']
  norm_num
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (neg_le_self (by positivity)) (min_le_right _ _)⟩

lemma movingMean_bound (A : ℤ → ℝ) (t : ℤ) : |movingMean A t| ≤ 1 / 2 := by
  rw [movingMean, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  linarith [(sum_envelope (contribution_bound A t)).2]

lemma measurable_movingMean (t : ℤ) : Measurable fun A => movingMean A t := by
  unfold movingMean contribution
  fun_prop

lemma contribution_local {A A' : ℤ → ℝ} {k t : ℤ} {j : ℕ}
    (h : ∀ i > k, A i = A' i) (hjt : k < t - 2 ^ j) :
    contribution A t j = contribution A' t j := by
  have heq : ∑ i ∈ Ico (t - 2 ^ j) t, A i = ∑ i ∈ Ico (t - 2 ^ j) t, A' i :=
    sum_congr rfl fun i hi => h i (hjt.trans_le (mem_Ico.mp hi).1)
  unfold contribution
  rw [heq]

lemma movingMean_change {A A' : ℤ → ℝ} {k : ℤ} (h : ∀ i > k, A i = A' i)
    {t : ℕ} (ht : 2 ≤ t) :
    |movingMean A (k + t) - movingMean A' (k + t)| ≤ envelope (Nat.clog 2 t) := by
  have heq : ∀ j < Nat.clog 2 t, contribution A (k + t) j = contribution A' (k + t) j := by
    intro j hj
    have hlt : (2 : ℤ) ^ j < t := by
      exact_mod_cast (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp hj
    exact contribution_local h (by omega)
  rw [movingMean, movingMean, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  linarith [tail_change (contribution_bound A (k + t)) (contribution_bound A' (k + t))
    (Nat.clog_pos (by norm_num : 1 < 2) ht) heq]

/-- Lemma 3.1, arbitrary cut and arbitrary finite subset of the future. -/
theorem movingMean_energy {A A' : ℤ → ℝ} {k : ℤ} (h : ∀ i > k, A i = A' i)
    {n : ℕ} (hn : 2 ≤ n) (s : Finset ℕ) :
    ∑ i ∈ s, (movingMean A (k + ↑(n+i)) - movingMean A' (k + ↑(n+i))) ^ 2 ≤
      4 * Real.log n ^ (-(1 / 2) : ℝ) :=
  energy_from_envelope hn (fun i => movingMean_change h (by omega : 2 ≤ n+i)) s

/-- Lemma 3.1 including summability of the infinite series. -/
theorem movingMean_energy_tsum {A A' : ℤ → ℝ} {k : ℤ} (h : ∀ i > k, A i = A' i)
    {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun i : ℕ => (movingMean A (k + ↑(n+i)) - movingMean A' (k + ↑(n+i))) ^ 2) ∧
    ∑' i : ℕ, (movingMean A (k + ↑(n+i)) - movingMean A' (k + ↑(n+i))) ^ 2 ≤
      4 * Real.log n ^ (-(1 / 2) : ℝ) := by
  have hs := summable_of_sum_le (fun i => sq_nonneg _) (movingMean_energy h hn)
  exact ⟨hs, hs.tsum_le_of_sum_le (movingMean_energy h hn)⟩

section Splitting
open ProbabilityTheory

/-- Split three disjoint families of coordinates in the iid source. No
assumption is made that the selected families exhaust the source. -/
lemma fresh_split {I J K L : Type*} (f : J → I) (g : K → I) (h : L → I)
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h)
    (hfg : ∀ j k, f j ≠ g k) (hfh : ∀ j l, f j ≠ h l) (hgh : ∀ k l, g k ≠ h l) :
    (fresh I).map (fun ω => (fun j => ω (f j), fun k => ω (g k), fun l => ω (h l))) =
      (fresh J).prod ((fresh K).prod (fresh L)) := by
  have hi : iIndepFun (fun i (ω : I → ℝ) => ω i) (fresh I) :=
    iIndepFun_infinitePi (P := fun _ : I => unitLaw)
      (X := fun _ u => u) (fun _ => measurable_id)
  let S := Set.range f
  let T := Set.range g
  let U := Set.range h
  have hSTU : Disjoint S (T ∪ U) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨j, rfl⟩ (⟨k, e⟩ | ⟨l, e⟩)
    · exact hfg _ _ e.symm
    · exact hfh _ _ e.symm
  have hTU : Disjoint T U := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨k, rfl⟩ ⟨l, e⟩
    exact hgh _ _ e.symm
  have h1 : IndepFun (fun ω j => ω (f j))
      (fun ω => (fun k => ω (g k), fun l => ω (h l))) (fresh I) := by
    let p (x : S → ℝ) j := x ⟨f j, Set.mem_range_self j⟩
    let q (x : ↥(T ∪ U) → ℝ) :=
      (fun k => x ⟨g k, Or.inl (Set.mem_range_self k)⟩,
       fun l => x ⟨h l, Or.inr (Set.mem_range_self l)⟩)
    have hp : Measurable p := by unfold p; fun_prop
    have hq : Measurable q := by unfold q; fun_prop
    exact (hi.indepFun_set S (T ∪ U) hSTU (fun i => measurable_pi_apply i)).comp hp hq
  have h2 : IndepFun (fun ω k => ω (g k))
      (fun ω l => ω (h l)) (fresh I) := by
    let p (x : T → ℝ) k := x ⟨g k, Set.mem_range_self k⟩
    let q (x : U → ℝ) l := x ⟨h l, Set.mem_range_self l⟩
    have hp : Measurable p := by unfold p; fun_prop
    have hq : Measurable q := by unfold q; fun_prop
    exact (hi.indepFun_set T U hTU (fun i => measurable_pi_apply i)).comp hp hq
  rw [h1.map_prod_eq_prod_map_map (by apply Measurable.aemeasurable; fun_prop)
      (by apply Measurable.aemeasurable; fun_prop),
    h2.map_prod_eq_prod_map_map (by apply Measurable.aemeasurable; fun_prop)
      (by apply Measurable.aemeasurable; fun_prop)]
  unfold fresh
  rw [Measure.map_infinitePi_infinitePi_of_inj hf,
    Measure.map_infinitePi_infinitePi_of_inj hg, Measure.map_infinitePi_infinitePi_of_inj hh]

end Splitting

/-- Source coordinates indexed by a channel and an integer time. `false`
provides the hidden fair sign, `true` the output uniform. -/
abbrev Source := Bool × ℤ
abbrev Past := Bool × ℕ
abbrev Split := (Past → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)

def splitAt (k : ℤ) (n : ℕ) (ω : Source → ℝ) : Split :=
  (fun p => ω (p.1, k - p.2), fun i => ω (false, k + 1 + i), fun i => ω (true, k + ↑(n+i)))

lemma measurable_splitAt (k : ℤ) (n : ℕ) : Measurable (splitAt k n) := by
  unfold splitAt
  fun_prop

def splitLaw := (fresh Past).prod ((fresh ℕ).prod (fresh ℕ))

lemma splitAt_law (k : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    (fresh Source).map (splitAt k n) = splitLaw := by
  apply fresh_split (fun p : Past => (p.1, k - p.2)) (fun i : ℕ => (false, k + 1 + i))
    (fun i : ℕ => (true, k + ↑(n+i)))
  · rintro ⟨c, x⟩ ⟨d, y⟩
    simp
  · intro i j
    simp
  · intro i j
    simp
  · rintro ⟨c, x⟩ i
    simp
    omega
  · rintro ⟨c, x⟩ i
    simp
    omega
  · simp

/-- A fair sign via the same threshold map at mean zero. -/
def fairSign (u : ℝ) : ℝ := if u ≤ 1 / 2 then 1 else -1

lemma measurable_fairSign : Measurable fairSign :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

def hidden (ω : Source → ℝ) (i : ℤ) := fairSign (ω (false, i))

/-- The two-sided output of the clipped moving-average construction.
Use `fresh Source` as the law of the independent input uniforms. -/
def observed (ω : Source → ℝ) (t : ℤ) : Bool :=
  threshold (movingMean (hidden ω) t) (ω (true, t))

def assembled (k : ℤ) (a : Past → ℝ) (u : ℕ → ℝ) (i : ℤ) : ℝ :=
  fairSign (if i ≤ k then a (false, (k - i).toNat) else u (i-k-1).toNat)

lemma assembled_measurable (k : ℤ) :
    Measurable fun p : (Past → ℝ) × (ℕ → ℝ) => assembled k p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i => measurable_fairSign.comp ?_
  by_cases hi : i ≤ k <;> simp only [hi, ↓reduceIte] <;> fun_prop

lemma assembled_split (k : ℤ) (n : ℕ) (ω : Source → ℝ) :
    assembled k (splitAt k n ω).1 (splitAt k n ω).2.1 = hidden ω := by
  funext i
  unfold assembled hidden splitAt
  dsimp only
  split
  · rw [show k - ↑(k-i).toNat = i by omega]
  · rw [show k + 1 + ↑(i-k-1).toNat = i by omega]

/-- Observing the entire past from the first component of the split.
Filling the unused future with zero uniforms does not affect this readout. -/
def pastReadout (k : ℤ) (a : Past → ℝ) (i : ℕ) :=
  threshold (movingMean (assembled k a 0) (k - i)) (a (true, i))

lemma measurable_pastReadout (k : ℤ) : Measurable (pastReadout k) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have hm : Measurable fun a => movingMean (assembled k a 0) (k - i) :=
    (measurable_movingMean _).comp
      ((assembled_measurable k).comp (measurable_id.prodMk measurable_const))
  exact Measurable.ite (measurableSet_le (measurable_pi_apply (true, i))
    ((measurable_const.add hm).div_const 2)) measurable_const measurable_const

lemma pastReadout_independent (k : ℤ) (a : Past → ℝ) (u : ℕ → ℝ) (i : ℕ) :
    movingMean (assembled k a 0) (k - i) = movingMean (assembled k a u) (k - i) := by
  unfold movingMean
  congr 1
  apply tsum_congr
  intro j
  have heq : ∑ t ∈ Ico (k - i - 2 ^ j) (k - i), assembled k a 0 t =
      ∑ t ∈ Ico (k - i - 2 ^ j) (k - i), assembled k a u t := by
    refine sum_congr rfl fun t ht => ?_
    have ht' := (mem_Ico.mp ht).2
    simp [assembled, show t ≤ k by omega]
  unfold contribution
  rw [heq]

def futureMeans (k : ℤ) (n : ℕ) (a : Past → ℝ) (u : ℕ → ℝ) (i : ℕ) :=
  movingMean (assembled k a u) (k + ↑(n+i))

lemma futureMeans_measurable (k : ℤ) (n i : ℕ) :
    Measurable fun p : (Past → ℝ) × (ℕ → ℝ) => futureMeans k n p.1 p.2 i :=
  (measurable_movingMean _).comp (assembled_measurable _)

lemma futureMeans_energy (k : ℤ) {n : ℕ} (hn : 2 ≤ n)
    (a a' : Past → ℝ) (u : ℕ → ℝ) (s : Finset ℕ) :
    ∑ i ∈ s, (futureMeans k n a u i - futureMeans k n a' u i) ^ 2 ≤
      4 * Real.log n ^ (-(1 / 2) : ℝ) := by
  apply movingMean_energy (k := k) _ hn
  intro i hi
  simp [assembled, not_le.mpr hi]

def past (k : ℤ) (ω : Source → ℝ) (i : ℕ) : Bool := observed ω (k - i)
def future (k : ℤ) (n : ℕ) (ω : Source → ℝ) (i : ℕ) : Bool := observed ω (k + ↑(n+i))

lemma past_split (k : ℤ) (n : ℕ) (ω : Source → ℝ) :
    pastReadout k (splitAt k n ω).1 = past k ω := by
  funext i
  rw [pastReadout, pastReadout_independent k _ (splitAt k n ω).2.1, assembled_split]
  rfl

lemma future_split (k : ℤ) (n : ℕ) (ω : Source → ℝ) :
    output (futureMeans k n) (splitAt k n ω) = future k n ω := by
  funext i
  unfold output readout futureMeans
  rw [assembled_split]
  rfl

theorem cutPhi_movingMean (k : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    cutPhi (fresh Past) (fresh ℕ) (futureMeans k n) ≤
      √2 * Real.log n ^ (-(1 / 4) : ℝ) := by
  simpa only [show (4 : ℝ) / 2 = 2 by norm_num] using
    (cutPhi_log (μ := fresh Past) (ν := fresh ℕ) hn (futureMeans_measurable k n)
    (fun _ _ _ => movingMean_bound _ _) (by norm_num : (0 : ℝ) ≤ 4) (futureMeans_energy k hn))

lemma split_probability (k : ℤ) {n : ℕ} (hn : 2 ≤ n) {E : Set Split} (hE : MeasurableSet E) :
    splitLaw.real E = (fresh Source).real (splitAt k n ⁻¹' E) := by
  rw [← splitAt_law k hn, measureReal_def, Measure.map_apply (measurable_splitAt k n) hE]
  rfl

/-- The observed past and future use all coordinates of their respective
half-lines. The probability space and process stay fixed as the cut varies. -/
theorem observed_mixing (k : ℤ) {n : ℕ} (hn : 2 ≤ n)
    {A B : Set (ℕ → Bool)} (hA : MeasurableSet A)
    (hpos : 0 < (fresh Source).real (past k ⁻¹' A)) (hB : MeasurableSet B) :
    |(fresh Source).real ((future k n ⁻¹' B) ∩ (past k ⁻¹' A)) /
       (fresh Source).real (past k ⁻¹' A) - (fresh Source).real (future k n ⁻¹' B)| ≤
       √2 * Real.log n ^ (-(1 / 4) : ℝ) := by
  let D := pastReadout k ⁻¹' A
  let E := output (futureMeans k n) ⁻¹' B
  have hD : MeasurableSet D := hA.preimage (measurable_pastReadout k)
  have hE : MeasurableSet E := hB.preimage (measurable_output (futureMeans_measurable k n))
  have hd : splitAt k n ⁻¹' (D ×ˢ (Set.univ : Set ((ℕ → ℝ) × (ℕ → ℝ)))) = past k ⁻¹' A := by
    ext ω
    simp [D, past_split]
  have he : splitAt k n ⁻¹' E = future k n ⁻¹' B := by
    ext ω
    simp [E, future_split]
  have denom : (fresh Source).real (past k ⁻¹' A) = (fresh Past).real D := by
    rw [← hd, ← split_probability k hn (hD.prod MeasurableSet.univ), splitLaw,
      measureReal_prod_prod, probReal_univ, mul_one]
  rw [denom] at hpos ⊢
  have num := split_probability k hn (hE.inter (hD.prod MeasurableSet.univ))
  rw [Set.preimage_inter, he, hd] at num
  rw [← num, ← he, ← split_probability k hn hE]
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  refine readout_mixing (ν := fresh ℕ) (futureMeans_measurable k n)
    (fun _ _ _ => movingMean_bound _ _) (by positivity) ?_ hD hpos hB
  intro a a' u s
  rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_mul_natCast hl]
  norm_num
  linarith [futureMeans_energy k hn a a' u s]

/-- The σ-field generated by a tuple is the supremum of its coordinate
σ-fields. This lets us quantify over arbitrary observed events. -/
lemma path_comap {Ω : Type*} (X : Ω → ℕ → Bool) :
    MeasurableSpace.comap X inferInstance =
      ⨆ i, MeasurableSpace.comap (fun ω => X ω i) inferInstance := by
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
    Function.comp_def]

/-- The paper's forward coefficient, with all integer cuts included. -/
def phi (n : ℕ) : ℝ :=
  let P := fresh Source
  sSup {r | ∃ (k : ℤ) (A B : Set (Source → ℝ)),
    MeasurableSet[MeasurableSpace.comap (past k) inferInstance] A ∧ 0 < P.real A ∧
    MeasurableSet[MeasurableSpace.comap (future k n) inferInstance] B ∧
    r = |P.real (B ∩ A) / P.real A - P.real B|}

/-- Proposition 3.3 for the explicit process, with constant √2. -/
theorem phi_log {n : ℕ} (hn : 2 ≤ n) :
    phi n ≤ √2 * Real.log n ^ (-(1 / 4) : ℝ) := by
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨k, A, B, ⟨U, hU, rfl⟩, hpos, ⟨V, hV, rfl⟩, rfl⟩
  exact observed_mixing k hn hU hpos hV


open Filter ProbabilityTheory
open scoped Topology

theorem phi_nonneg (n : ℕ) : 0 ≤ phi n := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, _, _, _, _, rfl⟩
  exact abs_nonneg _

theorem phi_tendsto_zero : Tendsto phi atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hb : Tendsto (fun n : ℕ => √2 * Real.log n ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using h.const_mul (√2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall phi_nonneg) ((eventually_ge_atTop 2).mono fun _ hn => phi_log hn)

section TwoSidedLaw

lemma measurable_observed : Measurable observed := by
  have hh : Measurable hidden :=
    measurable_pi_iff.mpr fun i => measurable_fairSign.comp (measurable_pi_apply (false, i))
  refine measurable_pi_iff.mpr fun t => ?_
  exact Measurable.ite (measurableSet_le (measurable_pi_apply (true, t))
    ((measurable_const.add ((measurable_movingMean t).comp hh)).div_const 2))
    measurable_const measurable_const

def shift (d : ℤ) (ω : Source → ℝ) (p : Source) := ω (p.1, d + p.2)

lemma shift_law (d : ℤ) : (fresh Source).map (shift d) = fresh Source := by
  have hf : Function.Injective (fun p : Source => (p.1, d + p.2)) := by
    rintro ⟨a,x⟩ ⟨b,y⟩
    simp
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => unitLaw) hf

lemma shift_observed (d : ℤ) (ω : Source → ℝ) (t : ℤ) :
    observed (shift d ω) t = observed ω (d + t) := by
  have hm : movingMean (hidden (shift d ω)) t = movingMean (hidden ω) (d + t) := by
    unfold movingMean
    congr 1
    refine tsum_congr fun j => ?_
    have heq : ∑ i ∈ Ico (t - 2 ^ j) t, hidden (shift d ω) i =
        ∑ i ∈ Ico (d + t - 2 ^ j) (d + t), hidden ω i := by
      change ∑ i ∈ Ico (t - 2 ^ j) t, hidden ω (d + i) = _
      rw [sum_Ico_add]
      rw [show t - 2 ^ j + d = d + t - 2 ^ j by omega, add_comm t d]
    unfold contribution
    rw [heq]
  rw [observed, hm]
  rfl

/-- Strict stationarity, as equality of laws on the full two-sided path space. -/
theorem strict_stationarity (d : ℤ) :
    (fresh Source).map (fun ω t => observed ω (d + t)) = (fresh Source).map observed := by
  have hm : Measurable (shift d) := by unfold shift; fun_prop
  have heq : (fun ω t => observed ω (d + t)) = observed ∘ shift d :=
    funext fun ω => funext fun t => (shift_observed d ω t).symm
  rw [heq, ← Measure.map_map measurable_observed hm, shift_law]

/-- Positive hidden times, using zero-based indices for finite initial sums. -/
def positiveHidden (i : ℕ) (ω : Source → ℝ) : ℝ := hidden ω (↑i + 1)

theorem positiveHidden_indep : iIndepFun positiveHidden (fresh Source) := by
  have h : iIndepFun (fun p (ω : Source → ℝ) => fairSign (ω p)) (fresh Source) :=
    iIndepFun_infinitePi (P := fun _ : Source => unitLaw) (X := fun _ => fairSign)
      (fun _ => measurable_fairSign)
  have hinj : Function.Injective (fun i : ℕ => (false, (i : ℤ) + 1)) := by
    intro i j
    simp
  exact iIndepFun.precomp (g := fun i : ℕ => (false, (i : ℤ) + 1)) hinj h

lemma positiveHidden_measurable (i : ℕ) : Measurable (positiveHidden i) :=
  measurable_fairSign.comp (measurable_pi_apply (false, (i : ℤ) + 1))

lemma positiveHidden_law (i : ℕ) :
    (fresh Source).map (positiveHidden i) = unitLaw.map fairSign := by
  let p : Source := (false, (i : ℤ) + 1)
  have heq : (fresh Source).map (fun ω => ω p) = unitLaw :=
    Measure.infinitePi_map_eval (fun _ => unitLaw) p
  rw [← heq, Measure.map_map measurable_fairSign (measurable_pi_apply _)]
  rfl

theorem positiveHidden_same (i : ℕ) :
    IdentDistrib (positiveHidden i) (positiveHidden 0) (fresh Source) (fresh Source) where
  aemeasurable_fst := (positiveHidden_measurable _).aemeasurable
  aemeasurable_snd := (positiveHidden_measurable _).aemeasurable
  map_eq := by rw [positiveHidden_law, positiveHidden_law]

lemma fairSign_mean : ∫ u, fairSign u ∂unitLaw = 0 := by
  let S := Set.Iic (1 / 2 : ℝ)
  have hs : MeasurableSet S := measurableSet_Iic
  have hmass : unitLaw.real S = 1 / 2 := by
    have h := threshold_mass (by norm_num : |(0 : ℝ)| ≤ 1 / 2) true
    have hpre : threshold 0 ⁻¹' {true} = S := by ext; simp [S, threshold]
    rw [measureReal_def, Measure.map_apply (measurable_threshold _) (measurableSet_singleton _),
      hpre] at h
    simpa [signMass, measureReal_def] using h
  have heq : fairSign = fun u => 2 * S.indicator (1 : ℝ → ℝ) u - 1 := by
    funext u
    by_cases hu : u ≤ 1/2 <;> norm_num [S, fairSign, hu]
  rw [heq, integral_sub, integral_const_mul, integral_indicator_one hs, hmass]
  · simp
  · exact ((integrable_const (1 : ℝ)).indicator hs).const_mul _
  · exact integrable_const _

theorem positiveHidden_mean (i : ℕ) : ∫ ω, positiveHidden i ω ∂fresh Source = 0 := by
  rw [← integral_map (positiveHidden_measurable i).aemeasurable
      (f := fun x => x) measurable_id.aestronglyMeasurable,
    positiveHidden_law, integral_map (f := fun x => x) measurable_fairSign.aemeasurable
      measurable_id.aestronglyMeasurable]
  exact fairSign_mean

theorem positiveHidden_second (i : ℕ) : ∫ ω, (positiveHidden i ω)^2 ∂fresh Source = 1 := by
  have h : ∀ ω, (positiveHidden i ω)^2 = 1 := by
    intro ω
    unfold positiveHidden hidden fairSign
    split <;> norm_num
  simp [h]

/-- Real-valued encoding for comparisons with sums of signs. -/
def observedReal (t : ℤ) (ω : Source → ℝ) : ℝ := if observed ω t then 1 else -1

lemma measurable_observedReal (t : ℤ) : Measurable (observedReal t) :=
  Measurable.ite (((measurable_pi_apply t).comp measurable_observed)
    (measurableSet_singleton true)) measurable_const measurable_const

lemma observedReal_memLp (t : ℤ) : MemLp (observedReal t) 2 (fresh Source) := by
  refine MemLp.of_bound (measurable_observedReal t).aestronglyMeasurable 1 ?_
  refine Eventually.of_forall fun ω => ?_
  unfold observedReal
  split <;> norm_num

end TwoSidedLaw

end Interlaced.Cut
