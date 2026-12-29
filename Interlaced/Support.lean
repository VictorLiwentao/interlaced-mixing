module

public import Interlaced.Process
public import Interlaced.Source

@[expose] public section

/-! # Positive probability of every finite sign pattern -/

open MeasureTheory
noncomputable section
namespace Interlaced.Process
open Cut

/-- A prescribed sign pattern occurs with probability at least 4 to the
power minus the number of sites. Choose each output uniform sufficiently
near the appropriate end of its interval to force this readout for all
hidden inputs simultaneously. -/
theorem pattern_lower (D : Finset ℤ) (v : ℤ → Bool) :
    (1/4 : ℝ)^D.card ≤ P.real {ω | ∀ t ∈ D, X t ω = signOf (v t)} := by
  let m (t : ℤ) : ℝ := if v t then -(1/2) else 1/2
  let u (ω : Source → ℝ) (t : ℤ) := ω (true, t)
  have mu : Measurable u := by unfold u; fun_prop
  have hu : P.map u = fresh ℤ :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => unitLaw)
      (f := fun t : ℤ ↦ (true, t)) (by intro i j; simp)
  let V : D → Bool := fun t ↦ v t.val
  let B := cylinder (α := fun _ : ℤ ↦ Bool) D ({V} : Set (D → Bool))
  have hm (t : ℤ) : |m t| ≤ 1/2 := by unfold m; split <;> norm_num
  have hB : MeasurableSet B := MeasurableSet.cylinder D (measurableSet_singleton V)
  have hv : (1/4:ℝ)^D.card ≤ ((fresh ℤ).map (readout m)).real B := by
    unfold B
    rw [cylinder_probability hm D (measurableSet_singleton V)]
    have e : event (productMass (fun t : D ↦ m t)) {V} =
        productMass (fun t : D ↦ m t) V := by simp [event]
    rw [e, productMass]
    calc
      _ = ∏ _i : D, (1/4:ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) (fun i _ ↦ signMass_lower (hm _) _)
  rw [← hu, Measure.map_map (measurable_readout m) mu,
    measureReal_def, Measure.map_apply ((measurable_readout m).comp mu) hB] at hv
  refine hv.trans (measureReal_mono ?_)
  intro ω hω t ht
  have eq : D.restrict (readout m (u ω)) = V := hω
  have site : threshold (m t) (ω (true, t)) = v t := congrFun eq ⟨t, ht⟩
  have hb := abs_le.mp (movingMean_bound (hidden ω) t)
  have forced : Cut.observed ω t = v t := by
    unfold Cut.observed threshold
    unfold threshold m at site
    cases h : v t <;> simp [h] at site ⊢ <;> linarith
  simp [X, observedReal, forced, signOf]

end Interlaced.Process
