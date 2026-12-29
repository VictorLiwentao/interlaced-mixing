module

public import Interlaced.Approximation
public import Interlaced.Hellinger

@[expose] public section

/-!
# The same signs in the uniform and interlaced coefficients

The forward coefficient below uses the real-valued observations and
the sigma fields indexed by arbitrary subsets of integer times. The
identification with the Boolean path calculation is proved explicitly.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Real Topology
noncomputable section
namespace Interlaced

def phi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℤ → Ω → ℝ) (n : ℕ) : ℝ :=
  sSup {r | ∃ (k : ℤ) (A B : Set Ω),
    MeasurableSet[observed X (Set.Iic k)] A ∧ 0 < P.real A ∧
    MeasurableSet[observed X (Set.Ici (k + n))] B ∧
    r = |P.real (B ∩ A) / P.real A - P.real B|}

namespace Process
open Cut

abbrev P := fresh Source
abbrev X := observedReal

lemma bit_comap (t : ℤ) :
    MeasurableSpace.comap (fun ω ↦ Cut.observed ω t) inferInstance =
    MeasurableSpace.comap (X t) inferInstance := by
  let encode (b : Bool) : ℝ := if b then 1 else -1
  let decode (x : ℝ) : Bool := if x = 1 then true else false
  have me : Measurable encode := measurable_of_countable encode
  have md : Measurable decode := Measurable.ite (measurableSet_singleton 1)
    measurable_const measurable_const
  have hd : (fun ω ↦ Cut.observed ω t) = decode ∘ X t := by
    ext ω
    have e (b : Bool) : b = decode (encode b) := by cases b <;> norm_num [decode, encode]
    exact e _
  apply le_antisymm
  · rw [hd]
    exact (md.comp (comap_measurable (X t))).comap_le
  · exact (me.comp (comap_measurable (fun ω ↦ Cut.observed ω t))).comap_le

lemma path_sigma (u : ℕ → ℤ) (S : Set ℤ) (he : Set.range u = S) :
    MeasurableSpace.comap (fun ω i ↦ Cut.observed ω (u i)) inferInstance =
      Interlaced.observed X S := by
  rw [path_comap, ← he]
  simp only [bit_comap, Interlaced.observed, iSup_range]

lemma past_sigma (k : ℤ) :
    MeasurableSpace.comap (past k) inferInstance = Interlaced.observed X (Set.Iic k) := by
  apply path_sigma (fun i ↦ k - i)
  ext t
  simp only [Set.mem_range, Set.mem_Iic]
  exact ⟨fun ⟨i, hi⟩ ↦ by omega, fun h ↦ ⟨(k-t).toNat, by omega⟩⟩

lemma future_sigma (k : ℤ) (n : ℕ) :
    MeasurableSpace.comap (future k n) inferInstance =
      Interlaced.observed X (Set.Ici (k + n)) := by
  apply path_sigma (fun i ↦ k + ↑(n+i))
  ext t
  simp only [Set.mem_range, Set.mem_Ici]
  exact ⟨fun ⟨i, hi⟩ ↦ by omega, fun h ↦ ⟨(t-(k+n)).toNat, by omega⟩⟩

lemma phi_eq (n : ℕ) : Interlaced.phi P X n = Cut.phi n := by
  have a (k : ℤ) (A : Set (Source → ℝ)) :
      MeasurableSet[MeasurableSpace.comap (past k) inferInstance] A ↔
        MeasurableSet[Interlaced.observed X (Set.Iic k)] A := by rw [past_sigma]
  have b (k : ℤ) (B : Set (Source → ℝ)) :
      MeasurableSet[MeasurableSpace.comap (future k n) inferInstance] B ↔
        MeasurableSet[Interlaced.observed X (Set.Ici (k + n))] B := by rw [future_sigma]
  simp only [Interlaced.phi, Cut.phi, a, b, P]

theorem stationary (d : ℤ) :
    P.map (fun ω t ↦ X (d+t) ω) = P.map (fun ω t ↦ X t ω) := by
  have hom : Measurable (shift d) := by unfold shift; fun_prop
  have m : Measurable (fun ω t ↦ X t ω) := measurable_pi_iff.mpr measurable_observedReal
  have e : (fun ω t ↦ X (d+t) ω) = (fun ω t ↦ X t ω) ∘ shift d := by
    ext ω t
    simp [X, observedReal, shift_observed]
  rw [e, ← Measure.map_map m hom, P, shift_law]

lemma signs (t : ℤ) (ω : Source → ℝ) : X t ω = 1 ∨ X t ω = -1 := by
  unfold X observedReal
  split <;> simp

lemma fair_of_mean (t : ℤ) (h : (∫ ω, X t ω ∂P) = 0) :
    P.real {ω | X t ω = 1} = 1/2 := by
  let D := {ω | X t ω = 1}
  have m : MeasurableSet D := (measurable_observedReal t) (measurableSet_singleton 1)
  have eq : X t = fun ω ↦ 2 * D.indicator (1 : (Source → ℝ) → ℝ) ω - 1 := by
    ext ω
    rcases signs t ω with hp|hp <;> norm_num [D, hp]
  rw [eq] at h
  rw [integral_sub, integral_const_mul, integral_indicator_one m] at h
  · change P.real D = 1/2
    simp at h
    linarith
  · exact ((integrable_const (1 : ℝ)).indicator m).const_mul _
  · exact integrable_const _


end Process
end Interlaced
