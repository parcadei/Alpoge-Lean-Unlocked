module
public import P.FlatUltrafilterModel_M04735
import P.ThetaCompatibilityOfEvenLevel_M09226
import P.ExistsUniformWeightPowerBound_M00188
import P.IndependentSumMatrixEstimate_M99878
import P.ExistsThresholdForLogBound_M45441

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def filtration_comparison {L : Type*} [CompleteValuedLattice L] (r : ℝ) (x y : Mri_100 L) : Prop :=
  ∀ a, y.step (a + r) ≤ x.step a ∧ x.step a ≤ y.step (a - r)

section Lat
variable {L : Type*} [CompleteValuedLattice L]

theorem filtration_comparison.symm {r : ℝ} {x y : Mri_100 L} (h : filtration_comparison r x y) : filtration_comparison r y x := by
  intro a
  refine ⟨?_, ?_⟩
  · simpa using (h (a + r)).2
  · simpa using (h (a - r)).1

theorem filtration_comparison.trans {r r' : ℝ} {x y z : Mri_100 L} (h : filtration_comparison r x y) (h' : filtration_comparison r' y z) : filtration_comparison (r + r') x z := by
  intro a
  refine ⟨?_, ?_⟩
  · calc z.step (a + (r + r')) = z.step (a + r + r') := by rw [add_assoc]
      _ ≤ y.step (a + r) := (h' (a + r)).1
      _ ≤ x.step a := (h a).1
  · calc x.step a ≤ y.step (a - r) := (h a).2
      _ ≤ z.step (a - r - r') := (h' (a - r)).2
      _ = z.step (a - (r + r')) := by rw [sub_add_eq_sub_sub]

theorem filtration_comparison.mono {r r' : ℝ} {x y : Mri_100 L} (h : filtration_comparison r x y) (hr : r ≤ r') : filtration_comparison r' x y := by
  intro a
  exact ⟨le_trans (y.anti (by linarith)) (h a).1, le_trans (h a).2 (y.anti (by linarith))⟩

theorem filtration_comparison.smul_step_bounds {r : ℝ} {x y : Mri_100 L} (h : filtration_comparison r x y) {t : ℝ≥0} (ht : t ≠ 0) (a : ℝ) :
    y.step (a / t + r) ≤ (t • x).step a ∧ (t • x).step a ≤ y.step (a / t - r) := by
  rw [Mri_100.smul_step_bounds ht]
  exact h (a / t)

end Lat

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A}

theorem exists_filtration_approximation {C : ℝ} (hA : d.UniformBoxBounds C) {y : A.M.F} {R B : ℝ} (h : IsRat d y R B) {δ R' : ℝ}
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, A.type_a_weight_parity_condition w ∧ scale_radius_condition w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ ∧ filtration_comparison (2 * δ) w y := by
  obtain ⟨θ, ⟨h_ne_zero_1249, h_le_7163⟩, hD⟩ := d.exists_agreeing_functional h.fin hδ
  have prime_measure_eq_3 : δ ≠ 0 := hδ.ne'
  have exists_square_parameter_configuration : ∀ a, ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := by
    intro a
    rw [Mri_100.shift_step, Mri_100.rounded_filtration_step]
    have e : a - -θ - θ = a := by ring
    rw [e]
  have hlo : ∀ a, a ≤ θ + δ * ⌈a / δ⌉ := by
    intro a
    have h1 := Int.le_ceil (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  have hhi : ∀ a, θ + δ * ⌈a / δ⌉ < a + 2 * δ := by
    intro a
    have h1 := Int.ceil_lt_add_one (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  obtain ⟨h_loc_14115, h_loc_17712⟩ := h.fin
  obtain ⟨hyT, h_mem_824⟩ := h.range
  have hdist : dist ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)) y ≤ 2 * δ := by
    have hr := Mri_100.dist_discretization_le (θ := θ) hδ y
    rw [paired_integrals_unit, Real.sqrt_one, mul_one] at hr
    calc dist ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)) y
        ≤ dist ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)) (y.modular_transition δ θ hδ) + dist (y.modular_transition δ θ hδ) y :=
          dist_triangle _ _ _
      _ = |-θ| + dist y (y.modular_transition δ θ hδ) := by
          rw [Mri_100.dist_scalar_action (paired_integrals_unit A), dist_comm (y.modular_transition δ θ hδ) y]
      _ ≤ δ + δ := by
          rw [abs_neg, abs_of_nonneg h_ne_zero_1249]
          exact add_le_add h_le_7163.le hr
      _ = 2 * δ := by ring
  refine ⟨(y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ), ⟨h_loc_14115.subset ?_, fun a => ?_⟩, ⟨fun a => ?_, ?_, ?_⟩, ?_, hdist, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, (exists_square_parameter_configuration a).symm⟩
  · rw [exists_square_parameter_configuration a]
    exact h_loc_17712 _
  · rw [exists_square_parameter_configuration a, exists_square_parameter_configuration (δ * ⌈a / δ⌉)]
    have e : δ * (⌈a / δ⌉ : ℝ) / δ = ⌈a / δ⌉ := by field_simp
    rw [e, Int.ceil_intCast]
  · rw [exists_square_parameter_configuration]
    apply top_unique
    calc ⊤ = y.step (-R) := hyT.symm
      _ ≤ y.step (θ + δ * ⌈-R' / δ⌉) := y.anti (by linarith [hhi (-R')])
  · intro a ha
    rw [exists_square_parameter_configuration]
    exact h_mem_824 _ (by linarith [hlo a])
  · have e := d.density_shift_smul 1 (-θ) (y.modular_transition δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hD.trans h.ht
  · have hm := Mri_100.abs_sub_le_dist_of_normalized (paired_integrals_unit A) ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)) y
    rw [h.mean, sub_zero] at hm
    exact hm.trans hdist
  · intro a
    rw [exists_square_parameter_configuration a]
    exact ⟨y.anti (by linarith [hhi a]), y.anti (by linarith [hlo a])⟩

end com_125
