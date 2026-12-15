module

public import P.ExistsRatOfHeightBound_M64312
public import P.SmulStepBounds_M76334
public import P.IsRatSmul_M96174

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A}

theorem exists_box_approximation (hA : d.UniformBoxBounds 2000) {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) {σ t : ℝ} (hσ : 1 ≤ σ)
    (hH : Ari_102.PrimeLocalAnalysis.H Z ≤ σ ^ 2) (ht : 1 ≤ t) {R₀ : ℕ}
    (hR₀ : t * 20 * σ * (1 + Real.log (σ * t)) + 3 ≤ R₀) :
    ∃ y : A.M.F, A.type_a_weight_parity_condition y ∧ is_bounded_integral_filtration y R₀ ∧ d.D y ≤ 2000 * (t * σ + t + 1) ∧
      dist y (t.toNNReal • witt_lift_matrix_condition A.toNormalizedMeasureAction Z) ≤ 3 ∧
      ∀ P : Nat.Primes, dist (A.map_105 P y) (t.toNNReal • witt_lift_matrix_condition (A.res P) Z) ≤ 3 := by
  have exc_101 : (0 : ℝ) < t := by linarith
  have hδ : (0 : ℝ) < 1 / t := by positivity
  have hδ₁ : 1 / t ≤ 1 := by rw [div_le_one exc_101]; exact ht
  obtain ⟨y₀, hy₀, hd₀, hP₀⟩ := exists_rat_of_height_bound (A := A) hA int_109 hσ hδ hδ₁ hH
  obtain ⟨z, N, hf, hN, h_le_6503, -, hD, h_lt_573⟩ := exists_scaled_rational_approximation hA hy₀ ht
  have exh_100 : σ / (1 / t) = σ * t := by field_simp
  rw [exh_100] at h_le_6503
  have h_loc_19003 : N ≤ R₀ := by
    have : (N : ℝ) ≤ R₀ := by nlinarith
    exact_mod_cast this
  have h_loc_16547 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ exc_101.le
  have bounded_field_representation_one : t * (1 / t) = 1 := by field_simp
  have polynomial_criterion_of_level_bounds : dist (t.toNNReal • y₀) (t.toNNReal • witt_lift_matrix_condition A.toNormalizedMeasureAction Z) ≤ 1 := by
    rw [MetricCone.dist_smul_smul, h_loc_16547]
    calc t * dist y₀ (witt_lift_matrix_condition A.toNormalizedMeasureAction Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left hd₀ exc_101.le
      _ = 1 := bounded_field_representation_one
  refine ⟨z, hf, hN.mono h_loc_19003, ?_, ?_, fun P => ?_⟩
  · nlinarith
  · calc dist z (t.toNNReal • witt_lift_matrix_condition A.toNormalizedMeasureAction Z)
          ≤ dist z (t.toNNReal • y₀) + dist (t.toNNReal • y₀) (t.toNNReal • witt_lift_matrix_condition A.toNormalizedMeasureAction Z) :=
            dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h_lt_573 polynomial_criterion_of_level_bounds
      _ = 3 := by norm_num
  · have h1 : dist (A.map_105 P z) (A.map_105 P (t.toNNReal • y₀)) ≤ 2 := by
      have := (DenseRationalPlaceSystem.dist_map_to_residue_field_le P).dist_le_mul z (t.toNNReal • y₀)
      simp only [NNReal.coe_one, one_mul] at this
      linarith
    have h2 : dist (A.map_105 P (t.toNNReal • y₀)) (t.toNNReal • witt_lift_matrix_condition (A.res P) Z) ≤ 1 := by
      rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, h_loc_16547]
      calc t * dist (A.map_105 P y₀) (witt_lift_matrix_condition (A.res P) Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left (hP₀ P) exc_101.le
        _ = 1 := bounded_field_representation_one
    calc dist (A.map_105 P z) (t.toNNReal • witt_lift_matrix_condition (A.res P) Z)
          ≤ dist (A.map_105 P z) (A.map_105 P (t.toNNReal • y₀)) +
            dist (A.map_105 P (t.toNNReal • y₀)) (t.toNNReal • witt_lift_matrix_condition (A.res P) Z) := dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h1 h2
      _ = 3 := by norm_num

end com_125
