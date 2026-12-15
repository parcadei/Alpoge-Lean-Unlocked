module
public import P.ExistsRatOfHeightBound_M88502
public import P.ExistsFiltrationApproximation_M82896
public import P.IsRatSmul_M97998
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.MapToResidueFieldSmul_M56492

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_box_approximation (w : FlatUltrafilterModel L) {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) {σ t : ℝ} (hσ : 1 ≤ σ)
    (hH : Ari_102.PrimeLocalAnalysis.H Z ≤ σ ^ 2) (ht : 1 ≤ t) {R₀ : ℕ}
    (hR₀ : t * 20 * σ * (1 + Real.log (σ * t)) + 3 ≤ R₀) :
    ∃ y : w.W.M.F, w.type_a_weight_parity_condition y ∧ is_bounded_integral_filtration y R₀ ∧ w.height_1 y ≤ w.extension_set_of_finset * (t * σ + t + 1) ∧
      dist y (t.toNNReal • witt_lift_matrix_condition w.W Z) ≤ 3 ∧
      (∀ p : PadicComplexValuation L, dist (w.map_105 p y) (t.toNNReal • witt_lift_matrix_condition (w.A.res p.1.P) Z) ≤ 3) ∧
      ∀ P ∈ w.GermExpressionBound, dist (w.dist_le_of_rare_residue_error P y) (t.toNNReal • witt_lift_matrix_condition (w.A.res P) Z) ≤ 3 := by
  have exc_101 : (0 : ℝ) < t := by linarith
  have hδ : (0 : ℝ) < 1 / t := by positivity
  have hδ₁ : 1 / t ≤ 1 := by rw [div_le_one exc_101]; exact ht
  obtain ⟨y₀, hy₀, hd₀, -⟩ := exists_rat_of_height_bound w int_109 hσ hδ hδ₁ hH
  obtain ⟨z, N, hf, hN, h_le_6503, -, hD, h_lt_573⟩ := exists_scaled_rational_approximation w hy₀ ht
  have exh_100 : σ / (1 / t) = σ * t := by field_simp
  rw [exh_100] at h_le_6503
  have h_loc_19003 : N ≤ R₀ := by
    have : (N : ℝ) ≤ R₀ := by nlinarith
    exact_mod_cast this
  have h_loc_16547 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ exc_101.le
  have bounded_field_representation_one : t * (1 / t) = 1 := by field_simp
  have extension_size_le : (0 : ℝ) ≤ w.extension_set_of_finset := le_trans (Nat.cast_nonneg _) w.radial_contraction.finite_conjugates_of_integral_tuple
  have polynomial_criterion_of_level_bounds : dist (t.toNNReal • y₀) (t.toNNReal • witt_lift_matrix_condition w.W Z) ≤ 1 := by
    rw [MetricCone.dist_smul_smul, h_loc_16547]
    calc t * dist y₀ (witt_lift_matrix_condition w.W Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left hd₀ exc_101.le
      _ = 1 := bounded_field_representation_one
  have h_loc_7251 : ∀ p : PadicComplexValuation L, dist (w.map_105 p z) (t.toNNReal • witt_lift_matrix_condition (w.A.res p.1.P) Z) ≤ 3 := by
    intro p
    have h1 : dist (w.map_105 p z) (w.map_105 p (t.toNNReal • y₀)) ≤ 2 :=
      (com_125.Field.MaskedCoefficientBounds.dist_map_to_residue_field_le w.toMaskedCoefficientBounds p z (t.toNNReal • y₀)).trans h_lt_573
    have hF : w.map_105 p (witt_lift_matrix_condition w.W Z) = witt_lift_matrix_condition (w.A.res p.1.P) Z :=
      com_125.Field.MaskedCoefficientBounds.map_to_residue_field_apply_of_eventual_model w.toMaskedCoefficientBounds p _ (eventual_residue_model_of_local int_109)
    have h2 : dist (w.map_105 p (t.toNNReal • y₀)) (t.toNNReal • witt_lift_matrix_condition (w.A.res p.1.P) Z) ≤ 1 := by
      have hs : w.map_105 p (t.toNNReal • y₀) = t.toNNReal • w.map_105 p y₀ := GradedCoefficientSystem.map_to_residue_field_smul_2 _ _ _
      rw [hs, ← hF, MetricCone.dist_smul_smul, h_loc_16547]
      calc t * dist (w.map_105 p y₀) (w.map_105 p (witt_lift_matrix_condition w.W Z)) ≤ t * (1 / t) :=
            mul_le_mul_of_nonneg_left ((com_125.Field.MaskedCoefficientBounds.dist_map_to_residue_field_le w.toMaskedCoefficientBounds p _ _).trans hd₀) exc_101.le
        _ = 1 := bounded_field_representation_one
    calc dist (w.map_105 p z) (t.toNNReal • witt_lift_matrix_condition (w.A.res p.1.P) Z)
          ≤ dist (w.map_105 p z) (w.map_105 p (t.toNNReal • y₀)) +
            dist (w.map_105 p (t.toNNReal • y₀)) (t.toNNReal • witt_lift_matrix_condition (w.A.res p.1.P) Z) := dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h1 h2
      _ = 3 := by norm_num
  refine ⟨z, hf, hN.mono h_loc_19003, ?_, ?_, h_loc_7251, fun P hP => ?_⟩
  · calc w.height_1 z ≤ t * (w.extension_set_of_finset * (σ + 1)) := hD
      _ ≤ w.extension_set_of_finset * (t * σ + t + 1) := by nlinarith
  · calc dist z (t.toNNReal • witt_lift_matrix_condition w.W Z)
          ≤ dist z (t.toNNReal • y₀) + dist (t.toNNReal • y₀) (t.toNNReal • witt_lift_matrix_condition w.W Z) :=
            dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h_lt_573 polynomial_criterion_of_level_bounds
      _ = 3 := by norm_num
  · rw [FlatUltrafilterModel.residue_map_eq_of_prime w hP]
    exact h_loc_7251 (w.pair_of_node_eq_some P hP)

end com_125.Field.Quantitative_1
