module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.SublatticeWeightTop_M83406

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

namespace Ext.ArithmeticVolume_3
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem basis_card_pos : 0 < Fintype.card h.D := by
  rw [← Module.finrank_eq_card_basis h.b]
  exact Module.finrank_pos

theorem eventually_bounded_ratio_multiplier_1 (U : h.A.M.Sub Unit) : Fin_101.eta_100 (h.ext Unit U) = Fin_101.eta_100 U := by
  have h1 := h.rank_map_eq_card_mul (h.ext Unit U)
  rw [h.ext_of_sum_coordinates, Fin_101.product_dimension_eq_sum] at h1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast basis_card_pos h
  exact (mul_left_cancel₀ hd.ne' h1).symm

theorem extension_top : h.ext Unit ⊤ = ⊤ := by
  apply h.e_inj Unit
  rw [h.ext_of_sum_coordinates, map_top]
  simp

theorem exists_extension_infinite_place (U V : h.A.M.Sub Unit) : h.ext Unit (U ⊓ V) = h.ext Unit U ⊓ h.ext Unit V := by
  apply h.e_inj Unit
  rw [map_inf (h.e Unit), h.ext_of_sum_coordinates, h.ext_of_sum_coordinates, h.ext_of_sum_coordinates]
  exact (int_102.Sub.weighted_product_inf _ _)

def extend_derivation_fraction_field (y : h.A.M.F) : h.W.M.F :=
  Mri_100.ultraproduct_order_hom_transfer (h.ext Unit) (fun U => eventually_bounded_ratio_multiplier_1 h U) (extension_top h) y

theorem eq_piecewise_filtration (x : configuration_space prime_measure_index) (hx : x.EventualResidueModel) : h.W.F x = extend_derivation_fraction_field h (h.A.F x) :=
  Mri_100.ext (funext fun a => by simp [extend_derivation_fraction_field, Mri_100.map_filtration_step, h.step_eq_ext x a hx])

theorem extend_modular_transition (y : h.A.M.F) {δ θ : ℝ} (hδ : 0 < δ) :
    extend_derivation_fraction_field h (y.modular_transition δ θ hδ) = (extend_derivation_fraction_field h y).modular_transition δ θ hδ :=
  Mri_100.ext (funext fun a => by simp [extend_derivation_fraction_field, Mri_100.map_filtration_step, Mri_100.rounded_filtration_step])

theorem extend_prime_weight (y : h.A.M.F) (a : ℝ≥0) : extend_derivation_fraction_field h (y.prime_weight_bound_of_uniform_estimate a) = (extend_derivation_fraction_field h y).prime_weight_bound_of_uniform_estimate a :=
  Mri_100.transfer_smul_1 _ _ _ a y

theorem weight_parity_of_derivation_extension {y : h.A.M.F} (hy : h.A.type_a_weight_parity_condition y) : h.type_a_weight_parity_condition (extend_derivation_fraction_field h y) := by
  refine ⟨?_, fun a => ?_⟩
  · have : Set.range (extend_derivation_fraction_field h y).step = (h.ext Unit) '' Set.range y.step := by
      ext U; simp [extend_derivation_fraction_field, Mri_100.map_filtration_step]
    rw [this]; exact hy.1.image _
  · simp only [extend_derivation_fraction_field, Mri_100.map_filtration_step]
    exact h.generated_sublattice_ext _ (hy.2 a)

theorem height_extension_eq_degree {y : h.A.M.F} (hy : h.A.type_a_weight_parity_condition y) : h.height_1 (extend_derivation_fraction_field h y) = h.deg.D y := by
  simp only [Ext.height_1, SubspaceDegree.D, extend_derivation_fraction_field, Mri_100.map_filtration_step]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => h.finite_statistic_ext _ (hy.2 a))

theorem prime_local_tests_extend_fraction_field_eq (y : h.A.M.F) : isi_100 (extend_derivation_fraction_field h y) = isi_100 y := by
  have h0 : extend_derivation_fraction_field h 0 = 0 := Mri_100.order_transfer_zero _ _ _
  unfold isi_100
  rw [← h0]
  exact (Mri_100.isometry_ultraproduct_transfer _ _ _ (exists_extension_infinite_place h)).dist_eq y 0

end Ext.ArithmeticVolume_3

namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

open Ext.ArithmeticVolume_3 in
theorem transition_weight_parity (x : configuration_space prime_measure_index) (hx : x.EventualResidueModel) {δ θ : ℝ} (hδ : 0 < δ) (a : ℝ≥0) :
    (h.type_a_weight_parity_condition (((h.W.F x).modular_transition δ θ hδ).prime_weight_bound_of_uniform_estimate a) ↔ h.A.type_a_weight_parity_condition (((h.A.F x).modular_transition δ θ hδ).prime_weight_bound_of_uniform_estimate a)) ∧
      h.height_1 (((h.W.F x).modular_transition δ θ hδ).prime_weight_bound_of_uniform_estimate a) = h.deg.D (((h.A.F x).modular_transition δ θ hδ).prime_weight_bound_of_uniform_estimate a) := by
  have hA := (h.exists_bihomogeneous_coordinates.differential_height_data_of_coordinates_2 x δ θ hδ a hx).1
  have hE : ((h.W.F x).modular_transition δ θ hδ).prime_weight_bound_of_uniform_estimate a = extend_derivation_fraction_field h.toExt (((h.A.F x).modular_transition δ θ hδ).prime_weight_bound_of_uniform_estimate a) := by
    rw [eq_piecewise_filtration h.toExt x hx, extend_prime_weight, extend_modular_transition]
  rw [hE]
  exact ⟨⟨fun _ => hA, fun _ => weight_parity_of_derivation_extension h.toExt hA⟩, height_extension_eq_degree h.toExt hA⟩

open Ext.ArithmeticVolume_3 in
theorem residue_model_values_eq (x : configuration_space prime_measure_index) (hx : x.EventualResidueModel) : isi_100 (h.W.F x) = isi_100 (h.A.F x) := by
  rw [eq_piecewise_filtration h.toExt x hx, prime_local_tests_extend_fraction_field_eq]

theorem eventually_number_field_condition : ∃ c : ℝ, ∀ extension_set_of_finset ≥ c, h.residue_transition_parity_and_height_bound extension_set_of_finset := by
  refine ⟨2000, fun extension_set_of_finset hc x δ θ hδ a hx => ?_⟩
  obtain ⟨hiff, h_loc_19600⟩ := h.transition_weight_parity x hx hδ a
  obtain ⟨hA, hD⟩ := h.exists_bihomogeneous_coordinates.differential_height_data_of_coordinates_2 x δ θ hδ a hx
  refine ⟨hiff.2 hA, ?_⟩
  rw [h_loc_19600, h.residue_model_values_eq x hx]
  have hn : 0 ≤ isi_100 (h.A.F x) + δ := add_nonneg (matrix_norm_nonneg _) hδ.le
  exact hD.trans (mul_le_mul_of_nonneg_right hc hn)

end MaskedCoefficientBounds

end com_125.Field
