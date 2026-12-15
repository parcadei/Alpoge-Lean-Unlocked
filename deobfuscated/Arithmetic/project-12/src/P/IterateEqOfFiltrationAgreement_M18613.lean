module

public import P.MultiplierEqMinorCriterion_M90576
public import P.EstimateAddLimitLeTranslate_M77331
import P.WeightSubLeBilinear_M99573
import P.WeightedMatrixConditions_M27107

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

namespace IterateGrowthBounds
theorem projective_specialization_shift (j : ℕ) (s : OnePoint K) (c : CoreHypotheses M) : ∃ F : IterateGrowthBounds Λ M →o M.Sub Unit, (∀ x, val (F x) = val x) ∧
    F ⊤ = ⊤ ∧ ∀ i 𝔟 h, F (gen Λ (j + i) 𝔟 h) = 𝔟.matrix_action_value (projective_point_matrix (Λ.coordinate_derivative_of_simple_root (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (PolynomialDistribution_1.exists_generator_preserving_order_hom j s c).imp fun _ h => ⟨h.val, h.top, h.gen⟩
def iterate_eq_of_filtration_agreement (j : ℕ) (s : OnePoint K) (c : CoreHypotheses M) : IterateGrowthBounds Λ M →o M.Sub Unit := (projective_specialization_shift j s c).choose
theorem val_iterate_eq (j : ℕ) (s : OnePoint K) (c : CoreHypotheses M) (x : IterateGrowthBounds Λ M) : val (iterate_eq_of_filtration_agreement j s c x) = val x :=
  (projective_specialization_shift j s c).choose_spec.1 x
theorem iterate_top (j : ℕ) (s : OnePoint K) (c : CoreHypotheses M) : iterate_eq_of_filtration_agreement j s c (⊤ : IterateGrowthBounds Λ M) = ⊤ :=
  (projective_specialization_shift j s c).choose_spec.2.1
theorem projective_value_specialization (j : ℕ) (s : OnePoint K) (c : CoreHypotheses M) (i : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) :
    iterate_eq_of_filtration_agreement j s c (gen Λ (j + i) 𝔟 h) = 𝔟.matrix_action_value (projective_point_matrix (Λ.coordinate_derivative_of_simple_root (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (projective_specialization_shift j s c).choose_spec.2.2 i 𝔟 h
private theorem measure_polynomial_spec (j : ℕ) (s : OnePoint K) (c : CoreHypotheses M) : PolynomialDistribution_1.GeneratorPreservingMap j s c (iterate_eq_of_filtration_agreement (Λ := Λ) j s c) :=
  ⟨val_iterate_eq j s c, projective_value_specialization j s c⟩
end IterateGrowthBounds

namespace TranscendentalParameter
def matrix_action_value (ξ : TranscendentalParameter Λ M) (j : ℕ) (s : OnePoint K) (c : CoreHypotheses M) : M.F :=
  Mri_100.ultraproduct_order_hom_transfer (IterateGrowthBounds.iterate_eq_of_filtration_agreement j s c) (IterateGrowthBounds.val_iterate_eq j s c) (IterateGrowthBounds.iterate_top j s c) ξ
variable (ξ η : TranscendentalParameter Λ M) (j : ℕ) (s : OnePoint K) (c : CoreHypotheses M)
theorem theta_level_matrix_action : (ξ.matrix_action_value j s c).exists_computable_theta_level = ξ.exists_computable_theta_level := Mri_100.filtration_map_level _ _ _ ξ
theorem integrality_matrix_action : isi_100 (ξ.matrix_action_value j s c) = isi_100 ξ := (Mri_100.pairing_le_and_norm_eq _ _ _ ξ ξ).2
theorem bilinear_form_matrix_action : matrix_family_bilinear_form ξ η ≤ matrix_family_bilinear_form (ξ.matrix_action_value j s c) (η.matrix_action_value j s c) := (Mri_100.pairing_le_and_norm_eq _ _ _ ξ η).1
theorem matrix_action_nonexpansive : dist (ξ.matrix_action_value j s c) (η.matrix_action_value j s c) ≤ dist ξ η := by
  simpa [matrix_action_value] using (Mri_100.lipschitz_with_one_pullback _ (IterateGrowthBounds.val_iterate_eq j s c) (IterateGrowthBounds.iterate_top j s c)).dist_le_mul ξ η
theorem matrix_action_value_smul (a : ℝ≥0) : matrix_action_value (a • ξ) j s c = a • ξ.matrix_action_value j s c := Mri_100.filtration_map_smul_1 _ _ _ a ξ
theorem matrix_action_eq_adjoint (y : M.F) : (algebraic_relation_of_cofinite_specializations Λ y).matrix_action_value j s c = c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y :=
  Mri_100.ext (funext fun _ => (IterateGrowthBounds.measure_polynomial_spec j s c).algebraic_relation_of_cofinite_specializations _)
theorem matrix_action_filtration_compatible : Mri_100.weighted_witt_matrix_condition c.z c.z' (ξ.matrix_action_value j s c) := fun _ => (IterateGrowthBounds.measure_polynomial_spec j s c).the_104 _
theorem matrix_action_eq_coordinate_value (hz : c.z = 0) : ξ.matrix_action_value j s c = ξ.exi_113 s := Mri_100.ext (funext fun _ => (IterateGrowthBounds.measure_polynomial_spec j s c).exists_bounded_local_ideal_expansion hz _)
theorem matrix_action_successor_scale : ξ.matrix_action_value (j + 1) s (c.smul Λ.q) = ξ.matrix_action_value j s c :=
  Mri_100.ext (funext fun _ => (IterateGrowthBounds.measure_polynomial_spec _ s _).plane_interpolation_bound (IterateGrowthBounds.measure_polynomial_spec j s c).resolution_step_of_smooth _)
theorem matrix_action_shift_invariant (c' : CoreHypotheses M) (m : ℤ) (hz : c'.z = c.z.represents_ultralimit_scalar_action m) (hz' : c'.z' = c.z'.represents_ultralimit_scalar_action (-m)) :
    ξ.matrix_action_value j s c' = ξ.matrix_action_value j s c :=
  Mri_100.ext (funext fun _ => (IterateGrowthBounds.measure_polynomial_spec j s c').plane_interpolation_bound ((IterateGrowthBounds.measure_polynomial_spec j s c).congr m hz hz') _)
theorem _root_.Ari_102.weighted_atlas_transform.FixedPairDecomposition.projective_matrix_action_formula (b : FixedPairDecomposition M) :
    (b.backward_orbit_parameter Λ j).matrix_action_value j s c = b.matrix_action_value (projective_point_matrix (Λ.coordinate_derivative_of_simple_root j s)) (by rw [det_projective_point_matrix]; exact one_ne_zero) c :=
  Mri_100.ext (funext fun a => (IterateGrowthBounds.measure_polynomial_spec j s c).map_generator_eq_backward_orbit (b.step a) (b.deg a))
theorem matrix_action_equivariant [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.exists_polynomial_mobius_transform γ).matrix_action_value j s c = ξ.matrix_action_value j (γ • s) c :=
  Mri_100.ext (funext fun _ => (IterateGrowthBounds.measure_polynomial_spec j _ c).exists_polynomial_mobius_transform γ (IterateGrowthBounds.measure_polynomial_spec j s c) rfl _)
theorem measure_preserving_hom_extension {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (c' : CoreHypotheses N)
    (hz : c'.z = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z) (hz' : c'.z' = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z') :
    (ξ.hom φ hφ).matrix_action_value j s c' = Fin_101.map_mem_cone_of_maps_generators φ hφ (ξ.matrix_action_value j s c) :=
  Mri_100.ext (funext fun _ => (IterateGrowthBounds.measure_polynomial_spec j s c).hom φ hφ (IterateGrowthBounds.measure_polynomial_spec j s c') hz hz' _)
theorem transformed_action_estimate (y : M.F) : estimate_of_single_depth_weight s y ξ - estimate_of_single_depth_weight s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    matrix_family_bilinear_form (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ (Λ.Q j)⁻¹ • c.z') (ξ.matrix_action_value j s c) := (IterateGrowthBounds.measure_polynomial_spec j s c).weight_sub_le_bilinear y ξ
theorem filtration_eq_of_compl_steps (c' : CoreHypotheses M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, finite_lattice_configuration A B (c.z.step a) ∧ finite_lattice_configuration A B (c.z'.step a) ∧ finite_lattice_configuration A B (c'.z.step a) ∧
      finite_lattice_configuration A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (a : ℝ) :
    Con_101.is_term_conditional_prod ((ξ.matrix_action_value j s c).step a) ((ξ.matrix_action_value j s c').step a) ≤ 4 * Fin_101.eta_100 B :=
  (IterateGrowthBounds.measure_polynomial_spec j s c).generator_maps_agree_on_summand (IterateGrowthBounds.measure_polynomial_spec j s c') hAB hs he _
theorem weighted_condition_matrix_action {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hξ : ∀ t, Mri_100.weighted_witt_matrix_condition n n' (ξ.exi_113 t))
    (hz : Mri_100.weighted_witt_matrix_condition n n' c.z) (hz' : Mri_100.weighted_witt_matrix_condition n n' c.z') : Mri_100.weighted_witt_matrix_condition n n' (ξ.matrix_action_value j s c) :=
  fun a => (IterateGrowthBounds.measure_polynomial_spec j s c).filtration_compatibility_of_pointwise hn hz hz' fun t => hξ t a
end TranscendentalParameter
end weighted_atlas_transform
end Ari_102
