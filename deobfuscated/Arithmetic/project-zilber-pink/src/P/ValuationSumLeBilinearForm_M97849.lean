module
public import P.LocalSumAddBaseLeBound_M32287
public import P.MeasureMapDifferenceBound_M10757
public import P.ResidueMapPreservesInvariants_M93060
public import P.BoundedFiltrationResidue_M22073
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.IntegrableAndPairingEqIntegral_M76341
public import P.IntegrableStepSubIndicator_M81303
public import P.TendstoBilinearForm_M31527

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem valuation_sum_le_bilinear_form {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) {y : M.F} {n : ℕ} (hy : is_bounded_integral_filtration y n) (V : Finset (OnePoint (prime_field_alg_closure P)))
    (hV : OnePoint.infty ∉ V) (q : ℕ) {p : prime_field_alg_closure P × prime_field_alg_closure P} (hp : p ≠ 0) :
    𝔟.matrix_action_weight (projective_point_matrix OnePoint.infty) y n - 𝔟.coefficient_bound_of_algebraic_independence + ∑ x ∈ V, Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x q ≤
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((Z.restrict_model 𝔟).exi_113 p)) (Z.map_105 y) := by
  obtain ⟨hfd, -, -, -⟩ := Z.model_transform_bounds h
  set g : Matrix (Fin 2) (Fin 2) O := !![0, 1; -1, 0] with h_arg_11927
  have hg : g.det = 1 := by simp [h_arg_11927, Matrix.det_fin_two]
  have hgx : g.map ι = projective_point_matrix OnePoint.infty := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h_arg_11927, projective_point_matrix]
  have constantH_1 : toF g = projective_point_matrix (OnePoint.infty : OnePoint 𝔽) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h_arg_11927, projective_point_matrix, toF]
  set q' := max q (2 * n) with hq'
  have hG := Z.matrix_action_weight_bound h hg hgx hy (q := q') (le_max_right _ _)
  rw [constantH_1] at hG
  classical
  have hB := Z.ultrascale_sqrt_bound h (insert OnePoint.infty V) q'
  rw [Finset.sum_insert hV] at hB
  have hO : ∑ x ∈ V, Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x q ≤ ∑ x ∈ V, Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x q' :=
    Finset.sum_le_sum fun x _ => Z.valuation_exponent_mono h x (le_max_left _ _)
  have h_loc_10199 : (projective_point_matrix (OnePoint.infty : OnePoint (prime_field_alg_closure P))).det ≠ 0 := by
    rw [det_projective_point_matrix]; exact one_ne_zero
  let D : Data_1 R 1 :=
    { g := fun _ => projective_point_matrix OnePoint.infty
      det := fun _ => h_loc_10199
      exists_uniform_weight_relation := fun v w hvw => absurd (Subsingleton.elim v w) hvw
      z := fun _ => Z.map_105 y
      R := fun _ => n
      int := fun _ => Z.bounded_filtration_residue hy }
  have hD := D.model_fiber_comparison hfd hp
  rw [fiber_eq_at_nonzero D p hp] at hD
  have exists_weighted_homogeneous_monic_relation : D.model_configuration_size (Z.restrict_model 𝔟) =
      (Z.restrict_model 𝔟).matrix_action_weight (projective_point_matrix OnePoint.infty) (Z.map_105 y) n - (Z.restrict_model 𝔟).coefficient_bound_of_algebraic_independence := by
    simp [Data_1.model_configuration_size, D]
  rw [exists_weighted_homogeneous_monic_relation] at hD
  linarith

theorem bounded_filtration_decomposition (c : FixedPairDecomposition M) {y : M.F} {n : ℕ} (hy : is_bounded_integral_filtration y n) (V : Finset (OnePoint (prime_field_alg_closure P)))
    (hV : OnePoint.infty ∉ V) (q : ℕ) {p : prime_field_alg_closure P × prime_field_alg_closure P} (hp : p ≠ 0) :
    c.matrix_action_weight (projective_point_matrix OnePoint.infty) y n - c.coefficient_bound_of_algebraic_independence + ∑ x ∈ V, Z.valuation_neighborhood_condition c x q ≤ matrix_family_bilinear_form (Z.map_105 y) (Z.residue_pair_value_2 c p) := by
  have hg : (projective_point_matrix (OnePoint.infty : OnePoint 𝔽)).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).matrix_action_weight (projective_point_matrix OnePoint.infty) y n - if a < 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0 :=
    PolynomialIntegrals.integrable_step_sub_indicator_2 c (fun 𝔟 => 𝔟.matrix_action_weight (projective_point_matrix OnePoint.infty) y n)
      (by rw [PolynomialIntegrals.const_model_transform_eq hg hy, MeasureDifferentiation.bilinear_bot_left])
      (by rw [PolynomialIntegrals.const_model_transform_eq hg hy, Mri_100.pairing_top_eq])
  have hD : MeasureTheory.Integrable fun a => (c.step a).coefficient_bound_of_algebraic_independence := PolynomialIntegrals_3.integrable_step_coefficient c
  have hO : ∀ x ∈ V, MeasureTheory.Integrable fun a => Z.valuation_pow_degree_le_of_total_degree_le (c.step a) x q :=
    fun x _ => Z.integrable_step_valuation c x q
  obtain ⟨hG, hip⟩ := PolynomialIntegrals.integrable_and_pairing_eq_integral (Z.residue_pair_value_2 c p) (Z.map_105 y)
  have hm : (Z.map_105 y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average := (Z.residue_map_preserves_invariants y).1
  have exists_square_parameter_configuration : ∀ a, (Z.residue_pair_value_2 c p).step a = (Z.restrict_model (c.step a)).exi_113 p := fun a => by
    simp only [residue_pair_value_2, FixedPairDecomposition.exi_113, IsCompleteFiltration.step_eq_1, restrict_fixed_pair]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a, ((c.step a).matrix_action_weight (projective_point_matrix OnePoint.infty) y n - if a < 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) -
      (c.step a).coefficient_bound_of_algebraic_independence + ∑ x ∈ V, Z.valuation_pow_degree_le_of_total_degree_le (c.step a) x q ≤
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((Z.residue_pair_value_2 c p).step a)) (Z.map_105 y) - if a < 0 then (Z.map_105 y).mul_volume_ball_le_lintegral_of_circle_average else 0 := by
    intro a
    have h := Z.valuation_sum_le_bilinear_form (c.deg a) hy V hV q hp
    rw [exists_square_parameter_configuration a, hm]
    split_ifs <;> linarith
  have hsum : ∫ a, ∑ x ∈ V, Z.valuation_pow_degree_le_of_total_degree_le (c.step a) x q = ∑ x ∈ V, Z.valuation_neighborhood_condition c x q :=
    MeasureTheory.integral_finsetSum _ hO
  rw [matrix_family_pairing_comm]
  calc c.matrix_action_weight (projective_point_matrix OnePoint.infty) y n - c.coefficient_bound_of_algebraic_independence + ∑ x ∈ V, Z.valuation_neighborhood_condition c x q
      = ∫ a, (((c.step a).matrix_action_weight (projective_point_matrix OnePoint.infty) y n - if a < 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) -
          (c.step a).coefficient_bound_of_algebraic_independence + ∑ x ∈ V, Z.valuation_pow_degree_le_of_total_degree_le (c.step a) x q) := by
        have e1 := MeasureTheory.integral_add (hF.sub hD) (MeasureTheory.integrable_finsetSum V hO)
        have e2 := MeasureTheory.integral_sub hF hD
        simp only [Pi.sub_apply] at e1
        have spe_100 : c.matrix_action_weight (projective_point_matrix OnePoint.infty) y n =
            ∫ a, ((c.step a).matrix_action_weight (projective_point_matrix OnePoint.infty) y n - if a < 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) := rfl
        have finite_prime_condition_of_max_valuation_diff : c.coefficient_bound_of_algebraic_independence = ∫ a, (c.step a).coefficient_bound_of_algebraic_independence := rfl
        rw [e1, e2, hsum, spe_100, finite_prime_condition_of_max_valuation_diff]
    _ ≤ ∫ a, (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((Z.residue_pair_value_2 c p).step a)) (Z.map_105 y) - if a < 0 then (Z.map_105 y).mul_volume_ball_le_lintegral_of_circle_average else 0) :=
        MeasureTheory.integral_mono ((hF.sub hD).add (MeasureTheory.integrable_finsetSum V hO)) hG exists_ad_nilpotent_eigenvector_of_row_pairings
    _ = matrix_family_bilinear_form (Z.residue_pair_value_2 c p) (Z.map_105 y) := hip.symm

end GradedCoefficientSystem

end com_125.Field
