module
public import P.ScaledFiltrationEquivariantLe_M14477
public import P.NeighborhoodLeCoefficientBound_M03230
public import P.MatrixActionWeightLe_M59409
public import P.ResidueMapFiberCompatibility_M61104

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem equivariant_coefficient_bound (c : FixedPairDecomposition M) (k : ℕ) (a₀ : ℝ≥0) : (Z.scaled_filtration_equivariant_le c k a₀).coefficient_bound_of_algebraic_independence ≤ c.coefficient_bound_of_algebraic_independence / ((k : ℝ) * a₀) := by
  rw [Z.normalized_coefficient_bound_eq]
  exact div_le_div_of_nonneg_right (Z.transcendental_coefficient_bound_le c) (by positivity)

theorem bounded_filtration_residue_distance (c : FixedPairDecomposition M) (k : ℕ) (a₀ : ℝ≥0) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (prime_field_alg_closure P)} (hgx : g.map ι = projective_point_matrix x) {y : M.F} {n : ℕ} (hy : is_bounded_integral_filtration y n) {w : R.F}
    (hw : dist w (Z.map_105 y) ≤ 3) {q : ℕ} (hq : 2 * n ≤ q) {Or : ℝ} (hOr : Z.valuation_neighborhood_condition c x q ≤ Or) :
    (c.matrix_action_weight (toF g) y n - Or - 6 * isi_100 (Z.transcendental_parameter_1 c)) / ((k : ℝ) * a₀) ≤ TranscendentalParameter.estimate_of_single_depth_weight x w (Z.scaled_filtration_equivariant_le c k a₀) := by
  have h1 := Z.matrix_action_weight_le_2 c hg hgx hy hq
  have h2 := TranscendentalParameter.weight_sub_le_dist_mul_sqrt (ξ := Z.transcendental_parameter_1 c) (s := x) (z := Z.map_105 y) (z' := w)
  have h3 : dist (Z.map_105 y) w ≤ 3 := by rw [dist_comm]; exact hw
  have hn := MetricCone.matrix_norm_nonneg (Z.transcendental_parameter_1 c)
  have h4 := mul_le_mul_of_nonneg_right h3 hn
  rw [Z.single_depth_weight_bound]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem filtration_residue_ball_estimate (c : FixedPairDecomposition M) (k : ℕ) (a₀ : ℝ≥0) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (prime_field_alg_closure P)} (hgx : g.map ι = projective_point_matrix x) {y : M.F} {n : ℕ} (hy : is_bounded_integral_filtration y n) {w : R.F}
    (hw : dist w (Z.map_105 y) ≤ 3) :
    (c.matrix_action_weight (toF g) y n - c.coefficient_bound_of_algebraic_independence - 6 * isi_100 (Z.transcendental_parameter_1 c)) / ((k : ℝ) * a₀) ≤
      TranscendentalParameter.estimate_of_single_depth_weight x w (Z.scaled_filtration_equivariant_le c k a₀) - (Z.scaled_filtration_equivariant_le c k a₀).coefficient_bound_of_algebraic_independence := by
  have hb := Z.neighborhood_le_coefficient_bound c {x} (2 * n)
  rw [Finset.sum_singleton] at hb
  have h1 := Z.matrix_action_weight_le_2 c hg hgx hy (le_refl (2 * n))
  have h2 := TranscendentalParameter.weight_sub_le_dist_mul_sqrt (ξ := Z.transcendental_parameter_1 c) (s := x) (z := Z.map_105 y) (z' := w)
  have h3 : dist (Z.map_105 y) w ≤ 3 := by rw [dist_comm]; exact hw
  have hn := MetricCone.matrix_norm_nonneg (Z.transcendental_parameter_1 c)
  have h4 := mul_le_mul_of_nonneg_right h3 hn
  rw [Z.single_depth_weight_bound, Z.normalized_coefficient_bound_eq, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem residue_backward_orbit_specialization_1 {m : ℕ} (D : weighted_atlas_transform.Data_1 M m) (k : ℕ) (a₀ : ℝ≥0) (y : M.F) :
    (∑ v, matrix_family_bilinear_form (D.z v) y) / ((k : ℝ) * a₀) ≤ matrix_family_bilinear_form (Z.scaled_filtration_equivariant_le D.exi_107 k a₀) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (residue_backward_orbit P) (Z.map_105 y)) := by
  have h := Z.residue_backward_orbit_specialization D y
  rw [scaled_filtration_equivariant_le, MetricCone.bilinear_form_smul_left, div_eq_inv_mul, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end GradedCoefficientSystem

end com_125.Field
