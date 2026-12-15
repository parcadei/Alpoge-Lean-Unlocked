import P.ModelLiftingPrinciples_M75159
import P.DegreeLtTwoCases_M07280
import P.DifferentialMemPowSmul_M98331
import P.WittAddCoeffOne_M63147
import P.ExistsPadeApproximants_M40048
import P.HomogeneousCoordinateTransform_M08984
import P.MemWeightFiltrationMono_M71846
import P.AevalMemWeightFiltration_M89340
import P.NumberFieldIntegrality_M41738
import P.PolynomialIdentityOfValuationAndBound_M11180
import P.ArchimedeanEstimate_M74105
import P.ExpPosLogEqMax_M37674
import P.AdmissibleFamilyEstimate_M85508
import P.LogTermsLeFractionalPowers_M93260
import P.InfinitePlaceApplyLeHouse_M29761
import P.GrowthBoundOfSquarefreeSpecialization_M20011
import P.WittLevelRepresentationBound_M33494

namespace w_arith.Flat.LieFactorIsomorphism
open w_arith.AllDegreesForm_1

theorem model_lifting_principles_1 : ModelLiftingPrinciples where
  two := vanishing_differential_condition
  loc := number_field_multivariate_polynomial_condition
  second := polynomial_relation_identity
  mat_110 := polynomial_evaluation_condition_holds
  theta_table_of_lists := polynomial_elimination_condition_holds_7
  mono := squarefree_specialization_1
  step := fixed_degree_log_reduction_1
  filtered_piece_le_homogeneous_image := number_field_integrality_16
  base := polynomial_identity_of_valuation_and_bound
  choice := archimedean_estimate_4
  witt_variable_renaming_of_polynomial_bounds := dedekind_number_field_criterion_8
  finite := admissible_family_estimate
  infinite := dedekind_ring_of_decomposition_and_independence
  sums_1 := dedekind_field_bound_holds_1
  cover := growth_bound_of_squarefree_specialization
  slope := ring_of_integers_condition_5

end w_arith.Flat.LieFactorIsomorphism
