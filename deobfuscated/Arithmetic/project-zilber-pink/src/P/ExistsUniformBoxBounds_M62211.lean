module

public import P.TruncatedStepApply_M93616
public import P.MeasureBoundOfDegreeDefect_M33033
public import P.UnimodularTupleEstimate_M35638
public import P.LogTwoLeLogProduct_M64505
public import P.LogTwoMulMulNonneg_M33237
public import P.PrimeBoundOfAffineEnlargement_M41544
public import P.PrimeBoundOfAdditiveEnlargement_M54796
public import P.RationalMatrixWeightOfBoundedFiltratio_M32058
public import P.ScaleRadiusOfBoundedFiltration_M81088

@[expose] public section

namespace com_125.EquivariantRadialContraction

theorem exists_uniform_box_bounds : ∀ (A : Ari_102.DenseRationalPlaceSystem) (d : Ari_102.SubspaceDegree A), d.UniformBoxBounds 2000 := fun _ d =>
  { nonneg := by norm_num
    differential_height_data_of_coordinates_2 := prime_estimate_of_constant_le d integral_constant_pi_le
    box := measure_bound_of_degree_defect d (by norm_num)
    prime_set_condition_8 := prime_bound_of_measure_bound d (by norm_num)
    log_bound_5 :=    log_bound_of_prime_sum d (by norm_num)
    log_measure_condition :=    log_bound_of_prime_sum_with_error d (by norm_num)
    goodReduction := prime_finset_bound_of_large_constant d (by norm_num)
    node := prime_bound_of_affine_enlargement d (by norm_num)
    submodule_le_of_prime_scale := prime_bound_of_additive_enlargement d (by norm_num)
    natural_parameter_condition := rational_matrix_weight_of_bounded_filtration d (by norm_num) }

end com_125.EquivariantRadialContraction
