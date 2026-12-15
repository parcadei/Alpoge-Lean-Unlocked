import P.FieldRangeLeOfRatiosGenerate_M97992
import P.LocalSubgroupData_M31581

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M
open finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.ValuationLinearAlgebra Matrix
variable {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (g : GradedFractionGenerators F) (sp : prime_finset_condition_6.polynomial_relation_condition_16 F) {D : IsHypersurfacePresentation} {c : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n} {R : ℕ}
theorem normalized_weights_of_eigenvector (h : ExplicitInequalities_1 F S) : finite_pair_index_1 F S := fun D _ R e s M l => e ▸ h.nm D M R s l
include sp
theorem TorsionUniformization_1.prime_condition_of_torsion_uniformization (h : TorsionUniformization_1 D c 𝔱 R) : prime_finset_condition_6.root_coordinate_condition_1 R D c 𝔱 := ⟨h.1, h.2.1, (sp R _ 𝔱 h.1.1 h.1.2.1.1).2 h.2.2.2, prime_finset_condition_6.valuation_parameter_iff.1 h.2.2.1⟩
theorem anticommutation_of_bounded (partial_derivative_relations : prime_finset_condition_6.root_coroot_compatible_card_bound F) : repeated_block_matrix F := fun D c 𝔱 R h => (partial_derivative_relations.1 D c 𝔱 R (h.prime_condition_of_torsion_uniformization sp)).2.2
include g
theorem abelian_uniformization_of_dimension (h : prime_finset_condition_6.root_coordinate_condition_1 R D c 𝔱) : TorsionUniformization_1 D c 𝔱 (F R) :=
  ⟨height_growth_bounds_mono_1 h.1 (g.m768693 R), h.2.1, weight_condition_mono (prime_finset_condition_6.valuation_parameter_iff.2 h.2.2.2) (g.m768693 R), (sp R _ 𝔱 h.1.1 h.1.2.1.1).1 h.2.2.1⟩
theorem analytic_regularity_of_prime_condition (transformed_chart_value : prime_finset_condition_6.analytic_regularity_1 F) : analytic_regularity_1 F := fun D 𝔱 R o h => (transformed_chart_value D 𝔱 R h.1 (h.prime_condition_of_torsion_uniformization sp).2.2.1 o).imp fun _ k =>
  ⟨o, finite_index_span_mono h.2.2.2 (g.m768693 R), fun i => prime_finset_condition_6.valuation_parameter_iff.2 (k.1 i), fun i j => dependence_int_cast (k.2 i j)⟩
theorem integer_condition_succ (exists_injective_matrix_extension : prime_finset_condition_6.integral_matrix_witness_of_compatibility F) : integral_matrix_witness_of_compatibility (mem_succ_of_bounded_iteration F) := fun D c 𝔱 R h U r =>
  let ⟨D₁, h_arg_2064, φ, z, l, a, b, e, f⟩ := exists_injective_matrix_extension D c 𝔱 U R (h.prime_condition_of_torsion_uniformization sp) r
  ⟨D₁, h_arg_2064, φ, z, l, (abelian_uniformization_of_dimension g sp ⟨a, l.one.1.1, b, prime_finset_condition_6.valuation_parameter_iff.1 a.2.2⟩).up (g.homogeneous_relation_matrix 2), sq_le_sq_add_error (fun i j => dependence_int_cast (e i j)) (g.homogeneous_relation_matrix 1),
    weight_condition_mono (prime_finset_condition_6.valuation_parameter_iff.2 f) (g.homogeneous_relation_matrix 1)⟩
theorem valuation_finset_condition_succ (tr : prime_finset_condition_6.rational_box_arithmetic_condition F) (matrix_transform_bound_mono_1 : prime_finset_condition_6.scale_valuation_restriction_condition F) : scale_valuation_restriction_condition (mem_succ_of_bounded_iteration F) := fun D R s => by
  refine ⟨?_, fun k => (matrix_transform_bound_mono_1 D R s k).1.imp fun _ h => (abelian_uniformization_of_dimension g sp h).up (g.homogeneous_relation_matrix 2)⟩
  obtain ⟨y, -, 𝔱, a, b, -, e⟩ := tr D R Set.univ s isOpen_univ (fun _ _ _ _ _ _ => trivial) ⟨_, trivial, mem_connectedComponentIn D.mem⟩
  have le : D.subobject_of_weighted_submodule y ≤ 𝔱 := sInf_le a.2
  refine ⟨y, ⟨a.1, Submodule.span_eq_bot.2 ?_⟩, weight_condition_mono (prime_finset_condition_6.valuation_parameter_iff.2 e) (g.homogeneous_relation_matrix 1)⟩
  rintro _ ⟨x, hx, x', hx', rfl⟩
  exact L.mem_matrix_centralizer_iff.1 (b.ge (le hx')) x (le hx)

end PolynomialMethods.M
