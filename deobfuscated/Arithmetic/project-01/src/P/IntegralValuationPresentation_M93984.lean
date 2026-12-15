import P.ExistsFiniteFiberOffExceptionalSet_M43545
import P.GaloisEquivariantPlaneData_M89221
import P.SeparatingFormFamily_M24717

noncomputable section

open MvPolynomial NumberField IsDedekindDomain SmoothHypersurfaces_1 IntermediateField

namespace ProjectiveVarieties_1.B

def intermediate_field_family_finiteness : Prop := ∀ (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω]
  [Algebra Ω R] [Algebra K R] [IsScalarTower K Ω R] (T : Set K) (𝓕 : Set (IntermediateField K R)), ArithmeticChartSizeBound K → T.Finite →
  Finite (R ≃ₐ[Ω] R) → (∀ W ∈ 𝓕, UniformBounds_1.extension_valuation_condition K W ∧ UniformBounds_1.GeometricReductionHypotheses K W ∧ adjoin Ω (W : Set R) = ⊤) →
  (∀ W ∈ 𝓕, ∀ W' ∈ 𝓕, ∀ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), (∀ t ∈ T, algebraMap K Ω t ∈ O) →
    preserves_valuation_subring O σ → (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
    (∀ w ∈ W, α w = w) → (∀ w ∈ W', β w = w) → α = β) → 𝓕.Finite

def IntegralValuationPresentation {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {O : ValuationSubring K} (π : O) (J : Ideal (is_polynomial_map N O))
    (x : Fin N → R) (V : ValuationSubring R) : Prop := IsDiscreteValuationRing V ∧ UniformBounds_1.siegel_uniformization_1 V (algebraMap K R π) ∧
  (∀ (f : is_polynomial_map N O) (m : ℕ) l, f.IsHomogeneous m → aeval x (map O.subtype f) / x l ^ m ∈ V ∧
    (V.valuation (aeval x (map O.subtype f) / x l ^ m) < 1 ↔ f ∈ exists_nsmul_mem_lattice_span (J ⊔ Ideal.span {C π}))) ∧
  ∀ w ∈ V, ∃ (f g : is_polynomial_map N O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ g ∉ exists_nsmul_mem_lattice_span (J ⊔ Ideal.span {C π}) ∧
    w = aeval x (map O.subtype f) / aeval x (map O.subtype g)

def valuation_subring_presentation_principle (Q : ∀ (N _n : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (O : ValuationSubring K) (_ : O)
    (_ : Ideal (is_polynomial_map N O)) (_ : Fin N → R), Prop) : Prop := ∀ (N n d : ℕ) (K R : Type) [Field K] [CharZero K] [Field R]
  [Algebra K R] (O : ValuationSubring K) (π : O) (I : Ideal (is_polynomial_map N K)) (x : Fin N → R), IsDiscreteValuationRing O →
    Irreducible π → IntegralProjectiveFamily n d 0 0 I → ShafarevichVarieties_2.FiberwisePrimePresentation n (I.comap (map O.subtype)) → BirationalCase_1.IsFunctionField_1 I x →
      Q N n K R O π (I.comap (map O.subtype)) x

def local_section_derivative_bound : Prop := valuation_subring_presentation_principle fun _ _ _ _ _ _ _ _ π J x => ∃ V, IntegralValuationPresentation π J x V

def valuation_subring_derivation_family_condition {n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (O : ValuationSubring K) (V : ValuationSubring R)
    (D : Fin n → Derivation K R R) : Prop := ∃ ρ : R, ρ ≠ 0 ∧
  (∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound D u) ≤ V.valuation ρ) ∧ ∀ m g, UniformBounds_1.PairedRepresentationBounds D m (fun _ => 1) g →
    V.valuation g ≤ V.valuation ρ ^ m → ∀ V' : ValuationSubring R, (∀ c ∈ O, algebraMap K R c ∈ V') → UniformBounds_1.EtaleSolution D V' m g 1

def prime_ideal_condition_2 : Prop := valuation_subring_presentation_principle fun _ n K R _ _ _ O π J x => ∀ V (y : Fin n → R) (D : Fin n → Derivation K R R),
  IntegralValuationPresentation π J x V → UniformBounds_1.OrthogonalTripotentDecomposition y D → valuation_subring_derivation_family_condition O V D

def local_ideal_condition_1 : Prop := valuation_subring_presentation_principle fun N n K R _ _ _ O π J x => ∀ (d' : ℕ) (I' : Ideal (is_polynomial_map N K)) (x' : Fin N → R) V V',
  IntegralProjectiveFamily n d' 0 0 I' → ShafarevichVarieties_2.FiberwisePrimePresentation n (I'.comap (map O.subtype)) → BirationalCase_1.IsFunctionField_1 I' x' →
  Algebra.trdeg K R = n → GT.GeneralType_1 K R → IntegralValuationPresentation π J x V → IntegralValuationPresentation π (I'.comap (map O.subtype)) x' V' → V = V'

def dedekind_field_condition_10 : Prop := ∀ (R : Type) [Field R] (V : ValuationSubring R) (π : R) (γ : R ≃+* R) (e : ℕ),
  IsDiscreteValuationRing V → UniformBounds_1.siegel_uniformization_1 V π → γ π = π → preserves_valuation_subring V γ → γ ^ e = 1 → V.valuation (e : R) = 1 → γ = 1

def automorphism_eq_of_ratio_constraints : Prop := ∀ (N n d : ℕ) (K Ω R : Type) [Field K] [NumberField K] [Field Ω] [Field R] [Algebra K Ω]
  [IsAlgClosure K Ω] [Algebra Ω R] [Finite (R ≃ₐ[Ω] R)] (S : Finset (HeightOneSpectrum (𝓞 K))) (I I' : Ideal (is_polynomial_map N K))
  (x x' : Fin N → R) (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), BirationalCase_1.PointTransferHypotheses n d S I →
  BirationalCase_1.PointTransferHypotheses n d S I' → BirationalCase_1.IsFunctionField_1 (I.map (map (algebraMap K Ω))) x →
  BirationalCase_1.IsFunctionField_1 (I'.map (map (algebraMap K Ω))) x' →
  O.valuation ((Nat.card (R ≃ₐ[Ω] R) * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : Ω) = 1 → preserves_valuation_subring O σ →
  (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
  (∀ i j, α (x i / x j) = x i / x j ∧ β (x' i / x' j) = x' i / x' j) → α = β

structure ArithmeticAtlasHypotheses : Prop extends ReductionAndAtlasHypotheses, UniformDehomogenizationBounds where
  integral_of_derivation_valuation_bounds : DifferentiablePointGerm
  rings : ValuationRingParametrization
  product : intermediate_field_valuation_comparison_1
  root : LocalPeriodChart
  integral_of_reduction : integrally_closed_of_smooth_domain
  ring_condition_of_reduction : absolute_valuation_condition
  finite_ring_of_reduction : exists_unit_derivation_minor_1
  resolve : valuation_compatibility_9
  frobenius_lift_approximation : witt_growth_condition
  intermediate_field_of_compatibility : abs_valuation_compatibility_1
  finset_of_reduction : chart_number_field_extension_condition
  polynomial_property_of_reduction : extend_family_off_zero_locus
  subset_chains : separated_basis_arithmetic_scheme_condition
  bounded : Bounded_1
  projective_valuation_data : log_derivative_unit_det_criterion
  matrix_condition_of_geometry : valuation_field_condition_6
  matrix_condition_of_polynomial_data : ScaledIntegralLift
  valuation_condition_of_matrix_1 : valuation_restriction_condition_7
  curve_field_twist_criterion : SemilinearNormComparison
  mem_range_of_mem_all_dvr : mem_base_ring_of_valuation_tests
  projective_module_condition : valuation_extension_condition_214
  projective_integrality : valuation_extension_condition_34
  valuation_field_of_reduction : valuation_extension_condition_100
  finite_field_of_reduction : valuation_absolute_value_condition_2
  equivariant_descent : polynomial_bounds_over_fraction_field
  glue : SmoothHypersurfaces_1.PoleBoundData
  smooth_hypersurface_condition : SmoothHypersurfaces_1.period_valuation_condition
  exists_bihomogeneous_coordinates : W.EquivariantRadialContraction
  cut : W.CutOutInWeight_1
  valuation_submodule_of_reduction : W.valuation_restriction_condition_56
  order : W.Order
  ideal_condition_of_weight_cut : W.valuation_subfield_condition
  eta : UniformBounds_1.differential_measure_bound_by_function
  derivation_of_leibniz_1 : UniformBounds_1.theta_integrality_condition
  aev_100 : UniformBounds_1.coordinate_ratio_analyticity_and_matrix_ode
  finite_bounds_of_algebraic_bounds : UniformBounds_1.valuation_minimality_under_restriction
  sub : UniformBounds_1.parabolic_automorphism_condition
  down : UniformBounds_1.mv_polynomial_elimination_condition
  general_position_analytic_theorem : UniformBounds_1.GeneralPosition_1.sequence_relation_property
  polynomial_result : ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], GT.GeneralType_1 k K →
    Finite (K ≃ₐ[k] K)

structure DedekindValuationImplications : Prop where
  intermediate_valuation_condition_60 : ArithmeticAtlasHypotheses → valuation_bound_condition_5
  intermediate_integer_eq : ArithmeticAtlasHypotheses → valuation_bound_condition_5 → differential_configuration_valuation_bound
  index_identity_eq : ArithmeticAtlasHypotheses → exists_common_projective_generator_model
  ring_index_eq : ArithmeticAtlasHypotheses → related_homogeneous_model_bounds
  ideal_finset_identity : ArithmeticAtlasHypotheses → paired_model_polynomial_compatibility
  analytic_continuity_eq : ArithmeticAtlasHypotheses → paired_model_coordinate_compatibility
  dom : ArithmeticAtlasHypotheses → BoundedArithmeticTheta
  core_identity : ArithmeticAtlasHypotheses → BoundedArithmeticTheta → form_valuation_extension_condition
  ring_compatibility_1 : ArithmeticAtlasHypotheses → homogeneous_valuation_tests_nonempty
  polynomial_formula_eq : ArithmeticAtlasHypotheses → homogeneous_test_iterate_bound
  finset_index_eq_1 : ArithmeticAtlasHypotheses → homogeneous_test_iterate_bound → valuation_space_condition_1
  polynomial_valuation_eq_1 : ArithmeticAtlasHypotheses → polynomial_span_condition → differential_configuration_valuation_bound → exists_common_projective_generator_model → related_homogeneous_model_bounds → paired_model_polynomial_compatibility → paired_model_coordinate_compatibility → form_valuation_extension_condition → homogeneous_valuation_tests_nonempty → homogeneous_test_iterate_bound → weighted_coordinate_iterate_norm_bound
  polynomial_valuation_aux_eq : ArithmeticAtlasHypotheses → homogeneous_valuation_tests_nonempty → valuation_space_condition_1 → weighted_coordinate_iterate_norm_bound → derivation_test_integral_columns
  spec : ArithmeticAtlasHypotheses → Spec
  drop : ArithmeticAtlasHypotheses → Spec → field_extension_and_tuple_algebraicity
  descend : ArithmeticAtlasHypotheses → homogeneous_test_restricted_valuation_condition
  derivation_vanishes_on_generated_field : ArithmeticAtlasHypotheses → field_extension_and_tuple_algebraicity → homogeneous_test_restricted_valuation_condition → polynomial_coordinate_height_comparison
  intermediate_integer_aux_eq : ArithmeticAtlasHypotheses → field_extension_and_tuple_algebraicity → field_tower_of_compatible_maps
  structural_identity_eq : ArithmeticAtlasHypotheses → homogeneous_valuation_tests_nonempty → derivation_test_integral_columns → field_tower_of_compatible_maps → derivation_sum_mem_valuation_subring
  adapt : ArithmeticAtlasHypotheses → derivation_maps_subring_into_valuation_ring
  exists_etale_factorization_1 : ArithmeticAtlasHypotheses → derivation_maps_subring_into_valuation_ring → valuation_level_condition
  valuation_criterion_of_integral_separable : ArithmeticAtlasHypotheses → valuation_level_condition → valuation_descent
  valuation_representation_condition_holds : ArithmeticAtlasHypotheses → valuation_representation_condition
  nat_formula_eq : ArithmeticAtlasHypotheses → homogeneous_valuation_tests_nonempty → Spec → field_extension_and_tuple_algebraicity → homogeneous_test_restricted_valuation_condition → polynomial_coordinate_height_comparison → derivation_sum_mem_valuation_subring → valuation_descent → valuation_cover_by_derivation_stable_algebras → valuation_representation_condition → valuation_unit_test_condition
  triple_frame_value : ArithmeticAtlasHypotheses → valuation_log_derivative_decomposition → log_derivative_expansion_with_integrality
  polynomial_identity_10 : ArithmeticAtlasHypotheses → dedekind_number_field_condition_10
  finite_field_condition_10 : ArithmeticAtlasHypotheses → finite_fiber_dedekind_condition
  finite_prime_condition_9 : ArithmeticAtlasHypotheses → dedekind_field_condition_8
  prime_ring_identity_1 : ArithmeticAtlasHypotheses → finite_fiber_dedekind_condition → dedekind_field_condition_8 → geometric_reduction_with_prescribed_trdeg
  polynomial_spec : ArithmeticAtlasHypotheses → finite_fiber_dedekind_condition → geometric_reduction_with_prescribed_trdeg → ideal_norm_condition_4
  exists_quotient_derivation_det : ArithmeticAtlasHypotheses → is_local_equation_pair
  core_spec : ArithmeticAtlasHypotheses → prime_ideal_condition_1
  aux_polynomial_formula_eq : ArithmeticAtlasHypotheses → finite_fiber_dedekind_condition → is_local_equation_pair → prime_ideal_condition_1 → polynomial_height_control_under_specialization
  number_field_valuation_eq : ArithmeticAtlasHypotheses → homogeneous_valuation_tests_nonempty → valuation_unit_test_condition → mixed_weight_condition → finite_fiber_dedekind_condition → ideal_norm_condition_4 → polynomial_height_control_under_specialization → polynomial_bound_in_terms_of_discriminant
  finite_integer_eq : ArithmeticAtlasHypotheses → arithmetic_divisor_condition_1
  dedekind_field_eq : ArithmeticAtlasHypotheses → finite_fiber_dedekind_condition → dedekind_field_condition_8 → arithmetic_divisor_condition_1 → global_arithmetic_condition_2
  OverField_1 : ArithmeticAtlasHypotheses → polynomial_bound_in_terms_of_discriminant → global_arithmetic_condition_2 → BirationalCase_1.Szpiro_1
  pointwise_stabilizer_1 : ArithmeticAtlasHypotheses → finite_fiber_dedekind_condition → dedekind_field_condition_8 → BirationalCase_1.Szpiro_1 → BirationalCase_1.GeometricReductionHypotheses
  natural_valuation_spec : ArithmeticAtlasHypotheses → intermediate_field_family_finiteness
  dual_analytic_derivative_bound : ArithmeticAtlasHypotheses → local_section_derivative_bound
  finite_submodule_identity : ArithmeticAtlasHypotheses → valuation_bound_condition_5 → prime_ideal_condition_2
  matrix_identity : ArithmeticAtlasHypotheses → prime_ideal_condition_2 → local_ideal_condition_1
  valuation_identity_1 : ArithmeticAtlasHypotheses → dedekind_field_condition_10
  height_one_condition : ArithmeticAtlasHypotheses → finite_fiber_dedekind_condition → dedekind_field_condition_8 → local_section_derivative_bound → local_ideal_condition_1 → dedekind_field_condition_10 → automorphism_eq_of_ratio_constraints
  quantitative_smooth_hypersurfaces : ArithmeticAtlasHypotheses → finite_fiber_dedekind_condition → dedekind_field_condition_8 → intermediate_field_family_finiteness → automorphism_eq_of_ratio_constraints → BirationalCase_1.GeometricReductionHypotheses → BirationalCase_1.shafarevich_finiteness_3

theorem point_subgroup_of_valuation_conditions (o : ArithmeticAtlasHypotheses) (q : DedekindValuationImplications) (h_loc_4817 : polynomial_span_condition) (h_arg_8216 : valuation_cover_by_derivation_stable_algebras) : valuation_unit_test_condition :=
  have h_loc_11742 := q.intermediate_valuation_condition_60 o
  have h_loc_2602 := q.intermediate_integer_eq o h_loc_11742
  have h_loc_12350 := q.index_identity_eq o
  have h_loc_6262 := q.ring_index_eq o
  have h_loc_21643 := q.ideal_finset_identity o
  have h_loc_2607 := q.analytic_continuity_eq o
  have h_loc_2838 := q.dom o
  have h_loc_8814 := q.core_identity o h_loc_2838
  have h_loc_10095 := q.ring_compatibility_1 o
  have h_loc_8591 := q.polynomial_formula_eq o
  have h_loc_16390 := q.finset_index_eq_1 o h_loc_8591
  have h_loc_21478 := q.polynomial_valuation_eq_1 o h_loc_4817 h_loc_2602 h_loc_12350 h_loc_6262 h_loc_21643 h_loc_2607 h_loc_8814 h_loc_10095 h_loc_8591
  have h_loc_3319 := q.polynomial_valuation_aux_eq o h_loc_10095 h_loc_16390 h_loc_21478
  have h_loc_13036 := q.spec o
  have h_loc_545 := q.drop o h_loc_13036
  have h_loc_11620 := q.descend o
  have h_loc_7466 := q.derivation_vanishes_on_generated_field o h_loc_545 h_loc_11620
  have h_loc_4057 := q.intermediate_integer_aux_eq o h_loc_545
  have h_loc_1918 := q.structural_identity_eq o h_loc_10095 h_loc_3319 h_loc_4057
  have h_loc_21729 := q.adapt o
  have h_loc_10260 := q.exists_etale_factorization_1 o h_loc_21729
  have h_loc_13335 := q.valuation_criterion_of_integral_separable o h_loc_10260
  have h_loc_4335 := q.valuation_representation_condition_holds o
  have h_loc_4828 := q.nat_formula_eq o h_loc_10095 h_loc_13036 h_loc_545 h_loc_11620 h_loc_7466 h_loc_1918 h_loc_13335 h_arg_8216 h_loc_4335
  h_loc_4828

theorem arithmetic_growth_of_auxiliary_bounds (o : ArithmeticAtlasHypotheses) (q : DedekindValuationImplications) (h_loc_4828 : valuation_unit_test_condition) (h_arg_14672 : mixed_weight_condition) :
    BirationalCase_1.Szpiro_1 ∧ BirationalCase_1.GeometricReductionHypotheses ∧ BirationalCase_1.shafarevich_finiteness_3 :=
  have h_loc_11742 := q.intermediate_valuation_condition_60 o
  have h_loc_10095 := q.ring_compatibility_1 o
  have h_loc_23984 := q.finite_field_condition_10 o
  have h_loc_18552 := q.finite_prime_condition_9 o
  have h_loc_18414 := q.prime_ring_identity_1 o h_loc_23984 h_loc_18552
  have h_loc_5795 := q.polynomial_spec o h_loc_23984 h_loc_18414
  have h_loc_12650 := q.exists_quotient_derivation_det o
  have h_loc_24480 := q.core_spec o
  have h_loc_1356 := q.aux_polynomial_formula_eq o h_loc_23984 h_loc_12650 h_loc_24480
  have h_loc_22994 := q.number_field_valuation_eq o h_loc_10095 h_loc_4828 h_arg_14672 h_loc_23984 h_loc_5795 h_loc_1356
  have h_loc_19701 := q.finite_integer_eq o
  have h_loc_3753 := q.dedekind_field_eq o h_loc_23984 h_loc_18552 h_loc_19701
  have h_loc_796 := q.OverField_1 o h_loc_22994 h_loc_3753
  have h_loc_13381 := q.pointwise_stabilizer_1 o h_loc_23984 h_loc_18552
  have h_loc_5227 := q.natural_valuation_spec o
  have h_loc_19136 := q.dual_analytic_derivative_bound o
  have h_loc_12742 := q.finite_submodule_identity o h_loc_11742
  have h_loc_14122 := q.matrix_identity o h_loc_12742
  have h_loc_9649 := q.valuation_identity_1 o
  have h_loc_18673 := q.height_one_condition o h_loc_23984 h_loc_18552 h_loc_19136 h_loc_14122 h_loc_9649
  have h_loc_19730 := q.quantitative_smooth_hypersurfaces o h_loc_23984 h_loc_18552 h_loc_5227 h_loc_18673
  ⟨h_loc_796, h_loc_13381 h_loc_796, h_loc_19730 (h_loc_13381 h_loc_796)⟩

end ProjectiveVarieties_1.B
