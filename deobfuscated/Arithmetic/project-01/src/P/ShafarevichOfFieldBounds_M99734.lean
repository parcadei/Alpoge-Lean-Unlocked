import P.ProjectiveValuationMatrixCondition_M79670
import P.ExistsIterateStablePrimeSubset_M75734
import P.MatrixSplittingConditions_M91512
import P.AnalyticGroupCoordinatesAtOne_M68290

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 ProjectiveVarieties_1.E ProjectiveVarieties_1.B ProjectiveVarieties_1.C ProjectiveVarieties_1.K.GeneralPosition_1

namespace ProjectiveVarieties_1.L

def dedekind_norm_hypothesis_1 : Prop := val_166 fun σ c => ∀ (N n d k T p : ℕ) (K J : Type) [Field K] [NumberField K] [Fintype J] (φ : K →+* ℂ)
  (G : J → is_polynomial_map N K) (y : Fin T → K) (τ : Fin p → K) (B : ℝ), N + n + k + p ≤ σ → 1 ≤ B → bounded_family_with_general_type_model n d G →
  polynomial_family_value_condition n k (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) (φ ∘ y) (φ ∘ τ) → (∀ a, Height.logHeight₁ (τ a) ≤ B) →
    bounded_polynomial_ideal n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * B) (exists_nsmul_mem_lattice_span (gen G))

def arithmetic_ideal_condition : Prop := val_166 fun σ c => ∀ (N n d s M : ℕ) (K : Type) [Field K] [NumberField K] (G : Fin (s + 1) → is_polynomial_map N K),
  N + d + s ≤ σ → 0 < M → IntegralProjectiveFamily n d 0 0 (exists_nsmul_mem_lattice_span (gen G)) → bounded_family_with_general_type_model n d G → (uniform_polynomial_criterion M fun O => polynomial_family_valuation_bound_1 (N - (n + 1)) O G) →
    bounded_polynomial_ideal n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * (1 + Real.log M + Real.log |(discr K : ℝ)|)) (exists_nsmul_mem_lattice_span (gen G))

def uniform_number_field_property_1 (Q : ∀ (_c _N _n _d : ℕ) (K : Type) [Field K] [NumberField K] (_ : Finset (HeightOneSpectrum (𝓞 K))), Prop) :
    Prop := val_166 fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] S, N + d ≤ σ → Q c N n d K S

def polynomial_ideal_bound_of_point_transfer : Prop := uniform_number_field_property_1 fun c N n d K _ _ S => ∀ I : Ideal (is_polynomial_map N K), BirationalCase_1.PointTransferHypotheses n d S I →
  bounded_polynomial_ideal n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * SmoothHypersurfaces_1.EffectiveCase_1.cond_1 S) I

def dedekind_domain_arithmetic_condition_1 : Prop := uniform_number_field_property_1 fun c N n d K _ _ S => ∃ T : Finset (Ideal (is_polynomial_map N K)),
  (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ c * SmoothHypersurfaces_1.EffectiveCase_1.cond_1 S) ∧ ∀ I, BirationalCase_1.PointTransferHypotheses n d S I →
    ∃ J ∈ T, BirationalCase_1.PointTransferHypotheses n d S J ∧ BirationalCase_1.Birational_1 (AlgebraicClosure K) I J

def dedekind_arithmetic_property_1 : Prop := uniform_number_field_property_1 fun c N n d K _ _ S => ∀ (I : Ideal (is_polynomial_map N K)) (R : Type) [Field R]
  [Algebra (AlgebraicClosure K) R] (x : Fin N → R), BirationalCase_1.PointTransferHypotheses n d S I →
  BirationalCase_1.IsFunctionField_1 (I.map (map (algebraMap K (AlgebraicClosure K)))) x → ENat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c

def dedekind_height_condition_2 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (M : ℕ),
  0 < M → (∀ O : ValuationSubring L, (M : L)⁻¹ ∈ O → ∀ σ : L ≃ₐ[K] L, preserves_valuation_subring O σ → σ = 1) →
    (discr L).natAbs ≤ (discr K).natAbs ^ finrank K L * (finrank K L * M) ^ finrank ℚ L

def dedekind_integrality_condition_6 : Prop := val_166 fun σ c => ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (M : ℕ), 0 < M → ∃ T : Finset (IntermediateField K Ω),
    (T.card : ℝ) ≤ (2 * M * |(discr K : ℝ)|) ^ (2 * finrank ℚ K) ^ c ∧
      ∀ L : IntermediateField K Ω, Module.rank K L ≤ σ → (∀ y ∈ L, mem_and_fixed_by_compatible_automorphisms {(M : K)⁻¹} y) → L ∈ T

def valuation_coloring_condition : Prop := uniform_number_field_property_1 fun c N n d K _ _ S => ∃ T : Finset (Ideal (is_polynomial_map N K)),
  (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ c * SmoothHypersurfaces_1.EffectiveCase_1.cond_1 S) ∧ ∀ I, BirationalCase_1.PointTransferHypotheses n d S I →
    ∃ J ∈ T, BirationalCase_1.Birational_1 K I J

structure PolynomialArithmeticConsequences : Prop where
  computation_eq_2 : SharpConductorHypotheses → dedekind_norm_hypothesis_1
  aux_computation_eq : SharpConductorHypotheses → polynomial_family_degree_of_variable_powers → primality_iff_polynomial_family_condition → primitive_recursive_relation_height_bound → dedekind_norm_hypothesis_1 → arithmetic_divisor_condition → has_primitive_code weighted_norm_bound → arithmetic_ideal_condition
  ideal_norm_eq : SharpConductorHypotheses → arithmetic_ideal_condition → polynomial_family_with_valuation_bounds → polynomial_ideal_bound_of_point_transfer
  norm_computation_eq : SharpConductorHypotheses → polynomial_ideal_bound_of_point_transfer → dedekind_domain_arithmetic_condition_1
  arithmetic_computation_eq : SharpConductorHypotheses → dedekind_arithmetic_property_1
  comparison_eq : SharpConductorHypotheses → dedekind_height_condition_2
  final_computation_eq : SharpConductorHypotheses → dedekind_height_condition_2 → dedekind_integrality_condition_6
  countP : SharpConductorHypotheses → dedekind_domain_arithmetic_condition_1 → dedekind_arithmetic_property_1 → dedekind_integrality_condition_6 → intermediate_field_family_card_bound → valuation_coloring_condition
  projective_valuation_criterion : SharpConductorHypotheses → polynomial_ideal_bound_of_point_transfer → valuation_coloring_condition → F.ring_relation_condition → G.polynomial_valuation_condition_58 → G.valuation_specialization_condition_15 → G.polynomial_valuation_condition_31 → G.local_coordinates_polynomial_valuation_bound → ShafarevichVarieties_1.projective_valuation_matrix_condition

theorem shafarevich_of_field_bounds (o : SharpConductorHypotheses) (f : PolynomialExtensionAxioms) (c : WeightedGaugeConstruction) (q : PolynomialArithmeticConsequences) (matrix_transform_bound_mono_1 : E.polynomial_degree_condition) (fb : valuation_unit_test_condition) (aeval_mem_span_of_quotient_span : K.special_linear_absolute_valuation_condition)
    (trace_mul_nilpotent_eq_zero : eventually_bounded_parameters_uniformly) (ch : primitive_recursive_relation_height_bound) : F.ring_relation_condition → G.polynomial_valuation_condition_58 → G.valuation_specialization_condition_15 → G.polynomial_valuation_condition_31 → G.local_coordinates_polynomial_valuation_bound → ShafarevichVarieties_1.projective_valuation_matrix_condition :=
  have ga := c.gauge o
  have sz := q.ideal_norm_eq o (q.aux_computation_eq o (c.dedekind_of_filtration_and_valuation o ga (c.genus_bound_4 o)) (c.prime_of_polynomial_data o) ch (q.computation_eq_2 o) (c.valuation_of_polynomial_data_1 o)
    (matrix_transform_bound_mono_1 _ (definable_of_prime_presentations f (c.polynomial_criterion f) (c.finite_index_criterion_5 f)) (all o fb (c.dedekind_of_filtration o ga) (c.prime_of_polynomial_data o) aeval_mem_span_of_quotient_span trace_mul_nilpotent_eq_zero (c.finite_field_criterion_5 o) (c.valuation_of_polynomial_data_1 o))))
    (c.height_one_criterion_2 o)
  q.projective_valuation_criterion o sz (q.countP o (q.norm_computation_eq o sz) (q.arithmetic_computation_eq o) (q.final_computation_eq o (q.comparison_eq o)) (c.intermediate_valuation_criterion_3 o))

end ProjectiveVarieties_1.L
