import P.GradedOperatorExpansion_M36065
import P.SeparatingFormFamily_M28235
import P.CoefficientBoundOfAlgebraicIndependenc_M87277
import P.FiniteSupportFieldCondition_M06217
import P.ExistsNonzeroMinorAndLargerVanish_M45603

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical

structure NormalLevelSubgroup : Prop where
  has_100 : Bou_101
  valuation_group_data : ValuationNormMeanHypotheses
  model : GaussSumFactorizationData
  form : DifferentialExactnessHypotheses
  pow_dvd_of_mem_sup_span : compatible_valuation_reductions_exist
  base_witness_eq : TranscendentalPlaceData.intermediate_valuation_bound_2
  tree : TranscendentalPlaceData.valued_subfield_law
  conn : presentation_parameter_condition
  nodal : simultaneous_model_existence_condition
  der_100 : exists_integral_projective_local_section
  insert : FiniteValuationWeights.exists_tagged_extension_with_slope
  refined : FiniteValuationWeights.valued_extension_parameter_condition
  family : finsupp_field_condition
  reindex_witness_function : differential_exactness_valuation_condition
  pairing : binary_polynomial_value_condition
  comap_height_valuation_bound : boundary_flag_growth_condition
  comap_height_estimate : polynomial_pair_condition_1
  intermediate_valuation_condition_26 : differential_exactness_valuation_condition_1
  positivity : Positivity_1
  height : Height.valued_submodule_property
  sign : Height.valued_submodule_condition
  loc : CoordinateFrameHypotheses
  connect : TranscendentalPlaceData.valued_subfield_hypothesis
  approx : TranscendentalPlaceData.WeightedFiberEstimate
  place_algebra_condition : TranscendentalPlaceData.valuation_extension_compatibility_1
  place_finset_condition : TranscendentalPlaceData.uniform_integral_presentation_iff_off_diag
  place_extension_condition_3 : TranscendentalPlaceData.valued_subfield_criterion
  transcendental_place_condition_3 : TranscendentalPlaceData.valuation_field_hypothesis
  place_valuation_condition_2 : TranscendentalPlaceData.valuation_subring_condition_8
  place_index_condition : TranscendentalPlaceData.exists_finite_injective_valuation_family
  place_submodule_condition : TranscendentalPlaceData.valuation_extension_law_3
  place_valuation_condition_3 : TranscendentalPlaceData.valuation_extension_compatibility_4
  linear_independence_of_constants_field : SubmoduleSystem.wronskian_product_span_inclusion
  smooth_center_condition : SubmoduleSystem.valuation_rank_condition_1
  core_proof_eq : SubmoduleSystem.valued_basis_condition
  meromorphic_height_condition : Height.meromorphic_derivative_condition
  height_subgroup_condition : Height.subspace_and_line_norm_bounds
  row_column_coordinate_polynomial : Height.valued_submodule_condition_2
  integral_matrix_condition_23 : uniform_ideal_estimate.local_expansion_and_residue_laws
  finite_matrix_condition_53 : uniform_ideal_estimate.prime_distribution_condition_1
  valuation_transfer_proof_eq : binary_polynomial_rational_region
  place_extension_condition_13 : TranscendentalPlaceData.valuation_extension_property
  transcendental_place_valuation : TranscendentalPlaceData.bounded_valuation_restriction_condition

def DerivationEmbeddingInvariance (K : Type) [Field K] : Type := {S : Finset K // ∃ s ∈ S, s ≠ 0}

abbrev is_metric_interpolant (K : Type) [Field K] : Type := DerivationEmbeddingInvariance K →₀ ℚ

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]

def exists_multiple_of_eigenvalue_mem {ι : Type} [Fintype ι] (s : ι → K) : is_metric_interpolant K :=
  if h : ∃ a ∈ Finset.univ.image s, a ≠ 0 then Finsupp.single ⟨_, h⟩ 1 else 0

def GeneralPosition_1 (D : is_metric_interpolant K) (V : ValuationSubring K) (u : K) : Prop := ∃ (n : ℕ) (m : DerivationEmbeddingInvariance K →₀ ℤ), 0 < n ∧
  (∀ S, (m S : ℚ) = n * D S) ∧ V.valuation u ^ n = m.prod fun S k => S.1.sup V.valuation ^ k

variable (L Ω) in
def Over (V : ValuationSubring K) : Prop := ∀ c : L, algebraic_relation_of_cofinite_specializations Ω c ∈ V

variable (L Ω) in
def EffectiveForm_1 (D : is_metric_interpolant K) : Prop := ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → ∀ u, GeneralPosition_1 D V u → s / u ∈ V

variable (K) in
def exi_113 (t : Ω) : is_metric_interpolant K := exists_multiple_of_eigenvalue_mem ![1, algebraMap Ω K t]

section FixedPairDecomposition

variable {ι : Type} [Fintype ι] (s : ι → F)

def low (P : Place_1 Ω F) : ℤ := sInf {n | ∃ i, s i ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (s i) = n}

variable (Ω) in
def exists_linear_derivation_matrix : CartierDivisor Ω F := .witt_vector_of_family fun P => -low s P

def exists_column_choice_for_det_product (P : Place_1 Ω F) (b : Valuation Ω ℝ≥0) : ℝ≥0 := Finset.univ.sup fun i => b (P.val (s i / P.exists_bounded_homogeneous_reduction ^ low s P))

variable (L) in
def affineHeight_1 (t : Ω) (P : Place_1 Ω F) : ℝ := -mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t => eta_100 (exists_column_choice_for_det_product s P b.1)

def valuation_at_level (n : ℕ) (b : Valuation Ω ℝ≥0) (φ : F) : ℝ≥0 := sInf {r | ∃ c : Ω, c ≠ 0 ∧ b c = r ∧
  ∀ V : ValuationSubring F, (∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V) → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n)}

end FixedPairDecomposition

variable (L) (t : Ω) (x : K) (B : is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ)

structure FiberDegreeBounds [Algebra F K] (y : F) {ι : Type} [Fintype ι] (s : ι → F) : Prop where
  fibre : finrank Ω⟮y⟯ F * B (exi_113 K t) (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ s)) = (exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels
  exists_marked_curve_family : ∀ (κ : Type) [Fintype κ] (s' : κ → F), s' ≠ 0 → ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l : ι → L,
    (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → ∀ σ, σ = ∑ i, algebraic_relation_of_cofinite_specializations Ω (l i) * s i → σ ≠ 0 ∧
      Isn_100 (fun b : AbsoluteValueExtensionPoint L t => eta_100 (valuation_at_level s 1 b.1 σ)) ∧
      finrank Ω⟮y⟯ F * B (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ s')) (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ s)) =
        (hol_100 Ω σ + exists_linear_derivation_matrix Ω s).sum (fun P k => k * affineHeight_1 L s' t P) +
          bivariate_polynomial_size (fun b : AbsoluteValueExtensionPoint L t => valuation_at_level s 1 b.1) σ * (exists_linear_derivation_matrix Ω s').finrank_adjoin_le_card_of_galois_labels
  affine_height_lower_bound_transfer : ∀ a : ℝ, (∀ P, a ≤ affineHeight_1 L s t P) → ∀ D, EffectiveForm_1 L Ω D → a * B (exi_113 K t) D ≤ B (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ s)) D
  volume : 0 < (exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels → ∃ c : ℝ, ∀ n : ℕ, is_bounded_subspace (fun b : AbsoluteValueExtensionPoint L t => valuation_at_level s n b.1) (galois_double_theta_translate Ω (n • exists_linear_derivation_matrix Ω s)) ∧
    weighted_subspace_height (fun b : AbsoluteValueExtensionPoint L t => valuation_at_level s n b.1) (galois_double_theta_translate Ω (n • exists_linear_derivation_matrix Ω s)) ≤
      n ^ 2 / 2 * (finrank Ω⟮y⟯ F * B (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ s)) (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ s))) + c * (n + 1)

structure SymmetricIntersectionLaws : Prop where
  symm : ∀ D D', B D D' = B D' D
  valued_matrix_criterion_1 : ∀ (S : DerivationEmbeddingInvariance K) D, EffectiveForm_1 L Ω D → 0 ≤ B (Finsupp.single S 1) D
  has_100 : ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K] [IsCurveFunctionField Ω F] (y : F),
    algebraMap F K y = x → ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → FiberDegreeBounds L t B y s

section Bundle

variable {W : Type} [AddCommGroup W] [Module K W] {ρ : ℕ} (G : Finset W) (e : Basis (Fin ρ) K W)

def exists_kernel_vector_or_bounded_multiplier (V : ValuationSubring K) : Submodule V W := Submodule.span V (G : Set W)

def polynomial_variable_condition_1 (V : ValuationSubring K) (i : Fin ρ) (u : K) : Prop :=
  ∃ w ∈ exists_kernel_vector_or_bounded_multiplier G V, (∀ j, i < j → e.repr w j = 0) ∧ e.repr w i = u

variable (Ω)

def UniformSectionFrameBounds (M : Fin ρ → is_metric_interpolant K) : Prop := ∀ V, Over L Ω V → ∀ i u, GeneralPosition_1 (M i) V u → polynomial_variable_condition_1 G e V i u

def ArithmeticHypotheses (M : Fin ρ → is_metric_interpolant K) : Prop :=
  UniformSectionFrameBounds L Ω G e M ∧ ∀ V, Over L Ω V → ∀ i u u', GeneralPosition_1 (M i) V u → polynomial_variable_condition_1 G e V i u' → u' / u ∈ V

variable {Ω}

def complex_realization_condition (D : is_metric_interpolant K) : Prop := ∀ w : W, w ≠ 0 → ∀ m : ℕ, 0 < m → ∀ s : K, s ≠ 0 → ¬∀ V, Over L Ω V → ∃ c u : K,
  c ≠ 0 ∧ GeneralPosition_1 D V u ∧ (u / c) • w ∈ exists_kernel_vector_or_bounded_multiplier G V ∧ s * c ^ m ∈ V ∧ s * c ^ m * algebraMap Ω K t ∈ V ∧ s * c ^ m * x ∈ V

end Bundle

def field_tower_predicate_condition (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K], Ω → K → Prop) :
    Prop := ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (x : K),
  TrivialPolynomialReduction L t → TrivialPolynomialReduction Ω x → p L Ω K t x

def effective_form_valuation_extension_condition : Prop := field_tower_predicate_condition fun L _ K _ _ _ _ _ t x => ∃ B : is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ, SymmetricIntersectionLaws L t x B

def valuation_lifting_condition : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W] (ρ : ℕ)
  (G : Finset W) (e : Basis (Fin ρ) K W), Submodule.span K (G : Set W) = ⊤ → ∃ M, ArithmeticHypotheses L Ω G e M

def valuation_restriction_condition_13 : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ t x => ∀ B, SymmetricIntersectionLaws L t x B → ∀ (W : Type) [AddCommGroup W]
  [Module K W] (ρ : ℕ) (G : Finset W) (e e' : Basis (Fin ρ) K W) (M M' : Fin ρ → is_metric_interpolant K) (D H : is_metric_interpolant K),
  ArithmeticHypotheses L Ω G e M → UniformSectionFrameBounds L Ω G e' M' → (∀ i, 0 ≤ B H (M' i - D)) → (∀ E, EffectiveForm_1 L Ω E → 0 ≤ B H E) → 0 < B H H →
  complex_realization_condition L t x G D → 3 * (∑ i, B (M i - D) (M i - D)) * B H H ≤ B H (∑ i, (M i - D)) ^ 2

end w_arith.ValuedFieldExtensions_5
