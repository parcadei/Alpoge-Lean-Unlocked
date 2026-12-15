import P.WittOrbitPolynomialGrowthFiltration_M54556
import P.SquareCornerBounds_M28939
import P.EventuallyAndOfFieldExtensions_M02356
import P.ValuationComparisonOfLinearForms_M96277

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.period_block_projection
open SiegelGeometry Matrix MvPolynomial differentiable_function_integral_estimate
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def block_diagonal_adjoint : (j : ℕ) → (Fin j → WittCoordinateLift (g + r)) → WittCoordinateLift (g * j + r * j)
  | 0, _ => 0
  | j + 1, p => polynomial_sum_bound (block_diagonal_adjoint j (Fin.init p)) (p (Fin.last j))
def sd (T : WittCoordinateLift (g + r)) : ℕ := dyadic_quadratic_valuation_bound (subobject_of_weighted_submodule T) T
def IndexedLocus (M : ℕ) (S : Set (WittCoordinateLift (g + r))) : Prop := ∃ 𝔥 T, SmallRangeSequence 𝔥 T ∧ bounded_doubled_coordinates g ⊥ ≤ 𝔥 ∧ S = mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T)
abbrev valuation_tuple_equivalent (M : ℕ) (W : Set (WittCoordinateLift (g + r))) : Prop := F.matrix_domain_condition (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) W
abbrev mollify_support_and_fderiv (M : ℕ) (W : Set (WittCoordinateLift (g + r))) : ℕ := F.dim (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) W
abbrev transfer_definable_iff_from_distinguished_model (M : ℕ) (W : Set (WittCoordinateLift (g + r))) : ℤ := F.local_derivation_defect (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) (IndexedLocus M) W
abbrev ideal_rank_relation (M : ℕ) (V W : Set (WittCoordinateLift (g + r))) : Prop := F.domain_pair_condition (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) (IndexedLocus M) V W
abbrev exists_equivariant_coordinate_algebra (M : ℕ) (K : Subfield ℂ) (p : WittCoordinateLift (g + r)) : Set (WittCoordinateLift (g + r)) := F.exists_column_choice_for_det_product (theta_coordinate_value_pow_four_transform g r) (co M) K p
structure SeparatingLevelCoordinates (g M : ℕ) : Prop where
  good : Num_100 g M (1 / N.dist_le_of_rare_residue_error g) (relation_witness_subsets g M)
  exists_nonzero_specialization_factor : ∀ r (𝔥 : Lie (g + r)) T, SmallRangeSequence 𝔥 T → valuation_tuple_equivalent M (mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T)) ∧ mollify_support_and_fderiv M (mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T)) = dyadic_quadratic_valuation_bound 𝔥 T ∧
    F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.complex_point_set (co M) F.Alg_100) (mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T))
  gen : ∀ r (K : Subfield ℂ), IsAlgClosed K → ∀ p ∈ theta_coordinate_value_pow_four_transform g r, valuation_tuple_equivalent M (exists_equivariant_coordinate_algebra M K p) ∧ mollify_support_and_fderiv M (exists_equivariant_coordinate_algebra M K p) = exi_111 K (co M p) ∧
    ∀ W, p ∈ W → W ⊆ exists_equivariant_coordinate_algebra M K p → transfer_definable_iff_from_distinguished_model M W = sd p - mollify_support_and_fderiv M W
def complex_parameter_condition_1 (g M : ℕ) : Prop := ∀ r (𝔨 : Lie (g + r)) T, lie_subspace_compatible 𝔨 T → F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) (mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔨 T))
def theta_matrix_compatibility : Prop := square_corner_number_field_polynomial_condition → indexed_infinite_place_condition 6 → infinite_place_bound_condition_1 7 → ∀ g M, Ari_100 7 g M → SeparatingLevelCoordinates g M ∧ complex_parameter_condition_1 g M
def local_basis_condition : Prop := ∀ g r j M, (∃ π : Fin j → is_admissible_complex_matrix (g * j) (r * j) M → is_admissible_complex_matrix g r M, ∀ p : Fin j → WittCoordinateLift (g + r), (∀ i, p i ∈ theta_coordinate_value_pow_four_transform g r) →
    block_diagonal_adjoint j p ∈ theta_coordinate_value_pow_four_transform (g * j) (r * j) ∧ ∀ k, co M (block_diagonal_adjoint j p) k = ∏ i, co M (p i) (π i k)) ∧
  ∀ M', 0 < M' → M ∣ M' → ∃ ι : is_admissible_complex_matrix g r M → is_admissible_complex_matrix g r M', ∀ T k, co M T k = co M' T (ι k)
def continuous_derivative_condition_16 : Prop := ∀ g₁ r₁ g r, ∀ s ∈ theta_coordinate_value_pow_four_transform g₁ r₁, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∃ 𝔨, lie_subspace_compatible 𝔨 T ∧
  analytic_sequence_of_auxiliary_hypotheses 𝔨 T = {T' | SmallRangeSequence (subobject_of_weighted_submodule (polynomial_sum_bound s T)) (polynomial_sum_bound s T')} ∧ sd (polynomial_sum_bound s T) = sd s + dyadic_quadratic_valuation_bound 𝔨 T
def SubobjectUltraproduct : Prop := ∀ g r j (𝔩 : Lie (g + r)) τ₀ (p : Fin j → WittCoordinateLift (g + r)), lie_subspace_compatible 𝔩 τ₀ → (∀ i, p i ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) →
  sd (block_diagonal_adjoint j p) ≤ (g + r) ^ 2 + ∑ i, dyadic_quadratic_valuation_bound (𝔩 ⊓ subobject_of_weighted_submodule (p i)) (p i)
def polynomial_sum_rank_comparison : Prop := (∀ g r M M', SeparatingLevelCoordinates g M → SeparatingLevelCoordinates g M' → M ∣ M' → ∀ T ∈ theta_coordinate_value_pow_four_transform g r, coordinate_field_relation_1 F.Alg_100 (co M T) (co M' T)) ∧
  ∀ g₁ r₁ g r M (K : Subfield ℂ), SeparatingLevelCoordinates g₁ M → SeparatingLevelCoordinates g M → ∀ s ∈ theta_coordinate_value_pow_four_transform g₁ r₁, ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
    exi_111 K (co M s) + exi_111 (exists_bounded_conjugate_fields K (co M s)) (co M T) ≤ exi_111 K (co M (polynomial_sum_bound s T))
def polynomial_identity_condition_5 : Prop := ∀ g r j M M' (V : Set (WittCoordinateLift (g + r))) (K : Subfield ℂ) (c₀ : is_admissible_complex_matrix g r M) (I : Fin (mollify_support_and_fderiv M V) → is_admissible_complex_matrix g r M) k
  (p : Fin j → WittCoordinateLift (g + r)), SeparatingLevelCoordinates g M → complex_parameter_condition_1 g M → SeparatingLevelCoordinates g M' → (∀ i ≤ j, SeparatingLevelCoordinates (g * i) M') → M ∣ M' → valuation_tuple_equivalent M V → Countable K →
  IsAlgClosed K → F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.complex_point_set (co M) K) V →
  (∀ 𝔩 τ, lie_subspace_compatible 𝔩 τ → V ⊆ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ) → k ≤ dyadic_quadratic_valuation_bound 𝔩 τ) → (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) →
  AlgebraicIndependent K (fun x : Fin j × Fin (mollify_support_and_fderiv M V) => F.exists_intermediate_field_with_indep_generators (co M) c₀ (p x.1) (I x.2)) → j * k ≤ sd (block_diagonal_adjoint j p)

def PolarizedPeriodData {σ : Type} (Z : ℕ) (f : MvPolynomial σ ℤ) : Prop := f.totalDegree ≤ Z ∧ ∀ m, |f.coeff m| ≤ 2 ^ Z
def matrix_coefficient_family_1 (g r M w Z : ℕ) : Set (WittCoordinateLift (g + r)) := {T ∈ theta_coordinate_value_pow_four_transform g r | ∀ c : Fin (w + 2) → is_admissible_complex_matrix g r M,
  ∃ f : MvPolynomial (Fin (w + 2)) ℤ, f ≠ 0 ∧ PolarizedPeriodData Z f ∧ (∃ k, f.IsHomogeneous k) ∧ aeval (co M T ∘ c) f = 0}
def coordinate_lift_condition (M ω : ℕ) (V : Set (WittCoordinateLift (g + r))) : Prop :=
  {W | ideal_rank_relation M V W}.Finite ∧ {W | ideal_rank_relation M V W}.ncard ≤ ω ∧ ∀ W, ideal_rank_relation M V W → theta_family_bound (co M) (mollify_support_and_fderiv M W) ω W
def witt_lift_matrix_condition : Prop := square_corner_polynomial_hypothesis_1 → ∀ g M, Ari_100 9 g M → SeparatingLevelCoordinates g M → ∀ r w R, rep_top_eq_smul g r M R → w ≤ R →
  F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.complex_point_set (co M) F.Alg_100) (matrix_coefficient_family_1 g r M w R) ∧ coordinate_lift_condition M (E (700 * ((g + r) ^ 2 + 3)) R) (matrix_coefficient_family_1 g r M w R)
def matrix_representation_condition (g r M R : ℕ) : Prop := ∀ c₀ : is_admissible_complex_matrix g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (is_admissible_complex_matrix g r M)) ℤ),
  (∀ f ∈ 𝓔, scalar_extension_condition_1.ClosedProjectiveEmbedding f R (2 ^ R) ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, co M T c₀ ≠ 0 →
    aeval (fun o : Option (is_admissible_complex_matrix g r M) => o.elim (galois_equivariant_correspondence_growth.dou_100 M) (F.exists_intermediate_field_with_indep_generators (co M) c₀ T)) f = 0) ∧
  ∀ x : is_admissible_complex_matrix g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (is_admissible_complex_matrix g r M) => o.elim (galois_equivariant_correspondence_growth.dou_100 M) x) f = 0) → uniform_polynomial_criterion (relation_witness_subsets g M) x →
    ∃ T ∈ theta_coordinate_value_pow_four_transform g r, co M T c₀ ≠ 0 ∧ F.exists_intermediate_field_with_indep_generators (co M) c₀ T = x
def locus_degree_bound (M D : ℕ) (V : Set (WittCoordinateLift (g + r))) : Prop := ∃ Θ : MvPolynomial (is_admissible_complex_matrix g r M) ℂ, CommonFormallyEtaleHypersurfaceChart Set.univ D Θ ∧
  (∃ T ∈ V, eval (co M T) Θ ≠ 0) ∧ ∀ W, valuation_tuple_equivalent M W → W ⊆ V → transfer_definable_iff_from_distinguished_model M W < transfer_definable_iff_from_distinguished_model M V → ∀ T ∈ W, eval (co M T) Θ = 0
def exists_bounded_conjugate_cocharacter (n e : ℕ) : ℕ := n * (e + 1) ^ (n + 1)
def arithmetic_family_specialization_condition : Prop := ∀ g r j M M' e R ω (V : Set (WittCoordinateLift (g + r))), SeparatingLevelCoordinates g M → complex_parameter_condition_1 g M → SeparatingLevelCoordinates g M' → (∀ i ≤ j, SeparatingLevelCoordinates (g * i) M') → M ∣ M' →
  ContainsSpecialLinear_1 R → exists_bounded_conjugate_cocharacter (Fintype.card (is_admissible_complex_matrix g r M)) e + (g + r) ^ 2 < j → j ≤ R → e ≤ R → M' ≤ R → Fintype.card (is_admissible_complex_matrix g r M) ≤ R →
  Fintype.card (is_admissible_complex_matrix g r M') ≤ R → Fintype.card (is_admissible_complex_matrix (g * j) (r * j) M') ≤ R → matrix_representation_condition g r M' R → R ≤ ω → valuation_tuple_equivalent M V →
  theta_family_bound (co M) (mollify_support_and_fderiv M V) e V → (∀ w ≤ E 1 R, F.Closed_1 (theta_coordinate_value_pow_four_transform (g * j) (r * j)) (F.complex_point_set (co M') F.Alg_100)
    (matrix_coefficient_family_1 (g * j) (r * j) M' w (E 3 R)) ∧ coordinate_lift_condition M' ω (matrix_coefficient_family_1 (g * j) (r * j) M' w (E 3 R))) → locus_degree_bound M (E 6 ω) V
def arithmetic_family_polynomial_lifting : Prop := ∀ g r M b (f : ℕ → ℕ), SeparatingLevelCoordinates g M → ContainsSpecialLinear_1 b → Fintype.card (is_admissible_complex_matrix g r M) ≤ b →
  theta_family_bound (co M) (mollify_support_and_fderiv M (theta_coordinate_value_pow_four_transform g r)) b (theta_coordinate_value_pow_four_transform g r) → Monotone f → (∀ x, x ≤ f x) →
  (∀ e (V : Set (WittCoordinateLift (g + r))), valuation_tuple_equivalent M V → theta_family_bound (co M) (mollify_support_and_fderiv M V) e V → locus_degree_bound M (f e) V) →
  ∀ δ V, is_relative_polynomial_zero_locus (theta_coordinate_value_pow_four_transform g r) (co M) Set.univ δ V → coordinate_lift_condition M ((fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b)) V
def shifted_degree_bounds_of_bot : Prop := ∀ g M, Ari_100 9 g M → ∀ r δ V, is_relative_polynomial_zero_locus (theta_coordinate_value_pow_four_transform g r) (co M) Set.univ δ V →
  ∃ ω, ω * ω ≤ ack 8 (δ + M + r) ∧ coordinate_lift_condition M ω V
def polynomial_family_condition_36 : Prop := (∀ g M, Ari_100 7 g M → SeparatingLevelCoordinates g M ∧ complex_parameter_condition_1 g M) → finite_polynomial_family_for_frames → orbit_image_count_and_theta_bound → square_corner_polynomial_hypothesis_1 → witt_lift_matrix_condition → arithmetic_family_specialization_condition → arithmetic_family_polynomial_lifting → shifted_degree_bounds_of_bot
def projective_image_with_scalar_integrality : Prop := analytic_zero_locus_closedness → square_corner_number_field_polynomial_condition → indexed_infinite_place_condition 6 → exists_analytic_bounds_of_symmetric_subspace 6 → shifted_degree_bounds_of_bot → witt_orbit_polynomial_growth_filtration ∧ orbit_weighted_height_condition
end is_admissible_matrix.period_block_projection
