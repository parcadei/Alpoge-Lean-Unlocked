import P.UniformGenusBound_M00336
import P.ExistsRingMapsWithNilpotentImages_M58304
import P.ThetaLevelHypotheses_M21750

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.U
open SiegelGeometry Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

def height_estimate_of_quartic_duplication (i : Fin j) (a : Fin g) : Fin (j * g) := finProdFinEquiv (i, a)
def block_diagonal_adjoint (τ : Fin j → WittCoordinateLift g) : WittCoordinateLift (j * g) := of fun a b =>
  if a.divNat = b.divNat then τ a.divNat a.modNat b.modNat else 0
def bounded_ideal_neighborhood : Set ℂ := Set.range (Rat.cast : ℚ → ℂ)
abbrev Sub (M : ℕ) (W : Set (WittCoordinateLift g)) : Prop := matrix_domain_condition (level_function_space M) W
abbrev mollify_support_and_fderiv (M : ℕ) (W : Set (WittCoordinateLift g)) : ℕ := dim (level_function_space M) W
abbrev transfer_definable_iff_from_distinguished_model (M : ℕ) (W : Set (WittCoordinateLift g)) : ℤ := local_derivation_defect (level_function_space M) (trace_span_of_paired_scalars g M) W
abbrev ideal_rank_relation (M : ℕ) (V W : Set (WittCoordinateLift g)) : Prop := domain_pair_condition (level_function_space M) (trace_span_of_paired_scalars g M) V W
def Ari_100 (g M : ℕ) : Prop := Sig_100 g M (relation_witness_subsets g M) ∧ level_action_with_cyclotomic_multiplier g M
def complex_polynomial_bound_2 (K : Set ℂ) (g M δ ω : ℕ) : Prop := ∀ V : Set (WittCoordinateLift g), is_bounded_polynomial_ideal K M δ V →
  {W | ideal_rank_relation M V W}.Finite ∧ {W | ideal_rank_relation M V W}.ncard ≤ ω ∧ ∀ W, ideal_rank_relation M V W → complex_set_ideal_degree_condition Set.univ M (mollify_support_and_fderiv M W) ω W
def locus_degree_bound (M D : ℕ) (V : Set (WittCoordinateLift g)) : Prop := ∃ Θ : MvPolynomial (FiniteRelationWitnesses g M) ℂ, CommonFormallyEtaleHypersurfaceChart Set.univ D Θ ∧
  (∃ τ ∈ V, eval (number_field_evaluation_estimate M τ) Θ ≠ 0) ∧ ∀ W, Sub M W → W ⊆ V → transfer_definable_iff_from_distinguished_model M W < transfer_definable_iff_from_distinguished_model M V → ∀ τ ∈ W, eval (number_field_evaluation_estimate M τ) Θ = 0
def GradedFractionGenerators (K : Subfield ℂ) (S : Set ℂ) (c r : ℕ) : Prop := ∀ n : ℕ,
  Module.Finite K ↥(Submodule.span K (insert 1 S) ^ n) ∧ Module.finrank K ↥(Submodule.span K (insert 1 S) ^ n) ≤ c * (n + 1) ^ r

def mv_polynomial_degree_bound_1 : Prop := ∀ g j, (∀ τ : Fin j → WittCoordinateLift g, (∀ i, τ i ∈ exi_130 g) → block_diagonal_adjoint τ ∈ exi_130 (j * g) ∧
    ∀ M c, number_field_evaluation_estimate M (block_diagonal_adjoint τ) c = ∏ i, number_field_evaluation_estimate M (τ i) (c ∘ Sum.map (height_estimate_of_quartic_duplication i) (height_estimate_of_quartic_duplication i))) ∧
  (∃ φ : ∀ (R : Type) [CommRing R], (Fin j → upper_half_plane_relation g R) →ₐ[R] upper_half_plane_relation (j * g) R, (∀ (R : Type) [CommRing R],
      Function.Injective (φ R) ∧ ∀ A, PlaceSpecialization (φ R A) ↔ ∀ i, PlaceSpecialization (A i)) ∧ (∀ A, toR (φ ℚ A) = φ ℝ fun i => toR (A i)) ∧
    ∀ τ : Fin j → WittCoordinateLift g, (∀ i, τ i ∈ exi_130 g) → complex_of_rooted_direction_system (block_diagonal_adjoint τ) = φ ℝ fun i => complex_of_rooted_direction_system (τ i)) ∧
  ∀ γ : Fin j → GermExpressionBound g, ∃ γ' : GermExpressionBound (j * g), ∀ τ : Fin j → WittCoordinateLift g, (∀ i, τ i ∈ exi_130 g) →
    arithmeticAction_1 γ'.1 (block_diagonal_adjoint τ) = block_diagonal_adjoint fun i => arithmeticAction_1 (γ i).1 (τ i)
def SubobjectUltraproduct : Prop := ∀ g j (𝔩 : Lie g) τ₀ (p : Fin j → WittCoordinateLift g), lie_subspace_compatible 𝔩 τ₀ → (∀ i, p i ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) →
  sd (block_diagonal_adjoint p) ≤ 4 * g ^ 2 + ∑ i, Module.finrank ℂ ↥(slice 𝔩 (p i) ⊓ slice (subobject_of_weighted_submodule (p i)) (p i))
def polynomial_identity_condition_5 : Prop := ∀ g j M (V : Set (WittCoordinateLift g)) (p : Fin j → WittCoordinateLift g) (k : ℕ), Ari_100 g M → Sub M V → (∀ i, p i ∈ V) →
  (∀ 𝔩 τ, lie_subspace_compatible 𝔩 τ → V ⊆ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ) → k ≤ dyadic_quadratic_valuation_bound 𝔩 τ) →
  (∀ τ : Fin j → WittCoordinateLift g, (∀ i, τ i ∈ V) → block_diagonal_adjoint τ ∈ witt_lift_neighborhood M (block_diagonal_adjoint p)) → j * k ≤ sd (block_diagonal_adjoint p)
def product_locus_dimension_bound_1 : Prop := ∀ g j M (W : Fin j → Set (WittCoordinateLift g)) (K : Subfield ℂ), Ari_100 g M → Ari_100 (j * g) M → Countable K → IsAlgClosed K →
  (∀ i, Sub M (W i)) → ∃ p : Fin j → WittCoordinateLift g, (∀ i, p i ∈ W i ∧ W i ⊆ F.exists_column_choice_for_det_product (exi_130 g) (number_field_evaluation_estimate M) K (p i)) ∧
    (∀ τ : Fin j → WittCoordinateLift g, (∀ i, τ i ∈ W i) → block_diagonal_adjoint τ ∈ F.exists_column_choice_for_det_product (exi_130 (j * g)) (number_field_evaluation_estimate M) K (block_diagonal_adjoint p)) ∧
    ∑ i, mollify_support_and_fderiv M (W i) ≤ mollify_support_and_fderiv M (F.exists_column_choice_for_det_product (exi_130 (j * g)) (number_field_evaluation_estimate M) K (block_diagonal_adjoint p))
def polynomial_degree_condition_11 : Prop := ∀ g M ω R (W : Set (WittCoordinateLift g)), Ari_100 g M → ContainsSpecialLinear_1 R → M ^ (2 * g) ≤ R → ω ≤ R → Sub M W →
  complex_set_ideal_degree_condition Set.univ M (mollify_support_and_fderiv M W) ω W → is_bounded_polynomial_ideal Set.univ M (E 1 R) W
def arithmetic_family_specialization_condition : Prop := ∀ g j M μ δ ω R (V : Set (WittCoordinateLift g)), Ari_100 g M → Ari_100 (j * g) M → ContainsSpecialLinear_1 R → M ^ (2 * (j * g)) ≤ R → ω ≤ R →
  μ + 4 * g ^ 2 < j → Sub M V → complex_polynomial_bound_2 bounded_ideal_neighborhood (j * g) M δ ω →
  complex_set_ideal_degree_condition bounded_ideal_neighborhood M (μ + j * mollify_support_and_fderiv M V) δ (block_diagonal_adjoint '' {τ : Fin j → WittCoordinateLift g | ∀ i, τ i ∈ V}) → locus_degree_bound M (E 2 R) V
def polynomial_specialization_of_degree_and_identity : Prop := mv_polynomial_degree_bound_1 → SubobjectUltraproduct → polynomial_identity_condition_5 → product_locus_dimension_bound_1 → polynomial_degree_condition_11 → arithmetic_family_specialization_condition
def growth_subalgebra : Prop := ∀ (K : Subfield ℂ) (S : Set ℂ) (c r e : ℕ), (∀ T : Finset ℂ, T.card ≤ r → GradedFractionGenerators K T 1 r) ∧ (GradedFractionGenerators K S c r →
  (∀ S' ⊆ S, GradedFractionGenerators K S' c r) ∧
  (∀ T : Finset ℂ, (∀ y ∈ T, ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ e ∧ P.eval y = 0 ∧
      ∀ k, P.coeff k ∈ Submodule.span K (insert 1 S) ^ e) → GradedFractionGenerators K (S ∪ T) (c * ((e + 1) ^ (r + 1)) ^ T.card) r) ∧
  (∀ T : Finset ℂ, (∀ y ∈ T, y ^ 4 ∈ Submodule.span K (insert 1 S) ^ e * Submodule.span K (T : Set ℂ)) →
    GradedFractionGenerators K (S ∪ T) (c * 4 ^ T.card * (e + 1) ^ r) r) ∧
  ∀ y : Fin (r + 1) → ℂ, (∀ i, y i ∈ Submodule.span K (insert 1 S) ^ e) → ∃ P : MvPolynomial (Fin (r + 1)) K, P ≠ 0 ∧
    P.totalDegree ≤ (r + 1) * (c * ((r + 1) * e + 1) ^ r) ∧ aeval y P = 0)
def intermediate_field_valuation_bound_6 : Prop := ∀ g M M', 0 < M' → 2 ∣ M → M ∣ M' → (∀ c : FiniteRelationWitnesses g M, ∃ c' : FiniteRelationWitnesses g M', ∀ τ, number_field_evaluation_estimate M τ c = number_field_evaluation_estimate M' τ c') ∧
  ∀ x : FiniteRelationWitnesses g M', ∃ (k : (power_series_order_ideal g → Fin 2) → ℕ) (a : (power_series_order_ideal g → Fin 2) → FiniteRelationWitnesses g M') (b : (power_series_order_ideal g → Fin 2) → FiniteRelationWitnesses g M), ∀ τ ∈ exi_130 g,
    2 ^ g * number_field_evaluation_estimate M' τ x ^ 4 = ∑ m, dou_100 M' ^ k m * (number_field_evaluation_estimate M' τ (a m) * number_field_evaluation_estimate M τ (b m) ^ 3)
def multivariate_polynomial_condition_14 : Prop := ∀ g M M' (V : Set (WittCoordinateLift g)), Ari_100 g M → Ari_100 g M' → M ∣ M' → Sub M V → ∃ V', Sub M' V' ∧
  mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) V' = V ∧ mollify_support_and_fderiv M' V' = mollify_support_and_fderiv M V ∧ transfer_definable_iff_from_distinguished_model M' V' = transfer_definable_iff_from_distinguished_model M V
def polynomial_condition_of_valuation : Prop := intermediate_field_valuation_bound_6 → multivariate_polynomial_condition_14
def polynomial_identity_of_degree_bound : Prop := mv_polynomial_degree_bound_1 → polynomial_identity_condition_5
def subobject_ultraproduct_of_degree_bound : Prop := mv_polynomial_degree_bound_1 → SubobjectUltraproduct
def product_dimension_of_stabilizer_lift : Prop := mv_polynomial_degree_bound_1 → product_locus_dimension_bound_1
def exists_bounded_conjugate_cocharacter (g M e : ℕ) : ℕ := M ^ (2 * g) * (e + 1) ^ (M ^ (2 * g) + 2)
def polynomial_identity_condition_1 : Prop := ∀ g j M M' e R (V V' : Set (WittCoordinateLift g)), Ari_100 g M → Ari_100 g M' → Ari_100 (j * g) M' → M ∣ M' → ContainsSpecialLinear_1 R → j ≤ R → M' ≤ R →
  M' ^ (2 * g) ≤ R → exists_bounded_conjugate_cocharacter g M e ≤ R → Sub M V → Sub M' V' → mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) V' = V → complex_set_ideal_degree_condition Set.univ M (mollify_support_and_fderiv M V) e V →
  complex_set_ideal_degree_condition bounded_ideal_neighborhood M' (exists_bounded_conjugate_cocharacter g M e + j * mollify_support_and_fderiv M V) (E 1 R) (block_diagonal_adjoint '' {τ : Fin j → WittCoordinateLift g | ∀ i, τ i ∈ V'})
def polynomial_family_criterion_3 : Prop := mv_polynomial_degree_bound_1 → product_locus_dimension_bound_1 → growth_subalgebra → intermediate_field_valuation_bound_6 → polynomial_identity_condition_1
def mv_polynomial_elimination_condition : Prop := ∀ g M M' e R (V V' : Set (WittCoordinateLift g)), Ari_100 g M → Ari_100 g M' → M ∣ M' → ContainsSpecialLinear_1 R → M' ≤ R → M' ^ (2 * g) ≤ R → e ≤ R →
  Sub M V → Sub M' V' → mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) V' = V → transfer_definable_iff_from_distinguished_model M' V' = transfer_definable_iff_from_distinguished_model M V → complex_set_ideal_degree_condition Set.univ M (mollify_support_and_fderiv M V) e V → locus_degree_bound M' R V' →
  locus_degree_bound M (E 1 R) V
def multivariate_relation_condition_4 : Prop := growth_subalgebra → intermediate_field_valuation_bound_6 → multivariate_polynomial_condition_14 → mv_polynomial_elimination_condition
def arithmetic_family_polynomial_lifting : Prop := ∀ g M b (f : ℕ → ℕ), Ari_100 g M → period_bound_condition_1 g M b → ContainsSpecialLinear_1 b → M ^ (2 * g) ≤ b → Monotone f → (∀ x, x ≤ f x) →
  (∀ e (V : Set (WittCoordinateLift g)), Sub M V → complex_set_ideal_degree_condition Set.univ M (mollify_support_and_fderiv M V) (e : ℕ) V → locus_degree_bound M (f e) V) →
  ∀ δ, complex_polynomial_bound_2 Set.univ g M δ ((fun e => E 1 (f e))^[b + 2] (δ + b + 1))
def polynomial_support_condition_6 : Prop := (∀ g M δ, 0 < M → norm_kronecker_eq_mul g ∣ M → Ari_100 g M ∧ period_bound_condition_1 g M (exists_integral_lift_of_integer M) ∧ complex_polynomial_bound_2 bounded_ideal_neighborhood g M δ (characteristic_locus g M δ 1)) ∧
  ∀ g M (C : ℕ → ℕ), Ari_100 g M → (∀ δ, complex_polynomial_bound_2 Set.univ g M δ (C δ)) → uniform_genus_bound g M fun δ => C δ ^ 2
def polynomial_filtration_condition_2 : Prop := arithmetic_family_specialization_condition → multivariate_polynomial_condition_14 → polynomial_identity_condition_1 → mv_polynomial_elimination_condition → arithmetic_family_polynomial_lifting → polynomial_support_condition_6 → genus_bound_core_condition

end PolynomialMatrix_4.U
