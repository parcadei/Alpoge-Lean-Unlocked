import P.WeightedIrreducibilityBounds_M28496
import P.PairingConditionOfAbsDetLe_M61201
import P.PadicComplexValuation_M83859
import P.PolynomialExpressionBoundMapOfMonomial_M13913

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.bounded_affine_hypersurface_realization
open Matrix Complex
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence valuative_differential_condition BoundedCentralizerWitness)
open polynomial_differentiation_condition_1 (com_124 eval_comp_const com_120 RationalLieEmbedding ContainsSpecialLinear_1 valuation_differential_condition_1)
open LT.A (InvariantTensorStabilizer PadicComplexValuation)
open LT.M (NormalLevelSubgroup)
abbrev BoundedLieFiltration := IntermediateField ℚ ℂ

def minimal_polynomial_field_condition : Prop := ∀ r (A : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (coefficient_family_condition_1 r)), Lie.PairedAnticommutationRelations A → Aᵀ = A → 2 ≤ r → (∀ μ ∈ 𝓜, Lie.integer_weight_condition A μ) →
  (∃ μ ∈ 𝓜, μ ≠ 0) → ∃ (e : Fin r ≃ Fin r) (f : coefficient_family_condition_1 r → coefficient_family_condition_1 r), (∀ μ ∈ 𝓜, Lie.complex_parameter_condition_1 (A.submatrix e e) (μ ∘ e) (f μ)) ∧
    RootEnumerationCertificate (A.submatrix e e) (f '' 𝓜)

section
variable (D : IsHypersurfacePresentation) (J : complex_coordinate_condition D.n ℝ) (E : BoundedLieFiltration) {ι : Type} [Fintype ι] [DecidableEq ι] (h : ι → ℂ) (ν : InvariantTensorStabilizer → ι → ℤ)
  (𝔪 : Submodule ℂ (InvolutionPreservingRepresentation ι)) (ρ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] InvolutionPreservingRepresentation ι)
structure HermitianLieRepresentation : Prop where
  mem : J ∈ D.X ∧ Lie.complex_matrix_function_condition E ∧ WeightedIrreducibilityBounds 𝔪 ∧ ∀ p, h p ∈ E ∧ star (h p) = h p ∧ h p ≠ 0
  lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  exists_uniform_residue_bound : ∀ k, complex_matrix_condition_9 E (ρ (Pi.single k 1))
  ad_kernel_stable : ∀ x, (ρ x)ᴴ * diagonal h + diagonal h * ρ (star x) = 0
  inj : ∀ x, (∀ σ : InvariantTensorStabilizer, ρ (σ ∘ x) = 0) → x = 0
  ran : ∀ x, ρ x ∈ 𝔪
  lift : ∀ X ∈ 𝔪, ∃ x, ρ x = X ∧ ∀ σ : InvariantTensorStabilizer, PadicComplexValuation E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0
  con_105 : ∀ (σ : InvariantTensorStabilizer) x, ρ (ad D.L ℂ (σ.symm ∘ block_mem_lie_algebra_iff J) *ᵥ x) = σ.symm I • (ρ x * coefficient_bound_of_algebraic_independence (ν σ) - coefficient_bound_of_algebraic_independence (ν σ) * ρ x)
variable {D}
def period_map_absolute_value_bound (T : InvolutionPreservingRepresentation ι) (t : transform_compatible D.n ℚ) : Prop := ∀ x, ρ (com_124 t *ᵥ x) * T = T * ρ x
def exists_alg_equiv_of_fixed_values (K K' : InvolutionPreservingRepresentation ι) : complex_coordinate_condition D.n ℂ →ₗ[ℂ] InvolutionPreservingRepresentation ι := LinearMap.mulLeft ℂ K' ∘ₗ LinearMap.mulRight ℂ K ∘ₗ ρ
variable {m : ℕ} (β : Matrix ι (Fin m) ℂ) (ϱ : Fin D.n → transform_compatible m ℚ) (ψ a : transform_compatible m ℚ) (z : transform_compatible m ℝ) (n : InvariantTensorStabilizer → ℤ)
def derivation_order_submodule (X : InvolutionPreservingRepresentation ι) (c : transform_compatible m ℚ) : Prop := β * com_124 c = X * β
def automorphy_factor_norm_bounds (y : complex_coordinate_condition D.n ℝ) : transform_compatible m ℝ := (2 : ℝ) • ∑ k, y k • bifiltration_and_deriv_compatibility_of_over (ϱ k) + z
structure PadicComplexRealization : Prop where
  sum_mul_vec_smul : HermitianLieRepresentation D J E h ν 𝔪 ρ ∧ ∀ C, FilteredCoefficientConditions 𝔪 C → ∃ c : ℂ, C = c • 1
  fr : ∃ (K : NormalLevelSubgroup E) (γ : Matrix (Fin m) ι ℂ) (α δ : ℂ), complex_matrix_condition_9 E β ∧ complex_matrix_condition_9 E γ ∧
    (∀ t u, β.map (K.s t) * γ.map (K.s u) = if t = u then 1 else 0) ∧ ∑ t, (γ * β).map (K.s t) = 1 ∧
    com_124 ψ = ∑ t, (βᴴ * diagonal (δ • h) * β).map (K.s t) ∧ derivation_order_submodule β (α • 1) a ∧ α ∈ E ∧ δ ∈ E ∧ star α = -α ∧ star δ = -δ ∧
    (∀ σ τ : InvariantTensorStabilizer, σ α = τ α → ∀ x ∈ E, σ x = τ x) ∧ ∀ (σ : InvariantTensorStabilizer) p, 0 < (I * σ (δ * h p)).re * (-1) ^ (n σ + ν σ p)
  lie_representation_of_adjoint_generation : ∀ k, derivation_order_submodule β (ρ (Pi.single k 1)) (ϱ k)
  matrix_minor_of_permutation_data : ∀ σ : InvariantTensorStabilizer, (∃ c : ℝ, β.map σ * z.map ofReal = (I * c) • β.map σ) ∧
    β.map σ * (automorphy_factor_norm_bounds ϱ z J).map ofReal = I • coefficient_bound_of_algebraic_independence (fun p => 2 * n σ + 1 - 2 * ν σ p) * β.map σ
  scaled_mul_mem_filtration : ∃ q : ℚ, 0 < q ∧ ∀ x, (eval_comp_const ϱ x * eval_comp_const ϱ x).trace = q * (x ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ x)
end
def representation_family_condition (P : ∀ (D : IsHypersurfacePresentation) (_ : complex_coordinate_condition D.n ℝ) (_ : BoundedLieFiltration) {ι : Type} [Fintype ι] [DecidableEq ι], (ι → ℂ) → (InvariantTensorStabilizer → ι → ℤ) →
    Submodule ℂ (InvolutionPreservingRepresentation ι) → (complex_coordinate_condition D.n ℂ →ₗ[ℂ] InvolutionPreservingRepresentation ι) → Prop) : Prop :=
  ∀ D J E (ι : Type) [Fintype ι] [DecidableEq ι] (h : ι → ℂ) ν 𝔪 ρ, HermitianLieRepresentation D J E h ν 𝔪 ρ → P D J E h ν 𝔪 ρ
def indexed_derivation_family_condition (P : ∀ (D : IsHypersurfacePresentation) (_ : complex_coordinate_condition D.n ℝ) (_ : BoundedLieFiltration) {ι : Type} [Fintype ι] [DecidableEq ι], (ι → ℂ) → (InvariantTensorStabilizer → ι → ℤ) →
    Submodule ℂ (InvolutionPreservingRepresentation ι) → (complex_coordinate_condition D.n ℂ →ₗ[ℂ] InvolutionPreservingRepresentation ι) → ∀ {m : ℕ}, Matrix ι (Fin m) ℂ → (Fin D.n → transform_compatible m ℚ) → transform_compatible m ℚ → transform_compatible m ℚ →
      transform_compatible m ℝ → (InvariantTensorStabilizer → ℤ) → Prop) : Prop := ∀ D J E (ι : Type) [Fintype ι] [DecidableEq ι] (h : ι → ℂ) ν 𝔪 ρ m
  (β : Matrix ι (Fin m) ℂ) ϱ ψ a z n, PadicComplexRealization J E h ν 𝔪 ρ β ϱ ψ a z n → P D J E h ν 𝔪 ρ β ϱ ψ a z n

def signed_cartan_span_certificate_condition : Prop := ∀ (D : IsHypersurfacePresentation) J E r A (P : Lie.ComplexVectorPairData D.L J E (r := r) A ⊤) ϖ s col (n : InvariantTensorStabilizer → ℤ), J ∈ D.X → Lie.complex_matrix_function_condition E → P.Full_1 →
  PositiveCartanMatrix A ϖ s col → (∀ σ τ : InvariantTensorStabilizer, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) → n τ = -n σ - 1)) →
  ∃ η : Fin r → ℝ, (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ P.μ (.refl ℂ) i) ∧ ∃ ρ m β ϱ ψ a z,
    PadicComplexRealization (m := m) J E (fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (local_number_field_estimate A ϖ s col Finset.univ) ρ β ϱ ψ a z n
def valuation_subring_encard_bound : Prop := representation_family_condition fun D _ E _ _ _ h _ 𝔪 ρ => (∀ X ∈ 𝔪, complex_matrix_condition_9 E X → (∃ x, ρ x = X ∧ (∀ k, x k ∈ E) ∧
      ∀ σ : InvariantTensorStabilizer, PadicComplexValuation E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0) ∧ (Xᴴ * diagonal h + diagonal h * X = 0 → ∃ x, ρ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) = X)) ∧
  (∀ ω ∈ matrix_sequence_congruence D, ∃ f ∈ E, star f = f ∧ ∀ x, ρ (com_124 ω *ᵥ x) = f • ρ x) ∧
  ∀ f ∈ E, star f = f → ∃ ω ∈ matrix_sequence_congruence D, ∀ x, ρ (com_124 ω *ᵥ x) = f • ρ x
def polynomial_degree_condition_11 : Prop := representation_family_condition fun D J E _ _ _ h ν 𝔪 ρ => (∀ K K', WeightedUnitaryPair E h ν 𝔪 K K' → HermitianLieRepresentation D J E h ν 𝔪 (exists_alg_equiv_of_fixed_values ρ K K')) ∧
  ∀ (h_arg_1812 : Fin 2 → _) (U : Fin 2 → _) K K', (∀ i, Ari_100 E h ν 𝔪 (h_arg_1812 i) (U i)) → WeightedUnitaryPair E h ν 𝔪 K K' → lift_residue_array ν 𝔪 U K K' → valuative_differential_condition D → ContainsSpecialLinear_1 D → valuation_differential_condition_1 D →
    ∃ t, polynomial_differentiation_condition_1.CutOutInWeight_1 D J t ∧ period_map_absolute_value_bound ρ (valuation_bound_weighted_family (U 0)) (t 0) ∧ period_map_absolute_value_bound (exists_alg_equiv_of_fixed_values ρ K K') (valuation_bound_weighted_family (U 1)) (t 1)
def parabolic_automorphism_condition : Prop := representation_family_condition fun D J E _ _ _ h ν 𝔪 ρ => ∀ h_arg_1812 U t, Ari_100 E h ν 𝔪 h_arg_1812 U → period_map_absolute_value_bound ρ (valuation_bound_weighted_family U) t → D.OrderedFamilyIso D t → aeval_eq_zero_iff_of_prime_relation t J = J → ContainsSpecialLinear_1 D →
  ∃ H φ c J', RationalLieEmbedding D t H φ c ∧ aeval_eq_zero_iff_of_prime_relation φ J' + c = J ∧ ContainsSpecialLinear_1 H ∧ valuation_differential_condition_1 H ∧ HermitianLieRepresentation H J' E h ν h_arg_1812 (ρ ∘ₗ (com_124 φ).mulVecLin)
def even_theta_prime_condition : Prop := indexed_derivation_family_condition fun D J E _ _ _ h ν 𝔪 ρ m β ϱ ψ a z n =>
  (∀ K K', WeightedUnitaryPair E h ν 𝔪 K K' → PadicComplexRealization J E h ν 𝔪 (exists_alg_equiv_of_fixed_values ρ K K') (K' * β) ϱ ψ a z n) ∧ (∀ X, complex_matrix_condition_9 E X → ∃ c, derivation_order_submodule β X c) ∧
  (∀ i j, ϱ i * ϱ j - ϱ j * ϱ i = ∑ k, (D.L.c i k j : ℚ) • ϱ k ∧ (ϱ i)ᵀ * ψ + ψ * ϱ i = 0 ∧ a * ϱ i = ϱ i * a) ∧
  (ψᵀ = -ψ ∧ ψ.det ≠ 0 ∧ aᵀ * ψ + ψ * a = 0 ∧ Irreducible (minpoly ℚ a) ∧ zᵀ * bifiltration_and_deriv_compatibility_of_over ψ + bifiltration_and_deriv_compatibility_of_over ψ * z = 0 ∧
    z ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a} ∧ ∃ ω ∈ matrix_sequence_congruence D, (∀ i, ∑ k, ω k i • ϱ k = a * a * ϱ i) ∧ matrix_sequence_congruence D ⊆ Algebra.adjoin ℚ {ω}) ∧ a ≠ 0 ∧
  (∀ c : transform_compatible m ℚ, c * a = a * c → (∀ i, c * ϱ i = ϱ i * c) → c ∈ Algebra.adjoin ℚ {a}) ∧
  (bifiltration_and_deriv_compatibility_of_over ψ * NormedSpace.exp ((Real.pi / 2) • automorphy_factor_norm_bounds ϱ z J)).PosDef
def minimal_polynomial_extension_condition : Prop := indexed_derivation_family_condition fun D J E _ _ _ h ν 𝔪 ρ m β ϱ ψ a z n => ∀ h_arg_1812 U t e (N N' : ℕ), Ari_100 E h ν 𝔪 h_arg_1812 U → period_map_absolute_value_bound ρ (valuation_bound_weighted_family U) t →
  D.OrderedFamilyIso D t → aeval_eq_zero_iff_of_prime_relation t J = J → derivation_order_submodule β (weighted_derivative_sequence U) e → (∀ C, (∀ X ∈ 𝔪, X * weighted_derivative_sequence U = weighted_derivative_sequence U * X → C * X = X * C) → C * weighted_derivative_sequence U = weighted_derivative_sequence U * C) →
  (∀ σ, ∀ p ∈ U, ν σ p = n σ ∨ ν σ p = n σ + 1) → (∀ X ∈ h_arg_1812, (X * X * weighted_derivative_sequence U).trace * N' = (X * X).trace * N) →
  (e * e = e ∧ eᵀ * ψ = ψ * e ∧ a * e = e * a ∧ ∀ x, t *ᵥ x = x ↔ (∑ k, x k • ϱ k) * e = e * ∑ k, x k • ϱ k) ∧
  (∀ c : transform_compatible m ℚ, c * a = a * c → (∀ x, t *ᵥ x = x → c * ∑ k, x k • ϱ k = (∑ k, x k • ϱ k) * c) → c * e = e * c) ∧
  ∀ y ∈ D.X, aeval_eq_zero_iff_of_prime_relation t y = y → (automorphy_factor_norm_bounds ϱ z y ^ 2 * bifiltration_and_deriv_compatibility_of_over e = -bifiltration_and_deriv_compatibility_of_over e ∧ ∀ v, bifiltration_and_deriv_compatibility_of_over e *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (bifiltration_and_deriv_compatibility_of_over ψ * automorphy_factor_norm_bounds ϱ z y) *ᵥ v) ∧
    ∀ v ∈ D.pp y, aeval_eq_zero_iff_of_prime_relation t v = v → ((∑ k, v k • bifiltration_and_deriv_compatibility_of_over (ϱ k)) ^ 2 * bifiltration_and_deriv_compatibility_of_over e).trace * N' = ((∑ k, v k • bifiltration_and_deriv_compatibility_of_over (ϱ k)) ^ 2).trace * N
def product_locus_dimension_bound_1 : Prop := indexed_derivation_family_condition fun D _ E _ _ _ h ν 𝔪 ρ m β ϱ _ a _ _ => ∀ U K K' (t : Fin 2 → transform_compatible D.n ℚ) (e : Fin 2 → transform_compatible m ℚ),
  WeightedUnitaryPair E h ν 𝔪 K K' → ValuationPullbackBounds U K' → period_map_absolute_value_bound ρ (valuation_bound_weighted_family (U 0)) (t 0) → period_map_absolute_value_bound (exists_alg_equiv_of_fixed_values ρ K K') (valuation_bound_weighted_family (U 1)) (t 1) → derivation_order_submodule β (weighted_derivative_sequence (U 0)) (e 0) →
  derivation_order_submodule (K' * β) (weighted_derivative_sequence (U 1)) (e 1) → ((e 0).rank = (e 1).rank ∧ (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree) ∧
  ∃ p ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a}, p ≠ 0 ∧ p * p = p ∧ ∀ (g : Fin 2 → transform_compatible D.n ℝ) (A : Fin 2 → transform_compatible m ℝ),
    (∀ i, g i ∈ BoundedCentralizerWitness D ∧ g i * bifiltration_and_deriv_compatibility_of_over (t i) = bifiltration_and_deriv_compatibility_of_over (t i) * g i ∧ IsUnit (A i) ∧ A i * bifiltration_and_deriv_compatibility_of_over a = bifiltration_and_deriv_compatibility_of_over a * A i ∧
      ∀ j, A i * bifiltration_and_deriv_compatibility_of_over (ϱ j) = (∑ l, g i l j • bifiltration_and_deriv_compatibility_of_over (ϱ l)) * A i) →
    (bifiltration_and_deriv_compatibility_of_over (e 0) * p).rank ≤ (bifiltration_and_deriv_compatibility_of_over (e 1) * (A 1)⁻¹ * A 0 * bifiltration_and_deriv_compatibility_of_over (e 0) * p).rank + 2
def parabolic_automorphism_condition_1 : Prop := indexed_derivation_family_condition fun D J E _ _ _ h ν _ ρ _ β ϱ ψ a _ _ => ∀ (H H' : IsHypersurfacePresentation) (φ : Matrix (Fin D.n) (Fin H.n) ℚ)
  (φ' : Matrix (Fin D.n) (Fin H'.n) ℚ) J' invariant_pair_approx h_arg_1812 h_arg_5762 U U' e, HermitianLieRepresentation H J' E h ν h_arg_1812 (ρ ∘ₗ (com_124 φ).mulVecLin) →
  HermitianLieRepresentation H' invariant_pair_approx E h ν h_arg_5762 (ρ ∘ₗ (com_124 φ').mulVecLin) → PeriodIsogenyData h ν h_arg_1812 h_arg_5762 U U' → derivation_order_submodule β (weighted_derivative_sequence U) e →
  ∃ e', e' * e = e' ∧ (∀ b ∈ com_120 ϱ a φ, b * com_124 e' = com_124 e' * b) ∧ polynomial_differentiation_condition_1.EquivariantThetaMap ϱ ψ a J φ' e'
def minimal_polynomial_descent : Prop := ∀ D, valuative_differential_condition D → ContainsSpecialLinear_1 D → valuation_differential_condition_1 D → ∃ y t m ϱ ψ a z e, polynomial_differentiation_condition_1.ModularDivisibilityData (D := D) (m := m) ϱ ψ a y z t e ∧
  (bifiltration_and_deriv_compatibility_of_over ψ * NormedSpace.exp ((Real.pi / 2) • automorphy_factor_norm_bounds ϱ z y)).PosDef ∧ ∃ q : ℚ, 0 < q ∧ ∀ i, ∀ y ∈ D.X, aeval_eq_zero_iff_of_prime_relation (t i) y = y →
    ∀ v ∈ D.pp y, aeval_eq_zero_iff_of_prime_relation (t i) v = v → ((∑ k, v k • bifiltration_and_deriv_compatibility_of_over (ϱ k)) ^ 2 * bifiltration_and_deriv_compatibility_of_over (e i)).trace = q * (v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v)
def minpoly_intermediate_field_condition : Prop := Lie.valuation_subring_extension_condition → minimal_polynomial_field_condition → CanonicalHeights_1 → period_isogeny_of_orthogonal_parity → sized_presentation_condition → signed_cartan_span_certificate_condition → polynomial_degree_condition_11 → parabolic_automorphism_condition → even_theta_prime_condition → minimal_polynomial_extension_condition → product_locus_dimension_bound_1 → parabolic_automorphism_condition_1 → minimal_polynomial_descent
theorem conjugate_projector_intertwining (h : minimal_polynomial_descent) : polynomial_differentiation_condition_1.matrix_extension_hypothesis := fun D a b c =>
  let ⟨y, t, m, ϱ, ψ, a, z, e, d, _⟩ := h D a b c
  ⟨y, t, m, ϱ, ψ, a, z, e, d⟩

end finite_scale_index.bounded_affine_hypersurface_realization
