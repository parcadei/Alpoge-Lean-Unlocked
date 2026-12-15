import P.SubmoduleLimitModel_M85544
import P.EquivariantDomainMap_M96860
import P.WeightedIrreducibilityBounds_M35656

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.monomial_parameter_count_condition
open Matrix Complex Polynomial
open IntegralExtensions (GeneratedDegreeBound CompatibleLevelCorrespondences matrix_condition_quadratic_update polynomial_coordinate_transform ev even_theta_valuation_condition_1)
open has_prescribed_valuation_exponents (bou_100 One definable_coordinate_bounds)
open multivariate_polynomial_analytic_hypothesis (Pad_200)
open Lie (exists_integral_commutator_expansion ProductFieldAutomorphism)
open NormedSpace (exp)

def RationalAndLocalMatrixData {V : Type} [Sub V] (B : V → V → V) : V → V → Prop := Relation.ReflTransGen fun x y => B x y = y - x ∨ B x y = x - y
variable {n m : ℕ}
abbrev intermediate_field_of_polynomial_hypotheses (α : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℂ := α.map Rat.cast
def exists_bounded_conjugate_cocharacter (y : complex_coordinate_condition n ℝ) : complex_coordinate_condition n ℂ := -I • block_mem_lie_algebra_iff y
def residue_factors_through_zmod (A : transform_compatible n ℂ) (z : ℂ) : transform_compatible n ℂ := 1 + (z - 1) • (2 : ℂ)⁻¹ • (A ^ 2 + A) + (z⁻¹ - 1) • (2 : ℂ)⁻¹ • (A ^ 2 - A)
def aeval_tower_eq_eval_map (Q : GeneratedDegreeBound n ℂ) (A : transform_compatible n ℂ) : ℂ := MvPolynomial.eval (fun i => A i.1 i.2) Q
def map_padic_matrix_to_complex {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (a : transform_compatible n ℤ_[p]) : transform_compatible n ℂ := (matrix_condition_quadratic_update a).map j
def transform_valuation_condition (g : transform_compatible n ℂ) : Prop := ∀ z ∈ Subgroup.closure {z : ℂˣ | z.1 ∈ spectrum ℂ g}, IsOfFinOrder z → z = 1
section
variable (L : IntegralLieBracket n)
def assemble_complex_blocks (x : complex_coordinate_condition n ℂ) : Prop := ad L ℂ x ^ 3 = ad L ℂ x
def LieEndomorphismCompatibility : Submonoid (transform_compatible n ℂ) := .closure (Set.range fun a => exp (ad L ℂ a))
def integral_matrix_candidates {r : ℕ} (e f : Fin r → complex_coordinate_condition n ℂ) (σ : ℂ ≃+* ℂ) (a : complex_coordinate_condition n ℂ) : Prop := ∀ i, exists_integral_commutator_expansion L ℂ a (σ ∘ e i) = 0 ∧ exists_integral_commutator_expansion L ℂ a (σ ∘ f i) = 0
structure LieRepresentationData (μ : complex_coordinate_condition n ℂ) (k : ℕ) {d : ℕ} (R : transform_compatible d (GeneratedDegreeBound n ℂ)) (hypersurface_presentation_inr : complex_coordinate_condition n ℂ →ₗ[ℂ] transform_compatible d ℂ) : Prop where
  mul : ∀ g ∈ LieEndomorphismCompatibility L, ∀ h, R.map (aeval_tower_eq_eval_map · (g * h)) = R.map (aeval_tower_eq_eval_map · g) * R.map (aeval_tower_eq_eval_map · h)
  lie : ∀ a b, hypersurface_presentation_inr (exists_integral_commutator_expansion L ℂ a b) = hypersurface_presentation_inr a * hypersurface_presentation_inr b - hypersurface_presentation_inr b * hypersurface_presentation_inr a
  ex : ∀ a, R.map (aeval_tower_eq_eval_map · (exp (ad L ℂ a))) = exp (hypersurface_presentation_inr a)
  wt : ∀ (P P' : transform_compatible n ℂ) a x (q : ℂ[X]) h, P' * P = 1 → P * diagonal a * P' ∈ LieEndomorphismCompatibility L → ad L ℂ h = P * diagonal x * P' →
    (∀ J : Fin k → Fin n, q.eval (∏ s, a (J s)) = ∑ s, x (J s)) → aeval (R.map (aeval_tower_eq_eval_map · (P * diagonal a * P'))) q = hypersurface_presentation_inr h
  top : (k : ℂ) ∈ spectrum ℂ (hypersurface_presentation_inr μ) ∧ ∀ x, assemble_complex_blocks L x → (ad L ℂ x ^ 2).trace = (ad L ℂ μ ^ 2).trace → (k : ℂ) ∈ spectrum ℂ (hypersurface_presentation_inr x) →
    RationalAndLocalMatrixData (exists_integral_commutator_expansion L ℂ) μ x
end

def multivariate_integrality_condition : Prop := ∀ (n p : ℕ) [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (a : transform_compatible n ℤ_[p]), (∀ i i', (2 * p : ℤ_[p]) ∣ (a - 1) i i') → transform_valuation_condition (map_padic_matrix_to_complex j a)
def dedekind_arithmetic_condition_68 : Prop := ∀ (n p : ℕ) [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (𝒮 : Set (transform_compatible n ℤ_[p])) (Q : GeneratedDegreeBound n ℂ), (∀ a ∈ 𝒮, aeval_tower_eq_eval_map Q (map_padic_matrix_to_complex j a) = 0) →
  (∀ a, (∀ m : ℕ, ∃ b ∈ 𝒮, ∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - b i i') → aeval_tower_eq_eval_map Q (map_padic_matrix_to_complex j a) = 0) ∧
  ∀ Θ, (∀ Q', (∀ a ∈ 𝒮, ev (RingHom.id _) Q' (matrix_condition_quadratic_update a) = 0) → polynomial_coordinate_transform j Q' Θ) → ∀ t : ℂ, aeval_tower_eq_eval_map Q (exp (t • Θ)) = 0
def exists_common_zero_with_prescribed_values : Prop := ∀ (n : ℕ) (Φ : ℕ ⊕ ℕ → MvPolynomial (Fin n) ℂ) (𝔞 : Ideal (MvPolynomial (Fin n) ℂ)) (c : ℕ ⊕ ℕ → ℂ),
  (∀ j, Φ (.inl j) = ∑ i, .X i ^ j) → (∀ F, MvPolynomial.aeval Φ F ∈ 𝔞 → MvPolynomial.eval c F = 0) →
  ∃ x, (∀ f ∈ 𝔞, MvPolynomial.eval x f = 0) ∧ ∀ s, MvPolynomial.eval x (Φ s) = c s
def intermediate_field_continuity_condition_3 : Prop := ∀ r (A : Matrix (Fin r) (Fin r) ℤ), Lie.PairedAnticommutationRelations A → ¬ (Aᵀ = A ∧ 2 ≤ r) → ∃ μ₀, ∀ μ, Lie.integer_weight_condition A μ → μ ≠ 0 → Lie.complex_parameter_condition_1 A μ μ₀

def lie_action_and_matrix_relation_symmetry : Prop := ∀ D : IsHypersurfacePresentation, (∀ g ∈ LieEndomorphismCompatibility D.L, ProductFieldAutomorphism D.L g ∧ g⁻¹ ∈ LieEndomorphismCompatibility D.L ∧ ∀ x, assemble_complex_blocks D.L x → RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x (g *ᵥ x)) ∧
  (∀ y ∈ D.X, assemble_complex_blocks D.L (exists_bounded_conjugate_cocharacter y) ∧ RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) (exists_bounded_conjugate_cocharacter D.y₀) (exists_bounded_conjugate_cocharacter y)) ∧ ∀ x x', RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x x' → RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x' x ∧ (assemble_complex_blocks D.L x → assemble_complex_blocks D.L x')
def mv_polynomial_relation_condition : Prop := ∀ (D : IsHypersurfacePresentation) μ, assemble_complex_blocks D.L μ → ∃ k d R hypersurface_presentation_inr, LieRepresentationData D.L μ k (d := d) R hypersurface_presentation_inr
def integral_polynomial_condition_5 : Prop := ∀ (D : IsHypersurfacePresentation) g, ProductFieldAutomorphism D.L g → transform_valuation_condition g → g ∈ LieEndomorphismCompatibility D.L
def polynomial_method_condition : Prop := ∀ (D : IsHypersurfacePresentation) (d : ℕ) (hypersurface_presentation_inr : complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible d ℂ) x x', (∀ a b, hypersurface_presentation_inr (exists_integral_commutator_expansion D.L ℂ a b) = hypersurface_presentation_inr a * hypersurface_presentation_inr b - hypersurface_presentation_inr b * hypersurface_presentation_inr a) →
  (∀ Q, IntegralExtensions.PositiveTraceInvolution D Q → MvPolynomial.aeval x Q = MvPolynomial.aeval x' Q) → ∀ t : ℂ, (exp (t • hypersurface_presentation_inr x)).trace = (exp (t • hypersurface_presentation_inr x')).trace
def exists_ad_intertwining_left_inverse : Prop := ∀ (D D' : IsHypersurfacePresentation) α, (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) → Function.Injective α.mulVec →
  Top.CommonFormallyEtaleHypersurfaceChart D' (LinearMap.range α.mulVecLin) → ∃ β : Matrix (Fin D.n) (Fin D'.n) ℂ, β * intermediate_field_of_polynomial_hypotheses α = 1 ∧
    ∀ x, β * ad D'.L ℂ x = ad D.L ℂ (β *ᵥ x) * β
def parabolic_automorphism_condition_1 : Prop := ∀ (D : IsHypersurfacePresentation) E r A (P : Lie.ComplexVectorPairData D.L D.y₀ E (r := r) A ⊤), ¬ (Aᵀ = A ∧ 2 ≤ r) → ∀ x x', assemble_complex_blocks D.L x → assemble_complex_blocks D.L x' →
  (∀ σ, integral_matrix_candidates D.L P.e P.f σ x ↔ integral_matrix_candidates D.L P.e P.f σ x') → RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x x'
def integral_polynomial_condition_76 : Prop := BinaryPolynomial_1.polynomial_arithmetic_valuation_condition → lie_action_and_matrix_relation_symmetry → intermediate_field_continuity_condition_3 → parabolic_automorphism_condition_1
def integral_polynomial_condition_77 : Prop := ∀ (D : IsHypersurfacePresentation) E r A (P : Lie.ComplexVectorPairData D.L D.y₀ E (r := r) A ⊤), Lie.complex_matrix_function_condition E → D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) →
  ∃ (D' : IsHypersurfacePresentation) (α : _), Top.AffineLieMorphism D D' α 0 ∧ Function.Injective α.mulVec ∧ Nonempty (Top.FermionicVacuumRelations D' E) ∧ Lie.Isn_100 D'.L ∧
    (∀ σ, ∃ K : Submodule ℂ (complex_coordinate_condition D'.n ℂ), (∀ x, ∀ y ∈ K, exists_integral_commutator_expansion D'.L ℂ x y ∈ K) ∧ ∀ a, intermediate_field_of_polynomial_hypotheses α *ᵥ a ∈ K ↔ integral_matrix_candidates D.L P.e P.f σ a) ∧
    ∀ c, ad D'.L ℂ c * intermediate_field_of_polynomial_hypotheses α = 0 → (∀ b, ad D'.L ℂ b * intermediate_field_of_polynomial_hypotheses α = 0 → exists_integral_commutator_expansion D'.L ℂ c b = 0) → c = 0
def hypersurface_matrix_compatibility (D D' : IsHypersurfacePresentation) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := ∀ x h h', assemble_complex_blocks D'.L (intermediate_field_of_polynomial_hypotheses α *ᵥ x) → RationalAndLocalMatrixData (exists_integral_commutator_expansion D'.L ℂ) (intermediate_field_of_polynomial_hypotheses α *ᵥ x) h' →
  ad D'.L ℂ h' * intermediate_field_of_polynomial_hypotheses α = intermediate_field_of_polynomial_hypotheses α * ad D.L ℂ h → (∀ b, ad D'.L ℂ b * intermediate_field_of_polynomial_hypotheses α = 0 → exists_integral_commutator_expansion D'.L ℂ h' b = 0) → RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x h
def house_bound_condition : Prop := ∀ D : IsHypersurfacePresentation, D.ultrafilter_bounded ⊤ D.y₀ → ∃ D' α U₀, D.Hom D' α ∧ Function.Injective α.mulVec ∧ Top.hypersurface_root_condition D' U₀ ∧
  (∀ x, α *ᵥ x ∈ U₀) ∧ hypersurface_matrix_compatibility D D' α
def integral_coefficient_condition_5 : Prop := Lie.bounded_convex_lie_chart_laws → Lie.matrix_extension_condition_4 → Lie.integral_commutator_matrix_condition → Top.eventual_linear_change_height_criterion → Top.SubobjectUltraproduct → lie_action_and_matrix_relation_symmetry → exists_ad_intertwining_left_inverse → parabolic_automorphism_condition_1 → integral_polynomial_condition_77 → house_bound_condition

def generated_function_algebra_transfer_along_hom : Prop := (∀ (D : IsHypersurfacePresentation) U y, D.ultrafilter_bounded U y → ∃ (D₁ : IsHypersurfacePresentation) (α : _), fib_100.CanonicalAnticommutationRelations D₁ D ⊤ α D₁.y₀ y ∧ Function.Injective α.mulVec ∧
    U = LinearMap.range α.mulVecLin) ∧ ∀ (D₁ D : IsHypersurfacePresentation) (C₁ : D₁.LevelIndexedCoordinateFamily) (C : D.LevelIndexedCoordinateFamily) α y₁ y, fib_100.CanonicalAnticommutationRelations D₁ D ⊤ α y₁ y →
  (∀ σ u₁ u, C₁.GaloisLevelCompatibility σ y₁ y₁ u₁ → C.GaloisLevelCompatibility σ y y u → ScaledFiltrationCompatibility u₁ u α α) ∧
  ∀ k, (Function.Injective α.mulVec → C.GeneratedFunctionAlgebra k y → ∃ k', k ≤ k' ∧ C₁.GeneratedFunctionAlgebra k' y₁) ∧
    (D₁.Hom D α → y = exists_positive_trace_ratio α *ᵥ y₁ → C₁.GeneratedFunctionAlgebra k y₁ → ∃ k', k ≤ k' ∧ C.GeneratedFunctionAlgebra k' y)
def analytic_continuity_criterion : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) k y (l : ℕ) [Fact l.Prime], C.GeneratedFunctionAlgebra k y → ∃ ρ : (ℂ ≃+* ℂ) → transform_compatible D.n ℤ_[l],
  (∀ σ, bou_100 k σ → (∀ a, CompatibleLevelCorrespondences C σ y y a ↔ a = ρ σ) ∧ ProductFieldAutomorphism D.L (ρ σ) ∧ (∀ i : ℕ, ρ (σ ^ i) = ρ σ ^ i) ∧
    ∀ u, C.GaloisLevelCompatibility σ y y u → ∀ j i i', (l : ℤ_[l]) ^ j ∣ ρ σ i i' - u (l ^ j) i i') ∧
  ∀ (k' : Top.BoundedLieFiltration) (r m : ℕ) σ, FiniteDimensional ℚ k' → k ≤ k' → 0 < r → bou_100 k' σ → ∃ (q : ℕ) (v : Pad_200 q), ¬ q ∣ r ∧ One v k' ∧
    ∀ i i', (l : ℤ_[l]) ^ m ∣ ρ σ i i' - ρ v.σ i i'
def even_theta_relations_condition_2 (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, MatrixReduction.WeightedIrreducibilityBounds D r₀ y → (S.C D).GeneratedFunctionAlgebra k y →
  ∃ (c r : ℕ) (k' : Top.BoundedLieFiltration), 0 < r ∧ FiniteDimensional ℚ k' ∧ ∀ q (v : Pad_200 q), ¬ q ∣ r → One v k' → ∃ (e N : ℕ) (δ : transform_compatible D.n ℚ),
    0 < e ∧ 0 < N ∧ ProductFieldAutomorphism D.L (intermediate_field_of_polynomial_hypotheses δ) ∧ (minpoly ℚ δ).Separable ∧ (∀ b ∈ definable_coordinate_bounds δ, ‖b‖ = 1 ∧ IsIntegral ℤ (q ^ c * b)) ∧
    ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ) a, l ≠ q → CompatibleLevelCorrespondences (S.C D) v.σ y y a → ∃ W ∈ LieEndomorphismCompatibility D.L, W * intermediate_field_of_polynomial_hypotheses δ ^ e = map_padic_matrix_to_complex j a ^ N * W
def integral_polynomial_condition_45 : Prop := fib_100.multivariate_polynomial_condition_29 → has_prescribed_valuation_exponents.field_extension_polynomial_condition → has_prescribed_valuation_exponents.complex_family_condition → has_prescribed_valuation_exponents.analytic_number_field_condition_1 → multivariate_integrality_condition → integral_polynomial_condition_5 → ∀ S, IntegralValuations_3.theta_presentation_condition S → even_theta_relations_condition_2 S
def even_theta_relation_condition_2 (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, MatrixReduction.WeightedIrreducibilityBounds D r₀ y → (S.C D).GeneratedFunctionAlgebra k y →
  ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ), ∃ h, RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) (exists_bounded_conjugate_cocharacter y) h ∧ ∀ Q,
    (∀ σ a, bou_100 k σ → CompatibleLevelCorrespondences (S.C D) σ y y a → aeval_tower_eq_eval_map Q (map_padic_matrix_to_complex j a) = 0) → ∀ z, z ≠ 0 → aeval_tower_eq_eval_map Q (residue_factors_through_zmod (ad D.L ℂ h) z) = 0
def polynomial_integrality : Prop := has_prescribed_valuation_exponents.complex_family_condition → has_prescribed_valuation_exponents.integral_series_condition_1 → multivariate_integrality_condition → dedekind_arithmetic_condition_68 → exists_common_zero_with_prescribed_values → lie_action_and_matrix_relation_symmetry → mv_polynomial_relation_condition → integral_polynomial_condition_5 → polynomial_method_condition → analytic_continuity_criterion → ∀ S, even_theta_relations_condition_2 S → even_theta_valuation_condition_1 S → even_theta_relation_condition_2 S
def even_theta_integrality_2 (S : DerivationEmbeddingInvariance) : Prop := ∀ D y k, (S.C D).GeneratedFunctionAlgebra k y → ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ), ∃ (s : ℕ) (Z : Fin s → complex_coordinate_condition D.n ℂ)
  (g : transform_compatible D.n ℂ), (∀ i, Z i ∈ Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set (D.subobject_of_weighted_submodule y) : Set (complex_coordinate_condition D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ (A : transform_compatible D.n ℚ) (Q : GeneratedDegreeBound D.n ℂ), (∀ a, A *ᵥ a ∈ D.aev_100 (D.subobject_of_weighted_submodule y)) →
    (∀ σ a, bou_100 k σ → CompatibleLevelCorrespondences (S.C D) σ y y a → aeval_tower_eq_eval_map Q (map_padic_matrix_to_complex j a * intermediate_field_of_polynomial_hypotheses A) = 0) →
    ∀ z : ℂ, z ≠ 0 → aeval_tower_eq_eval_map Q (g * (1 + (z - 1) • D.exi_101 y + (z⁻¹ - 1) • D.pm y) * g⁻¹ * intermediate_field_of_polynomial_hypotheses A) = 0
def integral_polynomial_relation_4 : Prop := fib_100.tagged_matrix_inverse_separation_condition → fib_100.multivariate_polynomial_condition_29 → polynomial_family_property_1 → MatrixReduction.arithmetic_valuation_hypothesis_1 → lie_action_and_matrix_relation_symmetry → generated_function_algebra_transfer_along_hom → analytic_continuity_criterion → house_bound_condition → ∀ S, even_theta_relation_condition_2 S → even_theta_integrality_2 S
def integral_polynomial_bound_6 : Prop := ∀ S, even_theta_integrality_2 S → MatrixReduction.even_theta_valuation_condition_2 S

end finite_scale_index.monomial_parameter_count_condition
