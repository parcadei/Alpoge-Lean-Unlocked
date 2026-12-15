import P.HeightAxioms_M95060
import P.LieRepresentationOfAdjointGeneration_M24506
import P.IterateGrowthBounds_M05918
import P.BoundedProjectionData_M33457
import P.ArithmeticFunctionFamily_M02216
import P.EventuallyDistanceBoundOfRationality_M94563
import P.ExistsFixedTripotentOfIdempotent_M34023
import P.ReducedPeriodMatrixHeightBounds_M70019
import P.FiniteMatrixCondition_M19929

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B
open Matrix finite_scale_index MvPolynomial
open Sym_100 (SeparatingFormFamily)
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation Lie FiniteRelationWitnesses exi_130 number_field_evaluation_estimate trace_span_of_paired_scalars congruent_at_prime HomogeneousEliminationData Med_100 Sig_100 SmallRangeSequence relation_witness_subsets)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E CommonFormallyEtaleHypersurfaceChart is_bounded_polynomial_ideal)
open PolynomialMatrix_4.U (Sub ideal_rank_relation Ari_100 complex_polynomial_bound_2)
open polynomial_differentiation_condition_1 (IterateGrowthBounds EvenAutomorphicFunctionConditions analytic_polynomial_bound_3)

section
variable {D : IsHypersurfacePresentation} {g m : ℕ} (c : SeparatingFormFamily D.L D.y₀ g m) (τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g)
def SquareCornerBounds (D : IsHypersurfacePresentation) (R : ℕ) : Prop := ContainsSpecialLinear_1 R ∧ projective_point_field_condition D.L R ∧ ∃ y ∈ D.X, ∀ i, |y i| ≤ R
def AffineLieMorphism : Prop := ∀ x ∈ D.X, c.LocalAutomorphismCompatibility (τ x) x
def square_corner_polynomial_order_condition (q : ℕ) : Prop := ∀ y ∈ D.X, ∀ v ∈ D.pp y, (c.lie_representation_of_adjoint_generation ℝ v ^ 2).trace = q * (v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v)
def Gal_100 (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (u : Fin D.n → complex_coordinate_condition D.n ℚ) : Prop := y ∈ D.X ∧ (∀ k l, ad D.L ℚ (u k) *ᵥ u l = 0) ∧
  y ∈ Submodule.span ℝ (Set.range fun k => cartier_operator_of_perfect_field (u k))
def ComplexPeriodPresentation (γ : matrix_transformation_group D.n) (δ : SiegelGeometry.GermExpressionBound g) : Prop := γ ∈ D.norm_kronecker_eq_mul 3 ∧ ∀ x ∈ D.X, τ (arithmeticAction_1 γ x) = SiegelGeometry.arithmeticAction_1 δ.1 (τ x)
def CompatibleLieEmbedding (M : ℕ) (Λ : Subgroup (matrix_transformation_group D.n)) : Prop := (∀ γ, γ ∈ Λ ↔ ∃ δ ∈ trace_span_of_paired_scalars g M, ComplexPeriodPresentation τ γ δ) ∧
  ∀ δ ∈ trace_span_of_paired_scalars g M, ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = SiegelGeometry.arithmeticAction_1 δ.1 (τ x) → ∃ γ, ComplexPeriodPresentation τ γ δ
def projective_line_zero_count (D : IsHypersurfacePresentation) (f : DifferentialGeneratingSystem D.L D.y₀ → ℂ) : Set (complex_coordinate_condition D.n ℝ) := {x ∈ D.X | ∀ B, IntegralDifferentialBasis D.L D.y₀ x B → f B = 0}
def exists_uniform_period_matrix_reduction (g R : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ c⁻¹ ≤ R ∧ ∀ σ ∈ exi_130 g, ∃ γ : SiegelGeometry.GermExpressionBound g, Med_100 c (SiegelGeometry.arithmeticAction_1 γ.1 σ)
def EquivariantFiltrationFamily {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (Δ : ℕ) : Prop := ∀ (U : Submodule ℂ (κ → ℂ)) (F P : Finset A),
  (∀ x ∈ X, θ x ∈ U → ∃ y ∈ F, y ∈ X ∧ HomogeneousEliminationData (θ y) (θ x)) →
  (∀ x ∈ P, x ∈ X ∧ θ x ∈ U ∧ ∀ x' ∈ P, HomogeneousEliminationData (θ x) (θ x') → x = x') → P.card ≤ Δ
def uniform_polynomial_criterion (M a : ℕ) (S V : Set (WittCoordinateLift g)) : Prop := SiegelGeometry.Closed_1 (SiegelGeometry.level_function_space M) V ∧ ∀ Y, Sub M Y → Y ⊆ S → ¬ Y ⊆ V →
  ∃ Θ, CommonFormallyEtaleHypersurfaceChart Set.univ a Θ ∧ (∃ σ ∈ Y, eval (number_field_evaluation_estimate M σ) Θ ≠ 0) ∧ ∀ σ ∈ Y ∩ V, eval (number_field_evaluation_estimate M σ) Θ = 0
def coordinate_lift_condition (M ω : ℕ) (V : Set (WittCoordinateLift g)) : Prop := {W | ideal_rank_relation M V W}.Finite ∧ {W | ideal_rank_relation M V W}.ncard ≤ ω ∧
  ∀ W, ideal_rank_relation M V W → is_bounded_polynomial_ideal Set.univ M ω W
end
def local_section_map_property (P : ∀ (D : IsHypersurfacePresentation) {g m : ℕ}, SeparatingFormFamily D.L D.y₀ g m → ℕ → Prop) : Prop :=
  ∀ (D : IsHypersurfacePresentation) g m (c : SeparatingFormFamily D.L D.y₀ g m) R, SquareCornerBounds D R → invariant_family_height_axioms c R → P D c R

def intermediate_field_elimination_condition_1 : Prop := ∀ (a b : Type) [Fintype a] [Fintype b] R (A : Matrix a b ℚ), ContainsSpecialLinear_1 R → Fintype.card a ≤ R → Fintype.card b ≤ R →
  (∀ i j, HeightAxioms R (A i j)) → ∃ G : Matrix b a ℚ, A * G * A = A ∧ ∀ i j, HeightAxioms (E 1 R) (G i j)
def algebraic_ratio_approximation : Prop := ∀ D R, SquareCornerBounds D R → ∃ y u, Gal_100 D y u ∧ ∀ k i, HeightAxioms (E 5 R) (u k i)
def analytic_polynomial_of_lie_reduction : Prop := intermediate_field_elimination_condition_1 → algebraic_ratio_approximation
def exists_bounded_invariant_family_and_order : Prop := local_section_map_property fun D _ _ _ R => ∃ g m, ∃ (c : SeparatingFormFamily D.L D.y₀ g m) (q : ℕ), 0 < q ∧ q ≤ E 8 R ∧ invariant_family_height_axioms c (E 8 R) ∧ square_corner_polynomial_order_condition c q
def polynomial_hypothesis_1 : Prop := intermediate_field_elimination_condition_1 → algebraic_ratio_approximation → exists_bounded_invariant_family_and_order
def bounded_iterate_growth_witness : Prop := local_section_map_property fun D _ _ c R => ∀ q τ, 0 < q → square_corner_polynomial_order_condition c q → AffineLieMorphism c τ → ∃ B ≤ E 3 R, IterateGrowthBounds D 1 c.ρ τ B q
def multivariate_polynomial_condition_36 : Prop := intermediate_field_elimination_condition_1 → bounded_iterate_growth_witness
def intermediate_field_polynomial_condition_5 : Prop := local_section_map_property fun _ g _ c R => ∃ N ≤ E 16 R, SiegelGeometry.subalgebra_compatibility (c.transfer_derivation_bounds : Set (upper_half_plane_relation g ℚ)) N
def integer_polynomial_root_and_separation_bounds : Prop := local_section_map_property fun D g _ c R => exists_uniform_period_matrix_reduction g R → ∀ τ, AffineLieMorphism c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ δ : SiegelGeometry.GermExpressionBound g, congruent_at_prime N δ.1 1 →
  ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = SiegelGeometry.arithmeticAction_1 δ.1 (τ x) → ∃ γ, ComplexPeriodPresentation τ γ δ
def analytic_differential_of_polynomial_conditions : Prop := intermediate_field_elimination_condition_1 → intermediate_field_polynomial_condition_5 → PolynomialMatrix_4.arithmetic_analytic_condition_1 → integer_polynomial_root_and_separation_bounds
def minimal_prime_count_and_generator_bounds : Prop := ∀ D g r τ (B q N R : ℕ) Λ, SquareCornerBounds D R → IterateGrowthBounds (g := g) D 1 r τ B q → exists_uniform_period_matrix_reduction g R → g ≤ R → B ≤ R → q ≤ R → 0 < N → N ≤ R →
  (∀ γ ∈ Λ, real_matrix_condition D.L D.y₀ γ) → (∀ γ δ, congruent_at_prime N δ.1 1 → ComplexPeriodPresentation τ γ δ → γ ∈ Λ) → sta_100 D.L D.y₀ Λ (E 12 R)

def corner_polynomial_specialization_condition : Prop := ∀ D g r τ (B q : ℕ) y u, IterateGrowthBounds (g := g) D 1 r τ B q → Gal_100 D y u → ∃ 𝒥, EvenAutomorphicFunctionConditions D 1 τ (2 * q) 1 𝒥
def square_corner_polynomial_reduction_condition : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → analytic_polynomial_bound_3 g M (8 * M ^ 2 * (Fintype.card (FiniteRelationWitnesses g M)).factorial) ∧
  ∀ δ : SiegelGeometry.GermExpressionBound g, congruent_at_prime (2 * M ^ 2) δ.1 1 → δ ∈ trace_span_of_paired_scalars g M
def form_zero_locus_characterization : Prop := ∀ D : IsHypersurfacePresentation, ∀ Γ ≤ D.norm_kronecker_eq_mul 1, ∀ k Z, (∃ f, IsForm_1 D.L D.y₀ Γ k f ∧ Z = projective_line_zero_count D f) ↔
  ∃ f, D.DifferentiablePointGerm f ∧ RationalBoxApproximation.AdicLiftingConditions D Γ k f ∧ analytic_on_complex_ball.has_normalized_inverse_data D k f ∧ Z = {x ∈ D.X | f x = 0}
def uniform_local_cover_condition (P : ∀ (D : IsHypersurfacePresentation) {g m : ℕ}, SeparatingFormFamily D.L D.y₀ g m → (complex_coordinate_condition D.n ℝ → WittCoordinateLift g) → ℕ → Subgroup (matrix_transformation_group D.n) → ℕ → ℕ → Prop) : Prop :=
  ∀ (D : IsHypersurfacePresentation) g m (c : SeparatingFormFamily D.L D.y₀ g m) τ M 𝒯 Λ p b 𝒥, AffineLieMorphism c τ → Sig_100 g M 𝒯 → 3 ∣ M → CompatibleLieEmbedding τ M Λ → 0 < p → 0 < b → Even b →
    analytic_polynomial_bound_3 g M b → EvenAutomorphicFunctionConditions D 1 τ p 1 𝒥 → P D c τ M Λ p b
def prime_power_window_integral_polynomial_condition : Prop := uniform_local_cover_condition fun D g _ _ τ M Λ p b => ∀ ω W, is_bounded_polynomial_ideal Set.univ M ω W → CutOutInWeight_1 D.L D.y₀ Λ (p * b * (ω + 4 ^ g)) {x ∈ D.X | τ x ∈ W}
def polynomial_system_hypothesis : Prop := form_zero_locus_characterization → prime_power_window_integral_polynomial_condition
def polynomial_relation_condition_111 : Prop := uniform_local_cover_condition fun D _ _ c τ M Λ _ b => ∀ k f, IsForm_1 D.L D.y₀ Λ k f →
  ∃ u, differential_continuity_condition.BoundedHomogeneousGerm (SiegelGeometry.exists_uniform_specialization_bounds c.transfer_derivation_bounds) M (2 * b * k) u ∧ ∀ x ∈ D.X, u (τ x) = 0 ↔ x ∈ projective_line_zero_count D f
def multivariate_elimination_condition_1 : Prop := form_zero_locus_characterization → polynomial_relation_condition_111

def analytic_continuation_hypothesis_1 : Prop := ∀ g M b₀ b₁ b N (𝔥 : Lie g) σ, PolynomialMatrix_4.Num_100 g M b₀ → PolynomialMatrix_4.analytic_family_order_condition g M b₁ → b₀ ≤ b → b₁ ≤ b →
  PolynomialMatrix_4.matrix_transform_bounds g (1 / SiegelGeometry.N.dist_le_of_rare_residue_error g) b → SmallRangeSequence 𝔥 σ → SiegelGeometry.subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N → N ≤ b → EquivariantFiltrationFamily (SiegelGeometry.exists_uniform_specialization_bounds 𝔥) (number_field_evaluation_estimate M) (E 2 b)
def multivariate_polynomial_compatibility : Prop := PolynomialMatrix_4.mv_polynomial_condition_4 → AnalyticFieldExtensions_2.tripotent_extension_condition → analytic_continuation_hypothesis_1
def alg_of_size_of_invariant_siegel_quot : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (h : MvPolynomial κ ℂ) Δ, (∃ x ∈ X, eval (θ x) h ≠ 0) →
  EquivariantFiltrationFamily X θ Δ → let G := fun b (u : A → ℂ) => RationalBoxApproximation.common_zero_iff_of_span_eq (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) X
  let Ok := fun b (u : A → ℂ) => (∀ x ∈ X, ∀ x' ∈ X, ∀ s : ℂ, θ x' = s • θ x → u x' = s ^ b * u x) ∧
    (∃ C : ℝ, ∀ x ∈ X, ‖u x‖ ≤ C * ‖θ x‖ ^ b) ∧ (vanishingIdeal ℂ (G b u)).IsPrime ∧
    ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ (G b u)), eval (z ∘ Sum.inl) h ≠ 0 → z ∈ G b u
  ∃ (d : ℕ) (S : Matrix (Fin d) κ ℂ), (∀ k (P : MvPolynomial (Fin d) ℂ), P.IsHomogeneous k → (∀ x ∈ X, eval (S *ᵥ θ x) P = 0) → P = 0) ∧
    ∀ b u, Ok b u → ∃ Q : Polynomial (MvPolynomial (Fin d) ℂ), Q.Monic ∧ Q.natDegree ≤ Δ ∧
      (∀ j, (Q.coeff j).IsHomogeneous ((Q.natDegree - j) * b)) ∧ ∀ x ∈ X, Q.eval₂ (eval (S *ᵥ θ x)) (u x) = 0
def valuation_condition_of_polynomial_system : Prop := Z.number_field_valuation_hypothesis_1 → alg_of_size_of_invariant_siegel_quot
def polynomial_compatibility_12 : Prop := ∀ g M (𝔥 : Lie g) σ Δ, Ari_100 g M → SmallRangeSequence 𝔥 σ → EquivariantFiltrationFamily (SiegelGeometry.exists_uniform_specialization_bounds 𝔥) (number_field_evaluation_estimate M) Δ →
  let S := SiegelGeometry.mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (SiegelGeometry.exists_uniform_specialization_bounds 𝔥)
  (∃ Z, is_bounded_polynomial_ideal Set.univ M Δ Z ∧ ideal_rank_relation M Z S) ∧ ∀ b u, differential_continuity_condition.BoundedHomogeneousGerm (SiegelGeometry.exists_uniform_specialization_bounds 𝔥) M b u →
    uniform_polynomial_criterion M (Δ * b) S (SiegelGeometry.mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) {σ ∈ SiegelGeometry.exists_uniform_specialization_bounds 𝔥 | u σ = 0})
def polynomial_degree_condition_147 : Prop := alg_of_size_of_invariant_siegel_quot → polynomial_compatibility_12
def dedekind_field_condition_19 : Prop := ∀ g M, 0 < M → PolynomialMatrix_4.norm_kronecker_eq_mul g ∣ M → Ari_100 g M ∧ PolynomialMatrix_4.analytic_family_order_condition g M (E 23 M) ∧
  ∀ δ (V : Set (WittCoordinateLift g)), is_bounded_polynomial_ideal Set.univ M δ V → coordinate_lift_condition M (ack 8 (δ + M + 3)) V
def arithmetic_family_polynomial_lifting : Prop := ∀ g M a (C : ℕ → ℕ) (S V : Set (WittCoordinateLift g)), Ari_100 g M → Monotone C → (∀ x, x ≤ C x) →
  (∀ δ (V : Set (WittCoordinateLift g)), is_bounded_polynomial_ideal Set.univ M δ V → coordinate_lift_condition M (C δ) V) → Sub M S → is_bounded_polynomial_ideal Set.univ M a S → V ⊆ S → uniform_polynomial_criterion M a S V →
    coordinate_lift_condition M (C^[g ^ 2 + 2] a ^ (g ^ 2 + 2)) V

def polynomial_method_condition_1 : Prop := ∀ (D : IsHypersurfacePresentation) g m (c : SeparatingFormFamily D.L D.y₀ g m) τ M Λ (a w F : ℕ → ℕ), AffineLieMorphism c τ → Ari_100 g M → CompatibleLieEmbedding τ M Λ → Monotone a →
  (∀ x, x ≤ w x) → (∀ ω W, is_bounded_polynomial_ideal Set.univ M ω W → CutOutInWeight_1 D.L D.y₀ Λ (w ω) {x ∈ D.X | τ x ∈ W}) →
  (∀ k f, IsForm_1 D.L D.y₀ Λ k f → uniform_polynomial_criterion M (a k) (SiegelGeometry.mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (SiegelGeometry.exists_uniform_specialization_bounds c.transfer_derivation_bounds)) (SiegelGeometry.mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (τ '' projective_line_zero_count D f))) →
  (∀ δ, ∀ V ⊆ SiegelGeometry.mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (SiegelGeometry.exists_uniform_specialization_bounds c.transfer_derivation_bounds), uniform_polynomial_criterion M (a δ) (SiegelGeometry.mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (SiegelGeometry.exists_uniform_specialization_bounds c.transfer_derivation_bounds)) V → coordinate_lift_condition M (F δ) V) →
    uniform_genus_bound D.L D.y₀ Λ fun δ => w (F δ)
def finite_encoding_bound : Prop := ∀ (D : IsHypersurfacePresentation) Γ, is_arithmetic_subgroup D.L D.y₀ Γ → SiegelGeometry.F.NoetherianHeightHypotheses D.X (RationalBoxApproximation.finite_closure_of_mul_sub_mul D Γ) ∧ search_procedure_spec D.L D.y₀ Γ
def cut_out_in_weight_translate_and_iterate : Prop := ∀ (D : IsHypersurfacePresentation) (Γ₀ Λ : Subgroup (matrix_transformation_group D.n)) i δ V, sta_100 D.L D.y₀ Γ₀ i → Γ₀ ≤ Λ → Λ ≤ D.norm_kronecker_eq_mul 1 →
  (∀ γ ∈ Λ, ∀ β ∈ Γ₀, γ * β * γ⁻¹ ∈ Γ₀) → CutOutInWeight_1 D.L D.y₀ Γ₀ δ V →
    (∀ γ ∈ Λ, CutOutInWeight_1 D.L D.y₀ Γ₀ δ (arithmeticAction_1 γ '' V)) ∧ CutOutInWeight_1 D.L D.y₀ Λ (i ^ 2 * δ) (mem_of_iterate_smul_relation Λ V)
def paired_indices_of_signed_level_realization : Prop := ∀ (D : IsHypersurfacePresentation) Λ Γ R (C : ℕ → ℕ), ContainsSpecialLinear_1 R → sta_100 D.L D.y₀ Λ R → sta_100 D.L D.y₀ Γ R → Monotone C →
  uniform_genus_bound D.L D.y₀ Λ C → uniform_genus_bound D.L D.y₀ Γ fun δ => E 1 (C (E 1 (δ + R)) + R)
def analytic_regularity_condition_10 : Prop := finite_encoding_bound → cut_out_in_weight_translate_and_iterate → paired_indices_of_signed_level_realization
def polynomial_filtration_condition_2 : Prop := algebraic_ratio_approximation → exists_bounded_invariant_family_and_order → bounded_iterate_growth_witness → intermediate_field_polynomial_condition_5 → integer_polynomial_root_and_separation_bounds → minimal_prime_count_and_generator_bounds → corner_polynomial_specialization_condition → square_corner_polynomial_reduction_condition → prime_power_window_integral_polynomial_condition → polynomial_relation_condition_111 → analytic_continuation_hypothesis_1 → polynomial_compatibility_12 → dedekind_field_condition_19 → arithmetic_family_polynomial_lifting → polynomial_method_condition_1 → paired_indices_of_signed_level_realization →
  PolynomialMatrix_4.analytic_number_field_condition_1 → PolynomialMatrix_4.arithmetic_analytic_condition_1 → finite_index_condition_27

end PolynomialMethods.B
