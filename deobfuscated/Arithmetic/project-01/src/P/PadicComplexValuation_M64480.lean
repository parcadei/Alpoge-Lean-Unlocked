import P.NormKroneckerEqMul_M25832
import P.EventuallyDistanceBoundOfRationality_M94563
import P.DistLeOfRareResidueError_M96084
import P.EquivariantCoordinateAlgebra_M96394

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4
open SiegelGeometry Matrix Complex MvPolynomial
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison lifted_complex_coordinate)
open SiegelGeometry.N (admissible_witt_coordinate dist_le_of_rare_residue_error)
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 GeneratedFunctionAlgebra arithmetic_point_condition optional_place_transition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def ContainsSpecialLinear_1 (R : ℕ) : Prop := 65536 ≤ R
def E : ℕ → ℕ → ℕ
  | 0, R => R
  | k + 1, R => exists_ring_maps_with_nilpotent_images (E k R) (E k R)

def g_of_lefschetz_and_symmetric_operators (M : ℕ) (c : Fin g → FiniteRelationWitnesses g M) (τ : WittCoordinateLift g) : ℂ :=
  (of fun j a => lifted_complex_coordinate τ (fun i => ((c a i : ℕ) : ℂ) / M) j).det
structure Num_100 (g M b : ℕ) : Prop where
  low : exists_ring_maps_with_nilpotent_images 3 (g + 8) ≤ M
  le : M ≤ b ∧ M ^ (2 * g) ≤ b
  dvd : 64 ∣ M
  field_tower_polynomial_criterion : Sig_100 g M (relation_witness_subsets g M)
  exists_independent_descent : level_action_with_cyclotomic_multiplier g M
  as : lie_witness_of_nonvanishing_on_ball g M
  red : (∀ τ ∈ exi_130 g, ∃ γ : GermExpressionBound g, admissible_witt_coordinate (arithmeticAction_1 γ.1 τ)) ∧ (∀ τ : WittCoordinateLift g, admissible_witt_coordinate τ → Med_100 (1 / dist_le_of_rare_residue_error g) τ) ∧ dist_le_of_rare_residue_error g ≤ b
  base : Base g M (1 / N.dist_le_of_rare_residue_error g) (relation_witness_subsets g M)
  decay : ∀ τ : WittCoordinateLift g, Med_100 (1 / N.dist_le_of_rare_residue_error g) τ → (∃ i, 1 / (b : ℝ) ≤ ‖number_field_evaluation_estimate M τ i‖) ∧ (∀ i, ‖number_field_evaluation_estimate M τ i‖ ≤ b) ∧
    ∀ T ∈ relation_witness_subsets g M, ‖∏ i ∈ T, number_field_evaluation_estimate M τ i‖ ≤ b * Real.exp (-(1 / (b : ℝ) * ∑ i, (τ i i).im))
  sz : ∀ (τ : WittCoordinateLift g) (k : Equ_100) [NumberField k] (c₀ : FiniteRelationWitnesses g M) (y : FiniteRelationWitnesses g M → k), GeneratedFunctionAlgebra M k τ → number_field_evaluation_estimate M τ c₀ ≠ 0 →
    (∀ c, (y c : ℂ) = tangent_minor_cross_identity M c₀ τ c) →
    Height.logHeight y ≤ b * (Module.finrank ℚ k : ℝ) ^ b * (1 + Real.log |(NumberField.discr k : ℝ)|)
  derivation_comparison_of_transcendence_basis : ∀ c : Option (Option (right_index_finset g)) → FiniteRelationWitnesses g M, ∃ P : MvPolynomial (Option (Option (right_index_finset g))) ℤ, P ≠ 0 ∧ scalar_extension_condition_1.ClosedProjectiveEmbedding P b (2 ^ b) ∧
    ∀ τ ∈ exi_130 g, ∀ s : ℂ, aeval (fun i => s * number_field_evaluation_estimate M τ (c i)) P = 0
  exists_compatible_ring_extension : ∀ (e : Fin g → FiniteRelationWitnesses g M) (c : Option (right_index_finset g) → FiniteRelationWitnesses g M), ∃ P : MvPolynomial (Option (Option (right_index_finset g))) ℂ,
    P ≠ 0 ∧ P.totalDegree ≤ b ∧ ∀ τ ∈ exi_130 g, ∀ s : ℂ,
      eval (fun o => o.elim (s ^ (g + 2) * g_of_lefschetz_and_symmetric_operators M e τ) fun i => s * number_field_evaluation_estimate M τ (c i)) P = 0
def analytic_number_field_condition_1 : Prop := ∀ g M, 0 < M → norm_kronecker_eq_mul g ∣ M → Num_100 g M (E 20 M)

def matrix_transform_bounds (g : ℕ) (c C : ℝ) : Prop := ∀ (𝔩 : Lie g) τ N, Med_100 c τ → lie_subspace_compatible 𝔩 τ →
  subalgebra_compatibility (𝔩 : Set (upper_half_plane_relation g ℚ)) N → ∃ v : HomogeneousDerivationPolynomial g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
    ∀ A : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • exists_derivation_over_algebraic_extension A - exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v A)) * Y).trace = 0
def arithmetic_analytic_bound_1 (g M b : ℕ) : Prop := ∀ d : ℕ, ∀ τ ∈ exi_130 g, complex_polynomial_ideal_degree_condition ⊥ M d τ →
  ∃ (𝔥 : Lie g) (N : ℕ), SmallRangeSequence 𝔥 τ ∧ dyadic_quadratic_valuation_bound 𝔥 τ = sd τ ∧ subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N ∧ N ≤ b * d ^ b
def coordinate_polynomial_complexity (g M : ℕ) (𝔉 : WittCoordinateLift g → Prop) (C : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) (V : Set (WittCoordinateLift g)), 0 < e →
  is_bounded_polynomial_ideal Set.univ M δ V → ∀ (T : ℝ) (S : Finset (WittCoordinateLift g)) (v : WittCoordinateLift g → HomogeneousDerivationPolynomial g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ weighted_witt_matrix_condition ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → WittCoordinateLift g) (w : ℂ → HomogeneousDerivationPolynomial g ℂ),
      PowerSeriesIntegralModel τ ∧ DifferentiablePointGerm (exists_uniform_residue_bound w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ complex_family_growth 1 (exists_uniform_residue_bound w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ weighted_witt_matrix_condition (w t) (τ t)
def projective_image_growth_condition_1 : Prop := ∀ g M 𝒯 (𝔉 : WittCoordinateLift g → Prop) (c : ℝ) (b : ℕ) (C : ℕ → ℕ → ℕ), Sig_100 g M 𝒯 → level_action_with_cyclotomic_multiplier g M → lie_witness_of_nonvanishing_on_ball g M →
  16 ≤ b → M ≤ b → M ^ (2 * g) ≤ b → 0 < c → (∀ τ ∈ exi_130 g, ∃ γ : GermExpressionBound g, 𝔉 (arithmeticAction_1 γ.1 τ)) → (∀ τ, 𝔉 τ → Med_100 c τ) →
  matrix_transform_bounds g c b → arithmetic_analytic_bound_1 g M b → coordinate_polynomial_complexity g M 𝔉 C →
    derivation_scalar_integrality g M (fun δ e => (exists_ring_maps_with_nilpotent_images 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def arithmetic_analytic_condition_1 : Prop := ∀ g (c : ℝ) R, ContainsSpecialLinear_1 R → g ≤ R → 0 < c → c⁻¹ ≤ R → matrix_transform_bounds g c (E 12 R)

def o153732 (g : ℕ) : ℕ := 2 ^ (g + 4) ^ 2
def analytic_jet_coordinates (v : invariant_forms_submodule g) (i j : Fin g) : ℝ := (sym v i j).im
def ReductionCompatible (g : ℕ) : Set (invariant_forms_submodule g) := {v | (∀ i, 1 < o153732 g * analytic_jet_coordinates v i i) ∧ (∀ i j, |analytic_jet_coordinates v i j| < o153732 g * analytic_jet_coordinates v i i) ∧
  (∀ m : Fin g → ℝ, m ≠ 0 → ∑ i, analytic_jet_coordinates v i i * m i ^ 2 < o153732 g * (m ⬝ᵥ (sym v).map im *ᵥ m)) ∧ ∀ p, |(v p).re| < 2}
def nhds_within_eq_of_generation_bounds (v Δ : invariant_forms_submodule g) : ℝ := ∑ p : right_index_finset g, ‖Δ p‖ / min (analytic_jet_coordinates v p.1.1 p.1.1) (analytic_jet_coordinates v p.1.2 p.1.2) ^ 2
def IsTerm (w : invariant_forms_submodule g → ℝ) (f : invariant_forms_submodule g → ℂ) : Prop :=
  ∀ v ∈ ReductionCompatible g, AnalyticAt ℂ f v ∧ ‖f v‖ ≤ w v ∧ ∀ Δ, ‖fderiv ℂ f v Δ‖ ≤ w v * nhds_within_eq_of_generation_bounds v Δ
def PadicComplexValuation {ν : Type} (φ : ν → invariant_forms_submodule g → ℂ) (b : ℕ) (f : invariant_forms_submodule g → ℂ) : Prop :=
  ∃ P : MvPolynomial ν ℂ, P.totalDegree ≤ b ∧ ∀ v ∈ ReductionCompatible g, f v = eval (fun a => φ a v) P
structure BoundedAnalyticFamily (M b : ℕ) {ν : Type} [Fintype ν] (φ : ν → invariant_forms_submodule g → ℂ) (ψ : invariant_forms_submodule g → invariant_forms_submodule g) (δ : right_index_finset g → invariant_forms_submodule g → invariant_forms_submodule g)
    (G : invariant_forms_submodule g → upper_half_plane_relation g ℂ) (s : invariant_forms_submodule g → ℂ) : Prop where
  card : Fintype.card ν ≤ b
  ana_103 : ∀ a, AnalyticOnNhd ℂ (φ a) (ReductionCompatible g)
  small : ∀ p, IsTerm (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v => ψ v p
  dual : ∀ k, ∀ v ∈ ReductionCompatible g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1
  vanishing_of_monomial_relations : ∀ a k, PadicComplexValuation φ b fun v => fderiv ℂ (φ a) v (δ k v)
  lin : ∀ k, ∃ Ω : invariant_forms_submodule g → upper_half_plane_relation g ℂ, (∀ i j, PadicComplexValuation φ b fun v => Ω v i j) ∧
    ∀ v ∈ ReductionCompatible g, ∀ i j, fderiv ℂ (fun u => G u i j) v (δ k v) = (G v * Ω v) i j
  sp : ∀ v ∈ ReductionCompatible g, (G v)ᵀ * J (Fin g) ℂ * G v = J (Fin g) ℂ ∧
    (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂ ∧ (G v).toBlocks₂₂.det ≠ 0
  norm_sq_mul_pow_le_sum_of_squares : ∀ i j, IsTerm (fun _ => b) fun v => (G v * (fromBlocks 1 (-sym (v + ψ v)) 0 1 : upper_half_plane_relation g ℂ)) i j
  alg : ∀ a, ∃ P : MvPolynomial (Option (right_index_finset g)) ℂ, P ≠ 0 ∧ P.totalDegree ≤ b ∧
    ∀ v ∈ ReductionCompatible g, eval (fun o => o.elim (φ a v) fun p => ex (v p + ψ v p)) P = 0
  number_field_evaluation_estimate : ∀ c, ∃ a, ∀ v ∈ ReductionCompatible g, s v ≠ 0 ∧ φ a v = s v * number_field_evaluation_estimate M (sym v) c
def analytic_level_condition_1 (g M b : ℕ) : Prop := ∃ (ν : Type) (_ : Fintype ν) (φ : ν → invariant_forms_submodule g → ℂ), ∃ ψ δ G s, BoundedAnalyticFamily M b φ ψ δ G s
def number_field_analytic_bound : Prop := ∀ g M b, Num_100 g M b → analytic_level_condition_1 g M (E 2 b)
def analytic_family_order_condition (g M b : ℕ) : Prop := ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (LinearApproximation.Mie_100 I)) (K : LinearApproximation.PolynomialListBounds 14)
  (τ : (I → ℝ) → WittCoordinateLift g) (s : polynomial_index_type_3 I), Fintype.card I ≤ b ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (LinearApproximation.pull e))) ∧ Continuous τ ∧ Function.Injective τ ∧ (∀ t, τ t ∈ exi_130 g ∧ s t ≠ 0) ∧
  (∀ p, admissible_witt_coordinate p → p ∈ Set.range τ) ∧ (∀ i j, satisfies_lie_constraints L b fun t => τ t i j) ∧ ∀ c, satisfies_lie_constraints L b fun t => s t * number_field_evaluation_estimate M (τ t) c
def aeval_congruence_differentiability_condition : Prop := ∀ g M b, exists_ring_maps_with_nilpotent_images 3 (g + 8) ≤ b → analytic_level_condition_1 g M b → analytic_family_order_condition g M (E 1 b)
def analytic_number_field_principle : Prop := ∀ (κ ι : Type) [Fintype κ] (f : ι → (κ → ℂ) → ℂ) (h : (κ → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (f i) 0) →
  AnalyticAt ℂ h 0 → (∃ᶠ x in nhds 0, h x ≠ 0 ∧ ∀ i, f i x = 0) → ∃ γ : ℂ → κ → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧
    (∀ i, ∀ᶠ s in nhds 0, f i (γ s) = 0) ∧ ¬ ∀ᶠ s in nhds 0, h (γ s) = 0
def intermediate_field_valuation_extension_property : Prop := ∀ g M b, 0 < M → exists_ring_maps_with_nilpotent_images 3 (g + 8) ≤ b → analytic_family_order_condition g M b →
  coordinate_polynomial_complexity g M admissible_witt_coordinate fun δ e => exists_ring_maps_with_nilpotent_images (16 * g ^ 4 + 27) (δ + e + b)

def analytic_height_condition_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : ℕ), ContainsSpecialLinear_1 R → Fintype.card ι ≤ R → ∃ c ≤ E 2 R,
  ∀ (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q δ : ℕ) (𝒰 : Set (Matrix ι ι ℤ)), MatrixSubmoduleGeometry.rational_matrix_height_condition_1 (𝔫 : Set (Matrix ι ι ℚ)) →
  0 < q → 0 < δ → (∀ u ∈ 𝒰, IsCoprime u.det q ∧ MatrixSubmoduleGeometry.integral_matrix_level_condition (𝔫 : Set (Matrix ι ι ℚ)) q u) →
  (∀ q' : ℕ, q' ∣ q → ∀ x, MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le x ∈ 𝔫 → (∀ u ∈ 𝒰, (q' : ℤ) ∣ (u * x).trace) → ∀ i j, (q' : ℤ) ∣ δ * x i j) →
  ∀ x, MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le x ∈ 𝔫 → (∀ y, MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le y ∈ 𝔫 → (q : ℤ) ∣ (x * y).trace) →
    ∀ i j, (q : ℤ) ∣ ((c.factorial * δ) ^ c : ℕ) * x i j
def period_bound_condition_1 (g M b : ℕ) : Prop := ∀ c₀ : FiniteRelationWitnesses g M, ∃ 𝓔 : Finset (MvPolynomial (Option (FiniteRelationWitnesses g M)) ℤ),
  (∀ f ∈ 𝓔, scalar_extension_condition_1.ClosedProjectiveEmbedding f b (2 ^ b)) ∧ (∀ τ ∈ exi_130 g, number_field_evaluation_estimate M τ c₀ ≠ 0 → ∀ f ∈ 𝓔,
    aeval (fun o : Option (FiniteRelationWitnesses g M) => o.elim (ex (1 / (8 * M ^ 2))) (tangent_minor_cross_identity M c₀ τ)) f = 0) ∧
  ∀ x : FiniteRelationWitnesses g M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (FiniteRelationWitnesses g M) => o.elim (ex (1 / (8 * M ^ 2))) x) f = 0) →
    (∃ T, weighted_degree_sequence_condition.finite_witness_condition T ∧ ∀ c ∈ T, x c ≠ 0) → ∃ τ ∈ exi_130 g, number_field_evaluation_estimate M τ c₀ ≠ 0 ∧ tangent_minor_cross_identity M c₀ τ = x
def graded_analytic_condition (g M c : ℕ) : Prop := ∀ (τ : WittCoordinateLift g) k η, GeneratedFunctionAlgebra M k τ → arithmetic_point_condition M k τ η →
  ∃ N, finite_place_chordal_distance_properties.BoundedCoefficientFamily τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def arithmetic_analytic_bound (g M c : ℕ) : Prop := ∀ (τ : WittCoordinateLift g) k 𝔫 X, GeneratedFunctionAlgebra M k τ → ultrafilter_bounded 𝔫 τ → 𝔫 ≤ subobject_of_weighted_submodule τ → 𝔫 ≠ ⊥ →
  subalgebra_compatibility (optional_place_transition 𝔫) X → ∃ (τ₁ : WittCoordinateLift g) (k₁ : Equ_100), GeneratedFunctionAlgebra M k₁ τ₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (subobject_of_weighted_submodule τ₁) < Module.finrank ℚ (subobject_of_weighted_submodule τ) ∧ ∀ N₁, finite_place_chordal_distance_properties.BoundedCoefficientFamily τ₁ N₁ → ∃ N, finite_place_chordal_distance_properties.BoundedCoefficientFamily τ N ∧ N ≤ (X + N₁ + 2) ^ c
def theta_frame_condition_2 (g M c : ℕ) : Prop := ∀ (τ : WittCoordinateLift g) k N, GeneratedFunctionAlgebra M k τ → finite_place_chordal_distance_properties.BoundedCoefficientFamily τ N →
  arithmetic_point_condition M k τ ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (𝔫 : Lie g) (X : ℕ), 𝔫 ≠ ⊥ ∧
    MatrixSubmoduleGeometry.rational_matrix_height_condition_1 (optional_place_transition 𝔫) ∧ 𝔫 ≤ subobject_of_weighted_submodule τ ∧ lie_subspace_compatible 𝔫 τ ∧ subalgebra_compatibility (optional_place_transition 𝔫) X ∧
      (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def analytic_bounds_of_prime_power_window : Prop := ∀ g M b, Num_100 g M b → graded_analytic_condition g M (E 30 b) ∧ arithmetic_analytic_bound g M (E 30 b)
def analytic_number_field_bound : Prop := ∀ g M b, Num_100 g M b → weighted_degree_sequence_condition.Ari_100 g M → period_bound_condition_1 g M (E 8 b)
def uniform_level_bound_1 (g M b : ℕ) : Prop := Num_100 g M b ∧ graded_analytic_condition g M b ∧ period_bound_condition_1 g M b
def exponential_parameter_transfer : Prop := ∀ g M b, weighted_degree_sequence_condition.Ari_100 g M → uniform_level_bound_1 g M b → theta_frame_condition_2 g M (E 40 b)
def analytic_height_condition : Prop := ∀ g M b, Num_100 g M b → ∀ (τ : WittCoordinateLift g) k η, Med_100 (1 / dist_le_of_rare_residue_error g) τ → GeneratedFunctionAlgebra M k τ → arithmetic_point_condition M k τ η →
  ∀ i j, |complex_of_rooted_direction_system τ i j| ≤ E 4 b * ((Module.finrank ℚ k + 1) * η + 1)
def arithmetic_analytic_bound_of_theta_frame : Prop := ∀ g M b, ContainsSpecialLinear_1 b → g ≤ b → 0 < M → M ≤ b → graded_analytic_condition g M b → arithmetic_analytic_bound g M b → theta_frame_condition_2 g M b → arithmetic_analytic_bound_1 g M (E 3 b)
def polynomial_filtration_condition_2 : Prop := analytic_number_field_condition_1 → projective_image_growth_condition_1 → arithmetic_analytic_condition_1 → number_field_analytic_bound → aeval_congruence_differentiability_condition → intermediate_field_valuation_extension_property → analytic_bounds_of_prime_power_window → analytic_number_field_bound → exponential_parameter_transfer → arithmetic_analytic_bound_of_theta_frame → residue_model_polynomial_vector_condition

end PolynomialMatrix_4
