import P.ExistsPowBound_M37232
import P.ExistsBallEventuallyRegular_M33608
import P.EquivariantAnalyticMap_M58527
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology Metric
open PolynomialMatrix_4 (E ContainsSpecialLinear_1)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure OrthogonalTripotentDecomposition (G R : ℕ) : Prop where
  exi_138 : ContainsSpecialLinear_1 R
  lin : 2 * G + 1 ≤ R
  sq : (G + G) * (G + G) ≤ R
theorem OrthogonalTripotentDecomposition.up {G R : ℕ} (h : OrthogonalTripotentDecomposition G R) (k : ℕ) : OrthogonalTripotentDecomposition G (E k R) := ⟨h.exi_138.E k, PolynomialMatrix_4.exists_alg_hom_of_relations k h.lin, PolynomialMatrix_4.exists_alg_hom_of_relations k h.sq⟩
theorem OrthogonalTripotentDecomposition.mono {G G' R : ℕ} (h : OrthogonalTripotentDecomposition G R) (e : G' ≤ G) : OrthogonalTripotentDecomposition G' R :=
  ⟨h.exi_138, by have := h.lin; omega, le_trans (by gcongr) h.sq⟩
theorem OrthogonalTripotentDecomposition.matrix_evaluations_eq_on_domain {g r R : ℕ} (h : OrthogonalTripotentDecomposition (g + r) R) : g ≤ R := by have := h.lin; omega
theorem OrthogonalTripotentDecomposition.r {g r R : ℕ} (h : OrthogonalTripotentDecomposition (g + r) R) : r ≤ R := by have := h.lin; omega
theorem OrthogonalTripotentDecomposition.s {G R : ℕ} (h : OrthogonalTripotentDecomposition G R) : G ≤ R := by have := h.lin; omega
theorem OrthogonalTripotentDecomposition.c {G R a b : ℕ} (h : OrthogonalTripotentDecomposition G R) (ha : a ≤ G + G) (hb : b ≤ G + G) : a * b ≤ R := (Nat.mul_le_mul ha hb).trans h.sq
theorem block_sum_equiv {a b c R : ℕ} (h : c ≤ E a (E b R)) : c ≤ E (a + b) R := PolynomialMatrix_4.exp_iterate_add a b R ▸ h

def analytic_polynomial_condition_70 : Prop := ∀ g R₀ : ℕ, ContainsSpecialLinear_1 R₀ → g ≤ R₀ → ∃ c : ℝ, c⁻¹ ≤ E 1 R₀ ∧ 0 < c ∧
  ∀ τ ∈ exi_130 g, ∃ γ : GermExpressionBound g, Med_100 c (arithmeticAction_1 γ.1 τ)
def bounded_rational_solution_of_real_solution : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def polynomial_finite_index_span_bounds : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 25 R₀ ∧
  ∀ (𝔩 : Lie (g + r)) T N, period_matrix_bound_3 c T → lie_subspace_compatible 𝔩 T → PolynomialExpressionBound 𝔩 N →
  ∃ (q : ℕ) (v₀ : is_projective_tensor_power g r ℤ) (s₀ : IteratedIdealBounds r ℤ) (h_arg_6425 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) h_arg_6425 𝔩 ∧ quotient_curve_label g r ∈ h_arg_6425.normalizer ∧
    (SmallRangeSequence 𝔩 T → quotient_curve_label g r ∈ h_arg_6425) ∧ finite_index_span_condition (ad_sq_sub_two_i_smul_ad_eq_zero h_arg_6425).toSubmodule ((N + 2) ^ e) ∧ finite_index_span_condition (analytic_composition_bound h_arg_6425) ((N + 2) ^ e) ∧
    finite_index_span_condition (ana_101 h_arg_6425) ((N + 2) ^ e)
namespace galois_equivariant_correspondence_growth
section
open SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility)
def analytic_polynomial_condition_101 : Prop := ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (X : ℝ) (h : MvPolynomial (Option d) ℤ)
  (S : Set (conjugate_point_condition G (Option d) e)) (Γ : Subgroup (GermExpressionBound G)) (f : invariant_forms_submodule G → invariant_forms_submodule G') (π : Γ →* GermExpressionBound G'), 2 ≤ X → Pol_100 X h →
  MvPolynomial.X none ∣ h → InvariantPrincipalOpenData (complexify_polynomial_1 h) S Γ → IsConnected S → bounded_orbit_condition X S Γ → EquivariantAnalyticMap S Γ f π (Real.exp (X ^ c)) →
  ∃ s y n β eve_101 T, ∃ (A : Set Γ) (b o : Option d → ℂ) (σ : ℂ → EquivariantFiltrationFamily G e) (a : HasComplexityBound G') (k : ℕ),
    IndependentGermFamily (complexify_polynomial_1 h) S Γ X s y n β eve_101 T ∧ (∀ u ∈ matrix_point_compatibility, ‖difference_eq_sum_self_pairings s y u‖ ≤ Real.exp (X ^ c)) ∧ X ≤ X ^ c ∧
    a.projective_chart_valuation_estimate ∧ a.c = 0 ∧ Real.exp (-X ^ c) ≤ a.R ∧ (∀ t, a.β t = f (σ t).1) ∧
    (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ Real.exp (X ^ c)) ∧
    (∀ m Q : ℕ, 0 < Q → m ≤ Q → complex_coordinate_bound (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)) ∧
    Submonoid.closure A = ⊤ ∧ (k : ℝ) ≤ X ^ c ∧ (∀ γ ∈ A, ArithmeticHypotheses SplitLieQuotient k a (a.map (act_on_analytic_coordinates (π γ)))) ∧
    ∀ i (G'' : ℕ) (F : invariant_forms_submodule G' → invariant_forms_submodule G''), AnalyticOnNhd ℂ F (weight_submonoid G') → Set.MapsTo F (weight_submonoid G') (weight_submonoid G'') →
      Eqv (Real.exp (X ^ c)) (sym (F (a.β 0))) (sym (F (f (β i I).1)))
end
namespace uniform_transform_bound_3
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data HasComplexityBound ArithmeticHypotheses SplitLieQuotient Inv_100 GeneratedSublattice Eqv conjugate_germ_representation)
def analytic_specialization_bound : Prop := ∀ g r, ∀ R₀ : ℕ, OrthogonalTripotentDecomposition (g + r) R₀ → ∃ c : ℕ, c ≤ E 1 R₀ ∧
  ∀ (lam : ℝ), ∀ w ∈ weight_submonoid (g + r), exists_bounded_eval_multiple lam w ∈ theta_coordinate_value_pow_four_transform g r ∧
  (∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → exists_bounded_eval_multiple lam (act_on_analytic_coordinates γ w) = arithmeticAction_1 γ.1 (exists_bounded_eval_multiple lam w)) ∧
  ∀ B : ℝ, 2 ≤ B → |lam| ≤ B → has_normalized_inverse_data B (lift_paired_indices w) → has_normalized_inverse_data (B ^ c) (exists_bounded_eval_multiple lam w) ∧ block_matrix_data (B ^ c) (exists_bounded_eval_multiple lam w)
def period_action_inverse_data_bounds : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, OrthogonalTripotentDecomposition (g + r) R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 4 R₀ ∧
  ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ (γ : GermExpressionBound (g + r)) (B : ℝ), 2 ≤ B → block_matrix_data B T → laurent_series_compatible γ →
  period_matrix_bound_3 c (arithmeticAction_1 γ.1 T) → has_normalized_inverse_data (B ^ e) γ.1 ∧ has_normalized_inverse_data (B ^ e) γ⁻¹.1
def analytic_evaluation_property_1 : Prop := ∀ g r, ∀ R₀ : ℕ, OrthogonalTripotentDecomposition (g + r) R₀ → ∃ e : ℕ, e ≤ E 1 R₀ ∧
  (∀ N q v₀ s₀ 𝔥 B L (𝔮 : Lie (g + r)), MonodromySubspaceConditions N q v₀ s₀ 𝔥 B L 𝔮 →
    finite_index_span_condition 𝔮.toSubmodule ((N + 2) ^ e)) ∧ ∀ (N : ℕ) (γ : GermExpressionBound (g + r)) (𝔮 h_arg_4013 : Lie (g + r)), has_normalized_inverse_data N γ.1 → has_normalized_inverse_data N γ⁻¹.1 →
    SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔮 h_arg_4013 → finite_index_span_condition h_arg_4013.toSubmodule N → finite_index_span_condition 𝔮.toSubmodule ((N + 2) ^ e)
def intermediate_field_condition_18 : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → Fintype.card m * Fintype.card n ≤ R₀ → ∃ e : ℕ, e ≤ E 11 R₀ ∧
  ∀ N : ℕ,
  (∃ 𝒰 : Finset (Submodule ℚ (Matrix m n ℚ)), 𝒰.card ≤ (N + 2) ^ e ∧ ∀ U, finite_index_span_condition U N → U ∈ 𝒰) ∧
  ∀ (U : Submodule ℚ (Matrix m n ℚ)) x, finite_index_span_condition U N → x ∉ U → ∃ l : Matrix m n ℤ, has_normalized_inverse_data ((N + 2) ^ e) l ∧ thi_100 l x ≠ 0 ∧
    ∀ y ∈ U, thi_100 l y = 0
def bounded_commuting_projection : Prop := ∀ g r, ∀ R₀ : ℕ, OrthogonalTripotentDecomposition (g + r) R₀ → ∃ e : ℕ, e ≤ E 2 R₀ ∧
  ∀ (𝔥 : Lie g) (B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) τ (X : ℝ), 2 ≤ X → SiegelGeometry.SmallRangeSequence 𝔥 τ →
  has_normalized_inverse_data X (complex_of_rooted_direction_system τ) → (∀ A ∈ 𝔥, ∀ v ∈ B, A * v ∈ B) → ∃ P : Fin r → Fin r → upper_half_plane_relation g ℚ, (∀ x, exists_ball_eventually_regular P x ∈ B) ∧ (∀ x ∈ B, exists_ball_eventually_regular P x = x) ∧
    ∀ j k, has_normalized_inverse_data (X ^ e) (P j k) ∧ ∀ A ∈ 𝔥, A * P j k = P j k * A
def bounded_rational_tensor_realization : Prop := ∀ g r, ∀ R₀ : ℕ, OrthogonalTripotentDecomposition (g + r) R₀ → ∃ c : ℕ, c ≤ E 14 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* GermExpressionBound (g + r)) (π : Γ →* GermExpressionBound g) (𝒯 : Set (Bool → WittCoordinateLift g))
  (A : Set Γ) (B ε : ℝ) (N : ℕ) (𝔥 : Lie g) 𝔮 T₀, Inv_100 (fun _ => π) 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → (N : ℝ) ≤ B →
  SiegelGeometry.weighted_degree_sequence_condition.HomogeneousMonomialCircuit π A B → finite_index_span_condition 𝔥.toSubmodule N → (∀ T, is_admissible_matrix.SmallRangeSequence 𝔮 T → SiegelGeometry.SmallRangeSequence 𝔥 (local_component_lifting T)) → is_admissible_matrix.SmallRangeSequence 𝔮 T₀ → (fun _ => local_component_lifting T₀) ∈ 𝒯 →
  coordinate_norm_bound_1 B T₀ → (∀ γ, local_component_lifting (arithmeticAction_1 (ρ γ).1 T₀) = arithmeticAction_1 (π γ).1 (local_component_lifting T₀)) → (∀ γ, GeneratedSublattice A c γ → padic_matrix_polynomial_condition 𝔮 B ε (arithmeticAction_1 (ρ γ).1 T₀)) → 0 ≤ ε →
  ε * B ^ c ≤ 1 → ∀ τ ∈ 𝒯, SiegelGeometry.SmallRangeSequence 𝔥 (τ false)
def arithmetic_matrix_compatibility : Prop := ∀ g r, ∀ R₀ : ℕ, OrthogonalTripotentDecomposition (g + r) R₀ → ∃ c : ℕ, c ≤ E 12 R₀ ∧
  ∀ (B ε : ℝ) (N q : ℕ) v₀ s₀ 𝔥 U L (𝔮 : Lie (g + r)) T₀ (γ : GermExpressionBound (g + r)), 2 ≤ B → (N : ℝ) ≤ B →
  MonodromySubspaceConditions N q v₀ s₀ 𝔥 U L 𝔮 → is_admissible_matrix.SmallRangeSequence 𝔮 T₀ → laurent_series_compatible γ → padic_matrix_polynomial_condition 𝔮 B ε (arithmeticAction_1 γ.1 T₀) → SiegelGeometry.SmallRangeSequence 𝔥 (local_component_lifting (arithmeticAction_1 γ.1 T₀)) →
  (∀ x : upper_half_plane_relation g ℚ, (∀ A ∈ 𝔥, A * x = x * A) → exists_derivation_over_algebraic_extension (algebraic_descent_of_valuation_tests γ.1) * x = x * exists_derivation_over_algebraic_extension (algebraic_descent_of_valuation_tests γ.1)) → 0 ≤ ε → ε * B ^ c ≤ 1 →
    is_admissible_matrix.SmallRangeSequence 𝔮 (arithmeticAction_1 γ.1 T₀)
def analytic_polynomial_bound_23 : Prop := ∀ g r c₀, ∀ R₀ : ℕ, OrthogonalTripotentDecomposition (g + r) R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ E 29 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* GermExpressionBound (g + r)) π 𝒯 A a (lam Y Z : ℝ) (δ : GermExpressionBound (g + r)),
  BoundedGroupActionData c₀ ρ π 𝒯 A a lam Y → laurent_series_compatible δ → has_normalized_inverse_data (Real.exp Y) (lift_paired_indices (act_on_analytic_coordinates δ (a.β 0))) → Y ≤ Z → ∃ (𝔮 : Lie (g + r)) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧ exists_bounded_eval_multiple lam (a.β t) ∈ 𝒯 ∧
      arithmetic_lie_lift ⊥ (arithmeticAction_1 δ.1 (exists_bounded_eval_multiple lam (a.β t))) = 𝔮 ∧ ∃ (N N' : ℕ) (γ : GermExpressionBound (g + r)), (N : ℝ) ≤ Z ^ c ∧ (N' : ℝ) ≤ Real.exp (Z ^ c) ∧
        PolynomialExpressionBound (arithmetic_lie_lift ⊥ (exists_bounded_eval_multiple lam (a.β t))) N ∧ finite_index_span_condition 𝔮.toSubmodule N' ∧ laurent_series_compatible γ ∧ has_normalized_inverse_data N' γ.1 ∧ has_normalized_inverse_data N' γ⁻¹.1 ∧
        ∃ q v₀ s₀ 𝔥 U L, MonodromySubspaceConditions N' q v₀ s₀ 𝔥 U L (arithmetic_lie_lift ⊥ (arithmeticAction_1 γ.1 (arithmeticAction_1 δ.1 (exists_bounded_eval_multiple lam (a.β t)))))
def bounded_action_lie_lift_small_range : Prop := ∀ g r c₀, ∀ R₀ : ℕ, OrthogonalTripotentDecomposition (g + r) R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ E 30 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* GermExpressionBound (g + r)) π 𝒯 A a (lam Y : ℝ) (δ : GermExpressionBound (g + r)),
  BoundedGroupActionData c₀ ρ π 𝒯 A a lam Y → laurent_series_compatible δ → has_normalized_inverse_data (Real.exp Y) (lift_paired_indices (act_on_analytic_coordinates δ (a.β 0))) → ∃ T ∈ 𝒯, ∃ N N' : ℕ, (N : ℝ) ≤ Y ^ c ∧
    (N' : ℝ) ≤ Real.exp (Y ^ c) ∧ PolynomialExpressionBound (arithmetic_lie_lift ⊥ T) N ∧ finite_index_span_condition (arithmetic_lie_lift ⊥ (arithmeticAction_1 δ.1 T)).toSubmodule N' ∧ ∀ P ∈ 𝒯, is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ T) P
end uniform_transform_bound_3
end galois_equivariant_correspondence_growth
end is_admissible_matrix
