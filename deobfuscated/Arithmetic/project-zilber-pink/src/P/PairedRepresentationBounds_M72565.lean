import P.AevalPreservesCongruence_M86627
set_option autoImplicit false
noncomputable section

namespace finite_scale_index.polynomial_differential_condition_15.T
open Matrix finite_scale_index.idempotent_component_hom.Q finite_scale_index.polynomial_differential_condition_15.K
open W (aeval_eq_zero_iff_of_prime_relation bounded_presentation_embedding valuative_differential_condition BoundedAlgebraicInteger bounded_complex_family LieFactorIsomorphism TaggedMatrixPreservation coordinate_set_bound_1 determinant_product_equations CompatibleLieEmbedding integral_matrix_candidates Int compatible_level_coordinates analytic_map_differential_bound analytic_continuation_hypothesis differential_anticommutes_with_action)
open polynomial_differentiation_condition_1 (ValuationPullbackBounds CutOutInWeight_1)
open polynomial_differentiation_condition_1.J (filtered_section_one_iff filtered_section_inf field_tower_polynomial_criterion)
variable {D₀ : IsHypersurfacePresentation} {y₀ : complex_coordinate_condition D₀.n ℝ} (t₀ : Fin 2 → transform_compatible D₀.n ℚ) (n w₀ : ℕ)

def period_map_absolute_value_bound (D : IsHypersurfacePresentation) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (t : Fin 2 → transform_compatible D.n ℚ) (M : ℕ) : Prop :=
  valuative_differential_condition D ∧ D.n ≤ n ∧ bounded_presentation_embedding D₀ D ι X X ∧ determinant_product_equations D ι t₀ t ∧ 0 < M ∧ 3 ∣ M ∧ M ≤ X ∧ n ≤ X
def universal_height_condition (P : (ℕ → ℕ) → ∀ D : IsHypersurfacePresentation, (Fin 2 → transform_compatible D.n ℚ) → ℕ → Prop) : Prop :=
  ∃ C, ∀ s, IteratedIdealBounds C s → ∀ D ι t M, period_map_absolute_value_bound t₀ n D ι (s 0) t M → P s D t M
def SmallParameterValuation : Prop := ∃ c : ℕ, ∀ D ι X t M, period_map_absolute_value_bound t₀ n D ι X t M → ∀ w B, w₀ ∣ w → ∃ (r : ℕ) (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ), GaloisRigidEquations D M w z ∧
  PolynomialExpressionBound D t M B ((X + M + w + 2) ^ c) fun y => z y ≠ 0 → bounded_complex_family ((X + M + w + B + 2) ^ c : ℕ) (z y)
def paired_representation_integral_matrix_condition : Prop := universal_height_condition t₀ n fun s D t M => ∀ P, PolynomialExpressionBound D t M (s 2) (s 0) P → ∃ S, coordinate_set_bound_1 D M (s 0) S ∧ ∀ y ∈ S, D.sd y = 0 ∧ P y
def matrix_regularity : Prop := universal_height_condition t₀ n fun s D _ M => ∃ w, w₀ ∣ w ∧ w ≤ s 1 ∧ ∀ r (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ), GaloisRigidEquations D M w z → TaggedMatrixPreservation D M w z (s 1)
def period_block_projection : Prop := universal_height_condition t₀ n fun s D t M => ∀ w P, w₀ ∣ w → w ≤ s 1 → (∀ y ∈ D.X, ∃ f, D.OrthogonalTripotentDecomposition M w f ∧ f y ≠ 0) →
  PolynomialExpressionBound D t M (s 5) (s 1) P → ∃ (r : ℕ) (u : complex_coordinate_condition D.n ℝ → Fin r → ℂ) (S : _), GaloisRigidEquations D M w u ∧ coordinate_set_bound_1 D M (s 3) S ∧
    ∀ y ∈ S, P y ∧ bounded_complex_family (s 6) (u y)
def irreducibility_valuation_extension_condition : Prop := universal_height_condition t₀ n fun s D t M => ∀ (k k' m m' : ℕ) (a : complex_coordinate_condition D.n ℝ → Fin m → ℂ) (b : complex_coordinate_condition D.n ℝ → Fin m' → ℂ) M' Δ, 0 < k →
  w₀ ∣ k' → k + k' + m + m' ≤ s 0 → (∀ i, D.OrthogonalTripotentDecomposition M k (a · i)) → TaggedMatrixPreservation D M' k' b Δ → M' ∣ M →
  (∀ f, D.OrthogonalTripotentDecomposition M (k * k') f → Int D.X Set.univ k' f a) → PolynomialExpressionBound D t M (s 5) (s 1) (fun y => bounded_complex_family (s 6) (a y) ∧ bounded_complex_family (s 6) (b y)) →
    ∃ d ρ : ℂ, d ≠ 0 ∧ BoundedAlgebraicInteger (s 7) d ∧ LieFactorIsomorphism D.X (s 7) d k' k (fun y => ρ • a y) b
def theta_matrix_compatibility : Prop := universal_height_condition t₀ n fun s D t M => ∀ w r (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ), w₀ ∣ w → TaggedMatrixPreservation D M w z (s 0) →
  PolynomialExpressionBound D t M (s 5) (s 1) (fun y => bounded_complex_family (s 6) (z y)) → ∃ β lam, CompatibleLieEmbedding D M w z β lam (s 3) (s 7)
def PairedRepresentationBounds (S : DerivationEmbeddingInvariance) (C : ℕ) (D : IsHypersurfacePresentation) (t : Fin 2 → transform_compatible D.n ℚ) (M Y w : ℕ) {r : ℕ} (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) : Prop :=
  w₀ ∣ w ∧ integral_matrix_candidates D M w ((S.C D).θ M) z ∧ ∀ s, IteratedIdealBounds C s → Y ≤ s 0 → TaggedMatrixPreservation D M w z (s 1) ∧
    (∃ β lam, CompatibleLieEmbedding D M w z β lam (s 4) (s 17)) ∧ ∀ i, PolynomialExpressionBound D t M (s i) (s 2) fun y => bounded_complex_family (s (i + 10)) (z y)
def polynomial_pair_relation (S : DerivationEmbeddingInvariance) (C : ℕ) : Prop := ∀ D ι Y t M, period_map_absolute_value_bound t₀ n D ι Y t M → ∃ (w r : ℕ) (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ), PairedRepresentationBounds w₀ S C D t M Y w z
variable {t₀ n w₀}

theorem period_map_absolute_value_bound.mono {D ι X X' t M} (h : period_map_absolute_value_bound t₀ n D ι X t M) (l : X ≤ X') : period_map_absolute_value_bound t₀ n D ι X' t M :=
  let ⟨a, b, c, d, e, f, g, i⟩ := h; ⟨a, b, theta_separation_mono c l l, d, e, f, g.trans l, i.trans l⟩
theorem exists_positive_small_parameter (h : is_adjoint_weight_basis.even_theta_independence) (c : ValuationPullbackBounds D₀ y₀ t₀) (n : ℕ) : ∃ w₀, 0 < w₀ ∧ SmallParameterValuation t₀ n w₀ := by
  obtain ⟨c, w₀, p, h⟩ := h D₀ y₀ t₀ c n
  refine ⟨w₀, p, c, fun D ι X t M ⟨a1, a2, a3, le_one_sub_inv_mul, m0, ad_cube_apply_eq_ad_apply, _⟩ w B d => ?_⟩
  obtain ⟨r, z, k, v, li, sp, l, nz, q⟩ := h D ι X t a1 a2 a3 le_one_sub_inv_mul M w B m0 ad_cube_apply_eq_ad_apply d
  exact ⟨r, z, ⟨li, sp⟩, k, l, v, filtered_section_one_iff.1 nz.1, nz.2, fun y ⟨f, a, b, c⟩ u u' =>
    coordinate_bound_mono_1 (q f y a b c u u') (le_of_eq (by norm_cast))⟩
theorem integral_matrix_of_weight_cutout (exists_integral_commutator_expansion : unit_valuation_locus_realization) (h : polynomial_differentiation_condition_1.analytic_differential_criterion) (c : CutOutInWeight_1 D₀ y₀ t₀) : paired_representation_integral_matrix_condition t₀ n := by
  obtain ⟨c, _, -, h⟩ := h D₀ y₀ t₀ c n
  refine ⟨c + n ^ 2, fun s q D ι t M ⟨a1, a2, a3, le_one_sub_inv_mul, m0, _, l, _⟩ P ⟨k, transcendence_basis_specialization_step, v, f, nz, p⟩ => ⟨{y | power_series_evaluation_condition D t (s 2) y ∧ v y ≠ 0},
    ⟨fun y o => o.1.choose_spec.2.2.1.1, fun j euler_derivation_extension g fg z => det_pow_mul_prod_det_eq exists_integral_commutator_expansion fg.1.1 f.1.1 nz (h D ι _ t a1 a2 a3 le_one_sub_inv_mul _ _ _ (s 2) _
      (field_tower_polynomial_criterion L.canonical_heights m0) ?_ (filtered_section_inf (tripotent_decomposition_mul fg f)) fun l' y a b c => ?_)⟩, fun y o => ⟨o.1.choose_spec.2.2.2.1, p y o.1 o.2⟩⟩⟩
  · have := Nat.pow_le_pow_left a2 2
    have := q.p 0 1 (a := M) (c := D.n ^ 2) (by omega)
    have := q.matrix_evaluations_eq_on_domain 0 1
    exact q.p 1 2 (by omega)
  · by_cases e : v y = 0
    exacts [mul_eq_zero_of_right _ e, mul_eq_zero_of_left (z y ⟨⟨l', a, b, c⟩, e⟩) _]
theorem matrix_regularity_of_small_parameter (h : polynomial_differentiation_condition_1.valuation_extension_assumption) (c : CutOutInWeight_1 D₀ y₀ t₀) (p : 0 < w₀) (zp : SmallParameterValuation t₀ n w₀) : matrix_regularity t₀ n w₀ := by
  obtain ⟨c, _, -, h⟩ := h w₀ p D₀ y₀ t₀ c n
  refine ⟨c, fun s q D ι t M a => ?_⟩
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, m0, ad_cube_apply_eq_ad_apply, l, -⟩ := id a
  obtain ⟨w, d, e⟩ := h D ι _ t a1 a2 a3 le_one_sub_inv_mul M m0 ad_cube_apply_eq_ad_apply
  have e' : ∀ r (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ), GaloisRigidEquations D M w z → TaggedMatrixPreservation D M w z (s 1) := fun r z b =>
    tagged_preservation_mono (e r z b.1 b.2) (q.p 0 1 (by omega))
  obtain ⟨r, z, b, -⟩ := zp.choose_spec D ι _ t M a w 0 d
  exact ⟨w, d, le_self_add.trans (e' r z b).pos.2.2.2.2, e'⟩
theorem period_block_projection_of_bounds (exists_integral_commutator_expansion : unit_valuation_locus_realization) (zp : SmallParameterValuation t₀ n w₀) (matrix_transform_bound_mono_1 : paired_representation_integral_matrix_condition t₀ n) : period_block_projection t₀ n w₀ := by
  obtain ⟨c, zp⟩ := zp
  obtain ⟨C, matrix_transform_bound_mono_1⟩ := matrix_transform_bound_mono_1
  refine ⟨c + C, fun s q D ι t M a w P d l nz p => ?_⟩
  have exists_uniform_length_of_degree_growth := a.2.2.2.2.2.2.1
  have := q.matrix_evaluations_eq_on_domain 0 1
  have := q.matrix_evaluations_eq_on_domain 1 2
  have := q.matrix_evaluations_eq_on_domain 2 3
  have := q.matrix_evaluations_eq_on_domain 3 5
  obtain ⟨r, u, b, z⟩ := zp D ι _ t M a w (s 5) d
  have := q.p 1 2 (a := s 0 + M + w + 2) (c := c) (by omega)
  obtain ⟨S, h1, h2⟩ := matrix_transform_bound_mono_1 _ (q.valuation_of_directional_difference 3).exi_145 D ι t M (a.mono (show s 0 ≤ s 3 by omega)) _ ((p.eve_100 exists_integral_commutator_expansion z).projective_point_condition_mono dvd_rfl le_rfl
    (show _ ≤ s 3 by omega) fun _ _ => id)
  refine ⟨r, u, S, b, h1, fun y m => ⟨(h2 y m).2.1, coordinate_bound_mono_1 ((h2 y m).2.2 fun o => ?_) (Nat.cast_le.2 (q.p 5 6 (by omega)))⟩⟩
  obtain ⟨f, f1, f2⟩ := nz y (h1.1 m)
  obtain ⟨x, e⟩ := b.2.2 f f1
  exact f2 ((e y (h1.1 m)).trans (by rw [o, dotProduct_zero]))
theorem exists_nonvanishing_form_mul_weight {D : IsHypersurfacePresentation} {r M M' w Δ : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (e : TaggedMatrixPreservation D M' w z Δ) (d : M' ∣ M) (k : ℕ) :
    ∀ y ∈ D.X, ∃ f, D.OrthogonalTripotentDecomposition M (k * w) f ∧ f y ≠ 0 := fun _ m => (Function.ne_iff.1 (tagged_coordinates_ne_zero e m)).elim fun i n =>
  ⟨_, orthogonal_decomposition_pow (orthogonal_decomposition_of_dvd (e.exists_valuation_comparison_family i) d) k, pow_ne_zero k n⟩
theorem valuation_extension_from_projection (exists_integral_commutator_expansion : unit_valuation_locus_realization) (h : analytic_map_differential_bound) (zp : SmallParameterValuation t₀ n w₀) (em : matrix_regularity t₀ n w₀) (eva_110 : period_block_projection t₀ n w₀) : irreducibility_valuation_extension_condition t₀ n w₀ := by
  obtain ⟨c, h⟩ := h n
  obtain ⟨C, em⟩ := em
  obtain ⟨C', eva_110⟩ := eva_110
  refine ⟨c + C + C', fun s q D ι t M a k k' m m' A b M' Δ com_109 d l fa antilinear_part_eq matrix_directional_derivative ia p => ?_⟩
  have exists_uniform_length_of_degree_growth := a.2.2.2.2.2.2.1
  have := q.matrix_evaluations_eq_on_domain 0 1
  have := q.matrix_evaluations_eq_on_domain 1 6
  obtain ⟨w, iterated_directional_deriv, -, e⟩ := em s q.exi_145 D ι t M a
  obtain ⟨r, z, exists_common_pullback_ring, -⟩ := zp.choose_spec D ι _ t M a w 0 iterated_directional_deriv
  obtain ⟨r', u, S, bu, matrix_transform_bound_mono_1, hp⟩ := eva_110 s q.exi_145 D ι t M a (k * k') _ (d.mul_left k) (q.m 0 1 (by omega) (by omega)) (exists_nonvanishing_form_mul_weight antilinear_part_eq matrix_directional_derivative k) p
  obtain ⟨d, ρ, d0, hz, exists_ring_maps_with_nilpotent_images⟩ := h D r M w z (s 1) a.2.1 (by omega) (e r z exists_common_pullback_ring) k k' m m' r' A b u S (s 6) (Nat.cast_nonneg _) com_109
    antilinear_part_eq.pos.2.2.2.1 (by omega) (coordinate_bound_antitone matrix_transform_bound_mono_1 (q.p 1 3 (by omega))) fa (fun i => orthogonal_decomposition_of_dvd (antilinear_part_eq.exists_valuation_comparison_family i) matrix_directional_derivative) bu.1 bu.iff
    (fun i => ⟨ia _ (bu.2.1 i), antilinear_part_eq.int M k _ a.2.2.2.2.1 (by rw [mul_comm]; exact bu.2.1 i)⟩) (compatible_level_coordinates_reindex exists_integral_commutator_expansion antilinear_part_eq)
    (fun _ => tagged_coordinates_ne_zero antilinear_part_eq) fun y m => ⟨(hp y m).1.1, (hp y m).1.2, (hp y m).2⟩
  have : ((s 1 : ℝ) + s 6 + 2) ^ c ≤ s 7 := by exact_mod_cast q.p 6 7 (a := s 1 + s 6 + 2) (by omega)
  exact ⟨d, ρ, d0, W.IntegralLinearIndependence.mono hz this, lie_factor_isomorphism_mono exists_ring_maps_with_nilpotent_images this⟩
theorem etale_solution_transfer (exists_integral_commutator_expansion : unit_valuation_locus_realization) (h : analytic_continuation_hypothesis) (eva_110 : period_block_projection t₀ n w₀) : theta_matrix_compatibility t₀ n w₀ := by
  obtain ⟨c, h⟩ := h n
  obtain ⟨C, eva_110⟩ := eva_110
  refine ⟨c + C, fun s q D ι t M a w r z d e p => ?_⟩
  obtain ⟨β, b⟩ := (exists_integral_commutator_expansion D).1
  have exi_145 : differential_anticommutes_with_action D ≤ s 0 := le_trans (by simpa using b.1.fintype_card_le_finrank) (a.2.1.trans a.2.2.2.2.2.2.2)
  have lw := le_self_add.trans e.pos.2.2.2.2
  have := q.matrix_evaluations_eq_on_domain 0 6
  obtain ⟨r', u, S, bu, matrix_transform_bound_mono_1, hp⟩ := eva_110 s q.exi_145 D ι t M a (w * (w * (differential_anticommutes_with_action D + 1) + 1)) _ (d.mul_right _)
    (calc _ ≤ s 0 * (s 0 * (s 0 + 1) + 1) := by gcongr
      _ ≤ (s 0 + 1) ^ 3 := Nat.le.intro (k := 2 * s 0 ^ 2 + 2 * s 0 + 1) (by ring)
      _ ≤ _ := q.p 0 1 (by omega)) (by rw [mul_comm]; exact exists_nonvanishing_form_mul_weight e dvd_rfl _) p
  obtain ⟨lam, h⟩ := h D r M w z (s 0) a.2.1 a.2.2.2.2.2.2.1 e r' u β (s 3) S (s 6) (Nat.cast_nonneg _) b (q.p 0 3 (by omega)) matrix_transform_bound_mono_1
    bu.1 bu.iff hp
  exact ⟨β, lam, compatible_lie_embedding_mono h le_rfl (by exact_mod_cast q.p 6 7 (a := s 0 + s 6 + 2) (by omega))⟩
theorem exists_of_even_theta_bounds {S : DerivationEmbeddingInvariance} (exists_integral_commutator_expansion : unit_valuation_locus_realization) (bounded_complexity_polynomial_locus : polynomial_differentiation_condition_1.theta_relation_condition_2 S) (definable_vector_combination : polynomial_differentiation_condition_1.ContainsSpecialLinear_1 D₀) (zp : SmallParameterValuation t₀ n w₀) (matrix_transform_bound_mono_1 : paired_representation_integral_matrix_condition t₀ n) (em : matrix_regularity t₀ n w₀)
    (derivation_residue_set : irreducibility_valuation_extension_condition t₀ n w₀) (lm : theta_matrix_compatibility t₀ n w₀) : ∃ C, polynomial_pair_relation t₀ n w₀ S C := by
  obtain ⟨c, zp⟩ := zp
  obtain ⟨C₁, matrix_transform_bound_mono_1⟩ := matrix_transform_bound_mono_1
  obtain ⟨C₂, em⟩ := em
  obtain ⟨C₃, derivation_residue_set⟩ := derivation_residue_set
  obtain ⟨C₄, lm⟩ := lm
  refine ⟨c + C₁ + C₂ + C₃ + C₄, fun D ι Y t M a => ?_⟩
  obtain ⟨r, q, rfl, ge⟩ : ∃ r, IteratedIdealBounds (c + C₁ + C₂ + C₃ + C₄) r ∧ r 0 = Y ∧
      ∀ s, IteratedIdealBounds (c + C₁ + C₂ + C₃ + C₄) s → Y ≤ s 0 → ∀ k, r k ≤ s k := ⟨exists_column_submatrix_factorization _ Y, column_factorization_ideal_bounds, rfl, fun _ => IteratedIdealBounds.finrank_le_sum_local_contributions⟩
  have exists_uniform_length_of_degree_growth := a.2.2.2.2.2.2.1
  obtain ⟨w, d, lw, e⟩ := em r q.exi_145 D ι t M a
  obtain ⟨m, z, b, p⟩ := zp D ι _ t M a w (r 7) d
  have specialize_integer_variables := e m z b
  have wei_121 := specialize_integer_variables.pos.2.2.2.1
  have := specialize_integer_variables.pos.2.2.2.2
  have := q.matrix_evaluations_eq_on_domain 0 1
  have := q.matrix_evaluations_eq_on_domain 1 2
  have := q.matrix_evaluations_eq_on_domain 2 3
  have := q.matrix_evaluations_eq_on_domain 2 4
  have := q.matrix_evaluations_eq_on_domain 4 7
  have mul_106 := q.p 1 2 (a := r 0 + M + w + 2) (c := c) (by omega)
  replace p : PolynomialExpressionBound D t M (r 7) (r 2) fun y => bounded_complex_family (r 8) (z y) := p.projective_point_condition_mono dvd_rfl le_rfl mul_106 fun y m h =>
    coordinate_bound_mono_1 (h (tagged_coordinates_ne_zero specialize_integer_variables m)) (Nat.cast_le.2 (q.p 7 8 (by omega)))
  have a2 := a.mono (show r 0 ≤ r 2 by omega)
  have key : ∀ s, IteratedIdealBounds (c + C₁ + C₂ + C₃ + C₄) s → r 0 ≤ s 0 → PolynomialExpressionBound D t M (s 0) (r 2) fun y => bounded_complex_family (s 10) (z y) := fun s q' l => by
    have g := ge s q' l
    have := g 1
    have := q'.matrix_evaluations_eq_on_domain 0 1
    have := q'.matrix_evaluations_eq_on_domain 1 7
    have := q'.matrix_evaluations_eq_on_domain 7 8
    have := q'.matrix_evaluations_eq_on_domain 9 10
    have := q'.m 8 9 (a := w) (b := s 8) (by omega) (by omega)
    obtain ⟨m', z', b', p'⟩ := zp D ι _ t M a w (s 7) d
    have h_loc_5276 := e m' z' b'
    have := h_loc_5276.pos.2.2.2.2
    replace p' : PolynomialExpressionBound D t M (s 7) (r 2) fun y => bounded_complex_family (s 8) (z' y) := p'.projective_point_condition_mono dvd_rfl le_rfl mul_106 fun y m h =>
      coordinate_bound_mono_1 (h (tagged_coordinates_ne_zero h_loc_5276 m)) (Nat.cast_le.2 (q'.p 7 8 (by omega)))
    obtain ⟨δ, ρ, δ0, -, exists_ring_maps_with_nilpotent_images⟩ := derivation_residue_set _ (q.exists_iterate_close_to_constant q' g 2 2).exi_145 D ι t M a2 w w m m' z z' M _ wei_121 d (show _ ≤ r 2 by omega) specialize_integer_variables.exists_valuation_comparison_family h_loc_5276 dvd_rfl
      (fun f => specialize_integer_variables.int M w f a.2.2.2.2.1) ((p.eve_100 exists_integral_commutator_expansion (p'.projective_point_condition_mono dvd_rfl (g 7) le_rfl fun _ _ => id)).projective_point_condition_mono dvd_rfl le_rfl
        (show _ ≤ r 3 by omega) fun y _ h => ⟨coordinate_bound_mono_1 h.1 (Nat.cast_le.2 (g 8)), h.2⟩)
    exact p'.projective_point_condition_mono dvd_rfl (by omega) le_rfl fun y m h => coordinate_bound_mono_1 (bounded_complex_family_of_smul (bounded_complex_family_add_weighted (B := s 9) exists_ring_maps_with_nilpotent_images δ0 wei_121 (by positivity) m h))
      (by exact_mod_cast (show s 9 + w * s 8 ≤ s 10 by omega))
  obtain ⟨A, h1, h2⟩ := matrix_transform_bound_mono_1 _ (q.valuation_of_directional_difference 2).exi_145 D ι t M a2 _ (p.projective_point_condition_mono dvd_rfl (show r 4 ≤ _ by omega) le_rfl fun _ _ => id)
  refine ⟨w, m, z, d, bounded_complexity_polynomial_locus D M w m z _ A _ (polynomial_differentiation_condition_1.J.exi_138 definable_vector_combination a.2.2.1) specialize_integer_variables b.2 (coordinate_bound_antitone h1 (show _ ≤ r 2 by omega)) h2, fun s q' l => ?_⟩
  have k : ∀ i, PolynomialExpressionBound D t M (s i) (s 2) fun y => bounded_complex_family (s (i + 10)) (z y) := fun i => (key _ (q'.valuation_of_directional_difference i) (l.trans (by
    rcases i with _ | i
    exacts [le_rfl, le_trans (by omega) (q'.matrix_evaluations_eq_on_domain 0 (i + 1))]))).projective_point_condition_mono dvd_rfl le_rfl (ge s q' l 2) fun _ _ => id
  have e1 := tagged_preservation_mono specialize_integer_variables (ge s q' l 1)
  have := q'.matrix_evaluations_eq_on_domain 0 1
  exact ⟨e1, lm _ (q'.exists_iterate_close_to_constant q' (fun _ => le_rfl) 1 10).exi_145 D ι t M (a.mono (show r 0 ≤ s 1 by omega)) w m z d e1 (k 6), k⟩

end finite_scale_index.polynomial_differential_condition_15.T
