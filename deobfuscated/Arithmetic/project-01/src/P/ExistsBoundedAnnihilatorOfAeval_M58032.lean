import P.TransferInvariantValuationPredicate_M88588
import P.DifferentialHeightData_M94773

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev is_projective_tensor_power (g r : ℕ) (R : Type) := Matrix (power_series_order_ideal g) (Fin r) R
abbrev IteratedIdealBounds (r : ℕ) (R : Type) := Matrix (Fin r) (Fin r) R
def spe_100 (g r : ℕ) : power_series_order_ideal g ⊕ (Fin r ⊕ Fin r) ≃ power_series_order_ideal (g + r) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)
section
variable {R : Type} [Field R]
def eval_sum_elim_eq_algebra_map_mul (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) (v' : Matrix (Fin r) (power_series_order_ideal g) R) (S c d : IteratedIdealBounds r R) : upper_half_plane_relation (g + r) R :=
  reindex (spe_100 g r) (spe_100 g r) (fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d))
def bounded_aeval_of_common_denominator (c : R) (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) (S : IteratedIdealBounds r R) : upper_half_plane_relation (g + r) R :=
  eval_sum_elim_eq_algebra_map_mul a v (-(vᵀ * J (Fin g) R)) S (-c • 1) (c • 1)
def bilinear_operation_bound (p q : is_projective_tensor_power g r R) : IteratedIdealBounds r R := qᵀ * J (Fin g) R * p - pᵀ * J (Fin g) R * q
def rel_index_bound_and_finite_cover (γ : upper_half_plane_relation g R) (b : is_projective_tensor_power g r R) (c : IteratedIdealBounds r R) : upper_half_plane_relation (g + r) R :=
  eval_sum_elim_eq_algebra_map_mul γ b (-(bᵀ * J (Fin g) R * γ)) (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) 1 1
def extend_matrix_subspace (K : Type) [Field K] {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) : Submodule K (Matrix m n K) :=
  Submodule.span K ((fun A => A.map (Rat.cast : ℚ → K)) '' (U : Set (Matrix m n ℚ)))
end
def exists_nonzero_twisted_power_sum {m n : Type} (A : Matrix m n ℝ) : Matrix m n ℂ := A.map ofReal
def exists_positive_trace_ratio {m n : Type} (A : Matrix m n ℚ) : Matrix m n ℝ := A.map (Rat.cast : ℚ → ℝ)
def field_range_le_of_ratios_generate (τ : WittCoordinateLift g) (v : is_projective_tensor_power g r ℝ) (s : WittCoordinateLift r) : WittCoordinateLift (g + r) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ (derivation_to_triples τ * exists_nonzero_twisted_power_sum v) (derivation_to_triples τ * exists_nonzero_twisted_power_sum v)ᵀ
    (s - (2 : ℂ)⁻¹ • ((exists_nonzero_twisted_power_sum v.toRows₂)ᵀ * (derivation_to_triples τ * exists_nonzero_twisted_power_sum v) + (derivation_to_triples τ * exists_nonzero_twisted_power_sum v)ᵀ * exists_nonzero_twisted_power_sum v.toRows₂)))
def adjoint_conjugate_bracket_coordinates (T : WittCoordinateLift (g + r)) : Matrix (Fin g) (Fin r) ℂ := T.submatrix (Fin.castAdd r) (Fin.natAdd g)
def elliptic_quotient_parameter (T : WittCoordinateLift (g + r)) : is_projective_tensor_power g r ℝ :=
  fromRows ((adjoint_conjugate_bracket_coordinates T).map re - (local_component_lifting T).map re * (((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im))
    (-(((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im))
def is_semisimple_ad_of_commuting (T : WittCoordinateLift (g + r)) : WittCoordinateLift r := T.submatrix (Fin.natAdd g) (Fin.natAdd g) +
  (2 : ℂ)⁻¹ • ((exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T).toRows₂)ᵀ * adjoint_conjugate_bracket_coordinates T + (adjoint_conjugate_bracket_coordinates T)ᵀ * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T).toRows₂)
def map_matrix_projector_formulas (α : upper_half_plane_relation (g + r) ℚ) : Prop := α ∈ symplecticGroup (Fin (g + r)) ℚ ∧ ∀ j, α *ᵥ low ℚ g j = low ℚ g j
def ad_sq_sub_two_i_smul_ad_eq_zero (𝔩 : Lie (g + r)) : Lie g := LieSubalgebra.lieSpan ℚ _ {a | bounded_aeval_of_common_denominator 0 a (0 : is_projective_tensor_power g r ℚ) 0 ∈ 𝔩}
def analytic_composition_bound (𝔩 : Lie (g + r)) : Submodule ℚ (is_projective_tensor_power g r ℚ) := Submodule.span ℚ {v | bounded_aeval_of_common_denominator 0 0 v 0 ∈ 𝔩}
def ana_101 (𝔩 : Lie (g + r)) : Sub r := Submodule.span ℚ {S | bounded_aeval_of_common_denominator 0 0 (0 : is_projective_tensor_power g r ℚ) S ∈ 𝔩}
def quotient_curve_label (g r : ℕ) : upper_half_plane_relation (g + r) ℚ := bounded_aeval_of_common_denominator 1 0 (0 : is_projective_tensor_power g r ℚ) 0
def mk (ε : Bool) (𝔥 : Lie g) (B : Submodule ℚ (is_projective_tensor_power g r ℚ)) (L : Sub r) : Lie (g + r) :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = bounded_aeval_of_common_denominator c a v S}
def IndicatorDecomposition (𝔥 : Lie g) (B : Submodule ℚ (is_projective_tensor_power g r ℚ)) (L : Sub r) : Prop := upper_half_plane_condition_1 𝔥 ∧ (∀ S ∈ L, S.IsSymm) ∧
  (∀ a ∈ 𝔥, ∀ v ∈ B, a * v ∈ B) ∧ ∀ v ∈ B, ∀ v' ∈ B, bilinear_operation_bound v v' ∈ L
def eval_eq_sum_of_degree_cover {G : ℕ} (𝔩 : Lie G) (T : WittCoordinateLift G) : Submodule ℂ (WittCoordinateLift G) :=
  Submodule.span ℂ ((fun A => derivation_to_triples T * toC A * stacked_period_matrix T) '' (𝔩 : Set (upper_half_plane_relation G ℚ)))
def period_matrix_bound_3 (c : ℝ) (T : WittCoordinateLift (g + r)) : Prop :=
  T ∈ theta_coordinate_value_pow_four_transform g r ∧ Med_100 c (local_component_lifting T) ∧ (∀ i j, |elliptic_quotient_parameter T i j| ≤ 1) ∧ ∀ i j, |(is_semisimple_ad_of_commuting T i j).re| ≤ 1
def finite_index_span_condition {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) (N : ℕ) : Prop :=
  U ≤ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A}
structure ConvexWittChart (𝔩 : Lie (g + r)) (T : WittCoordinateLift (g + r)) (D : Set (Fin (dyadic_quadratic_valuation_bound 𝔩 T) → ℂ))
    (Φ : (Fin (dyadic_quadratic_valuation_bound 𝔩 T) → ℂ) → WittCoordinateLift (g + r)) (Ξ : Fin (dyadic_quadratic_valuation_bound 𝔩 T) → WittCoordinateLift (g + r)) : Prop where
  op : IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ Φ 0 = T ∧ Φ '' D = analytic_sequence_of_auxiliary_hypotheses 𝔩 T
  ana_103 : ∀ i j, AnalyticOnNhd ℂ (fun w => Φ w i j) D
  ind : LinearIndependent ℂ Ξ
  rat : ∀ w ∈ D, ∃ k : WittCoordinateLift (g + r), k.det ≠ 0 ∧ stacked_period_matrix (Φ w) * k = exists_homogeneous_of_bounded_polynomial T * fromRows 1 (∑ i, w i • Ξ i)
  tan : ∀ w ∈ D, Function.Injective (fderiv ℂ (fun w i j => Φ w i j) w) ∧
    ∀ Δ : WittCoordinateLift (g + r), Δ ∈ eval_eq_sum_of_degree_cover 𝔩 (Φ w) ↔ ∃ y, Δ = Matrix.of (fderiv ℂ (fun w i j => Φ w i j) w y)
  sub : ∀ 𝔨, lie_subspace_compatible 𝔨 T → ∃ U : Submodule ℂ (Fin (dyadic_quadratic_valuation_bound 𝔩 T) → ℂ), Module.finrank ℂ U = dyadic_quadratic_valuation_bound (𝔩 ⊓ 𝔨) T ∧
    (∀ w ∈ D, Φ w ∈ analytic_sequence_of_auxiliary_hypotheses 𝔨 T ↔ w ∈ U) ∧ ∀ y, Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y) ∈ eval_eq_sum_of_degree_cover 𝔨 T ↔ y ∈ U
def sum_root_multiplicity_eq_degree {g₁ r₁ : ℕ} {R : Type} [Zero R] (A : upper_half_plane_relation (g₁ + r₁) R) (B : upper_half_plane_relation (g + r) R) : upper_half_plane_relation ((g₁ + g) + (r₁ + r)) R :=
  let e := (Equiv.sumSumSumComm _ _ _ _).trans ((cone_add_add_swap g₁ r₁ g r).sumCongr (cone_add_add_swap g₁ r₁ g r))
  reindex e e (fromBlocks A 0 0 B)
def pull {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (T : WittCoordinateLift (g + r)) : WittCoordinateLift (g + r') :=
  field_range_le_of_ratios_generate (local_component_lifting T) (elliptic_quotient_parameter T * exists_positive_trace_ratio D) ((exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D))ᵀ * is_semisimple_ad_of_commuting T * exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D))
def exi_101 {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (𝔩 : Lie (g + r)) : Lie (g + r') :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c a v S, bounded_aeval_of_common_denominator c a v S ∈ 𝔩 ∧ A = bounded_aeval_of_common_denominator c a (v * D) (Dᵀ * S * D)}

def block_coordinate_linearity_and_recovery : Prop := ∀ g r, (∀ (R : Type) [Field R] (c c' t : R) (a a' : upper_half_plane_relation g R) (v v' : is_projective_tensor_power g r R) (S S' : IteratedIdealBounds r R),
    bounded_aeval_of_common_denominator c a v S + t • bounded_aeval_of_common_denominator c' a' v' S' = bounded_aeval_of_common_denominator (c + t * c') (a + t • a') (v + t • v') (S + t • S') ∧
    (bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S') ∧ algebraic_descent_of_valuation_tests (bounded_aeval_of_common_denominator c a v S) = a ∧
    (bilinear_operation_bound v v').IsSymm ∧ (PlaceSpecialization a → PlaceSpecialization a' → bounded_aeval_of_common_denominator c a v S * bounded_aeval_of_common_denominator c' a' v' S' - bounded_aeval_of_common_denominator c' a' v' S' * bounded_aeval_of_common_denominator c a v S =
      bounded_aeval_of_common_denominator 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (bilinear_operation_bound v v' + (2 * c') • S - (2 * c) • S'))) ∧
  (∀ (R : Type) [Field R] (A : upper_half_plane_relation (g + r) R) (c : R), (PlaceSpecialization A ∧ ∀ j, A *ᵥ low R g j = -c • low R g j) ↔
    ∃ a v S, PlaceSpecialization a ∧ S.IsSymm ∧ A = bounded_aeval_of_common_denominator c a v S) ∧
  (∀ 𝔲 : Sub r, ∀ A, A ∈ bounded_doubled_coordinates g 𝔲 ↔ ∃ S ∈ 𝔲, A = bounded_aeval_of_common_denominator 0 0 0 S) ∧
  ∀ ε 𝔥 (B : Submodule ℚ (is_projective_tensor_power g r ℚ)) L, IndicatorDecomposition 𝔥 B L → (∀ A, A ∈ mk ε 𝔥 B L ↔
    ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = bounded_aeval_of_common_denominator c a v S) ∧
    ad_sq_sub_two_i_smul_ad_eq_zero (mk ε 𝔥 B L) = 𝔥 ∧ analytic_composition_bound (mk ε 𝔥 B L) = B ∧ ana_101 (mk ε 𝔥 B L) = L
def matrix_translation_half_bound : Prop := ∀ g r, (∀ (R : Type) [Field R] [CharZero R],
    (∀ α : upper_half_plane_relation (g + r) R, (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
      ∃ γ ∈ symplecticGroup (Fin g) R, ∃ b c, c.IsSymm ∧ α = rel_index_bound_and_finite_cover γ b c) ∧ rel_index_bound_and_finite_cover 1 (0 : is_projective_tensor_power g r R) 0 = 1 ∧
    ∀ γ ∈ symplecticGroup (Fin g) R, ∀ (b : is_projective_tensor_power g r R) c, algebraic_descent_of_valuation_tests (rel_index_bound_and_finite_cover γ b c) = γ ∧
      (∀ γ' b' c', rel_index_bound_and_finite_cover γ b c * rel_index_bound_and_finite_cover γ' b' c' = rel_index_bound_and_finite_cover (γ * γ') (b + γ * b') (c + c' + (2 : R)⁻¹ • bilinear_operation_bound b (γ * b'))) ∧
      ∀ t a v S, PlaceSpecialization a → rel_index_bound_and_finite_cover γ b c * bounded_aeval_of_common_denominator t a v S = bounded_aeval_of_common_denominator t (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + t • b)
        (S + bilinear_operation_bound b (γ * v) - (2 : R)⁻¹ • bilinear_operation_bound b (γ * a * γ⁻¹ * b) + (2 * t) • c) * rel_index_bound_and_finite_cover γ b c) ∧
  (∃ P : Subgroup (GermExpressionBound (g + r)), ∀ γ, γ ∈ P ↔ laurent_series_compatible γ) ∧
  (∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → map_matrix_projector_formulas (exists_derivation_over_algebraic_extension γ.1) ∧ ∃ (γ₀ : GermExpressionBound g) (b : is_projective_tensor_power g r ℤ) (c : IteratedIdealBounds r ℤ), γ₀.1 = algebraic_descent_of_valuation_tests γ.1 ∧
    exists_derivation_over_algebraic_extension γ.1 = rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension γ₀.1) (b.map Int.cast) ((2 : ℚ)⁻¹ • c.map Int.cast)) ∧
  ∀ (γ₀ : GermExpressionBound g) (b : is_projective_tensor_power g r ℤ) (x : IteratedIdealBounds r ℝ), x.IsSymm → ∃ γ : GermExpressionBound (g + r), laurent_series_compatible γ ∧ ∃ c : IteratedIdealBounds r ℚ,
    exists_derivation_over_algebraic_extension γ.1 = rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension γ₀.1) (b.map Int.cast) c ∧ ∀ i j, |x i j + c i j| ≤ 1 / 2
def exists_action_period_matrix_bound : Prop := ∀ g r, (∀ T ∈ theta_coordinate_value_pow_four_transform g r, field_range_le_of_ratios_generate (local_component_lifting T) (elliptic_quotient_parameter T) (is_semisimple_ad_of_commuting T) = T ∧ (is_semisimple_ad_of_commuting T).IsSymm ∧
    (T ∈ exi_130 (g + r) ↔ ((is_semisimple_ad_of_commuting T).map im).PosDef) ∧ ∀ S, T + idempotent_glue_mul g S = field_range_le_of_ratios_generate (local_component_lifting T) (elliptic_quotient_parameter T) (is_semisimple_ad_of_commuting T + S)) ∧
  (∀ τ ∈ exi_130 g, ∀ (v : is_projective_tensor_power g r ℝ) s, s.IsSymm → field_range_le_of_ratios_generate τ v s ∈ theta_coordinate_value_pow_four_transform g r ∧ local_component_lifting (field_range_le_of_ratios_generate τ v s) = τ ∧ elliptic_quotient_parameter (field_range_le_of_ratios_generate τ v s) = v ∧
    is_semisimple_ad_of_commuting (field_range_le_of_ratios_generate τ v s) = s ∧ ∀ γ ∈ symplecticGroup (Fin g) ℚ, ∀ b c, c.IsSymm → upper_half_plane_action (rel_index_bound_and_finite_cover γ b c) (field_range_le_of_ratios_generate τ v s) =
      field_range_le_of_ratios_generate (upper_half_plane_action γ τ) (toR γ * v + exists_positive_trace_ratio b) (s + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (toR γ * v)))) ∧
  (∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → ∀ T, (den γ.1 T).det = (den (algebraic_descent_of_valuation_tests γ.1) (local_component_lifting T)).det) ∧
  ContinuousOn elliptic_quotient_parameter (theta_coordinate_value_pow_four_transform g r) ∧ ContinuousOn is_semisimple_ad_of_commuting (theta_coordinate_value_pow_four_transform g r) ∧
  (Continuous fun p : WittCoordinateLift g × is_projective_tensor_power g r ℝ × WittCoordinateLift r => field_range_le_of_ratios_generate p.1 p.2.1 p.2.2) ∧
  ∀ c, (∀ τ ∈ exi_130 g, ∃ γ : GermExpressionBound g, Med_100 c (arithmeticAction_1 γ.1 τ)) → ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∃ γ, laurent_series_compatible γ ∧ period_matrix_bound_3 c (arithmeticAction_1 γ.1 T)
def upper_half_plane_action_laws : Prop := ∀ g r, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, (exists_homogeneous_of_bounded_polynomial T).det ≠ 0 ∧ (∀ A, period_relation_condition T A ↔ A = transfer_invariant_valuation_predicate T) ∧
  transfer_invariant_valuation_predicate T = bounded_aeval_of_common_denominator I (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T))) (I • exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) - exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T))
    ((2 * I) • is_semisimple_ad_of_commuting T - (2 : ℂ)⁻¹ • exists_nonzero_twisted_power_sum (bilinear_operation_bound (elliptic_quotient_parameter T) (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T))) ∧
  ∀ α, map_matrix_projector_formulas α → upper_half_plane_action α T ∈ theta_coordinate_value_pow_four_transform g r ∧ transfer_invariant_valuation_predicate (upper_half_plane_action α T) = toC α * transfer_invariant_valuation_predicate T * (toC α)⁻¹ ∧
    ∀ β, map_matrix_projector_formulas β → upper_half_plane_action (β * α) T = upper_half_plane_action β (upper_half_plane_action α T)
def analytic_continuity_condition_1 : Prop := ∀ g r, (∀ 𝒮 : Set (Lie (g + r)), exists_uniform_bound_of_small_sq_integral (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, exists_uniform_bound_of_small_sq_integral 𝔥) ∧
  (∃ 𝔭 : Lie (g + r), (∀ A, A ∈ 𝔭 ↔ rational_block_condition A) ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, SmallRangeSequence 𝔭 T ∧ analytic_sequence_of_auxiliary_hypotheses 𝔭 T = theta_coordinate_value_pow_four_transform g r ∧
    dyadic_quadratic_valuation_bound 𝔭 T = (g + r) * (g + r + 1) / 2) ∧
  ∀ T ∈ theta_coordinate_value_pow_four_transform g r, SmallRangeSequence (subobject_of_weighted_submodule T) T ∧ (∀ 𝔥, transfer_invariant_valuation_predicate T ∈ exists_uniform_bound_of_small_sq_integral 𝔥 → subobject_of_weighted_submodule T ≤ 𝔥) ∧ (∀ 𝔥, SmallRangeSequence 𝔥 T → lie_subspace_compatible 𝔥 T ∧ analytic_sequence_of_auxiliary_hypotheses 𝔥 T = witt_coordinate_locus 𝔥) ∧
    (∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, rational_block_condition A) → (lie_subspace_compatible 𝔩 T ↔ subobject_of_weighted_submodule T ≤ 𝔩.normalizer)) ∧
    (∀ 𝔥, T ∈ witt_coordinate_locus 𝔥 → ∃ h_arg_9587, SmallRangeSequence h_arg_9587 T ∧ witt_coordinate_locus h_arg_9587 = witt_coordinate_locus 𝔥) ∧
    ∀ 𝔲 : Sub r, (∀ S ∈ 𝔲, S.IsSymm) → SmallRangeSequence (witt_lie_lift 𝔲 T) T ∧ lie_subspace_compatible (bounded_doubled_coordinates g 𝔲) T ∧ dyadic_quadratic_valuation_bound (bounded_doubled_coordinates g 𝔲) T = Module.finrank ℚ 𝔲 ∧
      analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T = {T' | ∃ S ∈ extend_matrix_subspace ℂ 𝔲, T' = T + idempotent_glue_mul g S}
def analytic_continuity_condition_11 : Prop := ∀ g r (α : upper_half_plane_relation (g + r) ℚ), map_matrix_projector_formulas α → map_matrix_projector_formulas α⁻¹ ∧ (∀ 𝔲 : Sub r, RationalAndLocalMatrixData α (bounded_doubled_coordinates g 𝔲) (bounded_doubled_coordinates g 𝔲)) ∧
  (∀ 𝔲, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, RationalAndLocalMatrixData α (witt_lie_lift 𝔲 T) (witt_lie_lift 𝔲 (upper_half_plane_action α T))) ∧ ∀ 𝔩 h_arg_6425, RationalAndLocalMatrixData α 𝔩 h_arg_6425 →
    (∀ γ : GermExpressionBound (g + r), α = exists_derivation_over_algebraic_extension γ.1 → ∀ N, PolynomialExpressionBound 𝔩 N → PolynomialExpressionBound h_arg_6425 N) ∧ (∀ A, A ∈ exists_quartic_duplication_matrix 𝔩 → (∀ B ∈ 𝔩, rational_block_condition B) → α * A * α⁻¹ ∈ exists_quartic_duplication_matrix h_arg_6425) ∧
    ∀ T ∈ theta_coordinate_value_pow_four_transform g r, (lie_subspace_compatible 𝔩 T → lie_subspace_compatible h_arg_6425 (upper_half_plane_action α T)) ∧ (SmallRangeSequence 𝔩 T → SmallRangeSequence h_arg_6425 (upper_half_plane_action α T)) ∧
      upper_half_plane_action α '' analytic_sequence_of_auxiliary_hypotheses 𝔩 T = analytic_sequence_of_auxiliary_hypotheses h_arg_6425 (upper_half_plane_action α T) ∧ dyadic_quadratic_valuation_bound h_arg_6425 (upper_half_plane_action α T) = dyadic_quadratic_valuation_bound 𝔩 T
def analytic_continuation_condition_5 : Prop := ∀ g r, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, (∃ v₀ s₀, s₀.IsSymm ∧ quotient_curve_label g r ∈ subobject_of_weighted_submodule (upper_half_plane_action (rel_index_bound_and_finite_cover 1 v₀ s₀) T)) ∧
  (∀ 𝔥 B L, IndicatorDecomposition 𝔥 B L → (SmallRangeSequence (mk true 𝔥 B L) T ↔ SiegelGeometry.SmallRangeSequence 𝔥 (local_component_lifting T) ∧ elliptic_quotient_parameter T ∈ extend_matrix_subspace ℝ B ∧ is_semisimple_ad_of_commuting T ∈ extend_matrix_subspace ℂ L) ∧
    (lie_subspace_compatible (mk false 𝔥 B L) T ↔ SiegelGeometry.lie_subspace_compatible 𝔥 (local_component_lifting T) ∧ (∀ b ∈ B, complex_of_rooted_direction_system (local_component_lifting T) * exists_positive_trace_ratio b ∈ extend_matrix_subspace ℝ B ∧ bilinear_operation_bound (elliptic_quotient_parameter T) (exists_positive_trace_ratio b) ∈ extend_matrix_subspace ℝ L) ∧
      ∀ a ∈ 𝔥, toR a * elliptic_quotient_parameter T ∈ extend_matrix_subspace ℝ B)) ∧
  (∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, rational_block_condition A) → quotient_curve_label g r ∈ 𝔩.normalizer → IndicatorDecomposition (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) (analytic_composition_bound 𝔩) (ana_101 𝔩) ∧
    mk false (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) (analytic_composition_bound 𝔩) (ana_101 𝔩) ≤ 𝔩 ∧ (quotient_curve_label g r ∈ 𝔩 → 𝔩 = mk true (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) (analytic_composition_bound 𝔩) (ana_101 𝔩)) ∧
    (lie_subspace_compatible 𝔩 T → lie_subspace_compatible (mk false (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) (analytic_composition_bound 𝔩) (ana_101 𝔩)) T ∧
      analytic_sequence_of_auxiliary_hypotheses 𝔩 T = {T' ∈ theta_coordinate_value_pow_four_transform g r | local_component_lifting T' ∈ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) (local_component_lifting T) ∧ elliptic_quotient_parameter T' - elliptic_quotient_parameter T ∈ extend_matrix_subspace ℝ (analytic_composition_bound 𝔩) ∧
        is_semisimple_ad_of_commuting T' - is_semisimple_ad_of_commuting T ∈ extend_matrix_subspace ℂ (ana_101 𝔩)} ∧
      2 * dyadic_quadratic_valuation_bound 𝔩 T = 2 * SiegelGeometry.dyadic_quadratic_valuation_bound (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) (local_component_lifting T) + Module.finrank ℚ (analytic_composition_bound 𝔩) + 2 * Module.finrank ℚ (ana_101 𝔩))) ∧
  (quotient_curve_label g r ∈ subobject_of_weighted_submodule T → ad_sq_sub_two_i_smul_ad_eq_zero (subobject_of_weighted_submodule T) = SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T))
def analytic_continuation_condition_40 : Prop := ∀ g r (𝔩 : Lie (g + r)) T, lie_subspace_compatible 𝔩 T → ∃ D Φ Ξ, ConvexWittChart 𝔩 T D Φ Ξ
def annihilator_analytic_extension_condition : Prop := ∀ g r (𝔩 : Lie (g + r)) T, lie_subspace_compatible 𝔩 T → T ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 T ∧
  (∀ T' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 T, lie_subspace_compatible 𝔩 T' ∧ analytic_sequence_of_auxiliary_hypotheses 𝔩 T' = analytic_sequence_of_auxiliary_hypotheses 𝔩 T ∧ dyadic_quadratic_valuation_bound 𝔩 T' = dyadic_quadratic_valuation_bound 𝔩 T) ∧
  (∀ T' ∈ theta_coordinate_value_pow_four_transform g r, T' ∈ closure (analytic_sequence_of_auxiliary_hypotheses 𝔩 T) → T' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 T) ∧
  (∀ 𝔨, lie_subspace_compatible 𝔨 T → lie_subspace_compatible (𝔩 ⊓ 𝔨) T ∧ analytic_sequence_of_auxiliary_hypotheses (𝔩 ⊓ 𝔨) T = analytic_sequence_of_auxiliary_hypotheses 𝔩 T ∩ analytic_sequence_of_auxiliary_hypotheses 𝔨 T ∧ eval_eq_sum_of_degree_cover (𝔩 ⊓ 𝔨) T = eval_eq_sum_of_degree_cover 𝔩 T ⊓ eval_eq_sum_of_degree_cover 𝔨 T ∧
    (analytic_sequence_of_auxiliary_hypotheses 𝔩 T ⊆ analytic_sequence_of_auxiliary_hypotheses 𝔨 T ↔ dyadic_quadratic_valuation_bound 𝔩 T ≤ dyadic_quadratic_valuation_bound (𝔩 ⊓ 𝔨) T) ∧ (𝔨 ≤ 𝔩.normalizer → lie_subspace_compatible (𝔩 ⊔ 𝔨) T ∧
      dyadic_quadratic_valuation_bound (𝔩 ⊔ 𝔨) T + dyadic_quadratic_valuation_bound (𝔩 ⊓ 𝔨) T = dyadic_quadratic_valuation_bound 𝔩 T + dyadic_quadratic_valuation_bound 𝔨 T)) ∧
  (∀ S : IteratedIdealBounds r ℚ, idempotent_glue_mul g (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio S)) ∈ eval_eq_sum_of_degree_cover 𝔩 T → bounded_aeval_of_common_denominator 0 0 0 S ∈ 𝔩)
def annihilator_continuity_condition : Prop := ∀ g r (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (β : (κ → ℂ) → WittCoordinateLift (g + r))
  (𝒳 : Set (Set (WittCoordinateLift (g + r)))), IsOpen D → IsConnected D → (∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) D) →
    𝒳.Countable → (∀ X ∈ 𝒳, ∃ 𝔩 T, lie_subspace_compatible 𝔩 T ∧ X = analytic_sequence_of_auxiliary_hypotheses 𝔩 T) → β '' D ⊆ theta_coordinate_value_pow_four_transform g r →
    (∃ w ∈ D, ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) → ∃ X ∈ 𝒳, β '' D ⊆ X
def analytic_continuation_condition_4 : Prop := ∀ g₁ r₁ g r, (∀ (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)),
    (polynomial_sum_bound s T ∈ theta_coordinate_value_pow_four_transform _ _ ↔ s ∈ theta_coordinate_value_pow_four_transform g₁ r₁ ∧ T ∈ theta_coordinate_value_pow_four_transform g r) ∧ (∀ c, period_matrix_bound_3 c s → period_matrix_bound_3 c T → period_matrix_bound_3 c (polynomial_sum_bound s T)) ∧
    (polynomial_sum_bound s T ∈ theta_coordinate_value_pow_four_transform _ _ → transfer_invariant_valuation_predicate (polynomial_sum_bound s T) = sum_root_multiplicity_eq_degree (transfer_invariant_valuation_predicate s) (transfer_invariant_valuation_predicate T))) ∧
  (∀ (γ₁ : GermExpressionBound (g₁ + r₁)) (γ : GermExpressionBound (g + r)), laurent_series_compatible γ₁ → laurent_series_compatible γ → ∃ δ, laurent_series_compatible δ ∧ δ.1 = sum_root_multiplicity_eq_degree γ₁.1 γ.1 ∧
    ∀ s ∈ theta_coordinate_value_pow_four_transform g₁ r₁, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, arithmeticAction_1 δ.1 (polynomial_sum_bound s T) = polynomial_sum_bound (arithmeticAction_1 γ₁.1 s) (arithmeticAction_1 γ.1 T)) ∧
  (∀ 𝔥 (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)), SmallRangeSequence 𝔥 (polynomial_sum_bound s T) → ∃ 𝔨, lie_subspace_compatible 𝔨 T ∧
    analytic_sequence_of_auxiliary_hypotheses 𝔨 T = {T' | SmallRangeSequence 𝔥 (polynomial_sum_bound s T')} ∧ ∀ Δ, Δ ∈ eval_eq_sum_of_degree_cover 𝔨 T ↔ polynomial_sum_bound 0 Δ ∈ eval_eq_sum_of_degree_cover 𝔥 (polynomial_sum_bound s T)) ∧
  ∀ 𝔮 𝔟 h_arg_4013 : Lie (g + r), (∀ A ∈ 𝔮, rational_block_condition A) → 𝔟 ≤ 𝔮 → 𝔮 ≤ 𝔟.normalizer → h_arg_4013 ≤ 𝔮 → ∃ 𝔥 : Lie ((g + g) + (r + r)),
    ∀ X, SmallRangeSequence 𝔥 X ↔ ∃ T T', X = polynomial_sum_bound T T' ∧ SmallRangeSequence 𝔮 T ∧ SmallRangeSequence h_arg_4013 T' ∧ T' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 T
def annihilator_analytic_continuation : Prop := ∀ g r r' (D : Matrix (Fin r) (Fin r') ℚ), (∀ T ∈ theta_coordinate_value_pow_four_transform g r, pull D T ∈ theta_coordinate_value_pow_four_transform g r' ∧
    subobject_of_weighted_submodule (pull D T) = exi_101 D (subobject_of_weighted_submodule T) ∧ adjoint_conjugate_bracket_coordinates (pull D T) = adjoint_conjugate_bracket_coordinates T * exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D) ∧
    (pull D T).submatrix (Fin.natAdd g) (Fin.natAdd g) =
      (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D))ᵀ * T.submatrix (Fin.natAdd g) (Fin.natAdd g) * exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D) ∧
    ∀ 𝔩, lie_subspace_compatible 𝔩 T → lie_subspace_compatible (exi_101 D 𝔩) (pull D T) ∧ pull D '' analytic_sequence_of_auxiliary_hypotheses 𝔩 T = analytic_sequence_of_auxiliary_hypotheses (exi_101 D 𝔩) (pull D T) ∧
      ∀ 𝔢 : Sub r, bounded_doubled_coordinates g 𝔢 ≤ 𝔩 → (∀ S ∈ 𝔢, Dᵀ * S * D = 0) →
        dyadic_quadratic_valuation_bound (exi_101 D 𝔩) (pull D T) + Module.finrank ℚ 𝔢 ≤ dyadic_quadratic_valuation_bound 𝔩 T) ∧
  ∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, rational_block_condition A) → ∀ A, A ∈ exi_101 D 𝔩 ↔ ∃ c a v S, bounded_aeval_of_common_denominator c a v S ∈ 𝔩 ∧ A = bounded_aeval_of_common_denominator c a (v * D) (Dᵀ * S * D)

def annihilator_continuity_condition_1 : Prop := ∀ (κ : Type) [Fintype κ], ∃ e : ℕ, ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def differential_function_space : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ (𝔩 : Lie (g + r)) T N, period_matrix_bound_3 c T → lie_subspace_compatible 𝔩 T → PolynomialExpressionBound 𝔩 N →
  ∃ (q : ℕ) (v₀ : is_projective_tensor_power g r ℤ) (s₀ : IteratedIdealBounds r ℤ) (h_arg_6425 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) h_arg_6425 𝔩 ∧ quotient_curve_label g r ∈ h_arg_6425.normalizer ∧
    (SmallRangeSequence 𝔩 T → quotient_curve_label g r ∈ h_arg_6425) ∧ finite_index_span_condition (ad_sq_sub_two_i_smul_ad_eq_zero h_arg_6425).toSubmodule ((N + 2) ^ e) ∧ finite_index_span_condition (analytic_composition_bound h_arg_6425) ((N + 2) ^ e) ∧
    finite_index_span_condition (ana_101 h_arg_6425) ((N + 2) ^ e)
def matrix_coordinate_polynomial : Prop := ∀ g r, (∀ 𝔩 : Lie (g + r), ∃ N, PolynomialExpressionBound 𝔩 N) ∧
  (∀ (c : ℝ) N, 0 < c → ∃ 𝒩 : Set (Lie (g + r)), 𝒩.Finite ∧ ∀ 𝔩 T, period_matrix_bound_3 c T → PolynomialExpressionBound 𝔩 N →
    (SmallRangeSequence 𝔩 T → 𝔩 ∈ 𝒩) ∧ (lie_subspace_compatible 𝔩 T → ∃ h_arg_6425 ∈ 𝒩, h_arg_6425 ≤ 𝔩 ∧ lie_subspace_compatible h_arg_6425 T ∧ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 T = analytic_sequence_of_auxiliary_hypotheses 𝔩 T ∧ ∀ 𝔲, bounded_doubled_coordinates g 𝔲 ≤ 𝔩 → bounded_doubled_coordinates g 𝔲 ≤ h_arg_6425)) ∧
  ∀ (Γ : Subgroup (GermExpressionBound (g + r))) 𝔥 T, (∀ γ ∈ Γ, laurent_series_compatible γ) → SmallRangeSequence 𝔥 T →
    ∀ T' ∈ theta_coordinate_value_pow_four_transform g r, T' ∈ closure (mem_of_iterate_smul_relation Γ (analytic_sequence_of_auxiliary_hypotheses 𝔥 T)) → T' ∈ mem_of_iterate_smul_relation Γ (analytic_sequence_of_auxiliary_hypotheses 𝔥 T)
def adjoint_relation_of_local_coordinates : Prop := ∀ g (𝔫 : Lie g), ∃ t ∈ 𝔫, ∀ τ, SiegelGeometry.lie_subspace_compatible 𝔫 τ → ∃ τ' ∈ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔫 τ, complex_of_rooted_direction_system τ' * toR t = toR t * complex_of_rooted_direction_system τ' ∧
  ∀ A ∈ 𝔫, A * t = t * A → complex_of_rooted_direction_system τ' * toR A = toR A * complex_of_rooted_direction_system τ'
def annihilator_analytic_continuation_condition : Prop := ∀ g r (𝔮 𝔟 h_arg_4013 : Lie (g + r)) (𝔲 admissible_subobject : Sub r) a a', LieSubalgebraReduction 𝔮 𝔟 h_arg_4013 admissible_subobject → bounded_doubled_coordinates g 𝔲 ≤ 𝔟 → SmallRangeSequence 𝔮 a →
  a' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 a → SmallRangeSequence h_arg_4013 a' →
    dyadic_quadratic_valuation_bound (witt_lie_lift admissible_subobject a') a' + dyadic_quadratic_valuation_bound (𝔟 ⊓ witt_lie_lift 𝔲 a) a = dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 a) a + Module.finrank ℚ admissible_subobject ∧
    dyadic_quadratic_valuation_bound h_arg_4013 a' + dyadic_quadratic_valuation_bound 𝔟 a = dyadic_quadratic_valuation_bound 𝔮 a + Module.finrank ℚ admissible_subobject ∧ analytic_sequence_of_auxiliary_hypotheses 𝔟 a ∩ analytic_sequence_of_auxiliary_hypotheses h_arg_4013 a' = analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g admissible_subobject) a'
end is_admissible_matrix
