import P.ExistsIntegralAdjointSeparator_M06254

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.B
open Matrix Complex SiegelGeometry

variable {g r M : ℕ}

structure BlockMatrixModel : Prop where
  exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions
  a2 : binary_lie_comparison_property
  inv_seven_mem_valuation_subring : LieComparisonWitness
  m1 : block_coordinate_linearity_and_recovery
  dot_product_singleton_words : matrix_translation_half_bound
  ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound
  number_field_polynomial_data_2 : upper_half_plane_action_laws
  hf : analytic_continuation_hypothesis_1
  evr_100 : vector_submodule_of_matrix
  law : padic_complex_absolute_value_hypothesis

theorem homogeneous_elimination_refl {κ : Type} (x : κ → ℂ) : HomogeneousEliminationData x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem polarization_symm {κ : Type} {x y : κ → ℂ} (h : HomogeneousEliminationData x y) : HomogeneousEliminationData y x :=
  let ⟨s, hs, e⟩ := h; ⟨s⁻¹, inv_ne_zero hs, by rw [e, inv_smul_smul₀ hs]⟩
theorem div_eq_of_homogeneous_elimination_1 {κ : Type} {x y z : κ → ℂ} (h : HomogeneousEliminationData x y) (h' : HomogeneousEliminationData y z) : HomogeneousEliminationData x z :=
  let ⟨s, hs, e⟩ := h; let ⟨t, ht, e'⟩ := h'; ⟨t * s, mul_ne_zero ht hs, by rw [e', e, smul_smul]⟩
theorem ex_pow_eq_imaginary_unit (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [ex, ex, ← exp_nat_mul]; congr 1; ring

def local_congruence_of_intertwining (o : analytic_index_space r) : Fin r → ℝ := projective_line_zero_count (mem_zero_locus_iff o)
def period_lattice_transform (S : WittCoordinateLift r) (o : analytic_index_space r) : ℂ := siegel_lattice_integrality (local_congruence_of_intertwining o) ⬝ᵥ S *ᵥ siegel_lattice_integrality (local_congruence_of_intertwining o)
def coefficient_bound_of_algebraic_independence (j : Fin r) : analytic_index_space r := some ⟨(j, j), le_rfl⟩

theorem coordinate_eval_formula {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (o : analytic_index_space r) (c : FiniteRelationWitnesses g M) :
    co M T (o, c) = exi_113 M (local_component_lifting T) (elliptic_quotient_parameter T *ᵥ local_congruence_of_intertwining o) c * ex (period_lattice_transform (is_semisimple_ad_of_commuting T) o / 2) := by
  rw [coefficient_eq_mul_exp hT, reduction_coordinates_eq]; rfl

theorem coordinate_image_eq_single (j : Fin r) : local_congruence_of_intertwining (coefficient_bound_of_algebraic_independence j) = Pi.single j 1 := by
  funext k; simp [local_congruence_of_intertwining, projective_line_zero_count, mem_zero_locus_iff, coefficient_bound_of_algebraic_independence, Pi.single_apply]

theorem coordinate_transform_single (j : Fin r) : siegel_lattice_integrality (local_congruence_of_intertwining (coefficient_bound_of_algebraic_independence j)) = Pi.single j 1 := by
  funext k; simp [siegel_lattice_integrality, coordinate_image_eq_single, Pi.single_apply, apply_ite]

theorem period_lattice_transform_add (S S' : WittCoordinateLift r) (o : analytic_index_space r) : period_lattice_transform (S + S') o = period_lattice_transform S o + period_lattice_transform S' o := by
  rw [period_lattice_transform, add_mulVec, dotProduct_add]; rfl

theorem complex_quadratic_form_cast (A : IteratedIdealBounds r ℝ) (o : analytic_index_space r) : period_lattice_transform (exists_nonzero_twisted_power_sum A) o = ((local_congruence_of_intertwining o ⬝ᵥ A *ᵥ local_congruence_of_intertwining o : ℝ) : ℂ) := by
  rw [minor_dot_product, lift_mul_vec]; rfl

theorem regular_away_from_pole_criterion {D : WittCoordinateLift r} (hD : D.IsSymm) (i j : Fin r) :
    D i j = period_lattice_transform D (coefficient_bound_of_algebraic_independence i) ∨ ∃ o, 2 * D i j = period_lattice_transform D o - period_lattice_transform D (coefficient_bound_of_algebraic_independence i) - period_lattice_transform D (coefficient_bound_of_algebraic_independence j) := by
  have h0 : ∀ i, period_lattice_transform D (coefficient_bound_of_algebraic_independence i) = D i i := fun i => by simp [period_lattice_transform, coordinate_transform_single]
  have h1 : ∀ i j (h : i < j), period_lattice_transform D (some ⟨(i, j), h.le⟩) = D i i + D i j + (D j i + D j j) := fun i j h => by
    have : siegel_lattice_integrality (local_congruence_of_intertwining (some ⟨(i, j), h.le⟩)) = Pi.single i 1 + Pi.single j 1 := by
      funext k
      by_cases a : k = i
      · simp [siegel_lattice_integrality, local_congruence_of_intertwining, projective_line_zero_count, mem_zero_locus_iff, a, h.ne]
      · by_cases b : k = j
        · simp [siegel_lattice_integrality, local_congruence_of_intertwining, projective_line_zero_count, mem_zero_locus_iff, b, h.ne']
        · simp [siegel_lattice_integrality, local_congruence_of_intertwining, projective_line_zero_count, mem_zero_locus_iff, a, b]
    simp [period_lattice_transform, this, mulVec_add, add_dotProduct]
    ring
  rcases lt_trichotomy i j with h | rfl | h
  · exact .inr ⟨_, by rw [h1 i j h, h0, h0, hD.apply i j]; ring⟩
  · exact .inl (h0 i).symm
  · exact .inr ⟨_, by rw [h1 j i h, h0, h0, hD.apply i j]; ring⟩

theorem mixed_block_entry (γ : upper_half_plane_relation g ℚ) (b : is_projective_tensor_power g r ℚ) (c : IteratedIdealBounds r ℚ) (i : power_series_order_ideal g) (j : Fin r) :
    rel_index_bound_and_finite_cover γ b c (spe_100 g r (.inl i)) (spe_100 g r (.inr (.inr j))) = b i j := by simp [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul]

theorem symplectic_block_entry (γ : upper_half_plane_relation g ℚ) (b : is_projective_tensor_power g r ℚ) (c : IteratedIdealBounds r ℚ) (i j : Fin r) :
    rel_index_bound_and_finite_cover γ b c (spe_100 g r (.inr (.inl i))) (spe_100 g r (.inr (.inr j))) = c i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j := by
  simp [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul]

namespace BlockMatrixModel
variable (X : BlockMatrixModel) {γ δ : GermExpressionBound (g + r)} {γ₀ : GermExpressionBound g} {b : is_projective_tensor_power g r ℤ} {c : IteratedIdealBounds r ℚ} {T : WittCoordinateLift (g + r)}
include X

theorem laurent_series_compatible_one : laurent_series_compatible (1 : GermExpressionBound (g + r)) := let ⟨P, h⟩ := (X.dot_product_singleton_words g r).2.1; (h _).1 P.one_mem
theorem germ_condition_mul (h1 : laurent_series_compatible γ) (h2 : laurent_series_compatible δ) : laurent_series_compatible (γ * δ) :=
  let ⟨P, h⟩ := (X.dot_product_singleton_words g r).2.1; (h _).1 (P.mul_mem ((h _).2 h1) ((h _).2 h2))
theorem admissible_inv (h1 : laurent_series_compatible γ) : laurent_series_compatible γ⁻¹ := let ⟨P, h⟩ := (X.dot_product_singleton_words g r).2.1; (h _).1 (P.inv_mem ((h _).2 h1))

theorem matrix_action_mem_of_maps_le (h : laurent_series_compatible γ) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : arithmeticAction_1 γ.1 T ∈ theta_coordinate_value_pow_four_transform g r := by
  rw [(X.exists_square_decomposition_of_quartic _).1]; exact ((X.number_field_polynomial_data_2 g r T hT).2.2.2 _ ((X.dot_product_singleton_words g r).2.2.1 γ h).1).1

theorem matrix_mul_action_eq_comp_apply (h : laurent_series_compatible γ) (h' : laurent_series_compatible δ) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : arithmeticAction_1 (γ * δ).1 T = arithmeticAction_1 γ.1 (arithmeticAction_1 δ.1 T) := by
  have e : exists_derivation_over_algebraic_extension (γ * δ).1 = exists_derivation_over_algebraic_extension γ.1 * exists_derivation_over_algebraic_extension δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [(X.exists_square_decomposition_of_quartic _).1, (X.exists_square_decomposition_of_quartic _).1, (X.exists_square_decomposition_of_quartic _).1, e]
  exact ((X.number_field_polynomial_data_2 g r T hT).2.2.2 _ ((X.dot_product_singleton_words g r).2.2.1 δ h').1).2.2 _ ((X.dot_product_singleton_words g r).2.2.1 γ h).1

theorem one_matrix_action (T : WittCoordinateLift (g + r)) : arithmeticAction_1 (1 : GermExpressionBound (g + r)).1 T = T := by
  have e : exists_derivation_over_algebraic_extension (1 : GermExpressionBound (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [(X.exists_square_decomposition_of_quartic _).1, e]; exact ((X.exists_square_decomposition_of_quartic _).2.2.1 T).1

theorem arithmetic_action_mem_siegel (γ₀ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : arithmeticAction_1 γ₀.1 τ ∈ exi_130 g := by
  rw [(X.exists_square_decomposition_of_quartic _).1]; exact (((X.exists_square_decomposition_of_quartic g).2.2.2 _ ((X.exists_square_decomposition_of_quartic g).2.1 γ₀).1).2 τ hτ).1

theorem is_symm_of_cover (h : laurent_series_compatible γ) (e : exists_derivation_over_algebraic_extension γ.1 = rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension γ₀.1) (b.map Int.cast) c) : c.IsSymm := by
  obtain ⟨γ', -, b', c', hc, e'⟩ := (((X.dot_product_singleton_words g r).1 ℚ).1 _).1 ((X.dot_product_singleton_words g r).2.2.1 γ h).1
  rw [e] at e'
  obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j =>
    (mixed_block_entry (exists_derivation_over_algebraic_extension γ₀.1) _ c i j).symm.trans (by rw [e', mixed_block_entry])
  obtain rfl : c = c' := Matrix.ext fun i j => sub_left_injective
    ((symplectic_block_entry (exists_derivation_over_algebraic_extension γ₀.1) (b.map Int.cast) c i j).symm.trans (by rw [e', symplectic_block_entry]))
  exact hc

theorem arithmetic_action_block_formula (h : laurent_series_compatible γ) (e : exists_derivation_over_algebraic_extension γ.1 = rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension γ₀.1) (b.map Int.cast) c) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    arithmeticAction_1 γ.1 T = field_range_le_of_ratios_generate (arithmeticAction_1 γ₀.1 (local_component_lifting T)) (toR (exists_derivation_over_algebraic_extension γ₀.1) * elliptic_quotient_parameter T + exists_positive_trace_ratio (b.map Int.cast))
      (is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio (b.map Int.cast)) (toR (exists_derivation_over_algebraic_extension γ₀.1) * elliptic_quotient_parameter T))) := by
  obtain ⟨a1, a2, -⟩ := (X.ad_cube_apply_eq_ad_apply g r).1 T hT
  have := ((X.ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting T) hT.2 (elliptic_quotient_parameter T) _ a2).2.2.2.2 _ ((X.exists_square_decomposition_of_quartic g).2.1 γ₀).1 (b.map Int.cast) c (X.is_symm_of_cover h e)
  rwa [a1, ← e, ← (X.exists_square_decomposition_of_quartic _).1, ← (X.exists_square_decomposition_of_quartic _).1] at this

theorem arithmetic_action_coordinates_1 (h : laurent_series_compatible γ) (e : exists_derivation_over_algebraic_extension γ.1 = rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension γ₀.1) (b.map Int.cast) c) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    local_component_lifting (arithmeticAction_1 γ.1 T) = arithmeticAction_1 γ₀.1 (local_component_lifting T) ∧ elliptic_quotient_parameter (arithmeticAction_1 γ.1 T) = toR (exists_derivation_over_algebraic_extension γ₀.1) * elliptic_quotient_parameter T + exists_positive_trace_ratio (b.map Int.cast) ∧
      is_semisimple_ad_of_commuting (arithmeticAction_1 γ.1 T) = is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio (b.map Int.cast)) (toR (exists_derivation_over_algebraic_extension γ₀.1) * elliptic_quotient_parameter T)) := by
  obtain ⟨-, blm_100, def_100, par_102, -⟩ := (X.ad_cube_apply_eq_ad_apply g r).2.1 _ (X.arithmetic_action_mem_siegel γ₀ (τ := local_component_lifting T) hT.2)
    (toR (exists_derivation_over_algebraic_extension γ₀.1) * elliptic_quotient_parameter T + exists_positive_trace_ratio (b.map Int.cast))
    (is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio (b.map Int.cast)) (toR (exists_derivation_over_algebraic_extension γ₀.1) * elliptic_quotient_parameter T)))
    (((X.ad_cube_apply_eq_ad_apply g r).1 T hT).2.1.add (IsSymm.map (((X.is_symm_of_cover h e).map _).add
      (((X.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _)) ofReal))
  rw [X.arithmetic_action_block_formula h e hT]
  exact ⟨blm_100, def_100, par_102⟩

theorem quadratic_phase_expansion (h : laurent_series_compatible γ) (e : exists_derivation_over_algebraic_extension γ.1 = rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension γ₀.1) (b.map Int.cast) c) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (o : analytic_index_space r)
    (k : FiniteRelationWitnesses g M) : co M (arithmeticAction_1 γ.1 T) (o, k) =
      ex (root_weight_of_positive_form (b *ᵥ mem_zero_locus_iff o) / 2 + (smul_aeval_mem_of_integral (b *ᵥ mem_zero_locus_iff o) (reindex_sigma_of_admissible k) : ℂ) / M + period_lattice_transform (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c)) o / 2) *
        exi_113 M (arithmeticAction_1 γ₀.1 (local_component_lifting T)) (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ elliptic_quotient_parameter T *ᵥ local_congruence_of_intertwining o) k * ex (period_lattice_transform (is_semisimple_ad_of_commuting T) o / 2) := by
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := X.arithmetic_action_coordinates_1 h e hT
  have e1 : exists_positive_trace_ratio (b.map Int.cast) *ᵥ local_congruence_of_intertwining o = projective_line_zero_count (b *ᵥ mem_zero_locus_iff o) := (projective_map_mul_vec _ _).symm
  rw [coordinate_eval_formula (X.matrix_action_mem_of_maps_le h hT), p1, p2, projection_eq_of_bracket_eq_zero, add_mulVec, e1, ← mulVec_mulVec, theta_translation_formula, period_lattice_transform_add, complex_quadratic_form_cast, complex_quadratic_form_cast, add_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, symplectic_quadratic_identity, e1, ← mulVec_mulVec, ← exists_integral_adjoint_separator, mul_right_comm, ← determinant_product_equations_add,
    mul_right_comm, ← determinant_product_equations_add, smul_eq_mul]
  congr 2
  push_cast; ring

theorem exists_scalar_theta_transform (hM : 0 < M) (h2 : 2 ∣ M) (h : laurent_series_compatible γ) : ∃ (π : FiniteRelationWitnesses g M ≃ FiniteRelationWitnesses g M) (n : is_admissible_complex_matrix g r M → ℤ),
    ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∃ s : ℂ, s ≠ 0 ∧ ∀ k, co M (arithmeticAction_1 γ.1 T) (k.1, π k.2) = s * ex (n k / (4 * M)) * co M T k := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (X.dot_product_singleton_words g r).2.2.1 γ h
  obtain ⟨π, n, H⟩ := period_action_permutation X.law hM h2 γ₀
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨π, fun k => n k.2 + 2 * M * root_weight_of_positive_form (b *ᵥ mem_zero_locus_iff k.1) + 4 * smul_aeval_mem_of_integral (b *ᵥ mem_zero_locus_iff k.1) (reindex_sigma_of_admissible (π k.2)) +
    M * (mem_zero_locus_iff k.1 ⬝ᵥ c *ᵥ mem_zero_locus_iff k.1), fun T hT => ?_⟩
  obtain ⟨s, hs, H⟩ := H (local_component_lifting T) hT.2
  refine ⟨s, hs, fun ⟨o, k⟩ => ?_⟩
  have e1 : period_lattice_transform (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio ((2 : ℚ)⁻¹ • c.map Int.cast))) o = 2⁻¹ * ((mem_zero_locus_iff o ⬝ᵥ c *ᵥ mem_zero_locus_iff o : ℤ) : ℂ) := by
    simp only [period_lattice_transform, siegel_lattice_integrality, local_congruence_of_intertwining, projective_line_zero_count, exists_nonzero_twisted_power_sum, exists_positive_trace_ratio, dotProduct, mulVec, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have shifted_commutator_sandwich_eq_zero : ∀ a b c f h : ℂ, a + b = c → ex a * (s * ex b * f) * h = s * ex c * (f * h) := fun a b c f h e => by
    rw [← e, determinant_product_equations_add]; ring
  rw [X.quadratic_phase_expansion h e hT, H, coordinate_eval_formula hT, e1]
  refine shifted_commutator_sandwich_eq_zero _ _ _ _ _ ?_
  push_cast; field_simp; ring

theorem arithmetic_action_compatibility (hM : 0 < M) (h2 : 2 ∣ M) (h : laurent_series_compatible γ) {T' : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (hT' : T' ∈ theta_coordinate_value_pow_four_transform g r)
    (hp : HomogeneousEliminationData (co M T) (co M T')) : HomogeneousEliminationData (co M (arithmeticAction_1 γ.1 T)) (co M (arithmeticAction_1 γ.1 T')) := by
  obtain ⟨π, n, H⟩ := X.exists_scalar_theta_transform hM h2 h
  obtain ⟨s, hs, e⟩ := H T hT
  obtain ⟨s', hs', e'⟩ := H T' hT'
  obtain ⟨κ, hκ, prime_bound_of_valuation_reduction⟩ := hp
  refine ⟨s' * κ / s, div_ne_zero (mul_ne_zero hs' hκ) hs, funext fun ⟨o, k⟩ => ?_⟩
  obtain ⟨k, rfl⟩ := π.surjective k
  rw [Pi.smul_apply, e (o, k), e' (o, k), prime_bound_of_valuation_reduction, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

theorem homogeneous_theta_relation_of_action (γ : GermExpressionBound (g + r)) :
    γ ∈ iterated_ratio_analytic_criterion g r M ↔ laurent_series_compatible γ ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, HomogeneousEliminationData (co M T) (co M (arithmeticAction_1 γ.1 T)) := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem γ h => exact h
  | one => exact ⟨X.laurent_series_compatible_one, fun T _ => by rw [X.one_matrix_action]; exact homogeneous_elimination_refl _⟩
  | mul γ δ _ _ h h' => exact ⟨X.germ_condition_mul h.1 h'.1, fun T hT => by
      rw [X.matrix_mul_action_eq_comp_apply h.1 h'.1 hT]; exact div_eq_of_homogeneous_elimination_1 (h'.2 T hT) (h.2 _ (X.matrix_action_mem_of_maps_le h'.1 hT))⟩
  | inv γ _ h =>
    refine ⟨X.admissible_inv h.1, fun T hT => polarization_symm ?_⟩
    have := h.2 _ (X.matrix_action_mem_of_maps_le (X.admissible_inv h.1) hT)
    rwa [← X.matrix_mul_action_eq_comp_apply h.1 (X.admissible_inv h.1) hT, mul_inv_cancel, X.one_matrix_action] at this

theorem exists_compatible_coset_representative (hM : 0 < M) (h2 : 2 ∣ M) : ∃ G : Finset (GermExpressionBound (g + r)), ∀ γ, laurent_series_compatible γ →
    (∀ δ ∈ iterated_ratio_analytic_criterion g r M, γ * δ * γ⁻¹ ∈ iterated_ratio_analytic_criterion g r M) ∧ ∃ γ' ∈ G, laurent_series_compatible γ' ∧ γ'⁻¹ * γ ∈ iterated_ratio_analytic_criterion g r M := by
  classical
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  haveI : NeZero (4 * M) := ⟨by omega⟩
  haveI : Nonempty {γ : GermExpressionBound (g + r) // laurent_series_compatible γ} := ⟨⟨1, X.laurent_series_compatible_one⟩⟩
  choose π n H using fun γ : {γ : GermExpressionBound (g + r) // laurent_series_compatible γ} => X.exists_scalar_theta_transform (M := M) hM h2 γ.2
  let d : {γ : GermExpressionBound (g + r) // laurent_series_compatible γ} → (FiniteRelationWitnesses g M ≃ FiniteRelationWitnesses g M) × (is_admissible_complex_matrix g r M → ZMod (4 * M)) := fun γ => (π γ, fun k => n γ k)
  refine ⟨Finset.univ.image fun t => (Function.invFun d t).1, fun γ h => ⟨fun δ hδ => ?_, ?_⟩⟩
  · obtain ⟨h1, h3⟩ := (X.homogeneous_theta_relation_of_action δ).1 hδ
    have hi := X.admissible_inv h
    refine (X.homogeneous_theta_relation_of_action _).2 ⟨X.germ_condition_mul (X.germ_condition_mul h h1) hi, fun T hT => ?_⟩
    have hT' := X.matrix_action_mem_of_maps_le hi hT
    have := X.arithmetic_action_compatibility hM h2 h hT' (X.matrix_action_mem_of_maps_le h1 hT') (h3 _ hT')
    rwa [← X.matrix_mul_action_eq_comp_apply h hi hT, mul_inv_cancel, X.one_matrix_action, ← X.matrix_mul_action_eq_comp_apply h h1 hT',
      ← X.matrix_mul_action_eq_comp_apply (X.germ_condition_mul h h1) hi hT] at this
  · have e : d (Function.invFun d (d ⟨γ, h⟩)) = d ⟨γ, h⟩ := Function.invFun_eq ⟨_, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (d ⟨γ, h⟩)), ?_⟩
    generalize Function.invFun d (d ⟨γ, h⟩) = γ' at e
    have hi := X.admissible_inv γ'.2
    refine ⟨γ'.2, (X.homogeneous_theta_relation_of_action _).2 ⟨X.germ_condition_mul hi h, fun T hT => ?_⟩⟩
    obtain ⟨s, hs, eval_sum_smul_basis⟩ := H ⟨γ, h⟩ T hT
    obtain ⟨s', hs', es'⟩ := H γ' T hT
    have := X.arithmetic_action_compatibility hM h2 hi (X.matrix_action_mem_of_maps_le γ'.2 hT) (X.matrix_action_mem_of_maps_le h hT) ⟨s / s', div_ne_zero hs hs', funext fun ⟨o, k⟩ => by
      obtain ⟨k, rfl⟩ := (π γ').surjective k
      obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.snd e) (o, k))
      have e2 : ex (n ⟨γ, h⟩ (o, k) / (4 * M)) = ex (n γ' (o, k) / (4 * M)) := by
        rw [sub_eq_iff_eq_add.1 hq, ← one_mul (ex (n γ' (o, k) / _)), ← quadratic_exp_invariant_int_shift q, ← determinant_product_equations_add]
        congr 1
        push_cast; field_simp
      rw [Pi.smul_apply, es' (o, k), show π γ' = π ⟨γ, h⟩ from congrArg Prod.fst e, eval_sum_smul_basis (o, k), e2, smul_eq_mul]
      field_simp⟩
    rwa [← X.matrix_mul_action_eq_comp_apply hi γ'.2 hT, inv_mul_cancel, X.one_matrix_action, ← X.matrix_mul_action_eq_comp_apply hi h hT] at this

theorem mono {c₀ : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hG : Num_100 g M c₀ 𝒯) : ∃ e : ℕ, 0 < e ∧ ∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ →
    ∃ (π : analytic_index_space r → FiniteRelationWitnesses g M ≃ FiniteRelationWitnesses g M) (ζ : is_admissible_complex_matrix g r M → ℂ), (∀ k, ζ k ^ e = 1) ∧ (∀ o, π o = π none) ∧
      ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∃ s : ℂ, s ^ (2 * e) = (den γ.1 T).det ^ e ∧
        ∀ k, co M (arithmeticAction_1 γ.1 T) (k.1, π k.1 k.2) = s * ζ k * co M T k := by
  classical
  have hM := hG.field_tower_polynomial_criterion.1
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hζ : ∀ n : ℤ, ex (n / (4 * M)) ^ (8 * M ^ 2) = 1 := fun n => by
    rw [ex_pow_eq_imaginary_unit, ← quadratic_exp_invariant_int_shift (2 * M * n)]
    congr 1
    push_cast; field_simp; ring
  refine ⟨8 * M ^ 2 * Fintype.card (Equiv.Perm (FiniteRelationWitnesses g M)), by positivity, fun γ h => ?_⟩
  obtain ⟨π, n, H⟩ := X.exists_scalar_theta_transform hM (dvd_trans ⟨2, rfl⟩ hG.field_tower_polynomial_criterion.2.1) h
  refine ⟨fun _ => π, _, fun k => by rw [pow_mul, hζ (n k), one_pow], fun _ => rfl, fun T hT => ?_⟩
  obtain ⟨s, -, eval_sum_smul_basis⟩ := H T hT
  refine ⟨s, ?_, eval_sum_smul_basis⟩
  obtain ⟨-, γ₀, b, c, e0, e⟩ := (X.dot_product_singleton_words g r).2.2.1 γ h
  obtain ⟨π', ζ', map_zeta_ratio_inv_action, -, H'⟩ := hG.base.mono γ₀
  obtain ⟨s', hs', es'⟩ := H' (local_component_lifting T) hT.2
  let ρ : Equiv.Perm (FiniteRelationWitnesses g M) := π.trans π'.symm
  have h1 : ∀ i, s' ^ (8 * M ^ 2) * number_field_evaluation_estimate M (local_component_lifting T) (ρ i) ^ (8 * M ^ 2) =
      s ^ (8 * M ^ 2) * number_field_evaluation_estimate M (local_component_lifting T) i ^ (8 * M ^ 2) := fun i => by
    have := eval_sum_smul_basis (none, i)
    rw [coeff_none_eq_eval (X.matrix_action_mem_of_maps_le h hT).1, coeff_none_eq_eval hT.1, (X.arithmetic_action_coordinates_1 h e hT).1, ← π'.apply_symm_apply (π i), es'] at this
    have := congrArg (· ^ (8 * M ^ 2)) this
    simp only [mul_pow, map_zeta_ratio_inv_action, hζ, mul_one] at this
    exact this
  have h2 : ∀ (j : ℕ) i, (s' ^ (8 * M ^ 2)) ^ j * number_field_evaluation_estimate M (local_component_lifting T) ((ρ ^ j) i) ^ (8 * M ^ 2) =
      (s ^ (8 * M ^ 2)) ^ j * number_field_evaluation_estimate M (local_component_lifting T) i ^ (8 * M ^ 2) := fun j i => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ' ρ, Equiv.Perm.mul_apply, pow_succ _ j, mul_assoc, h1, mul_left_comm, ih, pow_succ' _ j,
        mul_assoc]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.a2 g M 𝒯 hG.field_tower_polynomial_criterion).2.2.2.1 (local_component_lifting T) hT.2)
  have h3 := h2 (Fintype.card (Equiv.Perm (FiniteRelationWitnesses g M))) i
  rw [pow_card_eq_one, Equiv.Perm.one_apply] at h3
  rw [(X.ad_cube_apply_eq_ad_apply g r).2.2.1 γ h, ← e0, pow_mul _ (8 * M ^ 2), ← hs', mul_comm 2, pow_mul, pow_mul s,
    ← mul_right_cancel₀ (pow_ne_zero _ hi) h3, ← pow_mul, ← pow_mul, ← pow_mul]
  congr 1; ring

end BlockMatrixModel

end is_admissible_matrix.B
