import P.ExistsNonzeroMinorAndLargerVanish_M81994
import P.MemHomogeneousSystem_M78420

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.matrix_analytic_at.PeriodUniformization
open Matrix Complex finite_scale_index finite_scale_index.L
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift PlaceSpecialization complex_of_rooted_direction_system exi_130 coefficientNorm_1)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound rel_index_bound_and_finite_cover eval_sum_elim_eq_algebra_map_mul spe_100 exists_nonzero_twisted_power_sum low theta_coordinate_value_pow_four_transform is_semisimple_ad_of_commuting local_component_lifting elliptic_quotient_parameter field_range_le_of_ratios_generate block_coordinate_linearity_and_recovery matrix_translation_half_bound exists_action_period_matrix_bound upper_half_plane_action_laws is_projective_tensor_power IteratedIdealBounds)
variable {n g r : ℕ}

section
variable {γ X : upper_half_plane_relation g ℝ} (h : γ ∈ symplecticGroup (Fin g) ℝ)
include h
theorem ist_101 : γ * γ⁻¹ = 1 := mul_nonsing_inv _ (SymplecticGroup.symplectic_det h)
theorem ite_101 : γ⁻¹ * γ = 1 := nonsing_inv_mul _ (SymplecticGroup.symplectic_det h)
theorem analytic_growth_of_local_bounds {A B : upper_half_plane_relation g ℝ} (e : A * γ = B * γ) : A = B := by rw [← mul_one A, ← ist_101 h, ← mul_assoc, e, mul_assoc, ist_101 h, mul_one]
theorem ad_intertwine_mul_vec : γᵀ * J (Fin g) ℝ = J (Fin g) ℝ * γ⁻¹ := analytic_growth_of_local_bounds h (by rw [SymplecticGroup.mem_iff'.1 h, mul_assoc, ite_101 h, mul_one])
theorem symmetric_lift_of_box : J (Fin g) ℝ * γ = γ⁻¹ᵀ * J (Fin g) ℝ := by
  conv_rhs => rw [← SymplecticGroup.mem_iff'.1 h, ← mul_assoc, ← mul_assoc, ← transpose_mul, ist_101 h, transpose_one, one_mul]
theorem inv_mem_symplectic : γ⁻¹ ∈ symplecticGroup (Fin g) ℝ := SymplecticGroup.mem_iff'.2 (by rw [← symmetric_lift_of_box h, mul_assoc, ist_101 h, mul_one])
theorem place_specialization_conj (x : PlaceSpecialization X) : PlaceSpecialization (γ * X * γ⁻¹) := by
  rw [PlaceSpecialization] at x ⊢
  rw [transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) γ⁻¹ᵀ * x * γ⁻¹ + γ⁻¹ᵀ * Xᵀ * ad_intertwine_mul_vec h + symmetric_lift_of_box h * X * γ⁻¹
theorem tensor_power_pairing_invariant (p q : is_projective_tensor_power g r ℝ) : bilinear_operation_bound (γ * p) (γ * q) = bilinear_operation_bound p q := by
  have e : ∀ p q : is_projective_tensor_power g r ℝ, (γ * p)ᵀ * J (Fin g) ℝ * (γ * q) = pᵀ * J (Fin g) ℝ * q := fun p q => by
    rw [transpose_mul, Matrix.mul_assoc pᵀ, ad_intertwine_mul_vec h, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc γ⁻¹, ite_101 h, Matrix.one_mul,
      Matrix.mul_assoc]
  rw [bilinear_operation_bound, bilinear_operation_bound, e, e]
end
theorem symplectic_pairing_derivative {X : upper_half_plane_relation g ℝ} (x : PlaceSpecialization X) (p q : is_projective_tensor_power g r ℝ) : bilinear_operation_bound p (X * q) = -(qᵀ * (J (Fin g) ℝ * X) * p) - pᵀ * (J (Fin g) ℝ * X) * q := by
  rw [bilinear_operation_bound, transpose_mul, Matrix.mul_assoc qᵀ, eq_neg_of_add_eq_zero_left x]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
theorem pairing_neg_right (p q : is_projective_tensor_power g r ℝ) : bilinear_operation_bound p (-q) = -bilinear_operation_bound p q := by
  simp only [bilinear_operation_bound, transpose_neg, Matrix.mul_neg, Matrix.neg_mul]; abel
theorem exists_uniformization_lattice {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : ∃ γ ∈ symplecticGroup (Fin g) ℝ, complex_of_rooted_direction_system τ * γ = γ * J (Fin g) ℝ := by
  obtain ⟨P', P, -, i', e, -⟩ := exists_quadratic_lie_separator h.2 (T := 1) (by simp)
  have i := mul_eq_one_comm.1 i'
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have t' := mul_eq_one_comm.1 t
  have x : (τ.map re)ᵀ = τ.map re := h.1.map re
  have y : (τ.map im)⁻¹ = P' * P'ᵀ := inv_eq_left_inv (by rw [e, mul_assoc, ← mul_assoc P'ᵀ, t', one_mul, i'])
  refine ⟨fromBlocks Pᵀ (τ.map re * P') 0 P', SymplecticGroup.mem_iff.2 ?_, ?_⟩
  · simp [J, fromBlocks_transpose, fromBlocks_multiply, mul_assoc, ← mul_assoc Pᵀ, i', t, x]
  · rw [complex_of_rooted_direction_system, y, e]
    simp [J, fromBlocks_multiply, mul_assoc, add_mul, t', i]

theorem complexify_block_matrix (c : ℝ) (a : upper_half_plane_relation g ℝ) (v : is_projective_tensor_power g r ℝ) (S : IteratedIdealBounds r ℝ) : exists_nonzero_twisted_power_sum (bounded_aeval_of_common_denominator c a v S) = bounded_aeval_of_common_denominator (c : ℂ) (exists_nonzero_twisted_power_sum a) (exists_nonzero_twisted_power_sum v) (exists_nonzero_twisted_power_sum S) := by
  have e : ∀ i j, ((J (Fin g) ℝ i j : ℝ) : ℂ) = J (Fin g) ℂ i j := by rintro (i | i) (j | j) <;> simp [J, one_apply, apply_ite ofReal]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (spe_100 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (spe_100 g r).surjective j <;>
    simp [exists_nonzero_twisted_power_sum, bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul, mul_apply, e, one_apply, apply_ite ofReal]
def extend_upper_half_plane (X : upper_half_plane_relation g ℝ) (v : is_projective_tensor_power g r ℝ) (B : IteratedIdealBounds r ℝ) : upper_half_plane_relation (g + r) ℝ := bounded_aeval_of_common_denominator 0 X (-(X * v)) (-((2 : ℝ) • B) - (2 : ℝ)⁻¹ • bilinear_operation_bound v (X * v))
def block_upper_half_plane_matrix (v : is_projective_tensor_power g r ℝ) (A : IteratedIdealBounds r ℝ) : upper_half_plane_relation (g + r) ℝ := bounded_aeval_of_common_denominator 1 0 v ((2 : ℝ) • A)
def real_coordinates (μ : complex_coordinate_condition n ℂ) : complex_coordinate_condition n ℝ := fun i => -2 * (μ i).im
def hermitian_pairing_eq_twice_norm_sq (μ : complex_coordinate_condition n ℂ) : complex_coordinate_condition n ℝ := fun i => 2 * (μ i).re
theorem real_coordinates_mul_vec (a : transform_compatible n ℝ) (μ : complex_coordinate_condition n ℂ) : real_coordinates (a.map ofReal *ᵥ μ) = a *ᵥ real_coordinates μ := by
  ext i; simp [real_coordinates, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
theorem imag_coordinates_mul_vec (a : transform_compatible n ℝ) (μ : complex_coordinate_condition n ℂ) : hermitian_pairing_eq_twice_norm_sq (a.map ofReal *ᵥ μ) = a *ᵥ hermitian_pairing_eq_twice_norm_sq μ := by
  ext i; simp [hermitian_pairing_eq_twice_norm_sq, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
theorem span_products_eq_prod_span : PlaceSpecialization (0 : upper_half_plane_relation g ℝ) := by simp [PlaceSpecialization]

variable {ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ} {T : WittCoordinateLift (g + r)} {μ : complex_coordinate_condition n ℂ} {p : upper_half_plane_relation (g + r) ℝ} {a : transform_compatible n ℝ}
theorem block_upper_half_plane_eq (FreeGradedGenerators : block_coordinate_linearity_and_recovery) (analytic_index_list_1 : upper_half_plane_action_laws) : EtaleSolution ρ T μ ↔ T ∈ theta_coordinate_value_pow_four_transform g r ∧ exi_111 ρ ℝ (real_coordinates μ) = extend_upper_half_plane (complex_of_rooted_direction_system (local_component_lifting T)) (elliptic_quotient_parameter T) ((is_semisimple_ad_of_commuting T).map im) ∧
    exi_111 ρ ℝ (hermitian_pairing_eq_twice_norm_sq μ) = block_upper_half_plane_matrix (elliptic_quotient_parameter T) ((is_semisimple_ad_of_commuting T).map re) := and_congr_right fun h => by
  have k : ∀ x : complex_coordinate_condition n ℝ, exi_111 ρ ℂ (block_mem_lie_algebra_iff x) = exists_nonzero_twisted_power_sum (exi_111 ρ ℝ x) := fun x => by
    ext; simp [exi_111, exists_nonzero_twisted_power_sum, block_mem_lie_algebra_iff, Fintype.linearCombination_apply, Matrix.sum_apply]
  have e : (2 * I) • μ = block_mem_lie_algebra_iff (real_coordinates μ) + I • block_mem_lie_algebra_iff (hermitian_pairing_eq_twice_norm_sq μ) := funext fun i => Complex.ext (by simp [block_mem_lie_algebra_iff, real_coordinates, hermitian_pairing_eq_twice_norm_sq]) (by simp [block_mem_lie_algebra_iff, real_coordinates, hermitian_pairing_eq_twice_norm_sq])
  have f : is_admissible_matrix.transfer_invariant_valuation_predicate T = exists_nonzero_twisted_power_sum (extend_upper_half_plane (complex_of_rooted_direction_system (local_component_lifting T)) (elliptic_quotient_parameter T) ((is_semisimple_ad_of_commuting T).map im)) + I • exists_nonzero_twisted_power_sum (block_upper_half_plane_matrix (elliptic_quotient_parameter T) ((is_semisimple_ad_of_commuting T).map re)) := by
    rw [(analytic_index_list_1 g r T h).2.2.1, extend_upper_half_plane, block_upper_half_plane_matrix, complexify_block_matrix, complexify_block_matrix, ((FreeGradedGenerators g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
    generalize bilinear_operation_bound (elliptic_quotient_parameter T) (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T) = K
    generalize complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T = W
    congr 1
    · simp
    all_goals ext i j; refine Complex.ext ?_ ?_ <;> simp [exists_nonzero_twisted_power_sum]
  rw [f, ← map_smul, e, map_add, map_smul, k, k, eq_comm]
  simp [← Matrix.ext_iff, exists_nonzero_twisted_power_sum, Complex.ext_iff, forall_and]

theorem aeval_preserves_congruence (l : coefficientNorm_1) (FreeGradedGenerators : block_coordinate_linearity_and_recovery) (M2 : matrix_translation_half_bound) (lie_word_functional_list : exists_action_period_matrix_bound) (analytic_index_list_1 : upper_half_plane_action_laws) {γ : upper_half_plane_relation g ℝ} (s : γ ∈ symplecticGroup (Fin g) ℝ) {b : is_projective_tensor_power g r ℝ}
    {c : IteratedIdealBounds r ℝ} (cs : c.IsSymm) (A : period_map_absolute_value_bound ρ ℝ (rel_index_bound_and_finite_cover γ b c) a) (h : EtaleSolution ρ T μ) {τ : WittCoordinateLift g} (t : τ ∈ exi_130 g) (e : complex_of_rooted_direction_system τ = γ * complex_of_rooted_direction_system (local_component_lifting T) * γ⁻¹) :
    EtaleSolution ρ (field_range_le_of_ratios_generate τ (γ * elliptic_quotient_parameter T + b) (is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum (c + (2 : ℝ)⁻¹ • bilinear_operation_bound b (γ * elliptic_quotient_parameter T)))) (a.map ofReal *ᵥ μ) := by
  obtain ⟨m, x, y⟩ := (block_upper_half_plane_eq FreeGradedGenerators analytic_index_list_1).1 h
  obtain ⟨m', p1, p2, projection_eq_of_bracket_eq_zero, -⟩ := (lie_word_functional_list g r).2.1 τ t (γ * elliptic_quotient_parameter T + b) _ (((lie_word_functional_list g r).1 T m).2.1.add
    ((cs.add (((FreeGradedGenerators g r).1 ℝ 0 0 0 0 0 b (γ * elliptic_quotient_parameter T) 0 0).2.2.2.1.smul (2 : ℝ)⁻¹)).map ofReal))
  have k := (((M2 g r).1 ℝ).2.2 γ s b c).2.2
  have w : γ * (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T) = complex_of_rooted_direction_system τ * (γ * elliptic_quotient_parameter T) := by
    rw [e, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc γ⁻¹, ite_101 s, Matrix.one_mul]
  refine (block_upper_half_plane_eq FreeGradedGenerators analytic_index_list_1).2 ⟨m', analytic_growth_of_local_bounds A.1 ?_, analytic_growth_of_local_bounds A.1 ?_⟩
  · erw [p1, p2, projection_eq_of_bracket_eq_zero]
    rw [real_coordinates_mul_vec, A.2.2, x, extend_upper_half_plane, k _ _ _ _ ((l g).1 (local_component_lifting T) m.2).2.1, extend_upper_half_plane, ← e, ← tensor_power_pairing_invariant s (elliptic_quotient_parameter T), Matrix.mul_neg, w, pairing_neg_right]
    congr 2
    · rw [Matrix.mul_add]; module
    · rw [show (is_semisimple_ad_of_commuting T + (c + (2 : ℝ)⁻¹ • bilinear_operation_bound b (γ * elliptic_quotient_parameter T)).map ofReal).map im = (is_semisimple_ad_of_commuting T).map im from by ext; simp [-ofReal_add]]
      simp only [symplectic_pairing_derivative ((l g).1 _ t).2.1]
      simp only [transpose_add, Matrix.add_mul, Matrix.mul_add]
      module
  · erw [p2, projection_eq_of_bracket_eq_zero]
    rw [imag_coordinates_mul_vec, A.2.2, y, block_upper_half_plane_matrix, k _ _ _ _ span_products_eq_prod_span, block_upper_half_plane_matrix]
    congr 2
    · simp
    · simp
    · rw [show (is_semisimple_ad_of_commuting T + (c + (2 : ℝ)⁻¹ • bilinear_operation_bound b (γ * elliptic_quotient_parameter T)).map ofReal).map re = (is_semisimple_ad_of_commuting T).map re + (c + (2 : ℝ)⁻¹ • bilinear_operation_bound b (γ * elliptic_quotient_parameter T)) from by
        ext; simp [-ofReal_add], show bilinear_operation_bound b (γ * 0 * γ⁻¹ * b) = 0 by simp [bilinear_operation_bound]]
      module

theorem siegel_specialization_of_analytic_data (l : coefficientNorm_1) (FreeGradedGenerators : block_coordinate_linearity_and_recovery) (M2 : matrix_translation_half_bound) (lie_word_functional_list : exists_action_period_matrix_bound) (analytic_index_list_1 : upper_half_plane_action_laws)
    (ce : ∀ g (X : upper_half_plane_relation g ℝ), X * X = -1 → (-(J (Fin g) ℝ * X)).PosDef → ∃ τ ∈ exi_130 g, complex_of_rooted_direction_system τ = X) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (homogeneous_system_of_integral_extension : etale_solution_specialization_lift) : even_theta_relations_condition_3 := by
  intro n g r 𝔲 D ρ T₀ μ₀ P h₀
  obtain ⟨inj, mem_adjoin_iff_exists_preimage, exists_integral_commutator_expansion, -, -, g2⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep n g r 𝔲 D ρ P ℝ
  have mollify_support_and_fderiv := (homogeneous_system_of_integral_extension n g r 𝔲 D ρ T₀ μ₀ P h₀).2
  have keep : ∀ p a, period_map_absolute_value_bound ρ ℝ p a → ∀ μ ∈ prime_quotient_substitution_relations D μ₀, a.map ofReal *ᵥ μ ∈ prime_quotient_substitution_relations D μ₀ := fun p a A μ m => by
    obtain ⟨γ, s, b, c, cs, rfl⟩ := (((M2 g r).1 ℝ).1 p).1 ⟨A.1, A.2.1⟩
    obtain ⟨T, h⟩ := (mollify_support_and_fderiv μ).1 m
    obtain ⟨bracket_quadratic_form_le, -, definable_formula_exists_arrays, -⟩ := (l g).1 (local_component_lifting T) h.1.2
    obtain ⟨τ, t, e⟩ := ce g (γ * complex_of_rooted_direction_system (local_component_lifting T) * γ⁻¹) (by
      linear_combination (norm := noncomm_ring) γ * complex_of_rooted_direction_system (local_component_lifting T) * ite_101 s * complex_of_rooted_direction_system (local_component_lifting T) * γ⁻¹ + γ * bracket_quadratic_form_le * γ⁻¹ - ist_101 s) (by
      have := definable_formula_exists_arrays.conjTranspose_mul_mul_same (B := γ⁻¹) (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ (ite_101 s)))
      rwa [conjTranspose_eq_transpose_of_trivial, SiegelGeometry.finite_type_of_open_fiber_point, mul_neg, neg_mul, ← mul_assoc, ← symmetric_lift_of_box s, mul_assoc (J _ _), mul_assoc (J _ _)] at this)
    exact (mollify_support_and_fderiv _).2 ⟨_, aeval_preserves_congruence l FreeGradedGenerators M2 lie_word_functional_list analytic_index_list_1 s cs A h t e⟩
  have norm_kronecker_eq_mul : ∀ T μ, EtaleSolution ρ T μ → exi_111 ρ ℝ (ad D.L ℝ (hermitian_pairing_eq_twice_norm_sq μ) *ᵥ real_coordinates μ) = bounded_aeval_of_common_denominator 0 0 0 ((4 : ℝ) • (is_semisimple_ad_of_commuting T).map im) := fun T μ h => by
    obtain ⟨m, x, y⟩ := (block_upper_half_plane_eq FreeGradedGenerators analytic_index_list_1).1 h
    rw [exists_integral_commutator_expansion, x, y, extend_upper_half_plane, block_upper_half_plane_matrix, ((FreeGradedGenerators g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.2.2.2 span_products_eq_prod_span ((l g).1 (local_component_lifting T) m.2).2.1, pairing_neg_right]
    congr 1
    · simp
    · simp
    · module
  refine ⟨fun p a A => ?_, fun T μ h e => ?_, fun a A T μ T' h h' => ?_⟩
  · have u : IsUnit a := mulVec_injective_iff_isUnit.1 fun x y e => inj (by
      rw [← one_mul (exi_111 ρ ℝ x), ← ite_101 A.1, mul_assoc, ← A.2.2, show a *ᵥ x = a *ᵥ y from e, A.2.2, ← mul_assoc, ite_101 A.1, one_mul])
    have d := (isUnit_iff_isUnit_det a).1 u
    refine ⟨d.ne_zero, fun x => mulVec_injective (funext fun y => inj (analytic_growth_of_local_bounds A.1 ?_)), fun x m => inj (analytic_growth_of_local_bounds A.1 ?_),
      (Set.image_subset_iff.2 (keep p a A)).antisymm fun μ m => ⟨_, keep p⁻¹ a⁻¹ ⟨inv_mem_symplectic A.1, fun j => ?_, fun x => analytic_growth_of_local_bounds A.1 ?_⟩ μ m, ?_⟩⟩
    · rw [← mulVec_mulVec, ← mulVec_mulVec, A.2.2, exists_integral_commutator_expansion, exists_integral_commutator_expansion]
      linear_combination (norm := noncomm_ring) exi_111 ρ ℝ (a *ᵥ y) * A.2.2 x + A.2.2 y * exi_111 ρ ℝ x - exi_111 ρ ℝ (a *ᵥ x) * A.2.2 y - A.2.2 x * exi_111 ρ ℝ y
    · obtain ⟨S, e⟩ := (g2 x).1 m
      obtain ⟨γ, s, b, c, -, rfl⟩ := (((M2 g r).1 ℝ).1 p).1 ⟨A.1, A.2.1⟩
      rw [A.2.2, e, (((M2 g r).1 ℝ).2.2 γ s b c).2.2 _ _ _ _ span_products_eq_prod_span]
      simp [bilinear_operation_bound]
    · conv_lhs => rw [← A.2.1 j, mulVec_mulVec, ite_101 A.1, one_mulVec]
    · have := A.2.2 (a⁻¹ *ᵥ x)
      rw [mulVec_mulVec, mul_nonsing_inv a d, one_mulVec] at this
      rw [mul_assoc, ite_101 A.1, mul_one, mul_assoc, this, ← mul_assoc, ite_101 A.1, one_mul]
    · show ofRealHom.mapMatrix a *ᵥ ofRealHom.mapMatrix a⁻¹ *ᵥ μ = μ
      rw [mulVec_mulVec, ← map_mul, mul_nonsing_inv a d, map_one, one_mulVec]
  · obtain ⟨α, s, f⟩ := exists_uniformization_lattice (τ := local_component_lifting T) h.1.2
    obtain ⟨β, s', f'⟩ := exists_uniformization_lattice (τ := local_component_lifting T₀) h₀.1.2
    obtain ⟨γ, s, f⟩ : ∃ γ ∈ symplecticGroup (Fin g) ℝ, complex_of_rooted_direction_system (local_component_lifting T₀) = γ * complex_of_rooted_direction_system (local_component_lifting T) * γ⁻¹ :=
      have k := mul_mem s' (inv_mem_symplectic s)
      ⟨_, k, analytic_growth_of_local_bounds k (by
        rw [mul_assoc _ _ (β * α⁻¹), ite_101 k, mul_one, ← mul_assoc, f']
        exact analytic_growth_of_local_bounds s (by rw [mul_assoc, ite_101 s, mul_one, mul_assoc, f, mul_assoc, ← mul_assoc α⁻¹, ite_101 s, one_mul]))⟩
    have bs := fun p q : is_projective_tensor_power g r ℝ => ((FreeGradedGenerators g r).1 ℝ 0 0 0 0 0 p q 0 0).2.2.2.1
    obtain ⟨b, antilinear_part_eq⟩ : ∃ b, γ * elliptic_quotient_parameter T + b = elliptic_quotient_parameter T₀ := ⟨_, add_sub_cancel _ _⟩
    obtain ⟨c, cs, aeval_tower_eq_eval_map⟩ : ∃ c : IteratedIdealBounds r ℝ, c.IsSymm ∧ is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum (c + (2 : ℝ)⁻¹ • bilinear_operation_bound b (γ * elliptic_quotient_parameter T)) = is_semisimple_ad_of_commuting T₀ :=
      ⟨(is_semisimple_ad_of_commuting T₀ - is_semisimple_ad_of_commuting T).map re - _, ((((lie_word_functional_list g r).1 _ h₀.1).2.1.sub ((lie_word_functional_list g r).1 _ h.1).2.1).map re).sub ((bs _ _).smul _), by
        rw [sub_add_cancel]
        exact Matrix.ext fun i j => Complex.ext (by simp [exists_nonzero_twisted_power_sum]) (by simpa [exists_nonzero_twisted_power_sum] using congrFun₂ e i j)⟩
    have k : ∀ x, ∃ y, exi_111 ρ ℝ y * rel_index_bound_and_finite_cover γ b c = rel_index_bound_and_finite_cover γ b c * exi_111 ρ ℝ x := fun x => by
      obtain ⟨t, X, v, S, a, a', q⟩ := (mem_adjoin_iff_exists_preimage _).1 ⟨x, rfl⟩
      rw [q, (((M2 g r).1 ℝ).2.2 γ s b c).2.2 _ _ _ _ a]
      exact ((mem_adjoin_iff_exists_preimage _).2 ⟨_, _, _, _, place_specialization_conj s a, ((a'.add (bs _ _)).sub ((bs _ _).smul _)).add (cs.smul _), rfl⟩).imp fun _ z => by rw [z]
    choose y hy using fun i => k (Pi.single i 1)
    have q := (((M2 g r).1 ℝ).1 _).2 ⟨γ, s, b, c, cs, rfl⟩
    have A : period_map_absolute_value_bound ρ ℝ (rel_index_bound_and_finite_cover γ b c) (of y)ᵀ := ⟨q.1, q.2, fun x => by
      conv_rhs => rw [pi_eq_sum_univ' x]
      rw [show (of y)ᵀ *ᵥ x = ∑ i, x i • y i from by ext; simp [mulVec, dotProduct, mul_comm]]
      simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hy]⟩
    have := aeval_preserves_congruence l FreeGradedGenerators M2 lie_word_functional_list analytic_index_list_1 s cs A h h₀.1.2 f
    erw [antilinear_part_eq, aeval_tower_eq_eval_map, ((lie_word_functional_list g r).1 _ h₀.1).1] at this
    exact ⟨_, _, A, (eval_eq_zero_of_aeval_eq_zero_of_indep n g r 𝔲 D ρ P ℂ).1 (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (this.2.symm.trans h₀.2))⟩
  · have e := norm_kronecker_eq_mul _ _ h'
    rw [real_coordinates_mul_vec, imag_coordinates_mul_vec, mulVec_mulVec, ← A.2.1, ← mulVec_mulVec, A.2.2.1 _ ((g2 _).2 ⟨_, norm_kronecker_eq_mul _ _ h⟩), norm_kronecker_eq_mul _ _ h] at e
    exact smul_right_injective _ four_ne_zero (((FreeGradedGenerators g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.1.1 e).2.2.2.symm

end ArithmeticMatrix.matrix_analytic_at.PeriodUniformization
