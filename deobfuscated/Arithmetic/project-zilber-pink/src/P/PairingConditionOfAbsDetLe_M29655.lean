import P.AlgebraicIndependentOfAdjoinEqTop_M98444

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.PolynomialSubstitution_15
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S PeriodDomainRepresentation
open SiegelGeometry (power_series_order_ideal upper_half_plane_relation WittCoordinateLift PlaceSpecialization derivation_to_triples stacked_period_matrix)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound is_projective_tensor_power IteratedIdealBounds block_coordinate_linearity_and_recovery matrix_translation_half_bound exists_action_period_matrix_bound upper_half_plane_action_laws spe_100 exists_nonzero_twisted_power_sum)
variable {n g r k : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ x y s s' : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲)

section
variable {q d : ℕ} (ε : Fin r → Fin q)
def homogeneous_gradient_estimate : (Fin q → complex_coordinate_condition n ℂ) →ₗ[ℂ] power_series_order_ideal g → ℂ where
  toFun x i := ∑ j, eval_comp_const e (x (ε j)) (spe_100 g r (.inl i)) (spe_100 g r (.inr (.inr j)))
  map_add' x y := by ext; simp [Finset.sum_add_distrib]
  map_smul' t x := by ext; simp [Finset.mul_sum]
theorem mul_vec_gradient_apply {x : Fin q → complex_coordinate_condition n ℂ} {v : Fin q → is_projective_tensor_power g r ℂ} {S : Fin q → IteratedIdealBounds r ℂ}
    (h : ∀ t, eval_comp_const e (x t) = bounded_aeval_of_common_denominator 0 0 (v t) (S t)) {κ : Type} (A : Matrix κ (power_series_order_ideal g) ℂ) (i : κ) :
    (A *ᵥ homogeneous_gradient_estimate e ε x) i = ∑ j, (A * v (ε j)) i j := by
  simp only [homogeneous_gradient_estimate, LinearMap.coe_mk, AddHom.coe_mk, h, specialize_rename_apply, mulVec, dotProduct, mul_apply, Finset.mul_sum]
  exact Finset.sum_comm
theorem block_column_mul_vec (h : Function.Injective ε) : ∃ FilteredCoefficientConditions : complex_coordinate_condition g ℂ →ₗ[ℂ] Fin q → complex_coordinate_condition n ℂ, ∀ b, (∀ t, FilteredCoefficientConditions b t ∈ G D ℂ 1) ∧
    homogeneous_gradient_estimate e ε (FilteredCoefficientConditions b) = fromRows (1 : WittCoordinateLift g) (0 : WittCoordinateLift g) *ᵥ b := by
  choose v wed_100 ev using fun i : Fin g => e.col.surjOn (Set.mem_univ (Pi.single (.inl i) 1))
  refine ⟨Fintype.linearCombination ℂ fun i => Function.extend ε (fun j => derivation_valuation_bound_mono ℂ (v i j)) 0, fun b => ⟨fun t => ?_, ?_⟩⟩
  · rw [Fintype.linearCombination_apply, Finset.sum_apply]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
    by_cases c : ∃ j, ε j = t
    · obtain ⟨j, rfl⟩ := c
      rw [h.extend_apply]; exact map_mem_generated_group (Rat.castHom ℂ) (wed_100 i j)
    · rw [Function.extend_apply' _ _ _ c]; exact zero_mem _
  have : ∀ i, homogeneous_gradient_estimate e ε (Function.extend ε (fun j => derivation_valuation_bound_mono ℂ (v i j)) 0) = Pi.single (.inl i) 1 := fun i => funext fun k => by
    have := congrArg (Rat.cast : ℚ → ℂ) (congrFun (ev i) k)
    simp only [homogeneous_gradient_estimate, LinearMap.coe_mk, AddHom.coe_mk, h.extend_apply, representation_base_change, minpoly_eq_of_monic_irreducible, map_apply]
    rw [← Rat.cast_sum, this, Pi.single_apply, Pi.single_apply]; split_ifs <;> simp
  rw [Fintype.linearCombination_apply, map_sum]
  ext (k | k) <;> simp [this, Pi.single_apply]
theorem exists_additive_map_algebraic_kernel (M : block_coordinate_linearity_and_recovery) : ∃ lam : WittCoordinateLift (g + r) →ₗ[ℂ] G D ℂ 2, ∀ T (s : G D ℂ 2), lam (Y e T s) = s := by
  let exists_subst_hom_preserving_constant : WittCoordinateLift (g + r) →ₗ[ℂ] IteratedIdealBounds r ℂ :=
    { toFun X := X.submatrix (Fin.natAdd g) (Fin.natAdd g), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have : ∀ s : G D ℂ 2, ∃ S, eval_comp_const e s = bounded_aeval_of_common_denominator 0 0 0 S ∧ ∀ T, exists_subst_hom_preserving_constant (Y e T s) = S := fun s => (prod_ratio_le_of_pointwise_le e M s.2).imp fun S h =>
    ⟨h, fun T => Matrix.ext fun i j => by rw [← period_matrix_lower_block_entry S T, matrix_eq_period_product, h]; rfl⟩
  obtain ⟨l, h⟩ := (exists_subst_hom_preserving_constant ∘ₗ Y e 0 ∘ₗ (G D ℂ 2).subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun s z => by
    obtain ⟨S, a, b⟩ := this s
    exact Subtype.ext (exp_continuous_at_zero_and_local_left_inv e (by rw [a, ← b 0, show exists_subst_hom_preserving_constant (Y e 0 s) = 0 from z, zero_tensor_bound]) (mul_vec_eq_zero_of_mem_succ e s.2)))
  refine ⟨l ∘ₗ exists_subst_hom_preserving_constant, fun T s => ?_⟩
  obtain ⟨S, -, b⟩ := this s
  rw [LinearMap.comp_apply, b, ← b 0]; exact LinearMap.congr_fun h s
abbrev bounded_ideal_neighborhood (D : ApproximateRootTranslations n) (g q d : ℕ) := (Fin q → complex_coordinate_condition d ℂ) × complex_coordinate_condition g ℂ × (Fin q → G D ℂ 2)
def coordinate_linear_map_2 (lam : WittCoordinateLift (g + r) →ₗ[ℂ] G D ℂ 2) (K : Matrix (Fin d) (Fin n) ℂ) (T : WittCoordinateLift (g + r)) : (Fin q → complex_coordinate_condition n ℂ) →ₗ[ℂ] bounded_ideal_neighborhood D g q d where
  toFun x := (exists_computable_bound q K x, fun i => ∑ j, Y e T (x (ε j)) (Fin.castAdd r i) (Fin.natAdd g j), fun t => lam (Y e T (x t)))
  map_add' x y := by ext <;> simp [Finset.sum_add_distrib]
  map_smul' t x := by ext <;> simp [Finset.mul_sum]
def section_evaluation_linear (C₁ : Matrix (Fin n) (Fin d) ℂ) (FilteredCoefficientConditions : complex_coordinate_condition g ℂ →ₗ[ℂ] Fin q → complex_coordinate_condition n ℂ) : bounded_ideal_neighborhood D g q d →ₗ[ℂ] Fin q → complex_coordinate_condition n ℂ where
  toFun p t := C₁ *ᵥ p.1 t + (FilteredCoefficientConditions p.2.1 t + p.2.2 t)
  map_add' x y := by ext; simp [mulVec_add]; ring
  map_smul' t x := by ext; simp [mulVec_smul]; ring
variable (M : block_coordinate_linearity_and_recovery) {lam : WittCoordinateLift (g + r) →ₗ[ℂ] G D ℂ 2} (hl : ∀ T (s : G D ℂ 2), lam (Y e T s) = s)
include M hl
theorem coordinate_lift_matrix_relation {FilteredCoefficientConditions : complex_coordinate_condition g ℂ →ₗ[ℂ] Fin q → complex_coordinate_condition n ℂ} (hm : ∀ b, (∀ t, FilteredCoefficientConditions b t ∈ G D ℂ 1) ∧
      homogeneous_gradient_estimate e ε (FilteredCoefficientConditions b) = fromRows (1 : WittCoordinateLift g) (0 : WittCoordinateLift g) *ᵥ b) (K : Matrix (Fin d) (Fin B.D.n) ℂ) (C₁ : Matrix (Fin n) (Fin d) ℂ)
    (T : WittCoordinateLift (g + r)) {Γ : transform_compatible n ℂ} {δ : transform_compatible B.D.n ℂ} {γ : upper_half_plane_relation g ℂ} {b₀ : is_projective_tensor_power g r ℂ} (ha : minpoly_eq_of_monic_irreducible ℂ e.α * Γ = δ * minpoly_eq_of_monic_irreducible ℂ e.α)
    (hr : ∀ x v S, eval_comp_const e x = bounded_aeval_of_common_denominator 0 0 v S → eval_comp_const e (Γ *ᵥ x) = bounded_aeval_of_common_denominator 0 0 (γ * v) (S + bilinear_operation_bound b₀ (γ * v))) :
    LinearMap.det (coordinate_linear_map_2 e ε lam (K * minpoly_eq_of_monic_irreducible ℂ e.α) T ∘ₗ exists_computable_bound q Γ ∘ₗ section_evaluation_linear C₁ FilteredCoefficientConditions) =
      (K * δ * (minpoly_eq_of_monic_irreducible ℂ e.α * C₁)).det ^ q * (derivation_to_triples (is_admissible_matrix.local_component_lifting T) * γ * fromRows (1 : WittCoordinateLift g) (0 : WittCoordinateLift g)).det := by
  rw [det_block_triangular _ (exists_computable_bound q (K * δ * (minpoly_eq_of_monic_irreducible ℂ e.α * C₁))), det_restriction_mul, det_block_triangular _ (toLin' (derivation_to_triples (is_admissible_matrix.local_component_lifting T) * γ * fromRows (1 : WittCoordinateLift g) (0 : WittCoordinateLift g))),
    LinearMap.det_toLin', (LinearMap.ext fun c => funext fun t => ?_ : LinearMap.snd ℂ (complex_coordinate_condition g ℂ) _ ∘ₗ _ = LinearMap.id),
    LinearMap.det_id, mul_one]
  · change lam (Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (FilteredCoefficientConditions 0 t + c t)))) = c t
    obtain ⟨S, h⟩ := prod_ratio_le_of_pointwise_le e M (c t).2
    rw [mulVec_zero, map_zero, Pi.zero_apply, zero_add, zero_add, matrix_eq_period_product, hr _ _ _ h, ← hl T (c t), matrix_eq_period_product, h]
    simp [bilinear_operation_bound]
  · refine fun b c => funext fun i => ?_
    change ∑ j, Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (FilteredCoefficientConditions b (ε j) + c (ε j)))) _ _ = (_ *ᵥ b) i
    choose v S wed_100 using fun t => pow_ratio_bounds_of_mul_eq e M ((hm b).1 t)
    choose S' hS using fun t => prod_ratio_le_of_pointwise_le e M (c t).2
    rw [← mulVec_mulVec, ← (hm b).2, mul_vec_gradient_apply e ε wed_100]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_zero, zero_add, matrix_eq_period_product, hr _ (v (ε j)) (S (ε j) + S' (ε j)) (by rw [map_add, wed_100, hS, common_denominator_add _ _ _ _ M]; simp), lifting_product_apply,
      Matrix.mul_assoc]
  · refine fun x y => funext fun t => ?_
    change (K * minpoly_eq_of_monic_irreducible ℂ e.α) *ᵥ Γ *ᵥ (C₁ *ᵥ x t + (FilteredCoefficientConditions y.1 t + y.2 t)) = _ *ᵥ x t
    rw [mulVec_mulVec, Matrix.mul_assoc, ha]
    simp only [← mulVec_mulVec, mulVec_add, mul_vec_eq_zero_of_mem_succ e ((hm _).1 _), mul_vec_eq_zero_of_mem_succ e (y.2 t).2, mulVec_zero, add_zero]
theorem differential_generators_analytic_bound (analytic_index_list_1 : upper_half_plane_action_laws) (l1 : SiegelGeometry.coefficientNorm_1) (hc : Lie.bounded_convex_lie_chart_laws) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) (hs : ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r))
    {F : DifferentialGeneratingSystem D μ₀} (f : IntegralDifferentialBasis D μ₀ μ F) {ControlledFiberMap : finite_scale_index.DifferentialGeneratingSystem B.D.L B.D.y₀} (f' : finite_scale_index.IntegralDifferentialBasis B.D.L B.D.y₀ (e.σ μ).2 ControlledFiberMap) (x : Fin q → complex_coordinate_condition n ℂ) :
    coordinate_linear_map_2 e ε lam ((of ControlledFiberMap)ᵀ * scaled_mul_mem_filtration B.D.L ℂ * minpoly_eq_of_monic_irreducible ℂ e.α) (e.σ μ).1 x = 0 ↔ exists_computable_bound q (of F)ᵀ x = 0 := by
  have h := f.1
  have z0 : ∀ z : Fin q → complex_coordinate_condition n ℂ, coordinate_linear_map_2 e ε lam ((of ControlledFiberMap)ᵀ * scaled_mul_mem_filtration B.D.L ℂ * minpoly_eq_of_monic_irreducible ℂ e.α) (e.σ μ).1 (fun t => (ad D.L ℂ μ + 1) *ᵥ z t) = 0 :=
    fun z => by
      simp only [coordinate_linear_map_2, LinearMap.coe_mk, AddHom.coe_mk, eval_ad_add_one_eq_zero e analytic_index_list_1 h, map_zero]
      exact Prod.mk_eq_zero.2 ⟨funext fun t => by rw [matrix_family_apply, mulVec_mulVec, filtration_product_ad_add_one_eq_zero e h f', zero_mulVec]; rfl,
        Prod.mk_eq_zero.2 ⟨funext fun i => by simp, rfl⟩⟩
  refine ⟨fun N => funext fun t => (transpose_kernel_iff_mem_ad_range (x := x t) weighted_projectors_mul_inverse h₀ f).2 ?_, fun N => ?_⟩
  swap
  · choose z a using fun t => (transpose_kernel_iff_mem_ad_range (x := x t) weighted_projectors_mul_inverse h₀ f).1 (congrFun N t)
    exact (congrArg _ (funext a).symm).trans (z0 z)
  choose x' z a b using fun t => split e analytic_index_list_1 h (x t)
  rw [show x = x' + fun t => (ad D.L ℂ μ + 1) *ᵥ z t from funext b, map_add, z0, add_zero] at N
  suffices x' t = 0 from ⟨z t, by rw [b t, this, zero_add]⟩
  have p : ∀ t, x' t = scaled_corrections_mem_valuation_subring D ℂ *ᵥ x' t + BinaryPolynomial_1 D ℂ *ᵥ x' t := fun t => by
    conv_lhs => rw [← exists_approx_of_decomposition_invariant (D := D) (x' t), ad_sq_sub_two_i_smul_ad_eq_zero e (a t) (mul_vec_eq_zero_of_product_eq_zero e h f' hc (a t) (congrFun (congrArg Prod.fst N) t)), zero_add]
  choose v S wed_100 using fun t => pow_ratio_bounds_of_mul_eq e M (supported_monomial_degree_bound (x' t))
  choose S' hS using fun t => prod_ratio_le_of_pointwise_le e M (dot_product_singleton_words (x' t))
  have hx : ∀ t, eval_comp_const e (x' t) = bounded_aeval_of_common_denominator 0 0 (v t) (S t + S' t) := fun t => by rw [p t, map_add, wed_100, hS, common_denominator_add _ _ _ _ M]; simp
  have commuting_span_involution_bound : ∀ t, exists_nonzero_twisted_power_sum (SiegelGeometry.complex_of_rooted_direction_system (is_admissible_matrix.local_component_lifting (e.σ μ).1)) * v t = -I • v t := fun t => Matrix.ext fun i j => by
    have := adjoint_coordinate_identity e h (x' t)
    rw [(analytic_index_list_1 g r _ (sigma_mem_and_identities e h).1).2.2.1, a, map_neg, hx, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (specialization_lift_identity e l1 h) span_products_eq_prod_span] at this
    replace this := congrFun (congrFun this (spe_100 g r (.inl i))) (spe_100 g r (.inr (.inr j)))
    rw [specialize_rename_apply, Matrix.smul_apply, Matrix.neg_apply, specialize_rename_apply] at this
    simp at this ⊢
    linear_combination this
  have c0 : homogeneous_gradient_estimate e ε (fun t => scaled_corrections_mem_valuation_subring D ℂ *ᵥ x' t) = 0 := by
    refine imaginary_eigenvector_eq_zero_of_kernel (X := exists_nonzero_twisted_power_sum (SiegelGeometry.complex_of_rooted_direction_system (is_admissible_matrix.local_component_lifting (e.σ μ).1))) (T := is_admissible_matrix.local_component_lifting (e.σ μ).1) ((((l1 g).1 _ (sigma_mem_and_identities e h).1.2).2.2.2.2 _).2 rfl)
      (funext fun i => ?_) (funext fun i => ?_)
    · rw [mul_vec_gradient_apply e ε wed_100, ← one_mulVec (homogeneous_gradient_estimate _ _ _), Pi.smul_apply, mul_vec_gradient_apply e ε wed_100]
      simp [commuting_span_involution_bound, Finset.mul_sum]
    · rw [mul_vec_gradient_apply e ε wed_100]
      exact Eq.trans (Finset.sum_congr rfl fun j _ => by rw [matrix_eq_period_product, hx, lifting_product_apply]) (congrFun (congrArg (·.2.1) N) i)
  have p1 : scaled_corrections_mem_valuation_subring D ℂ *ᵥ x' t = 0 := by
    obtain ⟨j, rfl⟩ | c := hs t
    · have o := e.col.injOn
      refine eq_zero_of_dual_vanishes fun φ => congrFun (@o (fun j => φ ∘ (scaled_corrections_mem_valuation_subring D ℂ *ᵥ x' (ε j)))
        (fun j => by beta_reduce; rw [← correction_base_change, map_sum_mul_of_mem_subfield]; exact supported_monomial_degree_bound _) 0 (fun _ => zero_mem (G D ℚ 1)) (funext fun i => ?_)) j
      have := congrArg φ (congrFun c0 i)
      simp only [← map_linear_functional_eval, map_apply, ← map_sum]
      simpa [homogeneous_gradient_estimate] using this
    · exact exp_continuous_at_zero_and_local_left_inv e (by rw [wed_100, show v t = 0 from Matrix.ext fun _ j => isEmptyElim j,
        show S t = 0 from  Matrix.ext fun _ j => isEmptyElim j, zero_tensor_bound]) (mul_vec_eq_zero_of_mem_succ e (supported_monomial_degree_bound _))
  exact congrArg Subtype.val ((hl _ ⟨x' t, by rw [p t, p1, zero_add]; exact dot_product_singleton_words _⟩).symm.trans (congrFun (congrArg (·.2.2) N) t))
end
theorem pairing_condition_of_abs_det_le {a b : Type} (A : Matrix a b ℤ) : minpoly_eq_of_monic_irreducible ℂ (A.map Int.cast) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem local_component_lifting_recover (τ : WittCoordinateLift g) (v : is_projective_tensor_power g r ℝ) (s : WittCoordinateLift r) : is_admissible_matrix.local_component_lifting (is_admissible_matrix.field_range_le_of_ratios_generate τ v s) = τ := by ext; simp [is_admissible_matrix.local_component_lifting, is_admissible_matrix.field_range_le_of_ratios_generate]
theorem complexify_matrix_action {m : ℕ} (δ : matrix_transformation_group m) (y : complex_coordinate_condition m ℝ) : block_mem_lie_algebra_iff (arithmeticAction_1 δ y) = exists_congruent_lift_of_small_coordinates ℂ δ *ᵥ block_mem_lie_algebra_iff y :=
  (complexify_mul_vec_1 _ _).trans (congrArg (· *ᵥ block_mem_lie_algebra_iff y) (Matrix.ext fun _ _ => ofReal_intCast _))
theorem eventually_analytic_orbit_relation (M2 : matrix_translation_half_bound) (lie_word_functional_list : exists_action_period_matrix_bound) (analytic_index_list_1 : upper_half_plane_action_laws) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) {γ : matrix_transformation_group n} {β : SiegelGeometry.GermExpressionBound (g + r)} {δ : matrix_transformation_group B.D.n} (matrix_family_bilinear_form : is_admissible_matrix.laurent_series_compatible β)
    (hδ : finite_scale_index.real_matrix_condition B.D.L B.D.y₀ δ) (ha : e.α * exists_congruent_lift_of_small_coordinates ℚ γ = exists_congruent_lift_of_small_coordinates ℚ δ * e.α)
    (hr : ∀ x, e.ρ (exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ x) * SiegelGeometry.exists_derivation_over_algebraic_extension β.1 = SiegelGeometry.exists_derivation_over_algebraic_extension β.1 * e.ρ x) (h : μ ∈ prime_quotient_substitution_relations D μ₀) :
    e.σ (exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ μ) = aeval_preserves_congruence β δ (e.σ μ) ∧ minpoly_eq_of_monic_irreducible ℂ e.α * exists_congruent_lift_of_small_coordinates ℂ γ = exists_congruent_lift_of_small_coordinates ℂ δ * minpoly_eq_of_monic_irreducible ℂ e.α ∧ ∃ (γ₀ : upper_half_plane_relation g ℂ) (b₀ : is_projective_tensor_power g r ℂ),
      (∀ x v S, eval_comp_const e x = bounded_aeval_of_common_denominator 0 0 v S → eval_comp_const e (exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ x) = bounded_aeval_of_common_denominator 0 0 (γ₀ * v) (S + bilinear_operation_bound b₀ (γ₀ * v))) ∧
      (derivation_to_triples (is_admissible_matrix.local_component_lifting (SiegelGeometry.arithmeticAction_1 β.1 (e.σ μ).1)) * γ₀ * fromRows (1 : WittCoordinateLift g) (0 : WittCoordinateLift g)).det * (SiegelGeometry.den β.1 (e.σ μ).1).det = 1 := by
  replace ha : minpoly_eq_of_monic_irreducible ℂ e.α * exists_congruent_lift_of_small_coordinates ℂ γ = exists_congruent_lift_of_small_coordinates ℂ δ * minpoly_eq_of_monic_irreducible ℂ e.α := by rw [exists_congruent_lift_of_small_coordinates, exists_congruent_lift_of_small_coordinates, ← pairing_condition_of_abs_det_le, ← pairing_condition_of_abs_det_le δ.1, ← map_rational_matrix_mul_1, ← map_rational_matrix_mul_1]; exact congrArg _ ha
  replace hr : ∀ x, eval_comp_const e (exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ x) * β.1.map Int.cast = β.1.map Int.cast * eval_comp_const e x := fun x => eq_of_rat_linear_forms fun φ => by
    rw [exists_congruent_lift_of_small_coordinates, ← pairing_condition_of_abs_det_le, ← pairing_condition_of_abs_det_le β.1, map_mul_algebra_map_matrix, map_mul_rational, map_linear_functional_eval, map_linear_functional_eval, map_sum_mul_of_mem_subfield]; exact hr _
  obtain ⟨homogeneous_relation_matrix, my, -, coordinate_valuation_data⟩ := sigma_mem_and_identities e h
  obtain ⟨exists_coordinate_slice_degree_lt_three, γ₀, -, -, pu, -⟩ := (M2 g r).2.2.1 β matrix_family_bilinear_form
  have u := SymplecticGroup.symplectic_det (cast_mem_symplectic_group β)
  obtain ⟨m1, dot_product_singleton_words, -⟩ := (analytic_index_list_1 g r _ homogeneous_relation_matrix).2.2.2 _ exists_coordinate_slice_degree_lt_three
  rw [← (exists_square_decomposition_of_quartic _).1] at m1 dot_product_singleton_words
  refine ⟨((e.pt _ (aeval_preserves_congruence β δ (e.σ μ))).2 ⟨⟨m1, hδ.2.subset ⟨_, my, rfl⟩⟩, ?_, dot_product_singleton_words.trans ?_⟩).2.symm, ha, ?_⟩
  · change block_mem_lie_algebra_iff (arithmeticAction_1 δ _) = I • minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ _
    rw [complexify_matrix_action, ((e.pt μ _).1 ⟨h, rfl⟩).2.1, mulVec_smul, mulVec_mulVec, mulVec_mulVec, ha]; rfl
  · rw [show is_admissible_matrix.toC (SiegelGeometry.exists_derivation_over_algebraic_extension β.1) = _ from pairing_condition_of_abs_det_le β.1, coordinate_valuation_data, mul_smul_comm, ← hr, smul_mul_assoc, mul_nonsing_inv_cancel_right _ _ u]; rfl
  obtain ⟨γ', s', b, c, -, eg⟩ := (((M2 g r).1 ℂ).1 _).1 ⟨cast_mem_symplectic_group β, fun j => funext fun i => by
    have := congrFun (matrix_family_bilinear_form j) i
    simp [is_admissible_matrix.low, Pi.single_apply] at this ⊢
    rw [this]; split_ifs <;> simp⟩
  obtain ⟨p1, -, p2⟩ := ((M2 g r).1 ℂ).2.2 γ' s' b c
  obtain ⟨h_arg_13798, sq, normalized_inverse_data_of_eval, cartier_operator_of_perfect_field, auxiliary_polynomial_substitution_1, eq⟩ := (((M2 g r).1 ℚ).1 _).1 exists_coordinate_slice_degree_lt_three
  obtain rfl : SiegelGeometry.exists_derivation_over_algebraic_extension γ₀.1 = h_arg_13798 := by rw [← (((M2 g r).1 ℚ).2.2 h_arg_13798 sq normalized_inverse_data_of_eval cartier_operator_of_perfect_field).1, ← eq, pu]; rfl
  obtain rfl : γ₀.1.map Int.cast = γ' := by rw [← p1, ← eg, pu]; rfl
  have ta : is_admissible_matrix.local_component_lifting (SiegelGeometry.arithmeticAction_1 β.1 (e.σ μ).1) = SiegelGeometry.arithmeticAction_1 γ₀.1 (is_admissible_matrix.local_component_lifting (e.σ μ).1) := by
    conv_lhs => rw [(exists_square_decomposition_of_quartic _).1, eq, ← ((lie_word_functional_list g r).1 _ homogeneous_relation_matrix).1,
      ((lie_word_functional_list g r).2.1 (is_admissible_matrix.local_component_lifting _) homogeneous_relation_matrix.2 _ _ ((lie_word_functional_list g r).1 _ homogeneous_relation_matrix).2.1).2.2.2.2 _ sq normalized_inverse_data_of_eval cartier_operator_of_perfect_field auxiliary_polynomial_substitution_1, local_component_lifting_recover, ← (exists_square_decomposition_of_quartic _).1]
  refine ⟨γ₀.1.map Int.cast, b, fun x v S k => ((isUnit_iff_isUnit_det _).2 u).mul_right_cancel ?_, ?_⟩
  · rw [hr, k, eg, p2 0 0 v S span_products_eq_prod_span]; simp [bilinear_operation_bound]
  · rw [(lie_word_functional_list g r).2.2.1 β matrix_family_bilinear_form, ← pu, ta]
    exact det_block_column_product γ₀ (((exists_square_decomposition_of_quartic g).2.1 γ₀).2 _ homogeneous_relation_matrix.2).1 homogeneous_relation_matrix.2.1 (ta ▸ m1.2.1)
def eigenvalue_valuation_eq_of_integral_left_mul {a b : Type} (s : MvPolynomial (a × b) ℂ) (F : Matrix a b ℂ) : ℂ := s.eval fun p => F p.1 p.2
theorem subring_contains_differential_values (FreeGradedGenerators : block_coordinate_linearity_and_recovery) (M2 : matrix_translation_half_bound) (lie_word_functional_list : exists_action_period_matrix_bound) (analytic_index_list_1 : upper_half_plane_action_laws) (l1 : SiegelGeometry.coefficientNorm_1) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (hc : Lie.bounded_convex_lie_chart_laws) (canonical_height_criterion : RationalBoxApproximation.weighted_irreducibility_automorphism_condition) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13)
    (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) : ∃ (q : ℕ) (s : MvPolynomial (Fin n × Fin (mollify_support_and_fderiv D μ₀)) ℂ), 0 < q ∧
      (∀ (F : Matrix (Fin n) _ ℂ) (u : transform_compatible (mollify_support_and_fderiv D μ₀) ℂ), eigenvalue_valuation_eq_of_integral_left_mul s (F * u) = u.det ^ q * eigenvalue_valuation_eq_of_integral_left_mul s F) ∧ ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → eigenvalue_valuation_eq_of_integral_left_mul s (of F) ≠ 0 ∧
        ∀ (γ : matrix_transformation_group n) (β : SiegelGeometry.GermExpressionBound (g + r)) (δ : matrix_transformation_group B.D.n), is_admissible_matrix.laurent_series_compatible β → finite_scale_index.real_matrix_condition B.D.L B.D.y₀ δ → e.α * exists_congruent_lift_of_small_coordinates ℚ γ = exists_congruent_lift_of_small_coordinates ℚ δ * e.α →
          (∀ x, e.ρ (exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ x) * SiegelGeometry.exists_derivation_over_algebraic_extension β.1 = SiegelGeometry.exists_derivation_over_algebraic_extension β.1 * e.ρ x) → ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, μ = exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ μ' →
            e.σ μ = aeval_preserves_congruence β δ (e.σ μ') ∧ eigenvalue_valuation_eq_of_integral_left_mul s ((exists_congruent_lift_of_small_coordinates ℂ γ)ᵀ * of F) * (SiegelGeometry.den β.1 (e.σ μ').1).det *
              B.D.automorphy_factor_pow_ne_zero_and_continuous (exists_congruent_lift_of_small_coordinates ℂ δ) (e.σ μ').2 ^ q = eigenvalue_valuation_eq_of_integral_left_mul s (of F) := by
  obtain ⟨q, ε, q0, hε, hs⟩ : ∃ (q : ℕ) (ε : Fin r → Fin q), 0 < q ∧ Function.Injective ε ∧ ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r) := by
    cases r with
    | zero => exact ⟨1, isEmptyElim, one_pos, fun j => isEmptyElim j, fun _ => .inr inferInstance⟩
    | succ r => exact ⟨_, id, r.succ_pos, fun _ _ => id, fun t => .inl ⟨t, rfl⟩⟩
  obtain ⟨B₀, _, d, _, -, -, ⟨C, hC⟩, fr⟩ := canonical_height_criterion B.D
  replace hC : ∀ F : Matrix _ _ ℂ, d F = (C * F).det := hC
  obtain ⟨β, hβ⟩ := exists_matrix_right_inverse e
  obtain ⟨FilteredCoefficientConditions, hm⟩ := block_column_mul_vec e ε hε
  obtain ⟨lam, hl⟩ := exists_additive_map_algebraic_kernel e FreeGradedGenerators
  have top : ∀ (F : Matrix (Fin B.D.n) (Fin (finite_scale_index.mollify_support_and_fderiv B.D.L B.D.y₀)) ℂ) (δ δ' : transform_compatible B.D.n ℂ), δᵀ * scaled_mul_mem_filtration B.D.L ℂ * δ = scaled_mul_mem_filtration B.D.L ℂ → δ * δ' = 1 →
      (Fᵀ * scaled_mul_mem_filtration B.D.L ℂ * δ * (minpoly_eq_of_monic_irreducible ℂ e.α * (β * ((scaled_mul_mem_filtration B.D.L ℂ)⁻¹ * Cᵀ)))).det = (C * (δ' * F)).det := fun F δ δ' a b => by
    have : scaled_mul_mem_filtration B.D.L ℂ * δ = δ'ᵀ * scaled_mul_mem_filtration B.D.L ℂ := by
      conv_rhs => rw [← a, ← mul_assoc, ← mul_assoc, ← transpose_mul, b, transpose_one, one_mul]
    rw [← Matrix.mul_assoc (minpoly_eq_of_monic_irreducible ℂ e.α), hβ, Matrix.one_mul, Matrix.mul_assoc Fᵀ, this, ← Matrix.mul_assoc Fᵀ, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (killing_det_ne_zero B.D.mem).isUnit, ← transpose_mul, ← transpose_mul, det_transpose]
  have d1 : ∀ y ∈ B.D.X, (C * RationalBoxApproximation.projection_inverse_identities B.D B₀ y).det = 1 := fun y m => by
    obtain ⟨-, u, a, b, c⟩ := (fr y m).2.2.2.2.2 _ (fr y m).1
    replace b : RationalBoxApproximation.projection_inverse_identities B.D B₀ y = RationalBoxApproximation.projection_inverse_identities B.D B₀ y * u := b
    rw [hC] at c
    have := c
    rw [congrArg (C * ·) b, ← Matrix.mul_assoc, det_mul] at this
    exact mul_right_cancel₀ a (this.trans (one_mul _).symm)
  have d0 : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, LinearMap.det (coordinate_linear_map_2 e ε lam ((RationalBoxApproximation.projection_inverse_identities B.D B₀ (e.σ μ).2)ᵀ * scaled_mul_mem_filtration B.D.L ℂ * minpoly_eq_of_monic_irreducible ℂ e.α) (e.σ μ).1 ∘ₗ
      section_evaluation_linear (β * ((scaled_mul_mem_filtration B.D.L ℂ)⁻¹ * Cᵀ)) FilteredCoefficientConditions) = 1 := fun μ h => by
    rw [← LinearMap.id_comp (section_evaluation_linear _ _), show LinearMap.id = exists_computable_bound q (1 : transform_compatible n ℂ) from
      LinearMap.ext fun _ => funext fun _ => (one_mulVec _).symm, coordinate_lift_matrix_relation e ε FreeGradedGenerators hl hm _ _ _ (δ := 1) (γ := 1) (b₀ := 0) (by simp)
      (fun x v S k => by simp [k, bilinear_operation_bound]), top _ 1 1 (by simp) (one_mul _), Matrix.one_mul, d1 _ (sigma_mem_and_identities e h).2.1, derivation_to_triples]
    simp [fromCols_mul_fromRows]
  have A := fun μ F (f : IntegralDifferentialBasis D μ₀ μ F) => exists_linear_equiv_det_comparison (exists_computable_bound q (of F)ᵀ) _ _ (fun p =>
    (representation_mul_inv (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)).elim fun R a =>
      ⟨exists_computable_bound q R p, funext fun t => by rw [matrix_family_apply, matrix_family_apply, mulVec_mulVec, a, one_mulVec]⟩)
    (differential_generators_analytic_bound e ε FreeGradedGenerators hl analytic_index_list_1 l1 hc weighted_projectors_mul_inverse h₀ hs f (fr _ (sigma_mem_and_identities e f.1).2.1).1) ((d0 μ f.1).trans_ne one_ne_zero)
  by_cases ex : Nonempty ((Fin q → complex_coordinate_condition (mollify_support_and_fderiv D μ₀) ℂ) ≃ₗ[ℂ] bounded_ideal_neighborhood D g q (finite_scale_index.mollify_support_and_fderiv B.D.L B.D.y₀))
  swap
  · exact ⟨q, 0, q0, fun _ _ => by simp [eigenvalue_valuation_eq_of_integral_left_mul], fun μ F f => (ex (A μ F f).1).elim⟩
  obtain ⟨κ⟩ := ex
  obtain ⟨s, ev⟩ := cont_diff_and_polynomial_of_linear_generators (κ := Fin n × Fin (mollify_support_and_fderiv D μ₀))
    { toFun c := exists_computable_bound q (of fun i j => c (i, j))ᵀ ∘ₗ section_evaluation_linear (β * ((scaled_mul_mem_filtration B.D.L ℂ)⁻¹ * Cᵀ)) FilteredCoefficientConditions ∘ₗ κ.toLinearMap
      map_add' a b := LinearMap.ext fun _ => funext fun _ => add_mulVec (of fun i j => a (i, j))ᵀ (of fun i j => b (i, j))ᵀ _
      map_smul' t a := LinearMap.ext fun _ => funext fun _ => smul_mulVec t (of fun i j => a (i, j))ᵀ _ }
  replace ev : ∀ F, eigenvalue_valuation_eq_of_integral_left_mul s F = LinearMap.det (exists_computable_bound q Fᵀ ∘ₗ section_evaluation_linear (β * ((scaled_mul_mem_filtration B.D.L ℂ)⁻¹ * Cᵀ)) FilteredCoefficientConditions ∘ₗ κ.toLinearMap) := fun _ => ev _
  refine ⟨q, s, q0, fun F u => by
    rw [ev, ev, transpose_mul, matrix_action_mul_eq_comp, LinearMap.comp_assoc, LinearMap.det_comp, det_restriction_mul, det_transpose], fun μ F f => ?_⟩
  obtain ⟨c, k⟩ := (A μ F f).2 κ
  have h1 : 1 = c * eigenvalue_valuation_eq_of_integral_left_mul s (of F) := ((d0 μ f.1).symm.trans (k LinearMap.id)).trans (by rw [ev]; rfl)
  refine ⟨fun z => by simp [z] at h1, ?_⟩
  rintro γ β' δ matrix_family_bilinear_form hδ ha hr μ' h' rfl
  obtain ⟨local_congruence_of_intertwining, ha, γ₀, b₀, hr, h4⟩ := eventually_analytic_orbit_relation e M2 lie_word_functional_list analytic_index_list_1 exists_square_decomposition_of_quartic matrix_family_bilinear_form hδ ha hr h'
  have h2 := (coordinate_lift_matrix_relation e ε FreeGradedGenerators hl hm _ _ _ ha hr).symm.trans (k (exists_computable_bound q (exists_congruent_lift_of_small_coordinates ℂ γ)))
  rw [← LinearMap.comp_assoc, ← matrix_action_mul_eq_comp, ← transpose_transpose (exists_congruent_lift_of_small_coordinates ℂ γ), ← transpose_mul, ← ev, transpose_transpose,
    top _ _ _ (transpose_mul_form_mul_eq_1 hδ) (lift_mul_inv_and_inv_mul δ).1, local_congruence_of_intertwining] at h2
  have my := (sigma_mem_and_identities e h').2.1
  have h_measurable : arithmeticAction_1 δ (e.σ μ').2 ∈ B.D.X := hδ.2.subset ⟨_, my, rfl⟩
  obtain ⟨-, u, -, b, du⟩ := (fr _ h_measurable).2.2.2.2.2 (exists_congruent_lift_of_small_coordinates ℂ δ * RationalBoxApproximation.projection_inverse_identities B.D B₀ (e.σ μ').2 :) ⟨h_measurable, by
    change (ad B.D.L ℝ (arithmeticAction_1 δ (e.σ μ').2)).map ofReal * (exists_congruent_lift_of_small_coordinates ℂ δ * RationalBoxApproximation.projection_inverse_identities B.D B₀ (e.σ μ').2) = I • (exists_congruent_lift_of_small_coordinates ℂ δ * RationalBoxApproximation.projection_inverse_identities B.D B₀ (e.σ μ').2)
    rw [← ad_complexification, complexify_matrix_action, ← Matrix.mul_assoc, ← mul_ad_eq_ad_mul hδ, Matrix.mul_assoc, ad_complexification, ← Matrix.mul_smul]
    exact congrArg _ (fr _ my).1.2.1,
    (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (lift_mul_inv_and_inv_mul δ).1)).trans (fr _ my).1.2.2⟩
  replace b : exists_congruent_lift_of_small_coordinates ℂ δ * RationalBoxApproximation.projection_inverse_identities B.D B₀ (e.σ μ').2 = RationalBoxApproximation.projection_inverse_identities B.D B₀ (arithmeticAction_1 δ (e.σ μ').2) * u := b
  have h3 : (C * (exists_congruent_lift_of_small_coordinates ℂ δ⁻¹ * RationalBoxApproximation.projection_inverse_identities B.D B₀ (arithmeticAction_1 δ (e.σ μ').2))).det * B.D.automorphy_factor_pow_ne_zero_and_continuous (exists_congruent_lift_of_small_coordinates ℂ δ) (e.σ μ').2 = 1 := by
    rw [← (fr _ my).2.2.2.2.1, du, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc (exists_congruent_lift_of_small_coordinates ℂ δ⁻¹), (lift_mul_inv_and_inv_mul δ).2,
      Matrix.one_mul, d1 _ my]
  have fin : ∀ s s' c X j m t : ℂ, 1 = c * s → X ^ q * m = c * s' → X * j = 1 → m * t = 1 → s' * t * j ^ q = s :=
    fun s s' c X j m t h1 h2 h3 h4 => by
      have : X ^ q * j ^ q = 1 := by rw [← mul_pow, h3, one_pow]
      linear_combination s' * t * j ^ q * h1 - s * t * j ^ q * h2 + s * m * t * this + s * h4
  exact ⟨local_congruence_of_intertwining, fin _ _ _ _ _ _ _ h1 h2 h3 h4⟩
end ArithmeticMatrix.PolynomialSubstitution_15
