import P.ContDiffClmApplyOfContDiff_M27531

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.ProjectiveVarieties_1
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S
open SiegelGeometry (power_series_order_ideal PlaceSpecialization upper_half_plane_relation complex_of_rooted_direction_system exists_derivation_over_algebraic_extension GermExpressionBound ThresholdIndexedPath)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound eval_sum_elim_eq_algebra_map_mul rel_index_bound_and_finite_cover spe_100 is_projective_tensor_power IteratedIdealBounds local_component_lifting exists_nonzero_twisted_power_sum laurent_series_compatible map_matrix_projector_formulas)
variable {n g r : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ μ' : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲)

theorem inj_on_zpow_of_order_bound {a b : Type} {A A' : Matrix a b ℤ} (h : A.map (Int.castRingHom ℚ) = A'.map (Int.castRingHom ℚ)) : A = A' :=
  Matrix.map_injective Int.cast_injective h
theorem exists_integral_transform_lift {u u' : transform_compatible n ℚ} (h : GeneratedFunctionAlgebra 1 u) (h' : GeneratedFunctionAlgebra 1 u') (i : u * u' = 1) : ∃ γ : matrix_transformation_group n, inv_height_bound_iff_mul_mem γ = u := by
  obtain ⟨Z, rfl⟩ := h.lift
  obtain ⟨Z', rfl⟩ := h'.lift
  have : Z * Z' = 1 := inj_on_zpow_of_order_bound (by rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]; exact i)
  exact ⟨⟨Z, Z', this, mul_eq_one_comm.1 this⟩, rfl⟩
theorem exists_compatible_lift_1 {β : upper_half_plane_relation (g + r) ℚ} (h : GeneratedFunctionAlgebra 1 β) (p : map_matrix_projector_formulas β) : ∃ γ : GermExpressionBound (g + r), laurent_series_compatible γ ∧ exists_derivation_over_algebraic_extension γ.1 = β := by
  obtain ⟨Z, rfl⟩ := h.lift
  have j : (J (Fin (g + r)) ℤ).map (Int.castRingHom ℚ) = J _ ℚ := by ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite]
  refine ⟨⟨Z, SymplecticGroup.mem_iff.2 (inj_on_zpow_of_order_bound ?_)⟩, fun k => funext fun i => Int.cast_injective (α := ℚ) ?_, rfl⟩
  · rw [Matrix.map_mul, Matrix.map_mul, j]; exact SymplecticGroup.mem_iff.1 p.1
  · simpa [is_admissible_matrix.low, Pi.single_apply] using congrFun (p.2 k) i
theorem transformation_condition_of_mem {E : IsHypersurfacePresentation} {δ : matrix_transformation_group E.n} (h : SurjectiveParabolicLieEndomorphism E.L (inv_height_bound_iff_mul_mem δ)) {y} (m : y ∈ E.X) (m' : arithmeticAction_1 δ y ∈ E.X) : finite_scale_index.real_matrix_condition E.L E.y₀ δ := by
  have sub : ∀ {δ : matrix_transformation_group E.n}, SurjectiveParabolicLieEndomorphism E.L (inv_height_bound_iff_mul_mem δ) → ∀ y ∈ E.X, arithmeticAction_1 δ y ∈ E.X → arithmeticAction_1 δ '' E.X ⊆ E.X := fun {δ} h y m m' => by
    refine .trans ((isPreconnected_connectedComponentIn.image _ (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨y, m, rfl⟩ ?_) (connectedComponentIn_eq m').ge
    rintro _ ⟨x, o, rfl⟩
    exact SurjectiveParabolicLieEndomorphism.homogeneous_system_of_integral_extension (by rw [exists_congruent_lift_of_small_coordinates, ← cast_group_matrix_eq]; exact parabolic_lie_automorphism_iff_real.1 h) (lift_mul_inv_and_inv_mul δ).1 (connectedComponentIn_subset _ _ o)
  refine ⟨fun x => inj_on_zpow_of_order_bound ?_, (sub h y m m').antisymm fun z o => ⟨arithmeticAction_1 δ⁻¹ z, sub (h.exi_104 (matrix_mul_inv_and_inv_mul δ).1) _ m' ?_ ⟨z, o, rfl⟩, ?_⟩⟩
  · have c : ∀ x, (ad E.L ℤ x).map (Int.castRingHom ℚ) = ad E.L ℚ (Int.castRingHom ℚ ∘ x) := fun x => by
      ext; simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; simp
    rw [Matrix.map_mul, Matrix.map_mul, c, c, show Int.castRingHom ℚ ∘ (δ.1 *ᵥ x) = _ from funext (RingHom.map_mulVec _ _ _)]
    exact h _
  · rwa [arithmeticAction_1, arithmeticAction_1, mulVec_mulVec, (lift_mul_inv_and_inv_mul δ).2, one_mulVec]
  · rw [arithmeticAction_1, arithmeticAction_1, mulVec_mulVec, (lift_mul_inv_and_inv_mul δ).1, one_mulVec]
theorem pos_def_sum_congruences {a ι : Type} [Fintype a] [DecidableEq a] [Fintype ι] {Q : Matrix a a ℝ} {E : ι → Matrix a a ℝ} (p : Q.PosDef)
    (h : ∑ j, E j = 1) : (∑ j, (E j)ᵀ * Q * E j).PosDef :=
  .of_dotProduct_mulVec_pos (show _ᵀ = _ by simp [transpose_sum, transpose_mul, transpose_eq_of_pos_def p, mul_assoc]) fun x z => by
    simp only [sum_mulVec, dotProduct_sum, ← mulVec_mulVec, star_trivial, dotProduct_mulVec x, vecMul_transpose]
    obtain ⟨j, o⟩ := not_forall.1 fun c : ∀ j, E j *ᵥ x = 0 => z (by rw [← one_mulVec x, ← h, sum_mulVec]; simp [c])
    exact Finset.sum_pos' (fun j _ => p.posSemidef.dotProduct_mulVec_nonneg _) ⟨j, Finset.mem_univ _, p.dotProduct_mulVec_pos o⟩
theorem valuation_eval_degree_bound {a : Type} [Fintype a] [DecidableEq a] {K K' : Matrix a a ℚ} {θ} (s : Kᵀ = -K) (s' : K'ᵀ = -K') (p : (minpoly_eq_of_monic_irreducible ℝ K * θ).PosDef)
    (p' : (minpoly_eq_of_monic_irreducible ℝ K' * θ).PosDef) : minpoly_eq_of_monic_irreducible ℝ (K⁻¹ * K') * θ = θ * minpoly_eq_of_monic_irreducible ℝ (K⁻¹ * K') := by
  have k : minpoly_eq_of_monic_irreducible ℝ K⁻¹ * minpoly_eq_of_monic_irreducible ℝ K = 1 := by rw [← map_rational_matrix_mul_1, det_pairing_change_frame p, matrix_invariant_one]
  have t : ∀ {K : Matrix a a ℚ}, Kᵀ = -K → (minpoly_eq_of_monic_irreducible ℝ K * θ).PosDef → minpoly_eq_of_monic_irreducible ℝ K * θ = -(θᵀ * minpoly_eq_of_monic_irreducible ℝ K) := fun s p => by
    rw [← transpose_eq_of_pos_def p, transpose_mul, ← matrix_base_change_transpose, s, ← mul_neg]; exact congrArg _ (Matrix.ext fun _ _ => Rat.cast_neg _)
  rw [map_rational_matrix_mul_1]
  linear_combination (norm := noncomm_ring) minpoly_eq_of_monic_irreducible ℝ K⁻¹ * t s' p' - minpoly_eq_of_monic_irreducible ℝ K⁻¹ * t s p * minpoly_eq_of_monic_irreducible ℝ K⁻¹ * minpoly_eq_of_monic_irreducible ℝ K' + k * θ * minpoly_eq_of_monic_irreducible ℝ K⁻¹ * minpoly_eq_of_monic_irreducible ℝ K' +
    minpoly_eq_of_monic_irreducible ℝ K⁻¹ * θᵀ * mul_eq_one_comm.1 k * minpoly_eq_of_monic_irreducible ℝ K'
theorem coefficient_bound_of_algebraic_independence (j : Fin r) (x y : complex_coordinate_condition n ℚ) : (is_algebraic_of_mem_adjoin_1 e j *ᵥ x) ⬝ᵥ (-J (Fin g) ℚ) *ᵥ is_algebraic_of_mem_adjoin_1 e j *ᵥ y = 2⁻¹ * bilinear_operation_bound (complex_coordinate_components e x) (complex_coordinate_components e y) j j := by
  rw [bilinear_operation_bound, Matrix.sub_apply, ← transpose_apply ((complex_coordinate_components e y)ᵀ * _ * _), transpose_mul, transpose_mul, J_transpose, transpose_transpose,
    Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_mulVec, dotProduct_neg, closed_translate_of_normal, closed_translate_of_normal, Matrix.neg_apply]
  exact (show ∀ t : ℚ, -t = 2⁻¹ * (-t - t) from fun _ => by ring) _

variable (D μ₀) in
structure RationalGradedStabilizer (u : transform_compatible n ℚ) : Prop where
  hm : SurjectiveParabolicLieEndomorphism D.L u
  fix : ∀ s ∈ G D ℚ 2, u *ᵥ s = s
  hi : ∀ y, local_matrix_subgroup D ℚ *ᵥ y = 0 → local_matrix_subgroup D ℚ *ᵥ u *ᵥ y = 0
  w : local_matrix_subgroup D ℚ *ᵥ u *ᵥ D.w = D.w
  mem : minpoly_eq_of_monic_irreducible ℂ u *ᵥ μ₀ ∈ prime_quotient_substitution_relations D μ₀
theorem exists_uniform_valuation_bound_of_is_algebraic : local_matrix_subgroup D ℚ *ᵥ D.w = D.w := (zero_grade_matrix_actions wei_121).1
theorem ad_mul_vec_decomposition (x : complex_coordinate_condition n ℚ) : ad D.L ℚ D.w *ᵥ x = scaled_corrections_mem_valuation_subring D ℚ *ᵥ x + (2 : ℚ) • BinaryPolynomial_1 D ℚ *ᵥ x := by
  conv_lhs => rw [← exists_approx_of_decomposition_invariant (D := D) x, mulVec_add, mulVec_add, show ad D.L ℚ D.w *ᵥ _ = _ from local_matrix_mul_vec_mem x, show ad D.L ℚ D.w *ᵥ _ = _ from supported_monomial_degree_bound x,
    show ad D.L ℚ D.w *ᵥ _ = _ from dot_product_singleton_words x]
  simp
def exists_factorial_unit_threshold_of_std (F : Fin r → Matrix (Fin n) (power_series_order_ideal g) ℚ) (u : transform_compatible n ℚ) : upper_half_plane_relation g ℚ := ∑ j, is_algebraic_of_mem_adjoin_1 e j * u * F j
variable {u u' : transform_compatible n ℚ}
theorem RationalGradedStabilizer.exists_ring_maps_with_nilpotent_images (q : RationalGradedStabilizer D μ₀ u) (i : u * u' = 1) (x : complex_coordinate_condition n ℚ) : exists_ring_maps_with_nilpotent_images D ℚ (u *ᵥ x) = exists_ring_maps_with_nilpotent_images D ℚ x := by
  have : scaled_mul_mem_filtration D.L ℚ *ᵥ D.w = scaled_mul_mem_filtration D.L ℚ *ᵥ u *ᵥ D.w := by
    have := congrArg (· *ᵥ (scaled_corrections_mem_valuation_subring D ℚ *ᵥ u *ᵥ D.w + (2 : ℚ)⁻¹ • BinaryPolynomial_1 D ℚ *ᵥ u *ᵥ D.w)) (exists_parity_witness (D := D) (R := ℚ))
    simp only [← mulVec_mulVec, mulVec_add (W D ℚ), mulVec_smul (W D ℚ), mem_weight_space_iff.1 (supported_monomial_degree_bound _), mem_weight_space_iff.1 (dot_product_singleton_words _), smul_smul, zero_mulVec] at this
    rw [← exists_approx_of_decomposition_invariant (D := D) (u *ᵥ D.w), q.w, add_assoc, mulVec_add, left_eq_add]
    simpa using this
  rw [multilinear_map_list_sum, multilinear_map_list_sum, rational_vector_map_id, show (u *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ D.w = _ by
    rw [this, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, q.hm.scaled_mul_mem_filtration i]]
theorem RationalGradedStabilizer.exists_bounded_projective_scaling (q : RationalGradedStabilizer D μ₀ u) (i : u * u' = 1) {s : Matrix (Fin n) (Fin B.D.n) ℚ} (hs : e.α * s = 1) : e.α * u = e.α * u * s * e.α :=
  matrix_ext_of_eval_eq fun v => by
    have := (rational_kernel_iff_ad_zero e).1 (show e.α *ᵥ (v - s *ᵥ e.α *ᵥ v) = 0 by rw [mulVec_sub, mulVec_mulVec, hs, one_mulVec, sub_self])
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, rational_kernel_iff_ad_zero, q.hm.adjoint_matrix_eq i]
    exact matrix_ext_of_eval_eq fun t => by
      simp only [← mulVec_mulVec, zero_mulVec]
      exact q.hi _ (by rw [mulVec_mulVec, this, zero_mulVec])
variable (a : EmbeddingWeightHypotheses) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D)
include a h₀
include e in
theorem skew_adjoint_of_hermitian_contraction {γ : matrix_transformation_group n} (h : real_matrix_condition D μ₀ (γ.1.map Int.cast)) : RationalGradedStabilizer D μ₀ (inv_height_bound_iff_mul_mem γ) := by
  rw [← cast_group_matrix_eq] at h
  generalize inv_height_bound_iff_mul_mem γ = u at h
  have m := mem_connectedComponentIn h₀
  have m' : minpoly_eq_of_monic_irreducible ℂ u *ᵥ μ₀ ∈ prime_quotient_substitution_relations D μ₀ := h.2.2.2.subset ⟨_, m, congrArg (· *ᵥ μ₀) (map_rational_transform ofRealHom u)⟩
  have hm : SurjectiveParabolicLieEndomorphism D.L u := parabolic_lie_automorphism_iff_real.2 h.2.1
  have fix : ∀ s ∈ G D ℚ 2, u *ᵥ s = s := fun s o => funext fun i => Rat.cast_injective (α := ℝ)
    (congrFun ((rational_cast_mul_vec u s).symm.trans (h.2.2.1 _ (map_mem_generated_group (Rat.castHom ℝ) o))) i)
  obtain ⟨φ, q⟩ := exists_rational_functional_and_solution e a
  have p := (q _ m _ rfl).2
  have p' := (q _ m' _ (by rw [← mulVec_smul, map_sum_mul_of_mem_subfield])).2
  generalize φ ∘ ((2 * I) • μ₀) = x at p p'
  have k : ∀ x z, local_matrix_subgroup D ℚ *ᵥ x = -D.w → local_matrix_subgroup D ℚ *ᵥ ad D.L ℚ x *ᵥ z = 0 := fun x z p => by
    rw [(exists_uniform_witnesses x z).1, p, ad_neg_2, neg_mulVec, show ad D.L ℚ D.w *ᵥ _ = _ from local_matrix_mul_vec_mem z]; simp
  have hi : ∀ y, local_matrix_subgroup D ℚ *ᵥ y = 0 → local_matrix_subgroup D ℚ *ᵥ u *ᵥ y = 0 := fun y o => by
    have d := exists_approx_of_decomposition_invariant (D := D) (ad D.L ℚ x *ᵥ scaled_corrections_mem_valuation_subring D ℚ *ᵥ y)
    rw [k _ _ p, (exists_uniform_witnesses x _).2.1, p, (matrix_actions_of_mem_middle (supported_monomial_degree_bound y)).1, (matrix_actions_of_mem_middle (supported_monomial_degree_bound y)).2.1, ad_neg_2, neg_mulVec, show ad D.L ℚ D.w *ᵥ _ = _ from supported_monomial_degree_bound y, mulVec_zero] at d
    have s := add_mem (dot_product_singleton_words (D := D) (ad D.L ℚ x *ᵥ scaled_corrections_mem_valuation_subring D ℚ *ᵥ y)) (dot_product_singleton_words y)
    rw [show y = BinaryPolynomial_1 D ℚ *ᵥ ad D.L ℚ x *ᵥ scaled_corrections_mem_valuation_subring D ℚ *ᵥ y + BinaryPolynomial_1 D ℚ *ᵥ y - ad D.L ℚ x *ᵥ scaled_corrections_mem_valuation_subring D ℚ *ᵥ y by
      linear_combination (norm := module) o - d - exists_approx_of_decomposition_invariant (D := D) y, mulVec_sub, fix _ s, hm.exists_integral_commutator_expansion, mulVec_sub, k _ _ p', (exists_evaluation_multiplier s).1, sub_zero]
  refine ⟨hm, fix, hi, ?_, m'⟩
  have := hi (x + D.w) (by rw [mulVec_add, p, exists_uniform_valuation_bound_of_is_algebraic, neg_add_cancel])
  rwa [mulVec_add, mulVec_add, p', neg_add_eq_zero, eq_comm] at this
section
variable {e} {F : Fin r → Matrix (Fin n) (power_series_order_ideal g) ℚ} (hF : compatible_presentation_maps e F)
include hF
omit a h₀ in
theorem compatible_presentation_maps.ext {A A' : upper_half_plane_relation g ℚ} (h : ∀ y, local_matrix_subgroup D ℚ *ᵥ y = 0 → A * complex_coordinate_components e y = A' * complex_coordinate_components e y) : A = A' := matrix_ext_of_eval_eq fun v => by
  rw [← one_mulVec v, ← hF.1, sum_mulVec, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mulVec_mulVec, closed_translate_of_normal]
  exact funext fun i => congrFun (congrFun (h _ (matrix_actions_of_mem_middle (hF.2.1 j v)).1) i) j
omit a h₀ in
theorem compatible_presentation_maps.graded_generators_of_bounded (j) : exists_factorial_unit_threshold_of_std e F u * is_algebraic_of_mem_adjoin_1 e j = is_algebraic_of_mem_adjoin_1 e j * (u * scaled_corrections_mem_valuation_subring D ℚ) := by
  rw [exists_factorial_unit_threshold_of_std, Matrix.sum_mul, Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> rw [Matrix.mul_assoc, hF.2.2]
  exacts [by rw [if_pos rfl, Matrix.mul_assoc], by simp [o]]
variable (q : RationalGradedStabilizer D μ₀ u) (i : u * u' = 1)
include q
omit h₀ in
theorem compatible_presentation_maps.exists_uniform_exponent_for_matrix_coefficients (y) : exists_factorial_unit_threshold_of_std e F u * complex_coordinate_components e y = complex_coordinate_components e (u *ᵥ scaled_corrections_mem_valuation_subring D ℚ *ᵥ y) ∧ (local_matrix_subgroup D ℚ *ᵥ y = 0 → exists_factorial_unit_threshold_of_std e F u * complex_coordinate_components e y = complex_coordinate_components e (u *ᵥ y)) := by
  have := (saturation_of_divisor_data e (A := exists_factorial_unit_threshold_of_std e F u) (x := y) (y := u *ᵥ scaled_corrections_mem_valuation_subring D ℚ *ᵥ y)).2 fun j => by simp only [mulVec_mulVec, hF.graded_generators_of_bounded]
  refine ⟨this, fun o => ?_⟩
  conv_rhs => rw [← exists_approx_of_decomposition_invariant (D := D) y, o, zero_add, mulVec_add, q.fix _ (dot_product_singleton_words y), map_add, (commuting_nilpotent_derivation_reduction e a (prod_ratio_le_of_pointwise_le e a (dot_product_singleton_words y))).2.1, add_zero, ← this]
theorem compatible_presentation_maps.preserves_sum_symplectic_forms : (exists_factorial_unit_threshold_of_std e F u)ᵀ * (∑ j, (is_algebraic_of_mem_adjoin_1 e j * F j)ᵀ * -J (Fin g) ℚ * (is_algebraic_of_mem_adjoin_1 e j * F j)) * exists_factorial_unit_threshold_of_std e F u =
    ∑ j, (is_algebraic_of_mem_adjoin_1 e j * F j)ᵀ * -J (Fin g) ℚ * (is_algebraic_of_mem_adjoin_1 e j * F j) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => exists_endomorphism_of_transcendence_basis fun x y => ?_
  have o := fun x => (matrix_actions_of_mem_middle (hF.2.1 j x)).1
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc _ _ (exists_factorial_unit_threshold_of_std e F u), ← (hF.bracket_eq_zero_of_fixed_by_pow a).1 ⟨_, hF.graded_generators_of_bounded⟩]
  simp only [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, (saturation_of_divisor_data e).1 ((hF.exists_uniform_exponent_for_matrix_coefficients a q _).2 (o _)), coefficient_bound_of_algebraic_independence]
  rw [abs_sum_le_of_forall_le e a h₀ (o _) (o _), abs_sum_le_of_forall_le e a h₀ (q.hi _ (o _)) (q.hi _ (o _)), ← q.hm.exists_integral_commutator_expansion, q.fix _ (ad_mem_add_grade (hF.2.1 j x) (hF.2.1 j y))]
include i
theorem compatible_presentation_maps.gaussian_twist_jet (x) : exists_factorial_unit_threshold_of_std e F u * theta_polynomial_criterion e x = theta_polynomial_criterion e (u *ᵥ x) * exists_factorial_unit_threshold_of_std e F u := hF.ext fun y o => by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, measure_estimate_of_continuous_graph e a h₀ x o, (hF.exists_uniform_exponent_for_matrix_coefficients a q y).2 o, measure_estimate_of_continuous_graph e a h₀ _ (q.hi _ o), q.exists_ring_maps_with_nilpotent_images i, ← q.hm.exists_integral_commutator_expansion, ← mulVec_smul, ← mulVec_sub,
    (hF.exists_uniform_exponent_for_matrix_coefficients a q _).2 (by rw [mulVec_sub, mulVec_smul, (exists_uniform_witnesses x y).1, o]; simp)]
theorem compatible_presentation_maps.rel (s : exists_factorial_unit_threshold_of_std e F u ∈ symplecticGroup (Fin g) ℚ) (x) : e.ρ (u *ᵥ x) * rel_index_bound_and_finite_cover (exists_factorial_unit_threshold_of_std e F u) (-complex_coordinate_components e (u *ᵥ D.w)) (-(2 : ℚ)⁻¹ • zero_free_polydisc_iff_ring_bifiltration e (u *ᵥ D.w)) =
    rel_index_bound_and_finite_cover (exists_factorial_unit_threshold_of_std e F u) (-complex_coordinate_components e (u *ᵥ D.w)) (-(2 : ℚ)⁻¹ • zero_free_polydisc_iff_ring_bifiltration e (u *ᵥ D.w)) * e.ρ x := by
  have w := (gram_form_eq_quadratic_of_sum e a h₀ (u *ᵥ D.w)).trans (((a.l.scalar_field_condition g r).1 ℚ _ (-1) 0 _ _ _ _ _ _).2.1.2 ⟨by
    rw [q.exists_ring_maps_with_nilpotent_images i]; exact (((a.l.scalar_field_condition g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((gram_form_eq_quadratic_of_sum e a h₀ _).symm.trans (weighted_coloring_bound e a))).1, rfl, rfl, rfl⟩)
  have k := fun x => (commuting_nilpotent_derivation_reduction e a (representation_commutator_formula e a w (gram_form_eq_quadratic_of_sum e a h₀ (u *ᵥ x)))).2
  simp only [← q.hm.exists_integral_commutator_expansion, q.exists_ring_maps_with_nilpotent_images i, show theta_polynomial_criterion e (u *ᵥ D.w) = 0 by rw [← (coordinate_components_invariant_1 e a _).1, q.w, (commuting_nilpotent_derivation_reduction e a (weighted_coloring_bound e a)).1], ad_mul_vec_decomposition, mulVec_add, mulVec_smul,
    q.fix _ (dot_product_singleton_words _), map_add, map_smul, (coordinate_components_invariant_1 e a _).2.2, (commuting_nilpotent_derivation_reduction e a (prod_ratio_le_of_pointwise_le e a (dot_product_singleton_words _))).2.1, ← (hF.exists_uniform_exponent_for_matrix_coefficients a q _).1] at k
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := k x
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (k (scaled_corrections_mem_valuation_subring D ℚ *ᵥ x)).2
  rw [(matrix_actions_of_mem_middle (supported_monomial_degree_bound x)).2.1, (commuting_nilpotent_derivation_reduction e a (pow_ratio_bounds_of_mul_eq e a (supported_monomial_degree_bound x))).2.2, refinement_vanishes_on_successor (k := 0) (supported_monomial_degree_bound x), ← (hF.exists_uniform_exponent_for_matrix_coefficients a q _).1] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  rw [gram_form_eq_quadratic_of_sum e a h₀ x, exists_alg_equiv_of_fixed_values a s _ _ _ _ _ (translated_form_symmetric e a x).2.1, gram_form_eq_quadratic_of_sum e a h₀ (u *ᵥ x), q.exists_ring_maps_with_nilpotent_images i, hF.gaussian_twist_jet a h₀ q i,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det s)]
  replace shifted_commutator_sandwich_eq_zero : complex_coordinate_components e (u *ᵥ x) = exists_factorial_unit_threshold_of_std e F u * complex_coordinate_components e x - theta_polynomial_criterion e (u *ᵥ x) * -complex_coordinate_components e (u *ᵥ D.w) + -exists_ring_maps_with_nilpotent_images D ℚ x • -complex_coordinate_components e (u *ᵥ D.w) := by
    rw [Matrix.mul_neg]; rw [Matrix.zero_mul] at shifted_commutator_sandwich_eq_zero; linear_combination (norm := module) -shifted_commutator_sandwich_eq_zero
  rw [shifted_commutator_sandwich_eq_zero] at mul_106 ⊢
  congr 2
  simp only [bilinear_operation_bound, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul,
    transpose_add, transpose_sub, transpose_neg, transpose_smul] at mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection ⊢
  linear_combination (norm := module) -(2 : ℚ)⁻¹ • mul_106 - (2 : ℚ)⁻¹ • ad_mul_vec_eq_inclusion_mul_ad_mul_projection
end
theorem lift : ∃ N, 0 < N ∧ ∀ γ : matrix_transformation_group n, real_matrix_condition D μ₀ (γ.1.map Int.cast) → real_matrix_condition D μ₀ (γ⁻¹.1.map Int.cast) → ConjugatePeriodLattice N γ.1 1 →
    ∃ (β : GermExpressionBound (g + r)) (δ : matrix_transformation_group B.D.n), laurent_series_compatible β ∧ finite_scale_index.real_matrix_condition B.D.L B.D.y₀ δ ∧ Bou_100 e (exists_derivation_over_algebraic_extension β.1) (inv_height_bound_iff_mul_mem δ) (inv_height_bound_iff_mul_mem γ) := by
  obtain ⟨F, hF⟩ := ordered_iso_mul_inv e a
  obtain ⟨s, hs⟩ := valuation_bound_of_derivation_stability e
  generalize hK : ∑ j, (is_algebraic_of_mem_adjoin_1 e j * F j)ᵀ * -J (Fin g) ℚ * (is_algebraic_of_mem_adjoin_1 e j * F j) = K
  have pd : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, (minpoly_eq_of_monic_irreducible ℝ K * complex_of_rooted_direction_system (local_component_lifting (e.σ μ).1)).PosDef := fun μ m => by
    convert pos_def_sum_congruences (symplectic_product_pos_def e a m) (E := fun j => minpoly_eq_of_monic_irreducible ℝ (is_algebraic_of_mem_adjoin_1 e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show minpoly_eq_of_monic_irreducible ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change minpoly_eq_of_monic_irreducible ℝ _ * _ = _
    rw [map_rational_matrix_mul_1 _ (is_algebraic_of_mem_adjoin_1 e j * F j), map_rational_matrix_mul_1 _ (-J _ ℚ), matrix_base_change_transpose, mul_assoc, hF.real_lift_commutes_with_period a h₀ m]
    simp only [mul_assoc]
  have cm := fun μ (m : μ ∈ prime_quotient_substitution_relations D μ₀) => valuation_eval_degree_bound (by simp [← hK, transpose_sum, mul_assoc, -transpose_mul, transpose_mul (_ : upper_half_plane_relation g ℚ)])
    (by simp) (pd μ m) (symplectic_product_pos_def e a m)
  obtain ⟨M, hM, h⟩ := exists_positive_of_backward_orbit (congruence_orbit_bound K (K⁻¹ * -J (Fin g) ℚ))
  have mem_span_bounded_kernel_vectors : IsLinearMap ℚ (exists_factorial_unit_threshold_of_std e F) := ⟨by simp [exists_factorial_unit_threshold_of_std, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib], by simp [exists_factorial_unit_threshold_of_std, Finset.smul_sum]⟩
  obtain ⟨N, hN, ⟨h1, h2⟩, h3, h4⟩ := exists_positive_of_backward_orbit (polynomial_backward_orbit_and (polynomial_backward_orbit_and (backward_orbit_generated_algebra mem_span_bounded_kernel_vectors hM) (backward_orbit_generated_algebra (f := fun X : transform_compatible n ℚ => e.α * X * s)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos)) (polynomial_backward_orbit_and
    (backward_orbit_generated_algebra (f := fun X : transform_compatible n ℚ => complex_coordinate_components e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos)
    (backward_orbit_generated_algebra (f := fun X : transform_compatible n ℚ => zero_free_polydisc_iff_ring_bifiltration e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos)))
  refine ⟨N, hN, fun γ A A' c => ?_⟩
  have q := skew_adjoint_of_hermitian_contraction e a h₀ A
  have q' := skew_adjoint_of_hermitian_contraction e a h₀ A'
  obtain ⟨i, i'⟩ := matrix_mul_inv_and_inv_mul γ
  have c : GeneratedFunctionAlgebra N (inv_height_bound_iff_mul_mem γ - 1) := rational_congruence_of_entrywise_dvd c
  have c' : GeneratedFunctionAlgebra N (inv_height_bound_iff_mul_mem γ⁻¹ - 1) := by simpa [sub_mul, i] using (c.bifiltration_and_deriv_compatibility_of_over (B := inv_height_bound_iff_mul_mem γ⁻¹) (generated_algebra_of_integral _)).exi_106
  generalize inv_height_bound_iff_mul_mem γ = u, inv_height_bound_iff_mul_mem γ⁻¹ = u' at q q' i i' c c'
  have m := mem_connectedComponentIn h₀
  replace h1 : ∀ X, GeneratedFunctionAlgebra N (X - 1) → GeneratedFunctionAlgebra M (exists_factorial_unit_threshold_of_std e F X - 1) ∧ GeneratedFunctionAlgebra 1 (exists_factorial_unit_threshold_of_std e F X) ∧ GeneratedFunctionAlgebra 1 (e.α * X * s) := fun X c => by
    have := h1 _ c
    rw [mem_span_bounded_kernel_vectors.map_sub, show exists_factorial_unit_threshold_of_std e F 1 = 1 by simpa [exists_factorial_unit_threshold_of_std] using hF.1] at this
    exact ⟨this, by simpa using this.tendsto_of_flat_valuation_transfer.add exists_bounded_weight_map, by simpa [Matrix.mul_sub, Matrix.sub_mul, hs] using (h2 _ c).tendsto_of_flat_valuation_transfer.add exists_bounded_weight_map⟩
  have sec_103 : ad_intertwine_mul_vec (minpoly_eq_of_monic_irreducible ℂ u *ᵥ μ₀) = minpoly_eq_of_monic_irreducible ℝ u *ᵥ ad_intertwine_mul_vec μ₀ := eq_of_rational_dual_eq fun φ => by
    rw [map_sum_mul_of_mem_subfield]
    exact .trans (by rw [mulVec_smul]; rfl) (map_sum_mul_of_mem_subfield (φ ∘ₗ reLm.restrictScalars ℚ) u ((2 * I) • μ₀))
  have sp : exists_factorial_unit_threshold_of_std e F u ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.mem_iff'.2 (by
    have k := hK ▸ hF.preserves_sum_symplectic_forms a h₀ q
    have k' := mul_eq_one_comm.1 (det_pairing_change_frame (pd _ m))
    have := h _ _ _ _ (hF.ext fun y o => by
      rw [Matrix.mul_assoc, (hF.exists_uniform_exponent_for_matrix_coefficients a q' y).2 o, (hF.exists_uniform_exponent_for_matrix_coefficients a q _).2 (q'.hi _ o), mulVec_mulVec, i, one_mulVec, Matrix.one_mul])
      (h1 _ c).1 (h1 _ c').2.1 k (pd _ q.mem) (cm _ m) (cm _ q.mem)
      (eq_of_rat_linear_forms fun φ => by rw [map_mul_rational, map_mul_algebra_map_matrix, map_theta_polynomial e a m, map_theta_polynomial e a q.mem, sec_103, map_sum_mul_of_mem_subfield, hF.gaussian_twist_jet a h₀ q i])
    linear_combination (norm := noncomm_ring) (exists_factorial_unit_threshold_of_std e F u)ᵀ * K * this + k * K⁻¹ * J (Fin g) ℚ + k' * J (Fin g) ℚ -
      (exists_factorial_unit_threshold_of_std e F u)ᵀ * k' * J (Fin g) ℚ * exists_factorial_unit_threshold_of_std e F u)
  have b := (h3 _ c).exi_106
  have d := (h4 _ c).cont_diff_at_smul_fderiv_apply (-2⁻¹)
  rw [sub_mulVec, one_mulVec, map_sub] at b d
  rw [(commuting_nilpotent_derivation_reduction e a (weighted_coloring_bound e a)).2.1, sub_zero] at b
  rw [(commuting_nilpotent_derivation_reduction e a (weighted_coloring_bound e a)).2.2, sub_zero] at d
  obtain ⟨β, p, e1⟩ := exists_compatible_lift_1 (by simpa using GeneratedFunctionAlgebra.add (block_matrix_entries_mem_algebra (h1 _ c).1.tendsto_of_flat_valuation_transfer b.tendsto_of_flat_valuation_transfer ((b.tendsto_of_flat_valuation_transfer.trdeg_of_independent_coordinate_polynomials.bifiltration_and_deriv_compatibility_of_over symplectic_matrix_mem_generated_algebra).bifiltration_and_deriv_compatibility_of_over (h1 _ c).2.1)
      ((d.mono (-1) (by simp)).fg_adjoin_and_is_transcendence_basis ((((b.trdeg_of_independent_coordinate_polynomials.bifiltration_and_deriv_compatibility_of_over symplectic_matrix_mem_generated_algebra).bifiltration_and_deriv_compatibility_of_over b.tendsto_of_flat_valuation_transfer).cont_diff_at_smul_fderiv_apply _).mono 1 (by simp)))) exists_bounded_weight_map)
    ((((a.l.group_field_condition g r).1 ℚ).1 _).2 ⟨_, sp, -complex_coordinate_components e (u *ᵥ D.w), -(2 : ℚ)⁻¹ • zero_free_polydisc_iff_ring_bifiltration e (u *ᵥ D.w), (translated_form_symmetric e a _).2.2.smul _, rfl⟩)
  obtain ⟨δ, e2⟩ := exists_integral_transform_lift (h1 _ c).2.2 (h1 _ c').2.2 (by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← q.exists_bounded_projective_scaling e i hs, Matrix.mul_assoc e.α, i, Matrix.mul_one, hs])
  have R : Bou_100 e (exists_derivation_over_algebraic_extension β.1) (inv_height_bound_iff_mul_mem δ) u := ⟨e2 ▸ q.exists_bounded_projective_scaling e i hs, e1 ▸ hF.rel a h₀ q i sp⟩
  refine ⟨β, δ, p, transformation_condition_of_mem (fun x => matrix_ext_of_eval_eq fun y => ?_) (derivation_tower_empty_tail e m).1.2 ?_, R⟩
  · rw [← one_mulVec x, ← one_mulVec y, ← hs]
    simp only [← mulVec_mulVec, ← complex_embedding_intertwines_ad, ← R.exists_bounded_projective_scaling, q.hm.exists_integral_commutator_expansion]
  · convert (derivation_tower_empty_tail e q.mem).1.2 using 1
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [arithmeticAction_1, ← cast_group_matrix_eq, ← mulVec_smul, ← matrix_mul_vec_eq_twice_component e m, ← matrix_mul_vec_eq_twice_component e q.mem, sec_103, mulVec_mulVec, ← map_rational_matrix_mul_1, R.1]
end ArithmeticMatrix.ProjectiveVarieties_1
