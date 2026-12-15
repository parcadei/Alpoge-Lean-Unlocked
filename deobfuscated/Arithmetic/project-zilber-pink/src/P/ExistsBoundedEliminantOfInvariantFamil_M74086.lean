import P.PolynomialExpressionBoundMapOfMonomial_M88561
import P.EmbeddingWeightHypotheses_M35156

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.S
open Matrix Complex finite_scale_index finite_scale_index.L Set Filter Topology
open SiegelGeometry (power_series_order_ideal upper_half_plane_relation PlaceSpecialization exi_130 complex_of_rooted_direction_system coefficientNorm_1)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound block_coordinate_linearity_and_recovery exists_action_period_matrix_bound upper_half_plane_action_laws exists_nonzero_twisted_power_sum local_component_lifting elliptic_quotient_parameter is_semisimple_ad_of_commuting theta_coordinate_value_pow_four_transform)
variable {n m g r : ℕ} {D : ApproximateRootTranslations n} {y y₀ v v₀ : complex_coordinate_condition n ℝ} {s s₀ μ : complex_coordinate_condition n ℂ}

theorem vanishing_of_principal_part_basis (h : PrincipalPartBasis D y) : exists_ring_maps_with_nilpotent_images D ℝ y = 0 := by_contra fun c => by
  have a : ∀ s ∈ G D ℝ 2, s = 0 := fun s q =>
    (smul_eq_zero.1 ((refinement_smul_identity (nhds_within_eq_of_generation_bounds h) y q).symm.trans (h.2.2.2 s q))).resolve_left (mul_ne_zero two_ne_zero c)
  have b : ∀ v ∈ G D ℝ 1, v = 0 := fun v q => by_contra fun z => by
    simpa [a _ (ad_mem_add_grade q (ad_mem_add_grade (j := 0) h.1 q)), -mulVec_mulVec] using (h.2.2.1.choose_spec v q).2 z
  have e : W D ℝ = 0 := matrix_ext_of_eval_eq fun u => by rw [← exists_approx_of_decomposition_invariant (D := D) u, a _ (dot_product_singleton_words u), b _ (supported_monomial_degree_bound u), add_zero, add_zero, mem_weight_space_iff.1 (local_matrix_mul_vec_mem u)]; simp
  exact c (by rw [multilinear_map_list_sum, dot_killing_mul_vec_eq_trace_2 y, ← W, e]; simp)
theorem refinement_vanishes_on_domain (h : PrincipalPartBasis D y) : exists_ring_maps_with_nilpotent_images D ℂ (block_mem_lie_algebra_iff y) = 0 := (map_coordinate_refinement ofRealHom y).symm.trans (by rw [vanishing_of_principal_part_basis h, map_zero])
theorem phase_coefficient_condition {k : ℕ} (h : v ∈ G D ℝ k) : block_mem_lie_algebra_iff v ∈ G D ℂ k := map_mem_generated_group ofRealHom h
theorem eventually_generated_degree_bound_1 (h : GeneratedDegreeBound D y v) : ∀ᶠ χ in 𝓝 v, GeneratedDegreeBound D y χ := by
  have := ((isCompact_sphere (0 : complex_coordinate_condition n ℝ) 1).inter_right (G D ℝ 1).closed_of_finiteDimensional).eventually_forall_of_forall_eventually
    (x₀ := v) (P := fun χ u => 0 < χ ⬝ᵥ ad D.L ℝ u *ᵥ ad D.L ℝ y *ᵥ u) fun u q => continuous_const.continuousAt.eventually_lt
      (continuous_fst.dotProduct (((matrix_to_derivation_polynomial D.L ℝ).continuous_of_finiteDimensional.comp continuous_snd).matrix_mulVec
        (continuous_const.matrix_mulVec continuous_snd))).continuousAt (h u q.2 (by rintro rfl; simpa using q.1))
  refine this.mono fun χ a u q z => ?_
  have p := norm_pos_iff.2 z
  have := a (‖u‖⁻¹ • u) ⟨by simp [norm_smul, p.ne'], (G D ℝ 1).smul_mem _ q⟩
  rw [ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 p)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 p)).1 this)
def FilteredValuationUnit (D : ApproximateRootTranslations n) (χ : Fin r → complex_coordinate_condition n ℚ) : Prop := (r = 0 ∧ D.w = 0) ∨ (r ≠ 0 ∧ exists_ring_maps_with_nilpotent_images D ℚ D.w = 1 ∧
  ∃ N : ℕ, ∀ i, ∃ j j', ∀ x : complex_coordinate_condition n ℚ, x i = N * (2 * (2 * χ j ⬝ᵥ x) - 2 * (2 * χ j' ⬝ᵥ x)))
theorem exists_bounded_eliminant_of_invariant_family (h : PrincipalPartBasis D y) : ∃ (r : ℕ) (χ : Fin r → complex_coordinate_condition n ℚ), (∀ j, GeneratedDegreeBound D y (derivation_valuation_bound_mono ℝ (χ j))) ∧ FilteredValuationUnit D χ := by
  obtain w | w := nhds_within_eq_of_generation_bounds h
  · exact ⟨0, isEmptyElim, isEmptyElim, .inl ⟨rfl, w⟩⟩
  obtain ⟨χ, p⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (eventually_generated_degree_bound_1 (D := D) (y := y) fun u q => (h.2.2.1.choose_spec u q).2)
  obtain ⟨N, q⟩ := (eventually_all.2 fun i : Fin n => (show Tendsto (fun N : ℕ => derivation_valuation_bound_mono ℝ χ + (1 / ((N : ℝ) + 1)) • Pi.single i 4⁻¹)
    atTop (𝓝 (derivation_valuation_bound_mono ℝ χ)) by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (Pi.single i 4⁻¹ : complex_coordinate_condition n ℝ)).const_add (derivation_valuation_bound_mono ℝ χ)).eventually
      (eventually_generated_degree_bound_1 p)).exists
  refine ⟨n + 1, Fin.cons χ fun i => χ + (1 / ((N : ℚ) + 1)) • Pi.single i 4⁻¹, Fin.cases p fun i => ?_,
    .inr ⟨n.succ_ne_zero, w, N + 1, fun i => ⟨i.succ, 0, fun x => ?_⟩⟩⟩
  · convert q i using 1
    funext j
    by_cases e : j = i <;> simp [derivation_valuation_bound_mono, e]
  · simp only [Fin.cons_succ, Fin.cons_zero, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
    push_cast; field_simp; ring

def twisted_mul_iterate (D : ApproximateRootTranslations n) (y v : complex_coordinate_condition n ℝ) (s : complex_coordinate_condition n ℂ) : complex_coordinate_condition n ℂ :=
  ((1 + ad D.L ℂ s) * (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal) *ᵥ fun i => -I * y i - D.w i / 2
theorem iterate_mul_ad_formula (h : PrincipalPartBasis D y) (wed_100 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) :
    local_matrix_subgroup D ℂ *ᵥ twisted_mul_iterate D y v s = -I • block_mem_lie_algebra_iff y - (2 : ℂ)⁻¹ • derivation_valuation_bound_mono ℂ D.w ∧
    scaled_corrections_mem_valuation_subring D ℂ *ᵥ twisted_mul_iterate D y v s = I • ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ block_mem_lie_algebra_iff v + (2 : ℂ)⁻¹ • block_mem_lie_algebra_iff v ∧
    BinaryPolynomial_1 D ℂ *ᵥ twisted_mul_iterate D y v s = (I / 2) • ad D.L ℂ (block_mem_lie_algebra_iff v) *ᵥ ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ block_mem_lie_algebra_iff v + s := by
  have a := phase_coefficient_condition (k := 0) h.1
  have b := phase_coefficient_condition wed_100
  have c : _ ∈ G D ℂ 1 := ad_mem_add_grade (j := 0) (k := 1) a b
  have d : _ ∈ G D ℂ 2 := ad_mem_add_grade (j := 1) (k := 1) b c
  have := lift_unique_of_jacobian (sub_mem (Submodule.smul_mem _ (-I) a) (Submodule.smul_mem _ (2 : ℂ)⁻¹ wei_121)) (add_mem (Submodule.smul_mem _ I c)
    (Submodule.smul_mem _ (2 : ℂ)⁻¹ b)) (add_mem (Submodule.smul_mem _ (I / 2) d) hs)
  refine (congrArg (fun z => local_matrix_subgroup D ℂ *ᵥ z = _ ∧ scaled_corrections_mem_valuation_subring D ℂ *ᵥ z = _ ∧ BinaryPolynomial_1 D ℂ *ᵥ z = _) ?_).mp this
  have e : (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal = 1 + ad D.L ℂ (block_mem_lie_algebra_iff v) + (2 : ℂ)⁻¹ • ad D.L ℂ (block_mem_lie_algebra_iff v) ^ 2 := by
    change ofRealHom.mapMatrix _ = _
    rw [map_add, map_add, map_one, map_matrix_half_smul, map_pow, ad_complexification]; rfl
  rw [twisted_mul_iterate, e, show (fun i => -I * y i - D.w i / 2) = -I • block_mem_lie_algebra_iff y - (2 : ℂ)⁻¹ • derivation_valuation_bound_mono ℂ D.w from
    funext fun i => by simp [block_mem_lie_algebra_iff, derivation_valuation_bound_mono, div_eq_inv_mul]]
  simp only [← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_sub, mulVec_smul, mulVec_neg, adjoint_weight_vector b,
    adjoint_weight_vector hs, ad_mul_vec_eq_neg_swap (block_mem_lie_algebra_iff v) (block_mem_lie_algebra_iff y), ad_mul_vec_eq_neg_swap s (block_mem_lie_algebra_iff y), ad_mul_vec_self_1, adjoint_mul_vec_zero hs b, adjoint_mul_vec_zero hs c, ad_mul_vec_eq_zero_of_grade_two hs d,
    refinement_smul_identity (nhds_within_eq_of_generation_bounds h) _ hs, refinement_vanishes_on_domain h, mulVec_zero]
  module
theorem analytic_action_orthogonality (h : PrincipalPartBasis D y₀) (wed_100 : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) :
    μ ∈ prime_quotient_substitution_relations D (twisted_mul_iterate D y₀ v₀ s₀) ↔ ∃ y ∈ val_166 D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = twisted_mul_iterate D y v s := by
  have p : ∀ {y v s}, PrincipalPartBasis D y → v ∈ G D ℝ 1 → s ∈ G D ℂ 2 → (fun i => -((local_matrix_subgroup D ℂ *ᵥ twisted_mul_iterate D y v s) i).im) = y := fun a b c => by
    rw [(iterate_mul_ad_formula a b c).1]; funext i; simp [block_mem_lie_algebra_iff, derivation_valuation_bound_mono]
  refine ⟨fun q => ?_, ?_⟩
  · obtain ⟨y, v, s, a, b, c, rfl⟩ := connectedComponentIn_subset _ _ q
    refine ⟨y, (isPreconnected_connectedComponentIn.image (fun μ i => -((local_matrix_subgroup D ℂ *ᵥ μ) i).im) (by fun_prop)).subset_connectedComponentIn
      ⟨_, mem_connectedComponentIn (F := homogeneous_system_of_integral_extension D) ⟨_, _, _, h, wed_100, hs, rfl⟩, p h wed_100 hs⟩ ?_ ⟨_, q, p a b c⟩, v, b, s, c, rfl⟩
    rintro _ ⟨_, q, rfl⟩
    obtain ⟨y, v, s, a, b, c, rfl⟩ := connectedComponentIn_subset _ _ q
    exact (congrArg (PrincipalPartBasis D) (p a b c)).mpr a
  · rintro ⟨y, a, v, b, s, c, rfl⟩
    refine ((isPreconnected_connectedComponentIn.prod ((G D ℝ 1).convex.isPreconnected.prod
      ((G D ℂ 2).restrictScalars ℝ).convex.isPreconnected)).image (fun t => twisted_mul_iterate D t.1 t.2.1 t.2.2)
      (Continuous.continuousOn ?_)).subset_connectedComponentIn ⟨(y₀, v₀, s₀), ⟨mem_connectedComponentIn h, wed_100, hs⟩, rfl⟩ ?_
        ⟨(y, v, s), ⟨a, b, c⟩, rfl⟩
    · unfold twisted_mul_iterate ad; fun_prop
    · rintro _ ⟨t, q, rfl⟩
      exact ⟨_, _, _, val_166.integral_factor_of_commuting_transform q.1, q.2.1, q.2.2, rfl⟩
theorem exists_period_of_complex_structure {X : upper_half_plane_relation g ℝ} (h : X * X = -1) (p : (-(J (Fin g) ℝ * X)).PosDef) : ∃ τ ∈ exi_130 g, complex_of_rooted_direction_system τ = X := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, X = fromBlocks a b c d := ⟨_, _, _, _, X.fromBlocks_toBlocks.symm⟩
  have e : -(J (Fin g) ℝ * fromBlocks a b c d) = fromBlocks c d (-a) (-b) := by simp [J, fromBlocks_multiply, fromBlocks_neg]
  rw [e] at p
  have pc : c.PosDef := p.submatrix Sum.inl_injective
  have u := pc.det_pos.ne'.isUnit
  have s1 : cᵀ = c := pc.1
  have s2 : dᵀ = -a := (isHermitian_fromBlocks_iff.1 p.1).2.1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj, neg_zero] at h
  have e1 : d = -(c * (a * c⁻¹)) := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left h.2.2.1, neg_mul, neg_neg, mul_nonsing_inv_cancel_right _ _ u]
  have e2 : (a * c⁻¹)ᵀ = a * c⁻¹ := by
    rw [transpose_mul, transpose_nonsing_inv, s1, ← neg_neg aᵀ, ← transpose_neg, ← s2, transpose_transpose, e1, neg_neg,
      nonsing_inv_mul_cancel_left _ _ u]
  have spe_100 : c⁻¹ᵀ = c⁻¹ := pc.inv.1
  obtain ⟨τ, r, i⟩ : ∃ τ : SiegelGeometry.WittCoordinateLift g, τ.map re = a * c⁻¹ ∧ τ.map im = c⁻¹ := ⟨Matrix.of fun i j => ⟨_, _⟩, rfl, rfl⟩
  refine ⟨τ, ⟨Matrix.ext fun k l => Complex.ext ?_ ?_, i ▸ pc.inv⟩, ?_⟩
  · rw [← r] at e2; exact congrFun (congrFun e2 k) l
  · rw [← i] at spe_100; exact congrFun (congrFun spe_100 k) l
  rw [complex_of_rooted_direction_system, r, i, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_right _ _ u, ← e1, ← mul_assoc,
    eq_sub_of_add_eq h.1, sub_mul, mul_nonsing_inv_cancel_right _ _ u]
  simp
theorem period_eq_of_valuation_comparison (l : coefficientNorm_1) {τ τ' : SiegelGeometry.WittCoordinateLift g} (h : τ ∈ exi_130 g) (h' : τ' ∈ exi_130 g) (c : complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ' = complex_of_rooted_direction_system τ' * complex_of_rooted_direction_system τ) : τ = τ' := by
  obtain ⟨a, -, b, -⟩ := (l g).1 τ h
  obtain ⟨a', -, b', -⟩ := (l g).1 τ' h'
  refine (l g).2.1 h h' (sub_eq_zero.1 ((b.add b').isUnit.mul_right_eq_zero.1 ?_))
  simp only [SiegelGeometry.finite_type_of_open_fiber_point]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (c - a + a')
theorem matrix_eq_of_twisted_sums {a b : Type} : Function.Injective (exists_nonzero_twisted_power_sum : Matrix a b ℝ → _) := map_injective ofReal_injective
theorem real_matrix_map_mul {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ) : exists_nonzero_twisted_power_sum (A * B) = exists_nonzero_twisted_power_sum A * exists_nonzero_twisted_power_sum B :=
  Matrix.map_mul (f := ofRealHom)
theorem eq_of_transfer_invariant (l : coefficientNorm_1) (M : block_coordinate_linearity_and_recovery) (lie_word_functional_list : exists_action_period_matrix_bound) (analytic_index_list_1 : upper_half_plane_action_laws) : InjOn is_admissible_matrix.transfer_invariant_valuation_predicate (theta_coordinate_value_pow_four_transform g r) := fun T h T' h' e => by
  rw [(analytic_index_list_1 g r T h).2.2.1, (analytic_index_list_1 g r T' h').2.2.1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
  have a : local_component_lifting T = local_component_lifting T' := (l g).2.1 h.2 h'.2 (matrix_eq_of_twisted_sums e.2.1)
  have b : elliptic_quotient_parameter T = elliptic_quotient_parameter T' := Matrix.ext fun i j => by simpa [exists_nonzero_twisted_power_sum] using congrArg im (congrFun (congrFun e.2.2.1 i) j)
  have c := e.2.2.2
  rw [a, b, sub_left_inj] at c
  rw [← ((lie_word_functional_list g r).1 T h).1, ← ((lie_word_functional_list g r).1 T' h').1, a, b, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) c]

namespace OrthogonalMatrixSplitting
variable (k : OrthogonalMatrixSplitting D g r)
theorem exists_period_matrix_of_cone (h : PrincipalPartBasis D y) (p : ∀ j, GeneratedDegreeBound D y (derivation_valuation_bound_mono ℝ (k.χ j))) : ∃ τ ∈ exi_130 g, complex_of_rooted_direction_system τ = (2 : ℝ) • k.a ℝ y := by
  have e : ∀ j, ∀ u ∈ G D ℝ 1, k.a ℝ y *ᵥ minpoly_eq_of_monic_irreducible ℝ (k.E j) *ᵥ u = minpoly_eq_of_monic_irreducible ℝ (k.E j) *ᵥ ad D.L ℝ y *ᵥ u := fun j u q => by
    rw [k.adjoint_intertwining_eq _ q, vanishing_of_principal_part_basis h, (zero_grade_matrix_actions h.1).1, zero_smul, sub_zero]
  refine exists_period_of_complex_structure (k.ext1 fun j u q => ?_) (PosDef.of_dotProduct_mulVec_pos ?_ fun u z => ?_)
  · have := congrArg (minpoly_eq_of_monic_irreducible ℝ (k.E j) *ᵥ ·) (h.2.2.1.choose_spec u q).1
    simp only [← mulVec_mulVec, smul_mulVec, mulVec_smul, pow_two, e j _ q, e j _ (ad_mem_add_grade (j := 0) h.1 q), neg_mulVec, one_mulVec,
      mulVec_neg] at this ⊢
    linear_combination (norm := module) this
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    have := k.place_specialization_apply (nhds_within_eq_of_generation_bounds h) y
    simp only [PlaceSpecialization, two_smul, transpose_neg, transpose_mul, transpose_add, J_transpose] at this ⊢
    linear_combination (norm := noncomm_ring) this + this
  · obtain ⟨j, c⟩ : ∃ j, minpoly_eq_of_monic_irreducible ℝ (k.F j) *ᵥ u ≠ 0 := by_contra fun c => z (by
      rw [← k.is_unit_of_specialized_block_matrix u]; exact Finset.sum_eq_zero fun j _ => by rw [not_not.1 fun q => c ⟨j, q⟩, mulVec_zero])
    rw [star_trivial, ← k.is_unit_of_specialized_block_matrix u, sum_dotProduct]
    simp only [neg_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, e _ _ (k.graded_generator_bound u), dotProduct_neg, dotProduct_smul,
      dotProduct_sum, k.symplectic_embedding_pairing, smul_ite, smul_zero, neg_ite, neg_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_neg, neg_neg, (matrix_actions_of_mem_middle (k.graded_generator_bound u)).2.1,
      (matrix_actions_of_mem_middle (ad_mem_add_grade (j := 0) h.1 (k.graded_generator_bound u))).2.1]
    refine Finset.sum_pos' (fun i _ => mul_nonneg two_pos.le ?_) ⟨j, Finset.mem_univ j, mul_pos two_pos (p j _ (k.graded_generator_bound u) c)⟩
    by_cases c : minpoly_eq_of_monic_irreducible ℝ (k.F i) *ᵥ u = 0
    exacts [by simp [c, -mulVec_mulVec], (p i _ (k.graded_generator_bound u) c).le]
variable {R : Type} [Field R] [CharZero R] (S : FilteredValuationUnit D k.χ) (M : block_coordinate_linearity_and_recovery)
theorem representation_block_identity (x : complex_coordinate_condition n R) : k.ρ R M x = bounded_aeval_of_common_denominator (-exists_ring_maps_with_nilpotent_images D R (local_matrix_subgroup D R *ᵥ x)) (k.a R (local_matrix_subgroup D R *ᵥ x)) (k.v R (scaled_corrections_mem_valuation_subring D R *ᵥ x)) (k.s R (BinaryPolynomial_1 D R *ᵥ x)) := by
  rw [exists_primitive_root_decomposition, exists_polynomial_circuit_coefficients, valuation_bound_of_derivation_basis, valuation_le_of_power_ratio_mem]; rfl
theorem specialization_components_eq {c : R} {a v S x} : bounded_aeval_of_common_denominator c a v S = k.ρ R M x ↔ (r = 0 ∨ c = -exists_ring_maps_with_nilpotent_images D R x) ∧ a = k.a R x ∧ v = k.v R x ∧ S = k.s R x :=
  ((M g r).1 R _ _ 0 _ _ _ _ _ _).2.1
theorem exists_equal_components {x y : complex_coordinate_condition n R} : k.ρ R M y = k.ρ R M x ↔ (r = 0 ∨ -exists_ring_maps_with_nilpotent_images D R y = -exists_ring_maps_with_nilpotent_images D R x) ∧ k.a R y = k.a R x ∧ k.v R y = k.v R x ∧
    k.s R y = k.s R x := k.specialization_components_eq M
theorem rho_eq_of_mem_level_two {x : complex_coordinate_condition n R} (h : x ∈ G D R 2) : k.ρ R M x = bounded_aeval_of_common_denominator 0 0 0 (k.s R x) := by simp [k.representation_block_identity, exists_evaluation_multiplier h, exists_ring_maps_with_nilpotent_images]
include S
theorem refinement_at_weight_eq_one : r = 0 ∨ exists_ring_maps_with_nilpotent_images D R (derivation_valuation_bound_mono R D.w) = 1 :=
  S.imp And.left fun q => (map_coordinate_refinement (Rat.castHom R) _).symm.trans (by rw [q.2.1, map_one])
theorem localize_at_element : k.a R (derivation_valuation_bound_mono R D.w) = 0 := k.ext1 fun j u q => by
  rw [k.adjoint_intertwining_eq _ q, (k.refinement_at_weight_eq_one S).resolve_left j.pos.ne', (zero_grade_matrix_actions wei_121).1, ← W, mem_weight_space_iff.1 q]; simp
theorem addition_formula_derivatives (lie_word_functional_list : exists_action_period_matrix_bound) (analytic_index_list_1 : upper_half_plane_action_laws) (h : PrincipalPartBasis D y) (wed_100 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) {τ : SiegelGeometry.WittCoordinateLift g} (t : τ ∈ exi_130 g)
    (e : complex_of_rooted_direction_system τ = (2 : ℝ) • k.a ℝ y) : ∃ T ∈ theta_coordinate_value_pow_four_transform g r, local_component_lifting T = τ ∧ elliptic_quotient_parameter T = k.v ℝ v ∧ is_admissible_matrix.transfer_invariant_valuation_predicate T = (2 * I) • k.ρ ℂ M (twisted_mul_iterate D y v s) := by
  obtain ⟨a, b, c, d, -⟩ := (lie_word_functional_list g r).2.1 τ t (k.v ℝ v) (k.s ℂ s) (isSymm_diagonal _)
  obtain ⟨pair_eq_code_of_equality, f1, f2⟩ := iterate_mul_ad_formula h wed_100 hs
  have frame_residual := phase_coefficient_condition (k := 0) h.1
  have v1 := phase_coefficient_condition wed_100
  have e1 : exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) = (2 : ℂ) • k.a ℂ (block_mem_lie_algebra_iff y) := by rw [e, two_smul, two_smul, ← map_add, ← map_add]; exact (k.product_field_automorphism_map_1 ofRealHom _).trans (congrArg _ (funext fun _ => ofReal_add _ _))
  have e2 : exists_nonzero_twisted_power_sum (k.v ℝ v) = k.v ℂ (block_mem_lie_algebra_iff v) := k.map_vector_component ofRealHom v
  have spe_100 : k.v ℂ (ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ block_mem_lie_algebra_iff v) = k.a ℂ (block_mem_lie_algebra_iff y) * k.v ℂ (block_mem_lie_algebra_iff v) := by
    rw [k.vector_component_bracket, ← k.valuation_bound_of_derivation_basis (block_mem_lie_algebra_iff y), (zero_grade_matrix_actions frame_residual).2.1, refinement_vanishes_on_domain h]; simp
  refine ⟨_, a, b, c, ?_⟩
  rw [(analytic_index_list_1 g r _ a).2.2.1, b, c, d, ← map_smul (k.ρ ℂ M), k.representation_block_identity, mulVec_smul, mulVec_smul, mulVec_smul, pair_eq_code_of_equality, f1, f2,
    ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1, real_matrix_map_mul, show exists_nonzero_twisted_power_sum (bilinear_operation_bound _ _) = bilinear_operation_bound (exists_nonzero_twisted_power_sum _) (exists_nonzero_twisted_power_sum _) from bilinear_map_base_change ofRealHom _ _, real_matrix_map_mul, e1, e2]
  simp only [map_smul, map_sub, map_add, k.localize_at_element S, spe_100, k.central_component_lie_bracket (nhds_within_eq_of_generation_bounds h) (block_mem_lie_algebra_iff v), functional_vanishes_on_bracket, refinement_vanishes_on_successor v1, bilinear_operation_bound, Matrix.smul_mul, Matrix.mul_smul,
    transpose_smul]
  refine ⟨(k.refinement_at_weight_eq_one (R := ℂ) S).imp_right fun q => ?_, ?_, ?_, ?_⟩
  · rw [exists_ring_maps_with_nilpotent_images, smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, ← exists_ring_maps_with_nilpotent_images, ← exists_ring_maps_with_nilpotent_images, q, refinement_vanishes_on_domain h]; simp only [smul_eq_mul]; ring
  all_goals match_scalars <;> ring_nf <;> simp
variable {L' : IntegralLieBracket m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} (A : SplitLieQuotient D L' α β) (h : PrincipalPartBasis D y₀)
include A h
theorem inj (x : complex_coordinate_condition n ℚ) (e : k.ρ ℚ M x = 0) (q : α *ᵥ x = 0) : x = 0 := by
  suffices t : x ∈ G D ℚ 0 ∧ ad D.L ℚ x = 0 by
    have z : ad D.L ℝ (derivation_valuation_bound_mono ℝ x) = 0 := (map_matrix_ad (Rat.castHom ℝ) x).symm.trans (by rw [t.2, Matrix.map_zero _ (map_zero _)])
    exact funext fun i => Rat.cast_eq_zero.1 (congrFun (A.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (d := derivation_valuation_bound_mono ℝ x) h (map_mem_generated_group (Rat.castHom ℝ) t.1)
      (A.factor_of_mul_period_eq_zero.2 (by rw [z, mul_zero])) (by simp [dot_killing_mul_vec_eq_trace_2, z]) (by simp [dot_killing_mul_vec_eq_trace_2, z])) i)
  obtain ⟨-, w⟩ | ⟨tendsto_inv_pow_at_top_zero, -, N, p⟩ := S
  · exact ⟨siegel_geometry_of_local_estimates w x, matrix_ext_of_eval_eq fun u => ((A.exists_finite_level_transforms (siegel_geometry_of_local_estimates w x)).1 q u (siegel_geometry_of_local_estimates w u)).trans (zero_mulVec u).symm⟩
  obtain ⟨c, e0, e1, e2⟩ := (k.exists_equal_components M).1 (e.trans (map_zero (k.ρ ℚ M)).symm)
  rw [map_zero] at e0 e1 e2
  have c : exists_ring_maps_with_nilpotent_images D ℚ x = 0 := by simpa [exists_ring_maps_with_nilpotent_images] using c.resolve_left tendsto_inv_pow_at_top_zero
  obtain ⟨j⟩ := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero tendsto_inv_pow_at_top_zero)
  have u : ∀ z, minpoly_eq_of_monic_irreducible ℚ (k.E j) *ᵥ z = 0 → scaled_corrections_mem_valuation_subring D ℚ *ᵥ z = 0 := fun z a => by
    simpa [a, -mulVec_mulVec] using (k.matrix_unit_mul_vec (i := j) (j := j) z).symm
  have deformed_anticommutator : BinaryPolynomial_1 D ℚ *ᵥ x = 0 := funext fun i => by
    obtain ⟨j, j', p⟩ := p i
    have := fun j => (diagonal_apply_eq _ j).symm.trans (congrFun (congrFun e2 j) j)
    rw [p (BinaryPolynomial_1 D ℚ *ᵥ x), ← rational_vector_map_id (k.χ j), ← rational_vector_map_id (k.χ j'), this, this]; simp
  have x0 : x ∈ G D ℚ 0 := by
    rw [← exists_approx_of_decomposition_invariant (D := D) x, deformed_anticommutator, u x (funext fun i => congrFun (congrFun e1 i) j), add_zero, add_zero]; exact local_matrix_mul_vec_mem x
  refine ⟨x0, matrix_ext_of_eval_eq fun z => ?_⟩
  have := k.adjoint_intertwining_eq (j := j) x (supported_monomial_degree_bound z)
  rw [e0, c, (zero_grade_matrix_actions x0).1, zero_smul, sub_zero, zero_mulVec] at this
  rw [← exists_approx_of_decomposition_invariant (D := D) z, mulVec_add, mulVec_add, (A.exists_finite_level_transforms x0).1 q _ (local_matrix_mul_vec_mem z), refinement_smul_identity (nhds_within_eq_of_generation_bounds h) _ (dot_product_singleton_words z), c, ← (matrix_actions_of_mem_middle (ad_mem_add_grade x0 (supported_monomial_degree_bound z))).2.1,
    u _ this.symm]
  simp
theorem eq_of_rho_and_mul_vec_eq {x x' : complex_coordinate_condition n R} (e : k.ρ R M x = k.ρ R M x') (q : minpoly_eq_of_monic_irreducible R α *ᵥ x = minpoly_eq_of_monic_irreducible R α *ᵥ x') : x = x' :=
  sub_eq_zero.1 (eq_zero_of_dual_vanishes fun φ => k.inj S M A h _ (by
    rw [← sub_eq_zero, ← map_sub, ← k.sum_smul_basis_eq_representation] at e
    rw [← k.sum_smul_basis_eq_representation, ← Matrix.map_zero φ φ.map_zero, ← e]
    exact (Finset.sum_congr rfl fun i _ => (map_smul_rat_matrix φ _ _).symm).trans (map_sum φ.mapMatrix _ _).symm)
    (by rw [← map_sum_mul_of_mem_subfield, mulVec_sub, q, sub_self]; exact funext fun _ => φ.map_zero))
theorem rel (l : coefficientNorm_1) (lie_word_functional_list : exists_action_period_matrix_bound) (analytic_index_list_1 : upper_half_plane_action_laws) (p : ∀ j, GeneratedDegreeBound D y₀ (derivation_valuation_bound_mono ℝ (k.χ j))) (wed_100 : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) :
    μ ∈ prime_quotient_substitution_relations D (twisted_mul_iterate D y₀ v₀ s₀) ↔ ∃ x ∈ theta_coordinate_value_pow_four_transform g r ×ˢ finite_scale_index.prime_quotient_substitution_relations L' (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y₀), block_mem_lie_algebra_iff x.2 = I • minpoly_eq_of_monic_irreducible ℂ α *ᵥ μ ∧
      is_admissible_matrix.transfer_invariant_valuation_predicate x.1 = (2 * I) • k.ρ ℂ M μ := by
  have c : ∀ y, block_mem_lie_algebra_iff (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y) = minpoly_eq_of_monic_irreducible ℂ α *ᵥ block_mem_lie_algebra_iff y := fun y => by rw [complexify_mul_vec_1, ← map_rational_transform ofRealHom]; rfl
  have f : ∀ {y v s}, PrincipalPartBasis D y → v ∈ G D ℝ 1 → s ∈ G D ℂ 2 → block_mem_lie_algebra_iff (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y) = I • minpoly_eq_of_monic_irreducible ℂ α *ᵥ twisted_mul_iterate D y v s := fun a b d => by
    rw [← A.mul_local_matrix_subgroup_eq_self (R := ℂ), ← mulVec_mulVec, (iterate_mul_ad_formula a b d).1, mulVec_sub, mulVec_smul, mulVec_smul, A.localize_at_element, c]; simp [smul_smul]
  rw [analytic_action_orthogonality h wed_100 hs]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, a, v, b, s, d, rfl⟩
    obtain ⟨τ, t, e⟩ := k.exists_period_matrix_of_cone (val_166.integral_factor_of_commuting_transform a) fun j => (A.transcendence_basis_specialization_step h a).1 _ (p j)
    obtain ⟨T, q, -, -, u⟩ := k.addition_formula_derivatives S M lie_word_functional_list analytic_index_list_1 (val_166.integral_factor_of_commuting_transform a) b d t e
    exact ⟨(T, _), ⟨q, A.exists_map_of_embedding_families h a⟩, f (val_166.integral_factor_of_commuting_transform a) b d, u⟩
  rintro ⟨⟨T, z⟩, ⟨q, o⟩, e1, e2⟩
  obtain ⟨y, a, rfl, u⟩ := A.exists_theta_mem_mul_with_smul_identity h o
  have hy := val_166.integral_factor_of_commuting_transform a
  have frame_residual := phase_coefficient_condition (k := 0) hy.1
  obtain ⟨τ, t, e⟩ := k.exists_period_matrix_of_cone hy fun j => u.1 _ (p j)
  obtain ⟨v, b, b'⟩ : ∃ v ∈ G D ℝ 1, k.v ℝ v = k.v ℝ fun i => (((2 * I) • μ) i).im := ⟨_, supported_monomial_degree_bound _, k.valuation_bound_of_derivation_basis _⟩
  obtain ⟨s, d, d'⟩ : ∃ s ∈ G D ℂ 2, (I / 2) • ad D.L ℂ (block_mem_lie_algebra_iff v) *ᵥ ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ block_mem_lie_algebra_iff v + s = BinaryPolynomial_1 D ℂ *ᵥ μ :=
    ⟨_, sub_mem (dot_product_singleton_words μ) (Submodule.smul_mem _ _ (ad_mem_add_grade (j := 1) (k := 1) (phase_coefficient_condition b) (ad_mem_add_grade (j := 0) (k := 1) frame_residual (phase_coefficient_condition b)))), add_sub_cancel _ _⟩
  obtain ⟨T', q', t1, t2, spe_100⟩ := k.addition_formula_derivatives S M lie_word_functional_list analytic_index_list_1 hy b d t e
  refine ⟨y, a, _, b, _, d, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) 
    (k.eq_of_rho_and_mul_vec_eq (x := (2 * I) • μ) (x' := (2 * I) • twisted_mul_iterate D y v s) S M A h ?_ ?_)⟩
  swap
  · rw [mulVec_smul, mulVec_smul, mul_smul, mul_smul, ← e1, ← f hy b d]
  rw [← map_smul] at e2 spe_100
  obtain ⟨a0, a1, a2, -⟩ := (k.specialization_components_eq M).1 ((analytic_index_list_1 g r T q).2.2.1.symm.trans e2)
  obtain ⟨exi_122, evr_100, blm_100, -⟩ := (k.specialization_components_eq M).1 ((analytic_index_list_1 g r T' q').2.2.1.symm.trans spe_100)
  have g1 : local_component_lifting T = τ := period_eq_of_valuation_comparison l q.2 t (matrix_eq_of_twisted_sums (by
    have := k.matrix_component_bracket (local_matrix_subgroup D ℂ *ᵥ (2 * I) • μ - (2 : ℂ) • block_mem_lie_algebra_iff y) (block_mem_lie_algebra_iff y)
    rw [(A.exists_finite_level_transforms (sub_mem (local_matrix_mul_vec_mem _) (Submodule.smul_mem _ _ frame_residual))).1 (by
      rw [mulVec_sub, mulVec_mulVec, A.mul_local_matrix_subgroup_eq_self, mulVec_smul, mulVec_smul, mul_smul, ← e1, c, sub_self]) _ frame_residual, map_zero, map_sub, k.exists_polynomial_circuit_coefficients,
      two_smul ℂ (block_mem_lie_algebra_iff y), map_add, ← show exists_nonzero_twisted_power_sum (k.a ℝ y) = k.a ℂ (block_mem_lie_algebra_iff y) from k.product_field_automorphism_map_1 ofRealHom y] at this
    rw [real_matrix_map_mul, real_matrix_map_mul, a1, e, two_smul ℝ, show exists_nonzero_twisted_power_sum (k.a ℝ y + k.a ℝ y) = exists_nonzero_twisted_power_sum _ + exists_nonzero_twisted_power_sum _ from Matrix.map_add _ ofReal_add _ _]
    linear_combination (norm := noncomm_ring) -this - this))
  have g2 : elliptic_quotient_parameter T = elliptic_quotient_parameter T' := by
    rw [t2, b']
    ext i j
    have := congrArg im (congrFun (congrFun a2 i) j)
    generalize (2 * I) • μ = ν at this ⊢
    simpa [exists_nonzero_twisted_power_sum, OrthogonalMatrixSplitting.v, minpoly_eq_of_monic_irreducible, mulVec, dotProduct] using this
  refine (k.exists_equal_components M).2 ⟨a0.elim .inl fun a0 => exi_122.imp_right a0.symm.trans, by rw [← a1, ← evr_100, g1, t1],
    by rw [← a2, ← blm_100, g1, g2, t1], ?_⟩
  rw [map_smul, map_smul, ← k.valuation_le_of_power_ratio_mem, ← k.valuation_le_of_power_ratio_mem (twisted_mul_iterate _ _ _ _), (iterate_mul_ad_formula hy b d).2.2, d']
end OrthogonalMatrixSplitting

theorem analytic_matrix_bound_of_fiber_data (l : coefficientNorm_1) (M : block_coordinate_linearity_and_recovery) (lie_word_functional_list : exists_action_period_matrix_bound) (analytic_index_list_1 : upper_half_plane_action_laws) (sp : fib_100.graded_fraction_analytic_growth_condition) (pd : fib_100.matrix_function_bound) : tagged_matrix_analytic_condition := by
  rintro n D _ ⟨y₀, v₀, s₀, h, wed_100, hs, rfl⟩
  obtain ⟨m, L', α, β, A⟩ := exists_spanning_families_of_power_bound D
  obtain ⟨r, _, p, S⟩ := exists_bounded_eliminant_of_invariant_family h
  obtain ⟨g, k, rfl⟩ := exists_orthogonal_splitting_with_character h _ p
  obtain ⟨LieDirectSumDecomposition, ρ, π, sg⟩ := sp g
  obtain ⟨E, e, pr⟩ := pd LieDirectSumDecomposition ⟨m, L', _, A.homogeneous_system_of_integral_extension h⟩
  have c : ∀ x i j, k.ρ ℚ M x (is_admissible_matrix.spe_100 g r (.inl i)) (is_admissible_matrix.spe_100 g r (.inr (.inr j))) = (minpoly_eq_of_monic_irreducible ℚ (k.E j) *ᵥ x) i := fun x i j => by
    simp [OrthogonalMatrixSplitting.ρ, OrthogonalMatrixSplitting.ρ₀, bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul, OrthogonalMatrixSplitting.v]
  have c' : ∀ (v : Fin r → complex_coordinate_condition n ℚ), (fun i => ∑ j, k.ρ ℚ M (v j) (is_admissible_matrix.spe_100 g r (.inl i)) (is_admissible_matrix.spe_100 g r (.inr (.inr j)))) =
      ∑ j, minpoly_eq_of_monic_irreducible ℚ (k.E j) *ᵥ v j := fun v => funext fun i => by simp only [c, Finset.sum_apply]
  refine ⟨g, r, ⟨_, LieDirectSumDecomposition, E, ρ, π, e, sg, pr⟩, D.u.map (k.s ℚ), ⟨⟨k.ρ ℚ M, α, fun μ => Classical.epsilon fun x =>
    x ∈ theta_coordinate_value_pow_four_transform g r ×ˢ finite_scale_index.prime_quotient_substitution_relations L' (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y₀) ∧ block_mem_lie_algebra_iff x.2 = I • minpoly_eq_of_monic_irreducible ℂ α *ᵥ μ ∧ is_admissible_matrix.transfer_invariant_valuation_predicate x.1 = (2 * I) • k.ρ ℂ M μ, ⟨?_, fun B => ?_⟩,
    fun x => ⟨?_, A.hom x, k.representation_ad_eq_commutator_1 M (nhds_within_eq_of_generation_bounds h) x⟩, ⟨A.finrank_add_one_of_cyclic_ker, k.inj S M A h, ?_, fun x q => (A.exists_finite_level_transforms (R := ℚ) q).1⟩, fun μ x => ?_,
    ⟨mapsTo_univ _ _, fun u a v b q => funext fun j => ?_, fun u _ => ⟨_, fun j => k.graded_generator_bound u, (c' _).trans (k.is_unit_of_specialized_block_matrix u)⟩⟩, fun s q d i => ?_⟩⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    exact isSymm_diagonal _
  · rw [(M g r).2.2.1]
    exact ⟨fun ⟨_, ⟨x, a, b⟩, d⟩ => ⟨x, a, by rw [d, ← b, k.rho_eq_of_mem_level_two M (D.low a)]⟩, fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, b.trans (k.rho_eq_of_mem_level_two M (D.low a))⟩⟩
  · exact (((M g r).2.1 ℚ _ _).2 ⟨_, _, _, k.place_specialization_apply (nhds_within_eq_of_generation_bounds h) x, isSymm_diagonal _, rfl⟩).imp_right fun q => ⟨_, q⟩
  · rw [eq_neg_iff_add_eq_zero, ← map_zero (k.ρ ℚ M), ← one_smul ℚ (is_admissible_matrix.quotient_curve_label g r), ← rational_vector_map_id D.w, k.representation_block_identity, is_admissible_matrix.quotient_curve_label,
      ((M g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    refine (k.specialization_components_eq M).2 ⟨(k.refinement_at_weight_eq_one (R := ℚ) S).imp_right fun q => ?_, ?_⟩
    · rw [exists_primitive_root_decomposition, q]; simp [exists_ring_maps_with_nilpotent_images]
    · simp [zero_grade_matrix_actions wei_121, k.localize_at_element S]
  · have := k.rel (μ := μ) S M A h l lie_word_functional_list analytic_index_list_1 p wed_100 hs
    rw [show ∑ i, μ i • is_admissible_matrix.toC (k.ρ ℚ M (Pi.single i 1)) = _ from k.sum_smul_basis_eq_representation M μ]
    refine ⟨fun q => q.2 ▸ Classical.epsilon_spec (this.1 q.1), fun q => ⟨this.2 ⟨x, q⟩, ?_⟩⟩
    have q' := Classical.epsilon_spec (this.1 (this.2 ⟨x, q⟩))
    exact Prod.ext (eq_of_transfer_invariant l M lie_word_functional_list analytic_index_list_1 q.1.1 q'.1.1 (q.2.2.trans q'.2.2.symm))
      (funext fun i => ofReal_injective (congrFun (q.2.1.trans q'.2.1.symm) i))
  · simpa [mulVec_sum, k.matrix_unit_mul_vec, matrix_actions_of_mem_middle (a j), matrix_actions_of_mem_middle (b j), -mulVec_mulVec] using
      congrArg (minpoly_eq_of_monic_irreducible ℚ (k.F j) *ᵥ ·) ((c' u).symm.trans (q.trans (c' v)))
  · obtain ⟨-, w⟩ | ⟨-, -, N, p⟩ := S
    · rw [← (exists_evaluation_multiplier q).2.2, (zero_grade_matrix_actions (siegel_geometry_of_local_estimates w s)).2.2]; rfl
    obtain ⟨j, j', p⟩ := p i
    have t : ∀ j, ∃ z : ℤ, 2 * (2 * k.χ j ⬝ᵥ s) = z := fun j => ⟨_, (Rat.coe_int_num_of_den_eq_one (by
      simpa [k.rho_eq_of_mem_level_two M q, bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul, OrthogonalMatrixSplitting.s, exists_evaluation_multiplier q, rational_vector_map_id] using d (is_admissible_matrix.spe_100 g r (.inr (.inl j))) (is_admissible_matrix.spe_100 g r (.inr (.inr j))))).symm⟩
    obtain ⟨z, a⟩ := t j
    obtain ⟨z', b⟩ := t j'
    rw [p s, a, b]
    exact_mod_cast Rat.den_intCast (N * (z - z'))
theorem analytic_matrix_of_fiber_hypotheses (a : EmbeddingWeightHypotheses) (y : FiberAnalyticHypotheses) : tagged_matrix_analytic_condition := analytic_matrix_bound_of_fiber_data a.G.f.coefficient_norm_1 a.l.scalar_field_condition a.l.continuous_group_condition a.l.analytic_matrix_condition_20 y.span_products_eq_prod_span y.pd
end ArithmeticMatrix.S
