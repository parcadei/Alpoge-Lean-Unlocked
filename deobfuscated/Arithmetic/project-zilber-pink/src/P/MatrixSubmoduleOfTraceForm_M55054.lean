import P.EventuallyReduceMulSpanPow_M52378
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.BoundedArithmeticTheta
open Matrix valuative_approximation RootCorootAxioms
open L (SurjectiveParabolicLieEndomorphism ad_mul_vec_eq_neg_swap ad_neg_2)
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {v : Val K} {a h x y : complex_coordinate_condition n K} {i : ℤ} {c : ℕ} {r b : ℝ} {e : transform_compatible n K}
  {g u u' : GL (Fin n) K} {V : Submodule K (complex_coordinate_condition n K)}
variable [CharZero K]
theorem matrix_submodule_of_trace_form [PolynomialMethods.T.Sc] (p1 : finite_scale_index.finitary_prime_condition.T.number_field_scalar_condition_1) (dom : finite_scale_index.finitary_prime_condition.T.local_conjugate_weight_compatibility) (un : finite_scale_index.finitary_prime_condition.T.polynomial_scale_condition_1) (fin : differential_integrality_1) (adjoin_image_eq_top_of_base_change : finite_scale_index.finitary_prime_condition.T.uniform_transform_bound_3) (quadratic_form_le_of_weight_bound : finite_scale_index.finitary_prime_condition.T.polynomial_methods_intermediate_field_condition) (quadratic_form_eq_neg_trace : differential_regularity) : finite_scale_index.finitary_prime_condition.T.field_valuation_hypothesis := by
  intro n n'
  obtain ⟨c₁, p1⟩ := p1 n n'
  obtain ⟨c₂, dom⟩ := dom n
  obtain ⟨c₃, adjoin_image_eq_top_of_base_change⟩ := adjoin_image_eq_top_of_base_change n n'
  refine ⟨c₁ + c₂ + c₃, fun c hc => ?_⟩
  obtain ⟨C₁, p1⟩ := p1 c (by omega)
  obtain ⟨C₃, adjoin_image_eq_top_of_base_change⟩ := adjoin_image_eq_top_of_base_change c (by omega)
  obtain ⟨C₄, un⟩ := un c
  obtain ⟨_, quadratic_form_le_of_weight_bound⟩ := quadratic_form_le_of_weight_bound c
  refine ⟨(C₁ + C₃ + 1) * C₄ * c + C₁, fun L L' K _ _ T T' R R' v b e e' ψ pd μ t z o i j l => ?_⟩
  obtain ⟨exi_122, d, ok⟩ := evr_100 pd.ok.1
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {k k'}, k ≤ k' → b ^ k ≤ b ^ k' := pow_le_pow_right₀ exi_122
  obtain ⟨a, r, sp, tendsto_inv_pow_at_top_zero, rc, ⟨a', h_loc_5229, Q⟩, RationalGradedStabilizer⟩ := p1 L L' K T T' R R' v b e e' ψ pd i j ((exists_uniform_valuation_bound_of_is_algebraic (Nat.le_add_left _ _)).trans_lt l)
  have la := monomial_circuit_antitone ((adjoin_image_eq_top_of_base_change L L' K T T' R R' v b e e' ψ pd).2.2 a sp.1 sp.2.2.2.1) (exists_uniform_valuation_bound_of_is_algebraic (k' := C₁ + C₃ + 1) (by omega))
  replace un := un n L K v _ (ok (C₁ + C₃)) (LinearMap.range e.mulVecLin)
  replace quadratic_form_le_of_weight_bound := (quadratic_form_le_of_weight_bound n L K v b pd.ok.1).1
  have cont_diff_at_smul_fderiv_apply := pd.zero_free_polydisc_iff_ring_bifiltration.1.1
  obtain ⟨h, x, E, F, B, sum_vanishes_iff_on_uniqueness_sets, mollify_support_and_fderiv⟩ := dom c (by omega) L K T R e μ a d cont_diff_at_smul_fderiv_apply pd.zero_free_polydisc_iff_ring_bifiltration.2.1 t z o sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1
  have hy := (quadratic_form_eq_neg_trace n n' L L' K T' R' e e' ψ d (evr_100 pd.ok.2).2.1 pd.zero_free_polydisc_iff_ring_bifiltration.1 pd.zero_free_polydisc_iff_ring_bifiltration.2.2).2.2
  replace hy : IrreducibleChartCriterion R' e := ⟨cont_diff_at_smul_fderiv_apply, pd.zero_free_polydisc_iff_ring_bifiltration.2.2, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩
  clear p1 adjoin_image_eq_top_of_base_change dom
  have mem_range_iff_mul_vec_eq : ∀ y, y ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ y = y := fun y =>
    ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, cont_diff_at_smul_fderiv_apply.1], fun m => ⟨y, m⟩⟩
  generalize LinearMap.range e.mulVecLin = V at *
  have sub : Lie.Sub L V := fun x p y q => (mem_range_iff_mul_vec_eq _).2 (exists_integral_commutator_expansion cont_diff_at_smul_fderiv_apply ((mem_range_iff_mul_vec_eq x).1 p) ((mem_range_iff_mul_vec_eq y).1 q))
  have weighted_basis_element := (mem_range_iff_mul_vec_eq a).2 sp.2.2.1
  have hV := (mem_range_iff_mul_vec_eq h).2 sum_vanishes_iff_on_uniqueness_sets.w.2.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (b ^ (C₁ + C₃ + 1)) ^ C₄ * r := ⟨_, rfl⟩
  have family_projection_1 : 0 < ρ := by rw [hρ]; positivity
  have h_cont_107 : ρ ^ c * v.ν (ψ i j) ≤ b ^ ((C₁ + C₃ + 1) * C₄ * c + C₁) := by
    rw [hρ, mul_pow, mul_assoc, pow_add _ _ C₁, pow_mul, pow_mul]; gcongr
  have h_loc_7310 : ρ ≤ 1 := by
    by_contra! w
    exact (h_cont_107.trans_lt l).not_ge (le_mul_of_one_le_left (v.ν.nonneg _) (one_le_pow₀ w.le))
  have d0 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0 := fun y p q => (mollify_support_and_fderiv 0 y q ((mem_range_iff_mul_vec_eq y).1 p)).1 rfl
  have d1 : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0 := fun y p q => (mem_range_iff_mul_vec_eq y).1 p ▸ le_mul_of_difference_bound ((lo L h 0).comap e.mulVecLin)
    (fun k l y q => (mollify_support_and_fderiv k _ (Adj_101.mul_vec_mem_weight (cont_diff_at_smul_fderiv_apply.2.2.1 a sp.2.2.1).symm q) (by rw [mulVec_mulVec, cont_diff_at_smul_fderiv_apply.1])).2 (by omega)) q
  have key : ∀ u u', PeriodIsogenyData L v c V a r u → PeriodIsogenyData L v c V (-a) (b ^ C₁) u' → integral_matrix_relation_1 L v a h ρ V u u' := fun u u' p p' => by
    have U := (un a r sp.2.2.2.1 la sub weighted_basis_element tendsto_inv_pow_at_top_zero.le ((le_mul_of_one_le_left tendsto_inv_pow_at_top_zero.le (one_le_pow₀ (one_le_pow₀ exi_122))).trans
      (hρ.ge.trans (h_loc_7310.trans (one_le_pow₀ exi_122))))).2
    have U' := (un (-a) _ (integral_matrix_realization_neg_2 sp.2.2.2.1) (fun k => (v.ν.map_neg _).trans_le (la k)) sub (neg_mem weighted_basis_element) (by positivity)
      (exists_uniform_valuation_bound_of_is_algebraic (k := C₁) (by omega))).2
    have w : ∀ u, PeriodIsogenyData L v c V a r u → SeparatingLevelCoordinates v 1 u.1 := fun u p => by
      simpa using (log_sup_difference_estimate (U u p).2.1 (hρ.ge.trans h_loc_7310)).add separating_identity
    exact ⟨(ModularMatrix_2.mem_congruence_subgroup_iff_1 family_projection_1.le).2 ⟨quadratic_form_le_of_weight_bound (U u p).1, ⟨w u p, w _ (U u p).2.2.1⟩, hρ ▸ (U u p).2.1⟩, mul_mem ⟨quadratic_form_le_of_weight_bound (U u p).1,
      fun y m => (U u p).2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U _ (U u p).2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩ ⟨quadratic_form_le_of_weight_bound (U' u' p').1,
      fun y m => (U' u' p').2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U' _ (U' u' p').2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩,
      fun m s f i y => eventually_residue_span_bound d1 p' (U' u' p').2.2.1 s f⟩
  clear un
  obtain ⟨u, u', p, p', rfl⟩ := Q
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := key u u' p p'
  replace ad_mul_vec_eq_inclusion_mul_ad_mul_projection := ad_mul_vec_eq_inclusion_mul_ad_mul_projection 1 (one_mem _) (one_mulVec a)
  simp only [mul_one, Units.val_one, one_mulVec] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have common_divisor_coordinates := (mem_range_iff_mul_vec_eq _).1 (mul_106.2.1 h hV)
  have scaled_product_le_scaled_sq : ∀ i y, u.1 *ᵥ y ∈ lo L ((u * u').1 *ᵥ h) i ↔ y ∈ lo L h i := fun i y => by
    rw [← poly_prime_of_valuation_test u' y, ← exists_bounded_conjugate_cocharacter, lower_weight_mem_action_iff mul_106.1, ad_mul_vec_eq_inclusion_mul_ad_mul_projection]
  refine ⟨h, x, E, F, (u * u').1 *ᵥ h, B, ρ, ⟨sum_vanishes_iff_on_uniqueness_sets.ty, sum_vanishes_iff_on_uniqueness_sets.mem, pow_mul_mem_of_span_mul_le R' T' (R'.dec _).1 fun k o => (o ?_).elim, common_divisor_coordinates,
    fun z => sum_vanishes_iff_on_uniqueness_sets.w.2.2.1 (by rw [← exists_uniform_adjoint_residual_bound (u * u') h, z, mulVec_zero]), integral_realization_mul_vec mul_106.1 sum_vanishes_iff_on_uniqueness_sets.w.2.2.2⟩, family_projection_1, h_cont_107, fun i =>
    ⟨fun y m s p q => ⟨_, (scaled_product_le_scaled_sq i _).1 ((poly_prime_of_valuation_test u y).symm ▸ m), arithmetic_family_action_bounds family_projection_1.le (inv_mem shifted_commutator_sandwich_eq_zero) p q⟩,
      fun y m s p q => ⟨_, (scaled_product_le_scaled_sq i y).2 m, arithmetic_family_action_bounds family_projection_1.le shifted_commutator_sandwich_eq_zero p q⟩⟩, ⟨a, sp⟩, fun 𝒜 is => ?_⟩
  · have w := hy.definable_coordinate_bounds common_divisor_coordinates o
    have := theta_polynomial_criterion R' (eq_zero_of_forall_lie_eq_zero R' k) k ((u * u').1 *ᵥ h)
    rw [ad_mul_vec_eq_neg_swap, ad_mul_vec_eq_zero_1 (y := R'.c k) d0 mul_106 ((mem_range_iff_mul_vec_eq _).2 (exists_integral_commutator_expansion cont_diff_at_smul_fderiv_apply w (hy.polynomial_family_relation_of_det_bound k w).1)) (wei_121 R' h_loc_5229 (eq_zero_of_forall_lie_eq_zero R' k)), neg_zero, mulVec_zero, exists_rescaled_parameter_bounds, eq_comm,
      smul_eq_zero] at this
    exact this.resolve_left two_ne_zero
  have : ∀ g ∈ 𝒜, ∀ y ∈ V, g.1 *ᵥ y ∈ V := fun g m y p => (mem_range_iff_mul_vec_eq _).2 (by
    rw [mulVec_mulVec, Adj_101.mem_centralizer_singleton_iff_1.1 (is.1 m).2, ← mulVec_mulVec, (mem_range_iff_mul_vec_eq y).1 p])
  exact rel fin d family_projection_1 sum_vanishes_iff_on_uniqueness_sets.w.2.2.2 hV (wei_121 R sp.1 sum_vanishes_iff_on_uniqueness_sets.mem.1) d0 (fun g m => (is.1 m).1) (fun g m => ⟨(is.1 m).1.1, this g m, this _ (inv_mem m)⟩)
    fun g => let ⟨u, u', p, p', q⟩ := RationalGradedStabilizer 𝒜 is g g.2; ⟨u, u', key u u' p p', q⟩
end finite_scale_index.finitary_prime_condition.BoundedArithmeticTheta
