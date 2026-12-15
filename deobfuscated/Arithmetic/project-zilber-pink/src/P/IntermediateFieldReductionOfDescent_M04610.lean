import P.MatrixBoundsOfEntrywiseApprox_M72728
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.BoundedArithmeticTheta
open Matrix Finset valuative_approximation RootCorootAxioms
open L (SurjectiveParabolicLieEndomorphism ad_mul_vec_eq_neg_swap ad_smul_of_comm_ring scaled_pairing_comm)
open LinearMap (range)
variable {n n' : ℕ} {L : IntegralLieBracket n} (L' : IntegralLieBracket n') {K : Type} [Field K] (v : Val K) {T Q : Submodule K (complex_coordinate_condition n K)} (R : EquivariantProjection L T)
  (e : transform_compatible n K) (ψ : Matrix (Fin n') (Fin n) K) (B S : ℝ) {x y : complex_coordinate_condition n K} {k : Fin R.m} {s : ℝ} {g : GL (Fin n) K}
variable {L' v R e ψ B S}
variable [CharZero K]
variable (h : BoundedCentralizerWitness L' v R e ψ B S)
include h
omit h
set_option maxHeartbeats 600000 in
theorem intermediate_field_reduction_of_descent [PolynomialMethods.T.Sc] (quadratic_form_eq_neg_trace : differential_regularity) (adjoin_image_eq_top_of_base_change : finite_scale_index.finitary_prime_condition.T.uniform_transform_bound_3) (fa : finite_scale_index.finitary_prime_condition.T.differential_coordinate_value) (un : finite_scale_index.finitary_prime_condition.T.polynomial_scale_condition_1) (quadratic_form_le_of_weight_bound : finite_scale_index.finitary_prime_condition.T.polynomial_methods_intermediate_field_condition) : finite_scale_index.finitary_prime_condition.T.number_field_scalar_condition_1 := by
  intro n n'
  obtain ⟨c₀, adjoin_image_eq_top_of_base_change⟩ := adjoin_image_eq_top_of_base_change n n'
  refine ⟨c₀ + n * n + 3 ^ (n + n + 1), fun c hc => ?_⟩
  have h3 := Nat.le_of_add_right_le hc
  replace hc := Nat.le_of_add_left_le hc
  obtain ⟨C₃, adjoin_image_eq_top_of_base_change⟩ := adjoin_image_eq_top_of_base_change c (by omega)
  obtain ⟨C₁, fa⟩ := fa c
  obtain ⟨C₂, un⟩ := un c
  obtain ⟨_, quadratic_form_le_of_weight_bound⟩ := quadratic_form_le_of_weight_bound c
  refine ⟨(C₃ + 1) * ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1)), fun L L' K _ _ T T' R R' v b e e' ψ pd i j l => ?_⟩
  obtain ⟨exi_122, d, ok⟩ := evr_100 pd.ok.1
  replace ok := ok C₃
  have add_le_of_power_bounds : b ≤ b ^ (C₃ + 1) := le_self_pow₀ exi_122 C₃.succ_ne_zero
  have bounded_constant : b ^ C₃ ≤ b ^ (C₃ + 1) := pow_le_pow_right₀ exi_122 C₃.le_succ
  rw [pow_mul] at l ⊢
  generalize b ^ (C₃ + 1) = B at *
  have vector_submodule_of_matrix := exi_122.trans add_le_of_power_bounds
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {k k'}, k ≤ k' → B ^ k ≤ B ^ k' := pow_le_pow_right₀ vector_submodule_of_matrix
  obtain ⟨s, s0, hs⟩ : ∃ s, 0 ≤ s ∧ s ^ 3 ^ (n + n + 1) = v.ν (ψ i j) :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (v.ν.nonneg _) (by positivity)⟩
  have AnalyticParametrization : B ^ (C₁ + 2 * C₂ + 2) < s := lt_of_pow_lt_pow_left₀ _ s0 (by rwa [hs, ← pow_mul])
  have s1 := ((one_le_pow₀ vector_submodule_of_matrix).trans_lt AnalyticParametrization).le
  obtain ⟨k, kl, gp⟩ := field_tower_derivation_property_of_uniformity (Sum.elim (fun k => sum_sq_norm_inner_matrix_mul_vec_eq v (ψ *ᵥ R.z k) / sum_sq_norm_inner_matrix_mul_vec_eq v (R.z k)) fun k => sum_sq_norm_inner_matrix_mul_vec_eq v (ψ *ᵥ R'.z k) / sum_sq_norm_inner_matrix_mul_vec_eq v (R'.z k)) s1
  have TypeARootRelations : (s ^ 3 ^ k) ^ 3 ≤ v.ν (ψ i j) := by
    rw [← hs, ← pow_mul, ← pow_succ]
    have := RootCorootAxioms.card R; have := RootCorootAxioms.card R'
    simp only [Fintype.card_sum, Fintype.card_fin] at kl
    exact pow_le_pow_right₀ s1 (Nat.pow_le_pow_right three_pos (by omega))
  have complex_transform : s ≤ s ^ 3 ^ k := le_self_pow₀ s1 (by positivity)
  generalize s ^ 3 ^ k = S at *
  replace AnalyticParametrization := AnalyticParametrization.trans_le complex_transform
  have series_evaluation_algebra : B < S := (le_self_pow₀ vector_submodule_of_matrix (by omega)).trans_lt AnalyticParametrization
  have S1 := vector_submodule_of_matrix.trans_lt series_evaluation_algebra
  have cont_diff_at_smul_fderiv_apply := pd.zero_free_polydisc_iff_ring_bifiltration.1.1
  have G : ∀ T T' (R : EquivariantProjection L T) (R' : EquivariantProjection L T'), BoundedMatrixComparison L' R v R' c b e e' ψ → (∀ k, S < sum_sq_norm_inner_matrix_mul_vec_eq v (ψ *ᵥ R.z k) / sum_sq_norm_inner_matrix_mul_vec_eq v (R.z k) →
      S ^ 3 ≤ sum_sq_norm_inner_matrix_mul_vec_eq v (ψ *ᵥ R.z k) / sum_sq_norm_inner_matrix_mul_vec_eq v (R.z k)) → BoundedCentralizerWitness L' v R e ψ B S := fun T T' R R' pd gp => by
    have hy := (quadratic_form_eq_neg_trace n n' L L' K T R e e' ψ d (evr_100 pd.ok.2).2.1 pd.zero_free_polydisc_iff_ring_bifiltration.1 pd.zero_free_polydisc_iff_ring_bifiltration.2.1).2.2
    have m : ∀ {m} (φ : Matrix (Fin m) (Fin n) K), R.PlaneCurveParametrizationData v e φ (b ^ C₃) → R.PlaneCurveParametrizationData v e φ B := fun φ a =>
      ⟨fun i w j k => (a.1 i w j k).trans bounded_constant, fun s t r p q => monomial_circuit_antitone (a.2 s t r p q) (by gcongr)⟩
    have := adjoin_image_eq_top_of_base_change L L' K T T' R R' v b e e' ψ pd
    obtain ⟨x, q⟩ := Nat.dvd_factorial two_pos (show 2 ≤ 2 * c by have := ok.1; omega)
    refine ⟨⟨cont_diff_at_smul_fderiv_apply, pd.zero_free_polydisc_iff_ring_bifiltration.2.1, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩, ⟨pd.zero_free_polydisc_iff_ring_bifiltration.1.2.2.1, pd.zero_free_polydisc_iff_ring_bifiltration.1.2.2.2.2⟩,
      ⟨m ψ this.1, m e this.2.1, fun k y s p q => monomial_circuit_antitone (pd.norm_sq_mul_pow_le_sum_of_squares.2.2.2.2.1 k y s p q) (by gcongr),
        fun k => log_sup_difference_estimate (pd.norm_sq_mul_pow_le_sum_of_squares.2.2.1 k) add_le_of_power_bounds⟩, ⟨vector_submodule_of_matrix, series_evaluation_algebra, ok.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩,
      fun k a => (le_div_iff₀ (coordinate_bound_pos_and_attained (R.proj_comp_smul_add k).1)).1 (gp k ((lt_div_iff₀ (coordinate_bound_pos_and_attained (R.proj_comp_smul_add k).1)).2 a))⟩
    rw [q, Nat.cast_mul, mul_assoc, map_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (v.ν.nonneg _) (Adj_101.abs_le_one_of_is_integral ((isIntegral_natCast _).mul (.det fun _ _ => isIntegral_intCast _)))
  have h := G T T' R R' pd fun k => gp (.inl k)
  have h' := G T' T R' R ⟨pd.ok, ⟨pd.zero_free_polydisc_iff_ring_bifiltration.1, pd.zero_free_polydisc_iff_ring_bifiltration.2.2, pd.zero_free_polydisc_iff_ring_bifiltration.2.1⟩, pd.norm_sq_mul_pow_le_sum_of_squares.1, pd.norm_sq_mul_pow_le_sum_of_squares.2.1, pd.norm_sq_mul_pow_le_sum_of_squares.2.2.2.1, pd.norm_sq_mul_pow_le_sum_of_squares.2.2.1, pd.norm_sq_mul_pow_le_sum_of_squares.2.2.2.2.2,
    pd.norm_sq_mul_pow_le_sum_of_squares.2.2.2.2.1⟩ fun k => gp (.inr k)
  have norm_sub_real_le_one_add_im : IntegralMatrixRealization L c (directional_valuation_bounds v R ψ S) := Adj_101.integral_matrix_realization_mono_2 mem_of_automorphic_norm_identity (by omega)
  have la := monomial_circuit_antitone ((adjoin_image_eq_top_of_base_change L L' K T T' R R' v b e e' ψ pd).2.2 _ image_mem_target norm_sub_real_le_one_add_im) bounded_constant
  have la' := monomial_circuit_antitone la (le_self_pow₀ vector_submodule_of_matrix (Nat.succ_ne_zero 1))
  replace quadratic_form_le_of_weight_bound := (quadratic_form_le_of_weight_bound n L K v b pd.ok.1).1
  have sub : Lie.Sub L (range e.mulVecLin) := fun x p y q => (mem_range_iff_mul_vec_eq cont_diff_at_smul_fderiv_apply).2 (exists_integral_commutator_expansion cont_diff_at_smul_fderiv_apply ((mem_range_iff_mul_vec_eq cont_diff_at_smul_fderiv_apply).1 p) ((mem_range_iff_mul_vec_eq cont_diff_at_smul_fderiv_apply).1 q))
  have weighted_basis_element := (mem_range_iff_mul_vec_eq cont_diff_at_smul_fderiv_apply).2 h.aeval_option_map_of_fixed
  have r1 : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ S1
  have coordinate_relation_splitting : B ^ C₁ * (B / S) ^ 2 ≤ S⁻¹ := by
    rw [div_pow, ← mul_div_assoc, ← pow_add, div_le_iff₀ (by positivity), pow_two, inv_mul_cancel_left₀ (by positivity)]
    exact (exists_uniform_valuation_bound_of_is_algebraic (by omega)).trans AnalyticParametrization.le
  have dedekind_valuation_condition_1 := (un n L K v _ ((evr_100 ok).2.2 1) _ _ S⁻¹ norm_sub_real_le_one_add_im la' sub weighted_basis_element (by positivity) (r1.le.trans (one_le_pow₀ vector_submodule_of_matrix))).2
  have matrix_inv_and_det_derivative_formulas := (un n L K v _ ((evr_100 ok).2.2 1) _ _ _ (integral_matrix_realization_neg_2 norm_sub_real_le_one_add_im) (fun k => (v.ν.map_neg _).trans_le (la' k)) sub (neg_mem weighted_basis_element)
    (by positivity) le_rfl).1
  replace fa := fun Q => fa n L K v B ok _ _ _ (fun _ => Q) {0} norm_sub_real_le_one_add_im la sub weighted_basis_element (sq_nonneg _) (coordinate_relation_splitting.trans_lt r1) rfl
  clear adjoin_image_eq_top_of_base_change un G gp quadratic_form_eq_neg_trace
  obtain ⟨β, m⟩ : (U v R ψ S).Nonempty := by_contra fun o => by
    have := h.low (y := Pi.single j 1) (fun k m => (o ⟨k, m⟩).elim) one_pos.le (fun k => by rw [Pi.single_apply]; split_ifs <;> simp) i
    rw [mulVec_single_one, mul_one] at this
    exact (TypeARootRelations.trans this).not_gt (by nlinarith [mul_pos (one_pos.trans S1) (one_pos.trans S1)])
  have w : ∀ u, PeriodIsogenyData L v c (range e.mulVecLin) (directional_valuation_bounds v R ψ S) S⁻¹ u → ∀ y s, 0 ≤ s → Ari_100 v s y → Ari_100 v s (u.1 *ᵥ y) := fun u p y s q t => by
    simpa using ((log_sup_difference_estimate (dedekind_valuation_condition_1 u p).2.1 (mul_inv_le_one_of_le₀ ((pow_mul B _ _).ge.trans ((exists_uniform_valuation_bound_of_is_algebraic (by omega)).trans AnalyticParametrization.le))
      (by positivity))).add separating_identity).exi_110 t one_pos.le q
  have key : ∀ Q ≤ range e.mulVecLin, (∀ x ∈ Q, ∀ y ∈ Q, ad L K x *ᵥ y ∈ Q) → (∀ y ∈ Q, ∀ s, 0 ≤ s → Ari_100 v s y →
      Ari_100 v (S * (B * s)) (ψ *ᵥ y)) → Module.finrank K (P v R e ψ S) ≤ Module.finrank K Q →
      ∃ u ∈ lie_subspace_stabilizer L (range e.mulVecLin), (P v R e ψ S).map u.1.mulVecLin = Q ∧ Ari_100 v B (u.1 *ᵥ directional_valuation_bounds v R ψ S) ∧
        ∀ a' ∈ range e.mulVecLin, Ari_100 v (B * B) a' → (∀ y ∈ Q, (u.1 *ᵥ directional_valuation_bounds v R ψ S - a') ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ y = 0) →
        ∃ u u', PeriodIsogenyData L v c (range e.mulVecLin) (directional_valuation_bounds v R ψ S) S⁻¹ u ∧ PeriodIsogenyData L v c (range e.mulVecLin) (-directional_valuation_bounds v R ψ S)
          (B ^ ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1))) u' ∧ a' = (u * u').1 *ᵥ directional_valuation_bounds v R ψ S := fun Q a1 a2 a3 le_one_sub_inv_mul => by
    obtain ⟨u, p, q⟩ := fa Q fun i z => by obtain rfl : i = 0 := z; exact ⟨a1, a2, (h.mab_100 a1 a3).1, le_one_sub_inv_mul⟩
    replace p := doubled_coordinates_le p coordinate_relation_splitting
    have p' := (dedekind_valuation_condition_1 u p).2.2.1
    have t : u ∈ lie_subspace_stabilizer L (range e.mulVecLin) := ⟨quadratic_form_le_of_weight_bound (dedekind_valuation_condition_1 u p).1, fun y m => (dedekind_valuation_condition_1 u p).2.2.2.1.le ⟨y, m, rfl⟩,
      fun y m => (dedekind_valuation_condition_1 _ p').2.2.2.1.le ⟨y, m, rfl⟩⟩
    refine ⟨u, t, q 0 rfl, w u p _ _ (by positivity) la, fun a' m l z => ?_⟩
    have m' : directional_valuation_bounds v R ψ S - u⁻¹.1 *ᵥ a' ∈ range e.mulVecLin := sub_mem weighted_basis_element (t.2.2 a' m)
    obtain ⟨u', p', f⟩ := matrix_inv_and_det_derivative_formulas _ ⟨m', h.homogeneous_dehomogenization_bound d m' fun x o => by
      rw [← group_preserves_bilinear_form t.1, mulVec_sub, poly_prime_of_valuation_test]; exact z _ ((q 0 rfl).le ⟨x, o, rfl⟩)⟩ (arithmetic_family_sub_2 la' (w _ p' _ _ (by positivity) (pow_two B ▸ l)))
    refine ⟨u, u', p, doubled_coordinates_le p' ?_, by rw [exists_bounded_conjugate_cocharacter, ← neg_neg (u'.1 *ᵥ _), ← mulVec_neg, f, neg_add_eq_sub, sub_sub_cancel_left, neg_neg, poly_prime_of_valuation_test]⟩
    rw [← pow_mul, ← pow_add]
    exact exists_uniform_valuation_bound_of_is_algebraic ((by omega : _ ≤ C₁ + 2 * C₂ + 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  clear dedekind_valuation_condition_1 matrix_inv_and_det_derivative_formulas fa w
  have lw := fun y m s => h.low (y := y) (s := s) (h.ad_sq_sub_two_i_smul_ad_eq_zero m)
  refine ⟨directional_valuation_bounds v R ψ S, S⁻¹, ⟨image_mem_target, fun z => ((h.root_weight_of_positive_form.2 β (h.root_weight_of_positive_form.1 β m)).1 m).ne' (Int.cast_eq_zero.1 ((measure_estimate_of_continuous_graph β).symm.trans (by
    rw [z, map_zero]))), h.aeval_option_map_of_fixed, norm_sub_real_le_one_add_im, fun σ i _ => exists_independent_descent σ i⟩, by positivity, ?_, ?_, fun 𝒜 is g o => ?_⟩
  · rw [← hs, inv_pow]
    exact (inv_mul_le_one_of_le₀ ((pow_le_pow_left₀ s0 complex_transform _).trans (pow_le_pow_right₀ S1.le hc)) (by positivity)).trans
      (one_le_pow₀ vector_submodule_of_matrix)
  · obtain ⟨u, t, q, l, f⟩ := key (P v R' e ψ S) inf_le_left (fun x a => (ad_preserves_range_and_subspace cont_diff_at_smul_fderiv_apply a).2) (fun y m s => h'.low (h'.ad_sq_sub_two_i_smul_ad_eq_zero m))
      (h'.mab_100 inf_le_left lw).2
    have h_loc_9419 : u.1 *ᵥ directional_valuation_bounds v R ψ S ∈ range e.mulVecLin := t.2.1 _ weighted_basis_element
    have := h'.sum_vanishes_iff_on_uniqueness_sets h_loc_9419 fun x a y a' => by
      obtain ⟨x, p, rfl⟩ := q.ge a
      obtain ⟨y, p', rfl⟩ := q.ge a'
      rw [mulVecLin_apply, mulVecLin_apply, ← (Adj_101.mem_weight_space_iff.1 t.1).1.exists_integral_commutator_expansion]
      exact (group_preserves_bilinear_form t.1 _ _).trans ((h.analytic_growth_of_local_bounds m p).1 y p')
    exact ⟨_, (R'.dec _).1, f _ (sub_mem h_loc_9419 this.1) (arithmetic_family_sub_sum_projections h'.adjoin_image_eq_top_of_base_change.2.2.2 vector_submodule_of_matrix (by positivity) l) fun y a => by
      rw [sub_sub_cancel]; exact this.2 y a⟩
  have h_loc_19474 : ∀ g ∈ 𝒜, ∀ y ∈ range e.mulVecLin, g.1 *ᵥ y ∈ range e.mulVecLin := fun g m y p => (mem_range_iff_mul_vec_eq cont_diff_at_smul_fderiv_apply).2 (by
    rw [mulVec_mulVec, Adj_101.mem_centralizer_singleton_iff_1.1 (is.1 m).2, ← mulVec_mulVec, (mem_range_iff_mul_vec_eq cont_diff_at_smul_fderiv_apply).1 p])
  have polynomial_coordinate_error : g ∈ G L K := (is.1 o).1.1
  obtain ⟨u, t, q, -, f⟩ := key ((P v R e ψ S).map g.1.mulVecLin) (by rintro _ ⟨y, a, rfl⟩; exact h_loc_19474 g o y a.1) (by
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, a', rfl⟩
    exact ⟨_, (ad_preserves_range_and_subspace cont_diff_at_smul_fderiv_apply a).2 y a', (Adj_101.mem_weight_space_iff.1 polynomial_coordinate_error).1.exists_integral_commutator_expansion x y⟩) (by
    rintro _ ⟨y, a, rfl⟩ s p q
    exact is.2 g o y _ (lw y a s p (exists_uniform_adjoint_residual_bound g y ▸ (arithmetic_family_action_bounds one_pos.le (is.1 (inv_mem o)).1 p q).1)))
    (Submodule.equivMapOfInjective g.1.mulVecLin (Function.LeftInverse.injective (g := (g⁻¹.1 *ᵥ ·)) (exists_uniform_adjoint_residual_bound g)) _).finrank_eq.le
  refine f _ (h_loc_19474 g o _ weighted_basis_element) (arithmetic_family_action_bounds one_pos.le (is.1 o).1 (by positivity) (pow_two B ▸ la')).1 ?_
  rintro _ ⟨y, a, rfl⟩
  have c : ∀ u g : GL (Fin n) K, (P v R e ψ S).map g.1.mulVecLin ≤ (P v R e ψ S).map u.1.mulVecLin → ∀ y ∈ P v R e ψ S,
      (u⁻¹ * g).1 *ᵥ y ∈ P v R e ψ S := fun u g q y a => by
    obtain ⟨x, p, z⟩ := q ⟨y, a, rfl⟩
    rwa [exists_bounded_conjugate_cocharacter, show g.1 *ᵥ y = u.1 *ᵥ x from z.symm, exists_uniform_adjoint_residual_bound]
  rw [mulVecLin_apply, sub_dotProduct, group_preserves_bilinear_form polynomial_coordinate_error, ← poly_prime_of_valuation_test u (g.1 *ᵥ y), group_preserves_bilinear_form t.1, ← exists_bounded_conjugate_cocharacter, sub_eq_zero]
  exact (h.analytic_growth_of_local_bounds m a).2 (u⁻¹ * g) (mul_mem (inv_mem t) ⟨polynomial_coordinate_error, h_loc_19474 g o, h_loc_19474 _ (inv_mem o)⟩)
    ⟨(G L K).mul_mem ((G L K).inv_mem t.1) polynomial_coordinate_error, c u g q.ge, c g u q.le⟩
end finite_scale_index.finitary_prime_condition.BoundedArithmeticTheta
