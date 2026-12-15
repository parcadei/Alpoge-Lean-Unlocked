import P.NormKroneckerEqMul_M94257
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArithmeticPolynomials_5.C
open MvPolynomial Module Matrix AlgebraicCoordinates_1.admissible_local_sections
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
open ValuedFieldExtensions_6 (affineHeight_1)
noncomputable section
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images

theorem BoundedLevelPresentation.mono {f : MonomialPhaseOperator 2} {J β β' : ℕ} {H H' : ℝ} (h : BoundedLevelPresentation f J β H) (a : β ≤ β') (b : H ≤ H') : BoundedLevelPresentation f J β' H' :=
  let ⟨E, V, ⟨e1, e2⟩, v⟩ := h
  ⟨E, V, ⟨fun i => ⟨(e1 i).1, (e1 i).2.1, (e1 i).2.2.trans a⟩, e2⟩, fun i =>
    ⟨⟨(v i).1.1, (v i).1.2.trans a⟩, (v i).2.1.trans b, (v i).2.2⟩⟩
theorem phase_polynomial_compatibility.mono {f : MonomialPhaseOperator 2} {E : is_polynomial_map 2} {L L' : ℕ} (h : phase_polynomial_compatibility f E L) (a : L' ≤ L) : phase_polynomial_compatibility f E L' :=
  ⟨h.1, h.2.1, fun s t x y => h.2.2 s t x (y.trans a)⟩
theorem tower_le_refinement {k x y : ℕ} (h : k + x + 4 ≤ y) : T k x ≤ exists_ring_maps_with_nilpotent_images y 1 := (recursive_growth_le k x).trans (refinement_mono_left h 1)

theorem polynomial_bound_of_linear_independence (one : number_field_mv_polynomial_condition) (ideal_polynomial_data : analytic_slice_decomposition) (a7 : local_section_differentiability_condition) (h_arg_2956 : number_field_coefficient_bound_1) (exists_integer_approximation : number_field_degree_condition_25) (inv_seven_mem_valuation_subring : LieComparisonWitness) (h_arg_10196 : number_field_polynomial_condition_102) : arithmetic_polynomial_condition_91 := by
  intro f n J c j hn hj w
  have d2 := c.cont_diff_at_smul_fderiv_apply.1
  obtain ⟨L, hL⟩ : ∃ L, L = T (220 * f.d) f.d := ⟨_, rfl⟩
  rw [← hL] at w
  have inst_normalized_inverse_data_linear : f.d ≤ L := hL ▸ le_iterate _ _
  have bL : 65536 ≤ L := hL ▸ contains_special_linear_growth _ _
  have BranchedFiberData : ∀ k ≤ 150, T k L ≤ n := fun k a => (box_integer_coordinates (growth_comp_le hL.le)).trans hn
  have SeparatingLevelCoordinates : ∀ k ≤ 150, T k L ≤ c.m j := fun k a => (tower_le_refinement ((show k + L + 4 ≤ L + 65536 by omega).trans
    (term_le_fibre_bound 25 _))).trans w.2.2.1
  have L1 : L + f.d ≤ T 1 L := flat_local_transfer_1 1 0 ((Le.measure_singleton_eq_zero (le_iterate 0 L)).add (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 inst_normalized_inverse_data_linear)))
  have threshold_subspace_1 : 0 ≤ c.U := zero_le_one.trans c.cont_diff_at_smul_fderiv_apply.2.1
  have complex_sequence_estimate : 15 * T 34 L ≤ J := c.le_chain_index (flat_local_transfer_1 1 34 (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero le_rfl)) le_rfl) (exists_alg_hom_of_relations _ inst_normalized_inverse_data_linear) (BranchedFiberData _ (by omega))
  have mutual_dependence_and_separation_1 : 65536 ≤ T 34 L := contains_special_linear_growth _ _
  have src : ∀ β k : ℕ, β ≤ T 34 L → k ≤ T 34 L → ¬ BoundedLevelPresentation f J β (k * c.U) := fun β k a b h => inv_seven_mem_valuation_subring f n J c _ j (exists_alg_hom_of_relations _ inst_normalized_inverse_data_linear)
    ((growth_comp_le le_rfl).trans (BranchedFiberData _ (by omega))) (by omega) (h.mono a (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) threshold_subspace_1))
    ((growth_comp_le le_rfl).trans (SeparatingLevelCoordinates _ (by omega)))
  by_cases eta_100 : ∃ E, E ∣ f.exists_section_derivative_matrix ∧ phase_polynomial_compatibility f E L
  · obtain ⟨E, e1, e2⟩ := eta_100
    by_cases integral_coordinate_specialization : ∀ i ≤ 4, (T 20 f.d : ℕ) * (integral_matrix_candidates (c.ι (j + i)) E).encard ≤ c.m (j + i)
    · obtain ⟨e, he, P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := a7 f _ c.toScaledLaurentMonomialData j E d2 (by omega) (e2.mono (by omega)) e1
        ((transform_mono le_rfl inst_normalized_inverse_data_linear).trans (SeparatingLevelCoordinates 30 (by omega))) integral_coordinate_specialization
      have spe_100 : f.d + 1 + e ≤ T 12 L := by
        have := box_integer_coordinates he le_rfl inst_normalized_inverse_data_linear
        exact flat_local_transfer_1 2 10 (((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations _ inst_normalized_inverse_data_linear)).add Le.exists_exponential_counting_parameters).add (Le.measure_singleton_eq_zero this))
      have := (h_arg_10196 f n J c 1 e P one_pos ((growth_comp_le spe_100).trans (BranchedFiberData _ (by omega))) p1 p2 (by rwa [f.pow_one_1]) j (by omega)).le (c.pr j) p1 p2
      have := SeparatingLevelCoordinates 12 (by omega)
      omega
    push Not at integral_coordinate_specialization
    obtain ⟨i, fou_104, hi⟩ := integral_coordinate_specialization
    obtain ⟨B, evr_100, blm_100⟩ := ideal_polynomial_data f _ c.toScaledLaurentMonomialData _ L j (j + i) E d2 (le_trans (iterated_bound_of_le _ (flat_local_transfer_1 1 20
      ((Le.measure_singleton_eq_zero (le_iterate _ _)).add (Le.measure_singleton_eq_zero le_rfl)) le_rfl)) hL.ge) w (by omega) (by omega) e2 e1 hi
    have := (le_iterate _ _).trans evr_100
    exact src _ _ (exists_alg_hom_of_relations _) (box_integer_coordinates (cubic_splitting_bound (j := 10) evr_100)) (h_arg_2956 f _ B E J c.cont_diff_at_smul_fderiv_apply (e2.mono evr_100) blm_100)
  rcases exists_integer_approximation f _ L J c.cont_diff_at_smul_fderiv_apply (by omega) (fun E a b => eta_100 ⟨E, a, b⟩) with h | ⟨G, g1, ⟨G', g2⟩, lift_compatibility_of_intertwining⟩
  · exact src _ _ (iterated_bound_of_le 34 L1) (iterated_bound_of_le 34 L1) h
  obtain ⟨shifted_commutator_sandwich_eq_zero, a, a0, mul_106⟩ := power_series_map_of_derivations f _ c.toScaledLaurentMonomialData j J (by omega)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := one _ _ _ _ _ _ a (c.pr j) a0 mul_106 ((c.one j (by omega) 1 _ G {y | eval y G = 0} one_pos g1 ((flat_local_transfer_1 3 3
    ((Le.measure_singleton_eq_zero (transform_mono le_rfl inst_normalized_inverse_data_linear)).mul ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations _ inst_normalized_inverse_data_linear)).pow Le.exists_exponential_counting_parameters)) le_rfl).trans (BranchedFiberData 6 (by omega))) (fun _ => id)
    (fun y h x => (AlgebraicCoordinates_1.eval_smul_of_homogeneous g1.1.2 x y).trans (mul_eq_zero_of_right _ h)) (by rw [f.pow_one_1]; exact lift_compatibility_of_intertwining)).anti fun t h => by
      obtain ⟨s, h⟩ := iterated_derivative_eval_zero f h
      replace h : eval (f.cont_diff_at_complex_linear_apply^[s] (field_range_le_of_ratios_generate (c.ι j) t.rep)) G = 0 := by rw [g2, map_mul, h, zero_mul]
      induction s with
      | zero => exact h
      | succ s ih => exact ih ((lift_compatibility_of_intertwining _).2 (by rwa [Function.iterate_succ_apply'] at h)))
  have scaled_product_le_scaled_sq := c.le (j + J) (by omega)
  have connected_invariant_open_comparison : 2 * c.D ≤ f.d ^ J := (Nat.mul_le_mul (by have := BranchedFiberData 34 (by omega); omega)
    (Nat.le_self_pow (show ex f.d ≠ 0 by rw [ex]; omega) _)).trans c.exi_138
  exact ((Nat.mul_le_mul_right _ connected_invariant_open_comparison).trans (shifted_commutator_sandwich_eq_zero.ge.trans (Nat.mul_le_mul_left _ scaled_product_le_scaled_sq))).not_gt
    ((Nat.mul_lt_mul_of_pos_right ad_mul_vec_eq_inclusion_mul_ad_mul_projection c.chain_degree_pos).trans_eq (mul_right_comm _ _ _))

theorem jump_1 {m : ℕ → ℕ} {δ D M R : ℕ} (h2 : 2 ≤ δ) (h : ∀ j ≤ R, m j ≤ D) (r j : ℕ) (a : D < δ ^ r * m j) (b : j + r * M ≤ R) :
    ∃ j', j ≤ j' ∧ j' + M ≤ R ∧ m j ≤ m j' ∧ ∀ i ≤ M, m (j' + i) ≤ δ * m j' := by
  induction r generalizing j with
  | zero => rw [pow_zero, one_mul] at a; exact absurd (h j (by omega)) (by omega)
  | succ r ih =>
    rw [Nat.succ_mul] at b
    by_cases e : ∀ i ≤ M, m (j + i) ≤ δ * m j
    · exact ⟨j, le_rfl, by omega, le_rfl, e⟩
    push Not at e
    obtain ⟨i, e1, e2⟩ := e
    obtain ⟨j', c, c1, c2, c'⟩ := ih (j + i) (a.trans_le (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ e2.le)) (by omega)
    exact ⟨j', by omega, c1, ((Nat.le_mul_of_pos_left _ (by omega)).trans e2.le).trans c2, c'⟩

theorem number_field_polynomial_criterion_33 : uniform_arithmetic_polynomial_bound := fun exists_integral_commutator_expansion arithmetic_polynomial_condition_holds exists_uniform_lattice_bound_1 δ h2 => by
  obtain ⟨L, hL⟩ : ∃ L, L = T (220 * δ) δ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = exists_ring_maps_with_nilpotent_images (T 25 L) 1 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = T 120 b := ⟨_, rfl⟩
  have inst_normalized_inverse_data_linear : δ ≤ T 0 L := exists_alg_hom_of_relations 0 (hL ▸ le_iterate _ _)
  have evr_100 : T (300 * δ) δ ≤ b := hb ▸ tower_le_refinement (flat_local_transfer_1 3 0 (((Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero inst_normalized_inverse_data_linear)).add (Le.measure_singleton_eq_zero inst_normalized_inverse_data_linear)).add Le.exists_exponential_counting_parameters))
  have ArithmeticCompatibility : L ≤ b := hL ▸ (transform_mono (by omega) le_rfl).trans evr_100
  have pulled_back_operator_condition : δ ≤ b := (le_iterate _ _).trans evr_100
  have recursive_bound_iff_norm_le : b ≤ n := hn ▸ le_iterate _ _
  refine ⟨n * n, ?_, ⟨fun d => ?_⟩⟩
  · have l : Le (120 + (0 + 1)) b n := hn ▸ (Le.measure_singleton_eq_zero le_rfl).T 120
    refine ((l.mul l) ((contains_special_linear_growth _ _).mono evr_100)).trans ?_
    rw [hb, map_polynomial_map]
    exact refinement_mono_left (flat_local_transfer_1 1 (220 * δ + 26) (Le.add Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero (iterated_bound_of_le _ hL.le)))) 1
  obtain ⟨F, rfl, ⟨c⟩⟩ := exists_integral_commutator_expansion δ n h2 (((transform_mono (by omega) le_rfl).trans evr_100).trans recursive_bound_iff_norm_le) d
  generalize d.J = J at c
  have w : F.d ^ (L + T 60 b + L) ≤ n := le_trans (flat_local_transfer_1 4 60 ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations _ pulled_back_operator_condition)).pow
    (((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations _ ArithmeticCompatibility)).add (Le.measure_singleton_eq_zero le_rfl)).add (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations _ ArithmeticCompatibility))))) hn.ge
  have w' := c.norm_kronecker_eq_mul w
  obtain ⟨i, ist_101, ite_101⟩ := exists_uniform_lattice_bound_1 F n J c b L pulled_back_operator_condition hn.ge (by omega)
  have a : L + T 60 b + L + Nat.log F.d c.D * L ≤ J := (Nat.pow_le_pow_iff_right h2).1 (le_trans (by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul w ((Nat.pow_le_pow_left (Nat.pow_log_le_self _ c.chain_degree_pos.ne') L).trans
      (Nat.pow_le_pow_right c.chain_degree_pos hL.le))) c.exi_138)
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound⟩ := jump_1 (R := J) (M := L) h2 (fun j e => c.le j (by omega)) (Nat.log F.d c.D + 1) (L + i)
    ((Nat.lt_pow_succ_log_self h2 _).trans_le (Nat.le_mul_of_pos_right _ (c.pr _).localized_indicator_weight_sub_eq)) (by rw [Nat.succ_mul]; omega)
  exact arithmetic_polynomial_condition_holds F n J c j (evr_100.trans recursive_bound_iff_norm_le) (by omega) (hL ▸ ⟨by omega, by omega, by omega, coordinate_ratio_bound⟩)

end
end ArithmeticPolynomials_5.C
