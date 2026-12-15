import P.ReciprocalReductionCondition_M06427
import P.ExistsAdmissibleRepresentativeMod_M14982
import P.SumFiberEqSumSigma_M86422
import P.ThetaCharacteristicExpansion_M68949
import P.ContinuousPolynomialEval_M45228
import P.SiegelTransformOne_M50034
import P.PolynomialFactorConditionHolds_M15187
import P.TowerExponentTranslation_M95738
import P.SiegelTransformOne_M93854
import P.ThetaCharacteristicExpansion_M16133
import P.ThetaPhaseTransformation_M05238

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.N
open SiegelGeometry.SchemeSetting_1 w_arith.AbelianHeights_1 Matrix Complex MvPolynomial

theorem fiber_weight_transform : RealPolynomialCoordinates.exists_frame_nonzero_divergence_at_multiples fun g => 2 * projective_index_bound g (dist_le_of_rare_residue_error g) := by
  have h := matrix_polynomial_construction _
    (fun g c => max (RealPolynomialCoordinates.polynomial_degree_threshold g c) (projective_index_bound g (dist_le_of_rare_residue_error g))) matrix_group_condition_holds reciprocal_reduction_condition
    (fun g c hc M hM => real_polynomial_coordinates g c hc M ((le_max_left _ _).trans hM))
    (weighted_polynomial_condition_holds matrix_group_condition_holds polynomial_factor_condition_holds_1
      polynomial_relation_condition_holds_15)
  convert h using 3 with g
  rw [max_eq_right (show _ ≤ projective_index_bound g (dist_le_of_rare_residue_error g) from FiniteIndexSet_3.exp_bound_le_finite_sum g (residue_error_bound_pos g)), max_eq_left (Nat.succ_pos _)]

theorem real_polynomial_coordinate_condition_1 : RealPolynomialCoordinates.derivation_locus_level_cutoff residue_error_degree_bound := by
  have h := real_polynomial_coordinates_1 _ (fun g c => max (RealPolynomialCoordinates.polynomial_cutoff g c) (finite_index_bound_1 g (dist_le_of_rare_residue_error g)))
    matrix_group_condition_holds reciprocal_reduction_condition polynomial_factor_condition_holds_1 polynomial_relation_condition_holds_15
    fun g c hc M hM => real_polynomial_coordinate_property g c hc M ((le_max_left _ _).trans hM)
  have h' : RealPolynomialCoordinates.sequence_growth_condition_1 fun g => 2 * finite_index_bound_1 g (dist_le_of_rare_residue_error g) := by
    convert h using 3 with g
    rw [max_eq_right (show _ ≤ finite_index_bound_1 g (dist_le_of_rare_residue_error g) from FiniteIndexSet_3.reciprocal_bound_le_grid_bound g (residue_error_bound_pos g)), max_eq_left (Nat.succ_pos _)]
  exact real_polynomial_theorem _ _ (polynomial_differential_bound polynomial_relation_condition_holds_15)
    (polynomial_elimination_of_relations matrix_group_condition_holds exists_symplectic_period_reduction) fiber_weight_transform polynomial_relation_condition_holds_15 h'
    polynomial_normalization_property continuous_integral_polynomial_condition
    (differential_continuity_criterion_holds polynomial_estimate differentiability_property)
    continuous_differential_condition_holds

theorem exp_estimate_of_threshold (g M n : ℕ) (hn : 0 < n) (hM : finite_index_bound_1 g n ≤ M) : reduced_period_bounds_and_product_decay g M n := by
  haveI : NeZero M := ⟨by unfold finite_index_bound_1 at hM; omega⟩
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have abv_100 : (1 : ℝ) ≤ (6 * (n : ℝ) ^ 2) ^ g := one_le_pow₀ (by nlinarith)
  rintro τ ⟨hτ, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩
  obtain ⟨⟨c', shifted_commutator_sandwich_eq_zero⟩, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := shifted_gaussian_summable g (1 / n) (by positivity) M ((FiniteIndexSet_3.reciprocal_bound_le_grid_bound g hn).trans hM) _ abv_100
    (fun c => tsum_le_of_sum_le' (by positivity) (FiniteIndexSet_3.shifted_gaussian_lattice_sum_le_1 hn
      (by have : 0 ≤ Real.pi * (1 / (n : ℝ)) ^ 2 := by positivity
          linarith)
      (fun i => by positivity) fun i => (div_le_one hM').2 (Nat.cast_le.2 (c.1 i).2.le))) τ
    ⟨r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hτ.1.apply i j] at this), add_le_mul_add_div, mul_pow_add_sq_le⟩
  have e : (exists_approx_of_decomposition_invariant g n : ℝ) = ((6 * (n : ℝ) ^ 2) ^ g) ^ 4 ^ g + 32 * n := by rw [exists_approx_of_decomposition_invariant, ← pow_mul]; push_cast; rfl
  have h7 := le_self_pow₀ abv_100 (by positivity : 4 ^ g ≠ 0)
  have hδ : 1 / (exists_approx_of_decomposition_invariant g n : ℝ) ≤ min (1 / 2) (Real.pi * (1 / n) / 32) := by
    refine (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 32 * n) (by linarith)).trans
      (le_min (one_div_le_one_div_of_le two_pos (by linarith)) ?_)
    rw [show Real.pi * (1 / (n : ℝ)) / 32 = Real.pi / (32 * n) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) (by positivity)
  refine ⟨⟨exi_103.symm c', hδ.trans ?_⟩, fun i => ?_, fun T hT => ?_⟩
  · rwa [theta_value_eq_scaled_eval, norm_mul, norm_separator_eq_one, one_mul, Equiv.apply_symm_apply]
  · rw [theta_value_eq_scaled_eval, norm_mul, norm_separator_eq_one, one_mul]; linarith [mul_106 (exi_103 i)]
  · rw [prod_eq, norm_mul, norm_prod, Finset.prod_eq_one fun i _ => norm_separator_eq_one i, one_mul, evaluation_lift_eq_theta_value]
    refine (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ ((admissible_iff_mapped_rank_indices T).1 (mem_relation_witness_subsets_iff.1 hT))).trans ?_
    rw [Finset.card_map, card_admissible_eq_four_pow (mem_relation_witness_subsets_iff.1 hT)]
    have trace_bound_of_entry_bounds : 0 ≤ ∑ i, (τ i i).im := Finset.sum_nonneg fun i _ => le_trans (by positivity) (r1 i)
    exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hδ trace_bound_of_entry_bounds)))
      (Real.exp_pos _).le (Nat.cast_nonneg _)

theorem arithmetic_polynomial_condition_holds_16 : arithmetic_polynomial_condition_12 := by
  intro g n M hn hM hd
  haveI : NeZero M := ⟨hM.ne'⟩
  have generated_algebra_coordinate_derivation : residue_error_degree_bound g ∣ M := ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans hd
  have analytic_complexity_bound : 4 ∣ M := dvd_trans ⟨projective_index_bound g (dist_le_of_rare_residue_error g) * finite_index_bound_1 g (dist_le_of_rare_residue_error g), by rw [residue_error_degree_bound]; ring⟩ generated_algebra_coordinate_derivation
  have d2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ analytic_complexity_bound
  have h₁ := exp_estimate_of_threshold g M n hn (Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd))
  have h₂ := (real_polynomial_coordinate_condition_1 g).2 M hM generated_algebra_coordinate_derivation
  have h₃ := exists_bounded_polynomial_family g M hM (((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans hd)
  have h₄ := (real_polynomial_coordinate_bound_1 g 2 le_rfl).2 M hM analytic_complexity_bound d2
  have h₅ := (fiber_weight_transform g).2 M hM ((dvd_mul_right _ _).trans generated_algebra_coordinate_derivation)
  refine ⟨analytic_complexity_bound, ⟨analytic_on_theta_coordinates, fun T hT => card_admissible_eq_four_pow (mem_relation_witness_subsets_iff.1 hT), exists_theta_relation_witness d2, exists_nonzero_witness_product analytic_complexity_bound,
    ⟨_, _, one_div_pos.2 (Nat.cast_pos.2 (by unfold exists_approx_of_decomposition_invariant; positivity)), h₁⟩, ?_, ?_, ?_, symmetric_direction_of_proportional_deriv h₅⟩, h₁⟩
  · rintro x ⟨T, hT, hx⟩ hP
    obtain ⟨τ, hτ, s, e⟩ := h₂ (toScaledLaurentMonomialData x) (fun P h_loc_542 => by
        show eval (toScaledLaurentMonomialData x) P = 0
        rw [← sum_homogeneousComponent P, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        obtain ⟨Q, hQ, complex_auxiliary_function_1⟩ := ValuedEmbeddingAgreement.is_form_of_homogeneous_eval_comp (homogeneousComponent_isHomogeneous k P) (toScaledLaurentMonomialData (g := g) (M := M))
        refine (complex_auxiliary_function_1 x).trans (hP k Q hQ fun τ hτ => (complex_auxiliary_function_1 _).symm.trans ?_)
        show eval (toScaledLaurentMonomialData (number_field_evaluation_estimate M τ)) _ = 0
        rw [evaluation_lift_eq_theta_value]
        exact homogeneous_coefficient_transform P _ (fun s => h_loc_542 _ ⟨τ, hτ, s, rfl⟩) k)
      ⟨_, (admissible_iff_mapped_rank_indices T).1 (mem_relation_witness_subsets_iff.1 hT), fun h0 => hx (by rw [prod_eq, h0, mul_zero])⟩
    have e' : x = s • number_field_evaluation_estimate M τ := relation_witness_map_injective (by rw [map_smul, evaluation_lift_eq_theta_value]; exact e)
    refine ⟨τ, hτ, s, fun h0 => hx ?_, e'⟩
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [card_admissible_eq_four_pow (mem_relation_witness_subsets_iff.1 hT)]; positivity)
    exact Finset.prod_eq_zero hi (by rw [e', h0, zero_smul, Pi.zero_apply])
  · intro τ hτ τ' hτ' hp
    obtain ⟨κ, hκ, h_loc_24655⟩ := (theta_elimination_iff τ τ').1 hp
    obtain ⟨γ, hγ, hcg, e⟩ := h₃ τ τ' hτ hτ' ⟨κ, hκ, h_loc_24655⟩
    refine ⟨⟨γ, hγ⟩, Subgroup.subset_closure fun σ hσ => (theta_elimination_iff _ _).2 ?_, e⟩
    obtain ⟨ε, hε, ht⟩ := h₄ γ hγ hcg
    obtain ⟨A, h, h0, e1⟩ := ht τ hτ
    obtain ⟨A', h', h_loc_23187, e2⟩ := ht σ hσ
    refine ⟨h' 0 * (κ / h 0), mul_ne_zero (h_loc_23187 0) (div_ne_zero hκ (h0 0)), funext fun c => ?_⟩
    obtain ⟨c', hc', hn⟩ := complex_matrix_polynomial_property CoordinateMap.differentiability_holds g M τ c hM d2 hτ
    have shifted_commutator_sandwich_eq_zero := e1 0 c'
    have mul_106 := e2 0 c
    rw [mulVec_zero] at shifted_commutator_sandwich_eq_zero mul_106
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : κ * theta_value_at_level M τ c' = h 0 * ε c' * theta_value_at_level M τ c' := by
      rw [← e] at shifted_commutator_sandwich_eq_zero
      exact (congrFun h_loc_24655 c').symm.trans shifted_commutator_sandwich_eq_zero
    have scaled_product_le_scaled_sq : ε c = κ / h 0 := by
      rw [hε c c' hc', mul_right_cancel₀ hn ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mul_div_cancel_left₀ _ (h0 0)]
    rw [scaled_product_le_scaled_sq] at mul_106
    exact mul_106
  · intro γ hγ
    obtain ⟨τ, hτ, hme_109⟩ := matrix_group_property_holds g
    obtain ⟨δ, hδ, hcg, e⟩ := h₃ τ (arithmeticAction_1 γ.1 τ) hτ (differential_integral_condition_holds g _ _ γ.2 hτ).2
      ((theta_elimination_iff _ _).1 (theta_coordinates_arithmetic_action hγ τ hτ))
    let d : GermExpressionBound g := ⟨δ, hδ⟩
    have hM' := differential_integrality_property_holds g
    have hfix : siegel_action (d⁻¹ * γ).1 τ = τ := by
      rw [show siegel_action (d⁻¹ * γ).1 τ = siegel_action d⁻¹.1 (arithmeticAction_1 γ.1 τ) from (hM' _ _ _ d⁻¹.2 γ.2 hτ).1, e,
        ← show siegel_action (d⁻¹ * d).1 τ = siegel_action d⁻¹.1 (siegel_action δ τ) from (hM' _ _ _ d⁻¹.2 hδ hτ).1,
        inv_mul_cancel]
      exact integer_matrix_bound g τ
    have h_loc_15429 : γ.1 = δ * (d⁻¹ * γ).1 := congrArg Subtype.val (mul_inv_cancel_left d γ).symm
    rw [mul_comm M 2] at hcg
    rcases hme_109 _ (d⁻¹ * γ).2 hfix with h1 | h1
    · left; rw [h_loc_15429, h1, mul_one]; exact hcg
    · right; rw [h_loc_15429, h1]
      intro i j
      have : δ * -1 - -1 = -(δ - 1) := by simp only [mul_neg, mul_one, neg_sub]; abel
      rw [this, Matrix.neg_apply]
      exact (hcg i j).neg_right

theorem multivariate_arithmetic_bound : galois_transport_of_level_values_up_to_scalar := by
  intro g L hL hd σ k hk τ hτ
  have analytic_complexity_bound : 4 ∣ L := dvd_trans ⟨projective_index_bound g (dist_le_of_rare_residue_error g) * finite_index_bound_1 g (dist_le_of_rare_residue_error g), by rw [residue_error_degree_bound]; ring⟩ hd
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  obtain ⟨⟨k', hk'⟩, t, prime_bound_of_valuation_reduction⟩ := exists_admissible_representative_mod (L := 2 * L ^ 2) (by positivity) k
  have h_loc_17226 : (k : ℂ) = k' + 2 * L ^ 2 * t := by exact_mod_cast prime_bound_of_valuation_reduction
  have hσ : ∀ n : ℤ, σ (ex (n / (2 * L ^ 2))) = ex (n * k / (2 * L ^ 2)) := by
    intro n
    rw [div_eq_mul_one_div, ex_zpow, map_zpow₀, hk, ← ex_zpow, mul_div_assoc]
  have h_loc_9611 : σ (complex_level_coefficient L 1) = complex_level_coefficient L k' := by
    have e1 : complex_level_coefficient L 1 = ex ((2 : ℤ) / (2 * L ^ 2)) := by
      rw [complex_level_coefficient, ex]; congr 1; push_cast; field_simp
    rw [e1, hσ, complex_level_coefficient, ex, exp_eq_exp_iff_exists_int]
    refine ⟨2 * t, ?_⟩
    rw [h_loc_17226]; push_cast; field_simp
  have hcop : Nat.Coprime k' L := by
    have hp : IsPrimitiveRoot (complex_level_coefficient L 1) (L ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (L ^ 2) (by positivity)
      simpa [complex_level_coefficient] using this
    have hq := hp.map_of_injective (f := σ) σ.injective
    have e : complex_level_coefficient L k' = complex_level_coefficient L 1 ^ k' := by
      rw [complex_level_coefficient, complex_level_coefficient, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [h_loc_9611, e] at hq
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self L two_ne_zero)
      ((hp.pow_iff_coprime (by positivity) k').1 hq)
  obtain ⟨w, hw⟩ := number_field_polynomial_bound_holds_5 g L hL k' hcop
  have hε : ∀ c : Der_100 g L, rank_condition_coefficient L k' c ≠ 0 := fun c => exp_ne_zero _
  obtain ⟨T, hT, hχ⟩ := polynomial_degree_condition_holds_4 g L hL analytic_complexity_bound τ hτ
  have hχ' : ∀ c ∈ T, theta_value_at_level L τ c ≠ 0 := by
    rw [rank_condition_polynomial_1, map_prod, Finset.prod_ne_zero_iff] at hχ
    exact fun c hc => by simpa [period_coordinate_value] using hχ c hc
  obtain ⟨τ', hτ', s, e⟩ := (real_polynomial_coordinate_condition_1 g).2 L hL hd
    (fun c => σ (theta_value_at_level L τ (w.symm c)) / rank_condition_coefficient L k' (w.symm c))
    (fun P hP => by
      have := matrix_bound_of_positive_level g L hL σ k' hcop h_loc_9611 w hw τ hτ 0 (rename Sum.inl P) (by
        rintro _ ⟨ρ, hρ, z, s, r, rfl⟩
        have := hP _ ⟨ρ, hρ, s, rfl⟩
        rw [aeval_rename]
        exact this)
      rw [eval_rename] at this
      exact this)
    ⟨_, theta_polynomial_condition_holds g L hL k' analytic_complexity_bound hcop w hw T hT, by
      rw [rank_condition_polynomial_1, map_prod, Finset.prod_map, Finset.prod_ne_zero_iff]
      intro c hc
      simpa [hε] using hχ' c hc⟩
  have e' : ∀ c, σ (theta_value_at_level L τ c) = rank_condition_coefficient L k' c * (s * theta_value_at_level L τ' (w c)) := by
    intro c
    have := congrFun e (w c)
    simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, period_coordinate_value] at this
    rw [← this, mul_div_cancel₀ _ (hε c)]
  refine ⟨τ', hτ', s, fun h0 => ?_, fun y => ?_⟩
  · obtain ⟨c, hc, -⟩ := hT.2.2.2 (show ((0, 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈ _ from fun j => by simp)
    have := e' c
    rw [h0, zero_mul, mul_zero, map_eq_zero] at this
    exact hχ' c hc this
  · choose a p hp using fun j => exists_admissible_representative_mod hL (-y (.inr j))
    choose b q hq using fun j => exists_admissible_representative_mod hL (y (.inl j))
    have hp' : ∀ j, -(y (.inr j) : ℂ) = (a j : ℕ) + L * p j := fun j => by exact_mod_cast hp j
    have hq' : ∀ j, (y (.inl j) : ℂ) = (b j : ℕ) + L * q j := fun j => by exact_mod_cast hq j
    have h_loc_17177 : ∀ j, ((fromBlocks (k • 1) 0 0 1 : upper_half_plane_relation g ℤ) *ᵥ y) (.inl j) = k * y (.inl j) := by
      intro j; simp [fromBlocks_mulVec, smul_mulVec]
    have yr : ∀ j, ((fromBlocks (k • 1) 0 0 1 : upper_half_plane_relation g ℤ) *ᵥ y) (.inr j) = y (.inr j) := by
      intro j; simp [fromBlocks_mulVec]
    have hdm : ∀ j, ((k' * (b j : ℕ) % L : ℕ) : ℂ) + L * ((k' * (b j : ℕ) / L : ℕ) : ℂ) = k' * (b j : ℕ) :=
      fun j => by exact_mod_cast Nat.mod_add_div (k' * (b j : ℕ)) L
    rw [theta_translate_eq_exp_mul τ _ (a, b) p q (fun j => by push_cast; field_simp; linear_combination hp' j)
        (fun j => by push_cast; field_simp; linear_combination hq' j),
      theta_translate_eq_exp_mul τ' _ (w (a, b)) p (fun j => ((k' * (b j : ℕ) / L : ℕ) : ℤ) + 2 * L * t * (b j : ℕ) + k * q j)
        (fun j => by
          rw [hw, yr]; show _ = ((a j : ℕ) : ℂ) / L + _
          push_cast; field_simp; linear_combination hp' j)
        (fun j => by
          rw [hw, h_loc_17177]; show _ = ((k' * (b j : ℕ) % L : ℕ) : ℂ) / L + _
          have := hdm j
          generalize (k' * (b j : ℕ) % L : ℕ) = u at this ⊢
          generalize (k' * (b j : ℕ) / L : ℕ) = v at this ⊢
          push_cast; field_simp
          linear_combination (k : ℂ) * hq' j - this + ((b j : ℕ) : ℂ) * h_loc_17226),
      map_mul, e']
    have e1 : ∑ j, (((((y (.inr j) : ℚ) / L : ℚ)) : ℂ) * ((((y (.inl j) : ℚ) / L : ℚ)) : ℂ) / 2 +
        ((a j : ℕ) : ℂ) / L * q j) =
        ((∑ j, (y (.inr j) * y (.inl j) + 2 * L * (a j : ℕ) * q j) : ℤ) : ℂ) / (2 * L ^ 2) := by
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [e1, hσ, ← mul_assoc, mul_left_comm]
    congr 2
    rw [rank_condition_coefficient, ex, ex, ← exp_add, exp_eq_exp_iff_exists_int]
    refine ⟨-∑ j, 2 * t * (a j : ℕ) * (b j : ℕ), ?_⟩
    simp only [h_loc_17177, yr, hw, shift_derivation_index]
    rw [← mul_add, mul_comm _ (2 * (Real.pi : ℂ) * I), ← mul_add]
    congr 1
    rw [Int.cast_neg, Int.cast_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize (k' * (b j : ℕ) / L : ℕ) = v
    push_cast; field_simp; ring

end SiegelGeometry.N
