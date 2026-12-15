import P.LocalCongruenceOfIntertwining_M56834

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.B
open Matrix Complex SiegelGeometry

variable {g r M : ℕ}

theorem component_lift_fiber_estimate {T T' : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (hT' : T' ∈ theta_coordinate_value_pow_four_transform g r) (h : HomogeneousEliminationData (co M T) (co M T'))
    (o : analytic_index_space r) : HomogeneousEliminationData (exi_113 M (local_component_lifting T) (elliptic_quotient_parameter T *ᵥ local_congruence_of_intertwining o)) (exi_113 M (local_component_lifting T') (elliptic_quotient_parameter T' *ᵥ local_congruence_of_intertwining o)) := by
  obtain ⟨s, hs, e⟩ := h
  refine ⟨s * ex (period_lattice_transform (is_semisimple_ad_of_commuting T) o / 2) / ex (period_lattice_transform (is_semisimple_ad_of_commuting T') o / 2), div_ne_zero (mul_ne_zero hs (ex_pow_succ_ne_zero _)) (ex_pow_succ_ne_zero _),
    funext fun c => ?_⟩
  have := congrFun e (o, c)
  rw [Pi.smul_apply, coordinate_eval_formula hT, coordinate_eval_formula hT', smul_eq_mul] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (ex_pow_succ_ne_zero _), this]
  ring

theorem evaluation_component_lift_smul {T T' : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (hT' : T' ∈ theta_coordinate_value_pow_four_transform g r) {s : ℂ}
    (e : co M T' = s • co M T) : number_field_evaluation_estimate M (local_component_lifting T') = s • number_field_evaluation_estimate M (local_component_lifting T) := funext fun c => by
  rw [Pi.smul_apply, ← coeff_none_eq_eval hT.1, ← coeff_none_eq_eval hT'.1, e]; rfl

theorem elimination_fiber_comparison {τ τ' : WittCoordinateLift g} (h : HomogeneousEliminationData (number_field_evaluation_estimate M τ) (number_field_evaluation_estimate M τ')) (a : power_series_order_ideal g → ℤ) :
    HomogeneousEliminationData (exi_113 M τ (projective_line_zero_count a)) (exi_113 M τ' (projective_line_zero_count a)) := by
  obtain ⟨s, hs, e⟩ := h
  refine ⟨s, hs, funext fun c => ?_⟩
  rw [Pi.smul_apply, ← zero_add (projective_line_zero_count a), theta_translation_formula, theta_translation_formula, fiber_eq_zero_of_ne_zero, fiber_eq_zero_of_ne_zero, e, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_left_comm]

theorem imaginary_identity_mem_siegel (g : ℕ) : (I • 1 : WittCoordinateLift g) ∈ exi_130 g := by
  refine ⟨isSymm_one.smul _, ?_⟩
  have : (I • 1 : WittCoordinateLift g).map im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [this]; exact PosDef.one

theorem exists_int_of_ex_eq_one {a : ℂ} (h : ex a = 1) : ∃ n : ℤ, a = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (hn.trans (mul_comm _ _))⟩

namespace BlockMatrixModel
variable (X : BlockMatrixModel) {c₀ : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}
include X

theorem symplectic_phase_eq (hG : Num_100 g M c₀ 𝒯) (γ : GermExpressionBound (g + r)) (hγ : γ ∈ iterated_ratio_analytic_criterion g r M) :
    (congruent_at_prime (2 * M) (algebraic_descent_of_valuation_tests γ.1) 1 ∨ r = 0 ∧ congruent_at_prime (2 * M) (algebraic_descent_of_valuation_tests γ.1) (-1)) ∧
      ∀ i j, (M : ℤ) ∣ γ.1 (spe_100 g r (.inl i)) (.inr (Fin.natAdd g j)) := by
  obtain ⟨h, hp⟩ := (X.homogeneous_theta_relation_of_action γ).1 hγ
  obtain ⟨-, γ₀, b, c, e0, e⟩ := (X.dot_product_singleton_words g r).2.2.1 γ h
  have hn : ∀ τ ∈ exi_130 g, HomogeneousEliminationData (number_field_evaluation_estimate M τ) (number_field_evaluation_estimate M (arithmeticAction_1 γ₀.1 τ)) := fun τ hτ => by
    obtain ⟨t1, t2, -⟩ := (X.ad_cube_apply_eq_ad_apply g r).2.1 τ hτ 0 0 isSymm_zero
    obtain ⟨s, hs, eval_sum_smul_basis⟩ := hp _ t1
    have := evaluation_component_lift_smul t1 (X.matrix_action_mem_of_maps_le h t1) eval_sum_smul_basis
    rw [(X.arithmetic_action_coordinates_1 h e t1).1, t2] at this
    exact ⟨s, hs, this⟩
  have key : ∀ (j : Fin r) (a : power_series_order_ideal g → ℤ) i, (M : ℤ) ∣ (γ₀.1 *ᵥ a) i + b i j - a i := fun j a i => by
    obtain ⟨t1, t2, matrix_submodule_bound_combined, -⟩ := (X.ad_cube_apply_eq_ad_apply g r).2.1 _ (imaginary_identity_mem_siegel g) (Matrix.of fun i _ => projective_line_zero_count a i) 0 isSymm_zero
    have h1 := component_lift_fiber_estimate t1 (X.matrix_action_mem_of_maps_le h t1) (hp _ t1) (coefficient_bound_of_algebraic_independence j)
    rw [(X.arithmetic_action_coordinates_1 h e t1).1, (X.arithmetic_action_coordinates_1 h e t1).2.1, t2, matrix_submodule_bound_combined, coordinate_image_eq_single, mulVec_single_one, mulVec_single_one] at h1
    obtain ⟨l, hl⟩ := (X.hf g M hG.field_tower_polynomial_criterion.1 (dvd_trans ⟨2, rfl⟩ hG.field_tower_polynomial_criterion.2.1) _ (X.arithmetic_action_mem_siegel γ₀ (imaginary_identity_mem_siegel g))).2.1 _ _
      (div_eq_of_homogeneous_elimination_1 (polarization_symm (elimination_fiber_comparison (hn _ (imaginary_identity_mem_siegel g)) a)) h1)
    have h2 : (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ projective_line_zero_count a) i + ((b i j : ℚ) : ℝ) = a i + M * l i := congrFun hl i
    rw [show toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ projective_line_zero_count a = _ from (projective_map_mul_vec γ₀.1 _).symm, projective_line_zero_count, Rat.cast_intCast] at h2
    have h3 : (γ₀.1 *ᵥ a) i + b i j = a i + M * l i := by exact_mod_cast h2
    exact ⟨l i, by linarith⟩
  have hb : ∀ i j, (M : ℤ) ∣ b i j := fun i j => by simpa using key j 0 i
  refine ⟨?_, fun i j => ?_⟩
  · rw [← e0]
    rcases hG.base.symplectic_phase_eq γ₀ (((X.a2 g M 𝒯 hG.field_tower_polynomial_criterion).1 γ₀).2 hn) with h1 | h1
    · exact .inl h1
    rcases r.eq_zero_or_pos with h0 | h0
    · exact .inr ⟨h0, h1⟩
    refine .inl fun i _ => False.elim ?_
    have h4 : (4 : ℤ) ∣ M := by exact_mod_cast hG.field_tower_polynomial_criterion.2.1
    have h5 := h4.trans (key ⟨0, h0⟩ (Pi.single i 1) i)
    have abv_100 := h4.trans (hb i ⟨0, h0⟩)
    have h7 := (h4.trans (by push_cast; exact dvd_mul_left _ _)).trans (h1 i i)
    simp only [mulVec_single_one, col_apply, Pi.single_eq_same, Matrix.sub_apply, Matrix.neg_apply, one_apply_eq]
      at h5 h7
    omega
  · have h1 : ((γ.1 (spe_100 g r (.inl i)) (.inr (Fin.natAdd g j)) : ℤ) : ℚ) = b i j :=
      (congrFun (congrFun e _) _).trans (mixed_block_entry _ _ _ i j)
    rw [Int.cast_injective h1]
    exact hb i j

theorem coefficient_property_of_finite_expansion (hG : Num_100 g M c₀ 𝒯) (T : WittCoordinateLift (g + r)) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (T' : WittCoordinateLift (g + r)) (hT' : T' ∈ theta_coordinate_value_pow_four_transform g r)
    (hp : HomogeneousEliminationData (co M T) (co M T')) : ∃ γ ∈ iterated_ratio_analytic_criterion g r M, T' = arithmeticAction_1 γ.1 T := by
  have hM := hG.field_tower_polynomial_criterion.1
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hG.field_tower_polynomial_criterion.2.1
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨κ, hκ, h_loc_24655⟩ := id hp
  have en := evaluation_component_lift_smul hT hT' h_loc_24655
  obtain ⟨γ₀, hc, hn, exists_unique_adic_variable_lift⟩ : ∃ γ₀ : GermExpressionBound g, congruent_at_prime (2 * M) γ₀.1 1 ∧ (∀ τ ∈ exi_130 g, HomogeneousEliminationData (number_field_evaluation_estimate M τ) (number_field_evaluation_estimate M (arithmeticAction_1 γ₀.1 τ))) ∧
      local_component_lifting T' = arithmeticAction_1 γ₀.1 (local_component_lifting T) := by
    obtain ⟨γ₀, h0, exists_unique_adic_variable_lift⟩ := hG.base.sep (local_component_lifting T) hT.2 (local_component_lifting T') hT'.2 ⟨κ, hκ, en⟩
    have hn := ((X.a2 g M 𝒯 hG.field_tower_polynomial_criterion).1 γ₀).1 h0
    rcases hG.base.symplectic_phase_eq γ₀ h0 with h1 | h1
    · exact ⟨γ₀, h1, hn, exists_unique_adic_variable_lift⟩
    have ha : ∀ τ ∈ exi_130 g, arithmeticAction_1 (-γ₀.1) τ = arithmeticAction_1 γ₀.1 τ := fun τ hτ => by
      have e : exists_derivation_over_algebraic_extension (-γ₀.1) = -1 * exists_derivation_over_algebraic_extension γ₀.1 := by ext i j; simp [exists_derivation_over_algebraic_extension]
      rw [(X.exists_square_decomposition_of_quartic g).1, (X.exists_square_decomposition_of_quartic g).1, e, (((X.exists_square_decomposition_of_quartic g).2.2.2 _ ((X.exists_square_decomposition_of_quartic g).2.1 γ₀).1).2 τ hτ).2.2 _
        (SymplecticGroup.neg_mem (one_mem _)), ((X.exists_square_decomposition_of_quartic g).2.2.1 _).2]
    refine ⟨⟨-γ₀.1, SymplecticGroup.neg_mem γ₀.2⟩, fun i j => ?_, fun τ hτ => (ha τ hτ).symm ▸ hn τ hτ,
      exists_unique_adic_variable_lift.trans (ha _ hT.2).symm⟩
    rw [show (-γ₀.1 - 1) i j = -((γ₀.1 - -1) i j) by simp [sub_eq_add_neg, add_comm]]
    exact (h1 i j).neg_right
  have pairing_sub_left := evaluation_transform_of_equivariance X.law X.hf hM hG.field_tower_polynomial_criterion.2.1 hc (τ := local_component_lifting T) hT.2 (exists_unique_adic_variable_lift ▸ en)
  choose l hl using fun j => (X.hf g M hM h2 _ (X.arithmetic_action_mem_siegel γ₀ (τ := local_component_lifting T) hT.2)).2.1 _ _
    (div_eq_of_homogeneous_elimination_1 (polarization_symm ⟨κ, hκ, pairing_sub_left _⟩) (exists_unique_adic_variable_lift ▸ component_lift_fiber_estimate hT hT' hp (coefficient_bound_of_algebraic_independence j)))
  obtain ⟨B, hB⟩ : ∃ B : is_projective_tensor_power g r ℤ, elliptic_quotient_parameter T' = toR (exists_derivation_over_algebraic_extension γ₀.1) * elliptic_quotient_parameter T + exists_positive_trace_ratio (((M : ℤ) • B).map Int.cast) :=
    ⟨Matrix.of fun i j => l j i, Matrix.ext fun i j => by
      have := congrFun (hl j) i
      rw [mulVec_mulVec, coordinate_image_eq_single, mulVec_single_one, mulVec_single_one] at this
      simpa [exists_positive_trace_ratio] using this⟩
  obtain ⟨D, hD⟩ : ∃ D, D = is_semisimple_ad_of_commuting T' - is_semisimple_ad_of_commuting T -
    exists_nonzero_twisted_power_sum ((2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio (((M : ℤ) • B).map Int.cast)) (toR (exists_derivation_over_algebraic_extension γ₀.1) * elliptic_quotient_parameter T)) := ⟨_, rfl⟩
  have LieDirectSumDecomposition : D.IsSymm := hD ▸ (((X.ad_cube_apply_eq_ad_apply g r).1 T' hT').2.1.sub ((X.ad_cube_apply_eq_ad_apply g r).1 T hT).2.1).sub
    (IsSymm.map (((X.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _) ofReal)
  obtain ⟨γ, h, c, e, hx⟩ := (X.dot_product_singleton_words g r).2.2.2 γ₀ ((M : ℤ) • B) (-D.map re) (LieDirectSumDecomposition.map _).neg
  obtain ⟨k, hk⟩ := h2
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ S ∈ theta_coordinate_value_pow_four_transform g r, ∀ t : ℂ, number_field_evaluation_estimate M (arithmeticAction_1 γ₀.1 (local_component_lifting S)) = t • number_field_evaluation_estimate M (local_component_lifting S) → ∀ o i,
      co M (arithmeticAction_1 γ.1 S) (o, i) = ex (period_lattice_transform (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c)) o / 2) * (t * co M S (o, i)) := fun S hS t ht o i => by
    have e1 : root_weight_of_positive_form (((M : ℤ) • B) *ᵥ mem_zero_locus_iff o) = M * M * root_weight_of_positive_form (B *ᵥ mem_zero_locus_iff o) := by
      simp only [smul_mulVec, root_weight_of_positive_form, dotProduct, Finset.mul_sum, Function.comp, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : smul_aeval_mem_of_integral (((M : ℤ) • B) *ᵥ mem_zero_locus_iff o) (reindex_sigma_of_admissible i) = M * smul_aeval_mem_of_integral (B *ᵥ mem_zero_locus_iff o) (reindex_sigma_of_admissible i) := by
      rw [smul_mulVec]; exact smul_dotProduct _ _ _
    have spe_100 : (((M * M * root_weight_of_positive_form (B *ᵥ mem_zero_locus_iff o) : ℤ) : ℂ) / 2 + ((M * smul_aeval_mem_of_integral (B *ᵥ mem_zero_locus_iff o) (reindex_sigma_of_admissible i) : ℤ) : ℂ) / M) =
        ((k * M * root_weight_of_positive_form (B *ᵥ mem_zero_locus_iff o) + smul_aeval_mem_of_integral (B *ᵥ mem_zero_locus_iff o) (reindex_sigma_of_admissible i) : ℤ) : ℂ) := by
      have : (M : ℂ) = 2 * k := by exact_mod_cast hk
      push_cast
      rw [mul_div_cancel_left₀ _ hM']
      linear_combination ((M : ℂ) * root_weight_of_positive_form (B *ᵥ mem_zero_locus_iff o) / 2) * this
    rw [X.quadratic_phase_expansion h e hS, evaluation_transform_of_equivariance X.law X.hf hM hG.field_tower_polynomial_criterion.2.1 hc (τ := local_component_lifting S) hS.2 ht, e1, e2, spe_100, determinant_product_equations_add, quadratic_exp_invariant_int_shift, one_mul,
      coordinate_eval_formula hS, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := X.arithmetic_action_coordinates_1 h e hT
  have transpose_mul_form_eq_form_mul : is_semisimple_ad_of_commuting (arithmeticAction_1 γ.1 T) + D = exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c) + is_semisimple_ad_of_commuting T' := by
    rw [projection_eq_of_bracket_eq_zero, hD]
    ext i j
    simp only [exists_nonzero_twisted_power_sum, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, ofReal_add]
    ring
  have hq : ∀ o, ex (period_lattice_transform D o / 2) = 1 := fun o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.hf g M hM ⟨k, hk⟩ (local_component_lifting T') hT'.2).1 (elliptic_quotient_parameter T' *ᵥ local_congruence_of_intertwining o))
    have h1 := co_mul_vec_eq_map_of_real_mul_vec T hT κ (exists_unique_adic_variable_lift ▸ en) o i
    rw [show κ * co M T (o, i) = co M T' (o, i) from (congrFun h_loc_24655 _).symm, coordinate_eval_formula (X.matrix_action_mem_of_maps_le h hT), coordinate_eval_formula hT', p1, p2,
      ← exists_unique_adic_variable_lift, ← hB, mul_left_comm, ← determinant_product_equations_add, ← add_div, ← period_lattice_transform_add, ← transpose_mul_form_eq_form_mul, period_lattice_transform_add, add_div, determinant_product_equations_add, ← mul_assoc] at h1
    exact (mul_eq_left₀ (mul_ne_zero hi (ex_pow_succ_ne_zero _))).1 h1.symm
  have h_ne_zero_817 : exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c) = D := Matrix.ext fun i j => by
    choose n hn using fun o => exists_int_of_ex_eq_one (hq o)
    obtain ⟨a, ha⟩ : ∃ a : ℤ, D i j = a := by
      rcases regular_away_from_pole_criterion LieDirectSumDecomposition i j with h1 | ⟨o, h1⟩
      · exact ⟨2 * n (coefficient_bound_of_algebraic_independence i), by push_cast; linear_combination h1 + 2 * hn (coefficient_bound_of_algebraic_independence i)⟩
      · exact ⟨n o - n (coefficient_bound_of_algebraic_independence i) - n (coefficient_bound_of_algebraic_independence j), by
          push_cast; linear_combination (1 / 2 : ℂ) * h1 + hn o - hn (coefficient_bound_of_algebraic_independence i) - hn (coefficient_bound_of_algebraic_independence j)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : ℤ, c i j = a' := by
      have h1 : ((γ.1 (spe_100 g r (.inr (.inl i))) (spe_100 g r (.inr (.inr j))) : ℤ) : ℚ) = _ :=
        (congrFun (congrFun e _) _).trans (symplectic_block_entry _ _ _ i j)
      have h3 : (((M : ℤ) • B).map (Int.cast : ℤ → ℚ))ᵀ * J (Fin g) ℚ * ((M : ℤ) • B).map Int.cast =
          (((M : ℤ) • B)ᵀ * J (Fin g) ℤ * ((M : ℤ) • B)).map (Int.castRingHom ℚ) := by
        rw [Matrix.map_mul, Matrix.map_mul]
        congr 2
        ext (i | i) (j | j) <;> simp [J, one_apply]
      replace h1 := h1.trans (congrArg (fun A : IteratedIdealBounds r ℚ => c i j - 2⁻¹ * A i j) h3)
      rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.map_apply, Matrix.smul_apply] at h1
      generalize (Bᵀ * J (Fin g) ℤ * ((M : ℤ) • B)) i j = w at h1
      have h4 : (M : ℚ) = 2 * k := by exact_mod_cast hk
      refine ⟨γ.1 (spe_100 g r (.inr (.inl i))) (spe_100 g r (.inr (.inr j))) + k * w, ?_⟩
      simp only [smul_eq_mul, eq_intCast, Int.cast_mul, Int.cast_natCast, Int.cast_add] at h1 ⊢
      rw [h1, h4]; ring
    have h5 := abs_le.1 (hx i j)
    simp only [Matrix.neg_apply, Matrix.map_apply, ha, ha', intCast_re, Rat.cast_intCast] at h5
    have abv_100 : a' < a + 1 := by exact_mod_cast (by linarith [h5.2] : (a' : ℝ) < a + 1)
    have h7 : a < a' + 1 := by exact_mod_cast (by linarith [h5.1] : (a : ℝ) < a' + 1)
    simp only [exists_nonzero_twisted_power_sum, exists_positive_trace_ratio, Matrix.map_apply, ha, ha', Rat.cast_intCast, ofReal_intCast]
    rw [show a' = a by omega]
  rw [h_ne_zero_817] at co_mul_vec_eq_map_of_real_mul_vec transpose_mul_form_eq_form_mul
  refine ⟨γ, (X.homogeneous_theta_relation_of_action γ).2 ⟨h, fun S hS => ?_⟩, ?_⟩
  · obtain ⟨t, ht, e'⟩ := hn (local_component_lifting S) hS.2
    exact ⟨t, ht, funext fun ⟨o, i⟩ => by rw [co_mul_vec_eq_map_of_real_mul_vec S hS t e', hq, one_mul]; rfl⟩
  · rw [← ((X.ad_cube_apply_eq_ad_apply g r).1 T' hT').1, ← ((X.ad_cube_apply_eq_ad_apply g r).1 _ (X.matrix_action_mem_of_maps_le h hT)).1, p1, p2, ← exists_unique_adic_variable_lift, ← hB,
      add_right_cancel (transpose_mul_form_eq_form_mul.trans (add_comm _ _))]

theorem scalar_eq_zero_of_tangent_relation (hG : Num_100 g M c₀ 𝒯) (T : WittCoordinateLift (g + r)) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (Δ : WittCoordinateLift (g + r)) (s : ℂ) (hΔ : Δ.IsSymm)
    (hd : ∀ k, deriv (fun t : ℂ => co M (T + t • Δ) k) 0 = s * co M T k) : Δ = 0 := by
  have hF := X.hf g M hG.field_tower_polynomial_criterion.1 (dvd_trans ⟨2, rfl⟩ hG.field_tower_polynomial_criterion.2.1) (local_component_lifting T) hT.2
  have hs : ∀ t : ℂ, (T + t • Δ).IsSymm := fun t => hT.1.add (hΔ.smul t)
  have t1 : ∀ t : ℂ, local_component_lifting (T + t • Δ) = local_component_lifting T + t • local_component_lifting Δ := fun _ => rfl
  have t2 : ∀ t : ℂ, adjoint_conjugate_bracket_coordinates (T + t • Δ) = adjoint_conjugate_bracket_coordinates T + t • adjoint_conjugate_bracket_coordinates Δ := fun _ => rfl
  have matrix_submodule_bound_combined : ∀ t : ℂ, (T + t • Δ).submatrix (Fin.natAdd g) (Fin.natAdd g) =
    T.submatrix (Fin.natAdd g) (Fin.natAdd g) + t • Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) := fun _ => rfl
  have h0 : ∀ c, deriv (fun t : ℂ => number_field_evaluation_estimate M (local_component_lifting T + t • local_component_lifting Δ) c) 0 = s * number_field_evaluation_estimate M (local_component_lifting T) c := fun c => by
    simpa only [coeff_none_eq_eval (hs _), coeff_none_eq_eval hT.1, t1] using hd (none, c)
  have h1 : local_component_lifting Δ = 0 := hG.base.scalar_eq_zero_of_tangent_relation (local_component_lifting T) hT.2 _ s (hΔ.submatrix _) h0
  obtain rfl : s = 0 := by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 ((X.a2 g M 𝒯 hG.field_tower_polynomial_criterion).2.2.2.1 (local_component_lifting T) hT.2)
    have := h0 c
    simp only [h1, smul_zero, add_zero, deriv_const] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hc
  have h2 : ∀ k, HasDerivAt (fun t : ℂ => co M (T + t • Δ) k) 0 0 := fun k => by
    have d0 : DifferentiableAt ℂ (fun (t : ℂ) i j => T i j + t * Δ i j) 0 := by fun_prop
    have d1 := DifferentiableAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => exists_bounded_rational_witness (Matrix.of T') (matrix_exponent_weight k)) 0
      (by simpa only [zero_mul, add_zero] using (((X.evr_100 g r).1 T hT).2.2.1 (matrix_exponent_weight k)).differentiableAt) d0
    have d2 : DifferentiableAt ℂ (fun t : ℂ => co M (T + t • Δ) k) 0 := by
      simp only [coefficient_eq_rational_witness]; exact d1
    have := d2.hasDerivAt
    rwa [hd, zero_mul] at this
  generalize hW : T.submatrix (Fin.natAdd g) (Fin.natAdd g) = W at matrix_submodule_bound_combined
  have h3 : ∀ (t : ℂ) o (c : FiniteRelationWitnesses g M), co M (T + t • Δ) (o, c) = filtered_prime_power_condition (local_component_lifting T) (fun i => ((c i : ℕ) : ℝ) / M)
      (adjoint_conjugate_bracket_coordinates T *ᵥ siegel_lattice_integrality (local_congruence_of_intertwining o) + t • adjoint_conjugate_bracket_coordinates Δ *ᵥ siegel_lattice_integrality (local_congruence_of_intertwining o)) *
        ex ((period_lattice_transform W o + t * period_lattice_transform (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o) / 2) := fun t o c => by
    rw [coefficient_block_formula (hs t), t1, t2, matrix_submodule_bound_combined, h1, smul_zero, add_zero, reduction_coordinates_eq, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_smul]
    rfl
  have h4 : ∀ o, adjoint_conjugate_bracket_coordinates Δ *ᵥ siegel_lattice_integrality (local_congruence_of_intertwining o) = 0 := fun o => by
    obtain ⟨η, hη⟩ := shifted_cyclic_ratio_surjective (τ := local_component_lifting T) hT.2 (adjoint_conjugate_bracket_coordinates Δ *ᵥ siegel_lattice_integrality (local_congruence_of_intertwining o))
    obtain ⟨y, hy⟩ := shifted_cyclic_ratio_surjective (τ := local_component_lifting T) hT.2 (adjoint_conjugate_bracket_coordinates T *ᵥ siegel_lattice_integrality (local_congruence_of_intertwining o))
    generalize period_lattice_transform (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) = q at h3
    let G : ℂ → ℂ := fun t => ex (-((is_term_grouped_coefficients y + t • is_term_grouped_coefficients η) ⬝ᵥ (shifted_cyclic_ratio (local_component_lifting T) y + t • shifted_cyclic_ratio (local_component_lifting T) η)) / 2 -
      (period_lattice_transform W o + t * q o) / 2)
    have bounded_relation_complexity_comp : DifferentiableAt ℂ G 0 := by unfold G ex dotProduct; fun_prop
    have e : ∀ (t : ℝ) c, exi_113 M (local_component_lifting T) (y + t • η) c = G t * co M (T + (t : ℂ) • Δ) (o, c) := fun t c => by
      rw [h3, exi_113, symmetric_theta_factorization (τ := local_component_lifting T) hT.2.1, grouped_coefficients_add, complexify_real_smul, shifted_cyclic_ratio_add, shifted_cyclic_ratio_real_smul, ← hy, ← hη, mul_left_comm, ← determinant_product_equations_add,
        sub_add_cancel, mul_comm]
    have := hF.2.2.1 y η (deriv G 0 / G 0) fun c => by
      have d := (bounded_relation_complexity_comp.hasDerivAt.mul (h2 (o, c))).comp_ofReal (z := 0)
      have e0 := e 0 c
      rw [zero_smul, add_zero, ofReal_zero] at e0
      simp only [e]
      rw [e0, ← mul_assoc, div_mul_cancel₀ _ (show G 0 ≠ 0 from ex_pow_succ_ne_zero _)]
      rw [mul_zero, add_zero] at d
      exact d
    rw [← hη, this, ← zero_smul ℝ (0 : power_series_order_ideal g → ℝ), shifted_cyclic_ratio_real_smul, ofReal_zero, zero_smul]
  have h5 : ∀ o, period_lattice_transform (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o = 0 := fun o => by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (hF.1 (elliptic_quotient_parameter T *ᵥ local_congruence_of_intertwining o))
    rw [exi_113, symmetric_theta_factorization (τ := local_component_lifting T) hT.2.1, lattice_map_equivariant hT] at hc
    have d := h2 (o, c)
    simp only [h3, h4, smul_zero, add_zero] at d
    generalize period_lattice_transform (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o = q at d ⊢
    have d1 := ((((((hasDerivAt_id (0 : ℂ)).mul_const q).const_add (period_lattice_transform W o)).div_const 2).const_mul
      (2 * Real.pi * I)).cexp).const_mul (filtered_prime_power_condition (local_component_lifting T) (fun i => ((c i : ℕ) : ℝ) / M) (adjoint_conjugate_bracket_coordinates T *ᵥ siegel_lattice_integrality (local_congruence_of_intertwining o)))
    have d2 := (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 (d1.unique d)).resolve_left
      (right_ne_zero_of_mul hc))).resolve_left (exp_ne_zero _))).resolve_left two_pi_I_ne_zero
    linear_combination 2 * d2
  have abv_100 : ∀ i j, Δ (Fin.castAdd r i) (Fin.natAdd g j) = 0 := fun i j => by
    have := congrFun (h4 (coefficient_bound_of_algebraic_independence j)) i
    rwa [coordinate_transform_single, mulVec_single_one] at this
  ext a b
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) b
  · exact congrFun (congrFun h1 i) j
  · exact abv_100 i j
  · exact (hΔ.apply _ _).trans (abv_100 j i)
  · rcases regular_away_from_pole_criterion (hΔ.submatrix (Fin.natAdd g)) i j with h | ⟨o, h⟩
    · exact h.trans (h5 _)
    · rw [h5, h5, h5, sub_zero, sub_zero] at h
      exact (mul_eq_zero.1 h).resolve_left two_ne_zero

end BlockMatrixModel

end is_admissible_matrix.B
