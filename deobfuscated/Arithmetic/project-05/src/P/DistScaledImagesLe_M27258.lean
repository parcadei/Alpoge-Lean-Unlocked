import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm

theorem dist_scaled_images_le {A : DenseRationalPlaceSystem} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • x)) ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.pl q).filtration_projection_properties _ _).1.trans ?_
  rw [Mri_100.filtration_value_smul, Mri_100.filtration_value_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Mri_100.dist_normalize_le_of_zero (A.pl q).pairing_singleton_eq_integral x y) (Nat.cast_nonneg m)

theorem dist_inv_smul_eq_inv_mul_dist {A : DenseRationalPlaceSystem} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast]

theorem dist_inv_smul_le {A : DenseRationalPlaceSystem} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [dist_inv_smul_eq_inv_mul_dist (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul val_151 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem rational_place_estimate : core_admissibility := by
  intro logarithmic_bound_data measure_independence_eq log_scale_condition real_identity A d n K hK σ _ _ Z z α γ a y hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_arg_827, finite_type_condition_holds⟩ := logarithmic_bound_data.var
  have hN := hK.num
  obtain ⟨h, h_le_4187, h_loc_21951⟩ := hK.step Z z α γ a y hc
  obtain ⟨B, hB, h_loc_21951⟩ := h_loc_21951
  refine ⟨B, hB, fun q hqW h_loc_18040 m weight_difference_bound blo_104 => ?_⟩
  have exists_square_parameter_configuration := h_loc_21951 q hqW h_loc_18040 m
  have hq : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
  have h_loc_12777 : (((q : ℕ) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log (q : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u : ℕ := (q : ℕ) ^ m with hu
  have h_loc_18716 : 2 * |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ K.π / (K.Q : ℝ) ^ 20 := by
    have h1 : |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ Real.exp (-K.prime_parameter_2) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), h_loc_12777, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-K.prime_parameter_2) ≤ K.π / (K.Q : ℝ) ^ 60 := by
      rw [le_div_iff₀ (hN.prime_pow_pos 60), mul_comm]
      exact hN.analytic_component_size.2.1
    have h3 := hN.scaled_div_pow_le hN.analytic_component_size.1.le (show 20 < 60 by norm_num)
    have h4 : 0 ≤ K.π / (K.Q : ℝ) ^ 60 := div_nonneg hN.analytic_component_size.1.le (hN.prime_pow_pos 60).le
    rw [mul_assoc]
    linarith
  have h_loc_16461 := hc.finite_index_condition_3
  have h_loc_6955 := h_arg_827 Z z 0 h_loc_16461 α γ hc.ne (u : ℤ)
  obtain ⟨g, hg⟩ := finite_type_condition_holds Z (update_index_pair Z α γ 1 (u : ℤ)) z 0 _ h_loc_16461 h_loc_6955
  have residue_pair_value_1 : uniform_polynomial_criterion (permute_configuration g Z) (update_index_pair Z α γ 1 (u : ℤ)) (K.π / (K.Q : ℝ) ^ 20) := by
    unfold uniform_polynomial_criterion at hg ⊢
    linarith
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hN.analytic_component_size.1.le (hN.one_le_relation_prime_pow 20)
  have h_loc_8097 : uniform_polynomial_criterion (permute_configuration g Z) (update_index_pair Z α γ 1 (u : ℤ)) K.π := by
    unfold uniform_polynomial_criterion at residue_pair_value_1 ⊢
    linarith
  have happ : cont_diff_at_complex_linear_apply (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) Z = update_index_pair Z α γ 1 (u : ℤ) := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [cont_diff_at_complex_linear_apply, update_index_pair, hu]
    · simp [cont_diff_at_complex_linear_apply, update_index_pair, hβ]
  refine ⟨g, happ ▸ residue_pair_value_1, ?_⟩
  have val_151 : 1 ≤ K.k := le_trans (by norm_num) hN.nodes.1
  have he1 : 1 ≤ K.eval_append_rename_right 60 := hN.one_le_eval_append_rename_right_of_le_sixty le_rfl
  have hL := measure_independence_eq K hN σ
  have map_product_le_add_degree_1 := log_scale_condition K hN Z (update_index_pair Z α γ 1 (u : ℤ)) z g h_loc_16461 hc.exi_138 hc.card
  have hcc : 1 + 2 ≤ K.Q ^ 59 := le_trans (by norm_num) (hN.hundred_le_Q.trans (Nat.le_self_pow (by norm_num) _))
  have hy : K.LieRepresentationData Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.eval_append_rename_right 60) 100 1 :=
    hL.dist_segment_le_max Z a y (K.eval_append_rename_right 60) 100 hc.dist_segment_le_max hc.exists_finite_level_representatives
  have h_loc_11293 : update_index_pair Z α γ 1 ((0 : ℕ) : ℤ) = Z := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [update_index_pair]
    · simp [update_index_pair, hβ]
  have h0 : K.LieRepresentationData Z ((K.k : ℝ≥0) • a) (h 0) (K.k * (2 * K.eval_append_rename_right 60)) 98 2 := by
    have := h_le_4187 0 (by simpa using (Real.exp_pos K.J).le)
    rwa [h_loc_11293] at this
  have d0 := real_identity K hN Z _ _ _ _ _ _ 100 98 1 2 map_product_le_add_degree_1.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have exists_preimage_of_mem_degree_zero : dist y ((K.k : ℝ≥0)⁻¹ • h 0) ≤ 4 * K.eval_append_rename_right 60 := by
    refine dist_inv_smul_le val_151 he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have hu_le : (u : ℝ) ≤ Real.exp K.J := by
    rw [h_loc_12777]
    exact Real.exp_le_exp.2 blo_104
  have hU := h_le_4187 u hu_le
  have hgy : K.LieRepresentationData (update_index_pair Z α γ 1 (u : ℤ)) ((K.k : ℝ≥0) • a) (g • ((K.k : ℝ≥0) • y)) (K.k * K.eval_append_rename_right 60) 99 1 :=
    hL.off _ _ _ _ _ _ _ h_loc_8097 (hL.mv Z _ _ _ _ _ g h_loc_16461.1 hy)
  have d1 := real_identity K hN (update_index_pair Z α γ 1 (u : ℤ)) _ _ _ _ _ _ 99 98 1 2 (map_product_le_add_degree_1.2.2 h_loc_8097) hgy hU
    (by norm_num) (by norm_num) hcc
  have hcomm : g • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g • y) := A.permutation_smul g _ y
  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • h u) ≤ 4 * K.eval_append_rename_right 60 := by
    refine dist_inv_smul_le val_151 he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have h_loc_6260 : g • (A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y) = (A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (g • y)) := by
    rw [← (A.action_equivariant_and_weight_invariant q g ((m : ℝ≥0) • y) 0 ((A.pl q).exists_fixed_tripotent_of_idempotent 0)).1]
    exact congrArg _ (A.permutation_smul g _ y)
  have e1 := (dist_scaled_images_le q m (g • y) ((K.k : ℝ≥0)⁻¹ • h u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have spe_100 := (dist_scaled_images_le q m y ((K.k : ℝ≥0)⁻¹ • h 0)).trans
    (mul_le_mul_of_nonneg_left exists_preimage_of_mem_degree_zero (Nat.cast_nonneg m))
  rw [dist_comm] at spe_100 exists_square_parameter_configuration
  have h_loc_15699 := mul_le_mul_of_nonneg_left (hN.hundred_mul_later_le_earlier (show 59 < 60 by norm_num)) (Nat.cast_nonneg (α := ℝ) m)
  have h_loc_1208 : 0 ≤ (m : ℝ) * K.eval_append_rename_right 60 := mul_nonneg (Nat.cast_nonneg m) (hN.scale_function_pos 60).le
  rw [h_loc_6260]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h u))
        ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0)) _
    _ ≤ m * (4 * K.eval_append_rename_right 60) + m * K.eval_append_rename_right 60 + m * (4 * K.eval_append_rename_right 60) := add_le_add (add_le_add e1 exists_square_parameter_configuration) spe_100
    _ ≤ m * K.eval_append_rename_right 59 := by linarith

end w_arith.E.RationalUltrascale
