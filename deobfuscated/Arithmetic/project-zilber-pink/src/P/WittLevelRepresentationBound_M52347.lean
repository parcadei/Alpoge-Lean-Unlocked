import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

namespace finite_type_prime_condition

theorem dist_scaled_images_le {A : MaskedCoefficientBounds} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • x)) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.exi_101 q).filtration_projection_properties _ _).1.trans ?_
  rw [Mri_100.filtration_value_smul, Mri_100.filtration_value_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Mri_100.dist_normalize_le_of_zero (A.exi_101 q).pairing_singleton_eq_integral x y) (Nat.cast_nonneg m)

theorem dist_inv_smul_eq_inv_mul_dist {A : MaskedCoefficientBounds} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast]

theorem dist_inv_smul_le {A : MaskedCoefficientBounds} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [dist_inv_smul_eq_inv_mul_dist (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul val_151 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem witt_level_representation_bound {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) :
    2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.eval_append_rename_right 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.one_le_q_pow 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.dist_segment_le_max.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.one_le_q_pow 45)) hK.dist_segment_le_max.1)
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  have h4 : 4 * m * (K.ρ₀ + 1) * g / K.k ≤ m := by
    rw [div_le_iff₀ hk]
    rw [le_div_iff₀ (by positivity)] at hg
    nlinarith [mul_le_mul_of_nonneg_left hg hm]
  have hsq : √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ 4 * m * √(K.ρ₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have abv_100 := hK.dist_segment_le_max.2.2.2
  have hs1 : (1 : ℝ) ≤ √(K.ρ₀ : ℝ) := Real.one_le_sqrt.2 hρ
  nlinarith

end finite_type_prime_condition

open finite_type_prime_condition in
theorem rational_place_estimate : core_admissibility := by
  intro arithmetic_bound_condition_2 prime_norm_bound_holds_1 measure_independence_eq finite_family_eq_1 finite_type_eq real_identity number_field_nnreal_spec A n K hK σ _ _ _ Z z α γ a y hc
    h_loc_16777 hcard eva_108 h_loc_20196 weight_difference_bound h_loc_4630 hrp intermediate_valuation_condition_holds_2
  have hM := arithmetic_bound_condition_2 K.S
  have height_bihomogeneous_le := (finite_family_eq_1 K).1 σ
  have height_bound_scaled_monomial := (finite_type_eq K hK).2 Z z hc hcard
  have hL := measure_independence_eq K hK Z (K.exists_complementary_rank_minor σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, h_arg_9551, -, -⟩ := prime_norm_bound_holds_1 (F := A.F) 0 0
  have val_151 : 1 ≤ K.k := le_trans (hK.one_le_q_pow 122) hK.nodes.1
  have valuation_condition_of_analytic_hypotheses : 2 ≤ K.k := by
    have := hK.mul_pow_le_geometric_moment (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have h_loc_23798 : (0 : ℝ) < K.k := by exact_mod_cast val_151
  have he1 : 1 ≤ K.eval_append_rename_right 60 := hK.one_le_eval_append_rename_right_of_le_sixty le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.analytic_component_size.1.le (hK.one_le_relation_prime_pow 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.mul_pow_le_geometric_moment (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have map_product_le_add_degree_1 : K.S.Inv_100 Z ((10 : ℕ) * K.π) := height_bound_scaled_monomial.1 h_loc_16777 10 (by norm_num)
  let N : Fin K.k → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have h_lt_572 : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have h_inj_145 : Function.Injective N := fun v w h => by simp only [N] at h; exact Fin.ext (by omega)
  have h_le_6503 : ∀ v, |N v| ≤ K.k := fun v => by
    have := v.isLt
    simp only [N]
    rw [abs_le]
    constructor <;> omega
  have h_loc_9796 : ∀ v, |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.prime_parameter_2) ≤ Real.exp (z α) := fun v => by
    have h1 : |((N v : ℤ) : ℝ)| ≤ Real.exp K.prime_parameter_2 := by
      have : |((N v : ℤ) : ℝ)| ≤ (K.k : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast h_le_6503 v
      exact this.trans hK.nodes.2.2.2.2.1
    calc |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.prime_parameter_2) ≤ Real.exp K.prime_parameter_2 * Real.exp (z γ + K.prime_parameter_2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (z γ + 2 * K.prime_parameter_2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z α) := Real.exp_le_exp.2 weight_difference_bound
  choose g hg using fun v => height_bound_scaled_monomial.2.1 α γ (N v) eva_108 (h_loc_9796 v)
  obtain ⟨C, h_loc_2216, hlo_133⟩ := number_field_nnreal_spec K hK Z (K.exists_complementary_rank_minor σ) (K.exists_complementary_rank_minor σ) α γ a y N g
    (fun v => theta_addition_condition_of_plane_curve (transfer_exponent α γ (N v))) hloc eva_108 intermediate_valuation_condition_holds_2 h_inj_145 h_le_6503 h_loc_4630 hrp height_bihomogeneous_le.frame
    fun v => ⟨le_trans (hg v) hπ, height_bihomogeneous_le.add α γ (N v) eva_108 h_loc_20196⟩
  obtain ⟨G, h_loc_11854, h_arg_10323⟩ := K.S.exists_bihomogeneous_coordinates.has_100.step C valuation_condition_of_analytic_hypotheses h_lt_572
  rw [h_loc_2216] at h_loc_11854
  have h_le_1312 : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.dist_segment_le_max.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.one_le_q_pow 45)) hK.dist_segment_le_max.1)
    exact_mod_cast this
  have h_lt_1201 : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have h_loc_22551 := hM.of_prime h_loc_11854 h_lt_1201
  have hX :
      2 * (K.k * A.D y + prime_counting_scale K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have h_loc_8654 := hK.base_constant_pos
    have h1 : K.k * A.D y + prime_counting_scale K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left h_loc_4630.2.2 h_loc_23798.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have h_loc_15566 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have h_le_6587 : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.mul_pow_le_of_mul_le (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.prime_density_constant.2.2
      have hη := hK.eta_le_one
      have hμ := hK.first_scale_nonneg
      have h_le_6790 : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at h_le_6587
      nlinarith [mul_le_mul_of_nonneg_right h_loc_15566 h_loc_8654.le]
    rw [div_le_iff₀ h_lt_1201, mul_div_assoc', le_div_iff₀ (by positivity)]
    have h_loc_5511 : (1 : ℝ) ≤ K.k := by exact_mod_cast val_151
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.first_scale_nonneg h_loc_5511
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono h_loc_22551 hX fun P _ hP m hm h_loc_10918 => ?_
  have tangent_size_one_of_height_axioms : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have exh_100 : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg tangent_size_one_of_height_axioms.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have h_loc_11098 : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.prime_parameter_2) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := height_bound_scaled_monomial.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) eva_108 h_loc_11098
  refine ⟨g', hg', ?_⟩
  have hy : K.LieRepresentationData Z (K.exists_complementary_rank_minor σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.eval_append_rename_right 60) 100 1 :=
    hL.dist_segment_le_max a y (K.eval_append_rename_right 60) 100 h_loc_4630 hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.Pol_101) ≠ (N v : A.Pol_101) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [h_lt_572 v]
  have h_loc_1131 : lie_hom_of_commutator (0 : A.Pol_101) ≤ 3 * K.J := by
    have := h_arg_9551 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.scale_j_pos]
  have h0 := hlo_133 0 h_loc_1131 (by simpa using hsN 0 le_rfl)
  have h_ne_zero_710 :
      weighted_incidence_operator (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.Pol_101)) (K.exists_complementary_rank_minor σ) = K.exists_complementary_rank_minor σ := by
    funext β l
    simp [weighted_incidence_operator]
  rw [h_ne_zero_710] at h0
  have d0 := real_identity K hK Z _ _ _ _ _ _ _ 100 99 1 2 map_product_le_add_degree_1 hy h0 (by norm_num) (by norm_num) hcc
  have exists_preimage_of_mem_degree_zero : dist y ((K.k : ℝ≥0)⁻¹ • C.exi_113 0) ≤ 4 * K.eval_append_rename_right 60 := by
    refine dist_inv_smul_le val_151 he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have h_loc_8896 : lie_hom_of_commutator (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.Pol_101) ≤ 3 * K.J := by
    have := h_arg_9551 _ _ exh_100 hu.le
    linarith [hK.scale_j_pos]
  have hU := hlo_133 _ h_loc_8896 (hsN _ (by positivity))
  have hgy := hL.carry Z (theta_addition_condition_of_plane_curve (transfer_exponent α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (height_bihomogeneous_le.add α γ _ eva_108 h_loc_20196) hy
  have d1 := real_identity K hK Z _ _ _ _ _ _ _ 99 99 1 2 map_product_le_add_degree_1 hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.toNormalizedMeasureAction.permutation_smul g' _ y
  have A1 :
      dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.exi_113 (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.Pol_101)) ≤ 4 * K.eval_append_rename_right 60 := by
    refine dist_inv_smul_le val_151 he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have h_loc_6260 : g' • (A.exi_101 P.1).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y) = (A.exi_101 P.1).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (g' • y)) := by
    rw [← (A.action_equivariant_and_weight_invariant P.1 g' ((m : ℝ≥0) • y) 0 ProjectiveKobayashiChain.o).1]
    exact congrArg _ (A.toNormalizedMeasureAction.permutation_smul g' _ y)
  have exists_square_parameter_configuration := (h_arg_10323 P.1 m).trans (witt_level_representation_bound hK m hP)
  have hcast : (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.Pol_101) = ((P.1 : ℕ) : A.Pol_101) ^ m := by push_cast; rfl
  have e1 := (dist_scaled_images_le P.1 m (g' • y) _).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have spe_100 := (dist_scaled_images_le P.1 m y _).trans (mul_le_mul_of_nonneg_left exists_preimage_of_mem_degree_zero (Nat.cast_nonneg m))
  rw [dist_comm] at spe_100 exists_square_parameter_configuration
  rw [hcast] at e1
  have h_loc_15699 := mul_le_mul_of_nonneg_left (hK.hundred_mul_later_le_earlier (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have h_loc_1208 : 0 ≤ (m : ℝ) * K.eval_append_rename_right 60 := mul_nonneg (Nat.cast_nonneg m) (hK.scale_function_pos 60).le
  rw [h_loc_6260]
  calc _ ≤ _ := dist_triangle4 _
        ((A.exi_101 P.1).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.exi_113 (((P.1 : ℕ) : A.Pol_101) ^ m)))
        ((A.exi_101 P.1).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.exi_113 0)) _
    _ ≤ m * (4 * K.eval_append_rename_right 60) + m * K.eval_append_rename_right 60 + m * (4 * K.eval_append_rename_right 60) := add_le_add (add_le_add e1 exists_square_parameter_configuration) spe_100
    _ ≤ m * K.eval_append_rename_right 59 := by linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
