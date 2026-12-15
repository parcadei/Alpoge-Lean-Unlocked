import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

theorem core_estimate_3 : core_finiteness_2 := by
  intro _ finite_family_eq finset_card_eq nnreal_estimate measure_independence_eq log_scale_condition real_identity
  intro A d n ι _ _ K dep τ a hK hS N s t y hN hst hrp
  have h_loc_4271 := a.local_exponent_sum_sub_correction N s t y hN hst hrp
  have hmid : K.AdjointInvariantProjector y := (nnreal_estimate K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have h_loc_7696 := (measure_independence_eq K hK (NormalizedWeightCoordinates dep)).rescaled_level_condition a.F _ y _ 10 (K.Q ^ 10) hrp
  have h_loc_20605 : IntegralZeroSetBounds.algebraic_coordinate_polynomial_condition K.S a.F y (N * K.eval_append_rename_right 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at h_loc_7696
    exact h_loc_7696
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have blo_104 := hK.scale_j_pos
  have homogeneous_pred := hK.eventually_one_le_scale_1
  have frame_sub_ne_zero := hK.scale_function_pos 10
  have h_loc_24931 := hK.scale_function_pos 40
  have h_loc_21515 := hK.scale_function_pos 50
  have he0 : 0 ≤ (N : ℝ) * K.eval_append_rename_right 50 := mul_nonneg (Nat.cast_nonneg N) h_loc_21515.le
  have htop := a.top y (N * K.eval_append_rename_right 50) hmid he0 h_loc_20605
  unfold prime_local_weight_1 at htop
  have extended_function_family := (log_scale_condition K hK a.F a.F a.irreducibility_scalar 1 a.finite_index_condition_3 (fun α => (a.size α).2)
    (finite_family_eq K dep τ hK hS).card.2.2).2.1
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.mul_pow_le_geometric_moment (show 10 <        59 by norm_num)
  have h_loc_6445 := (real_identity K hK a.F _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) extended_function_family hrp hrp le_rfl le_rfl hc).2.2.1
  have hX : isi_100 y.exists_maximal_ideal_of_valuation ≤ N * (9 / 10 * K.Q * K.lam) + N * K.eval_append_rename_right 50 := by
    have hw := ((finset_card_eq K dep τ hK hS).bounded_weight_comparison_1 N s t hst).1
    have := (abs_le.1 h_loc_6445).2
    linarith
  have hQe : (K.Q : ℝ) * K.eval_append_rename_right 10 = K.eval_append_rename_right 9 := hK.scale_mul_successor 9
  have h_loc_18377 : (K.Q : ℝ) ^ 11 * K.eval_append_rename_right 50 = K.eval_append_rename_right 39 := hK.scale_pow_mul_shift (by norm_num)
  have h_le_4474 : K.eval_append_rename_right 50 ≤ K.lam := by
    have := hK.weighted_valuation_bound (show 0 ≤ 50 by norm_num)
    rwa [BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1] at this
  have rational_representation_exists := hK.hundred_mul_later_le_earlier (show 9 < 10 by norm_num)
  have h_loc_19573 := hK.hundred_mul_later_le_earlier (show 9 < 39 by norm_num)
  have h_loc_19861 := hK.hundred_mul_later_le_earlier (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) blo_104.le) (zero_le_one.trans homogeneous_pred)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 homogeneous_pred
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 blo_104.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.eval_append_rename_right 10 * K.J * isi_100 y.exists_maximal_ideal_of_valuation ≤ K.eval_append_rename_right 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.eval_append_rename_right 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg frame_sub_ne_zero.le blo_104.le)
  have a2 : K.eval_append_rename_right 10 * K.J * (N * K.eval_append_rename_right 50) ≤ K.eval_append_rename_right 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.eval_append_rename_right 10 * K.J * (N * K.eval_append_rename_right 50) = (K.eval_append_rename_right 10 * K.J * N) * K.eval_append_rename_right 50 := by ring
      _ ≤ (K.eval_append_rename_right 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left h_le_4474 (mul_nonneg (mul_nonneg frame_sub_ne_zero.le blo_104.le) (Nat.cast_nonneg N))
      _ = K.eval_append_rename_right 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.eval_append_rename_right 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) = 9 / 10 * K.eval_append_rename_right 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have le_one_sub_inv_mul : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.eval_append_rename_right 50) = K.eval_append_rename_right 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← h_loc_18377]; ring
  have iterate_two_pow_le_ack : K.eval_append_rename_right 40 * K.J ≤ K.eval_append_rename_right 40 * ((N : ℝ) * K.J * K.lam) := mul_le_mul_of_nonneg_left hP1 h_loc_24931.le
  have h_loc_24637 := mul_le_mul_of_nonneg_right rational_representation_exists hP0
  have h_loc_16009 := mul_le_mul_of_nonneg_right h_loc_19573 hP0
  have h_loc_17568 := mul_le_mul_of_nonneg_right h_loc_19861 hP0
  have assemble_block_matrix := mul_nonneg (hK.scale_function_pos 9).le hP0
  linarith
