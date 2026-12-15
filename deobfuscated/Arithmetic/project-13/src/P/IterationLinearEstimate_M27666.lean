import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.DistNormalizeLeOfZero_M88122
import P.NormKroneckerEqMul_M07387
import P.ResidueWeightEqSucc_M71103
import P.ValMono_M81603
import P.MatrixFamilyPairingComm_M10674
import P.IndependentSumMatrixEstimate_M99878
import P.AlgebraicIndependentOfAdjoinEqTop_M59505

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

private theorem convolution_commutes_with_projection {L : Type*} [CompleteValuedLattice L] (u v : Mri_100 L) :
    u.exists_maximal_ideal_of_valuation ⊞₂ v.exists_maximal_ideal_of_valuation = (u ⊞₂ v).exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm,
    Mri_100.shift_shift_1, Mri_100.filtration_sum_projection, neg_add_rev]

private theorem projected_degree_bound {A : MaskedCoefficientBounds} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    isi_100 (y ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation ≤ isi_100 y.exists_maximal_ideal_of_valuation + k := by
  have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
  have h₁ : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T) ≤ 1 := by
    have h₂ := (Mri_100.val_le_total T).trans_eq hm
    rw [← Mri_100.sq_eq_val] at h₂
    nlinarith [matrix_norm_nonneg (Mri_100.algebraic_independent_of_adjoin_eq_top T)]
  have h₃ := (Mri_100.size_le_of_bounded_filtration hm (Mri_100.algebraic_independent_of_adjoin_eq_top T)).trans h₁
  rw [← convolution_commutes_with_projection, Mri_100.filtration_value_smul]
  have h₄ : isi_100 (y.exists_maximal_ideal_of_valuation ⊞₂ (k : ℝ≥0) • (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation) ≤
      isi_100 y.exists_maximal_ideal_of_valuation + isi_100 ((k : ℝ≥0) • (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation) := by
    simpa [MetricCone.isi_100] using MetricCone.dist_translate_scaled_sum y.exists_maximal_ideal_of_valuation ((k : ℝ≥0) • (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation) 0 0
  rw [gauss_valuation_smul, NNReal.coe_natCast] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) k)
  linarith

private theorem iteration_linear_estimate {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) (k mem_succ_of_bounded_iteration ny : ℝ)
    (hk₁ : K.eval_append_rename_right 4 ≤ k) (hk₂ : k ≤ 2 * K.eval_append_rename_right 4) (hnx : mem_succ_of_bounded_iteration ≤ K.Q * K.lam) (hny : ny ≤ mem_succ_of_bounded_iteration + k) :
    K.eval_append_rename_right 10 * ny + (K.Q : ℝ) ^ 11 * K.lam * (K.eval_append_rename_right 60 + k / (K.Q : ℝ) ^ 15 + K.S.trdeg_of_independent_coordinate_polynomials) + K.eval_append_rename_right 40 +
      2 * K.eval_append_rename_right 9 * K.lam + k ^ 2 / 2 + K.eval_append_rename_right 10 * (2 * mem_succ_of_bounded_iteration + k) + 1 / (K.Q : ℝ) ^ 60 ≤
        k * K.eval_append_rename_right 3 := by
  have homogeneous_pred := hK.eventually_lambda_pos
  have matrix_comparison_of_local_data : 0 ≤ k := (hK.scale_function_pos 4).le.trans hk₁
  have e1 : (K.Q : ℝ) ^ 11 * K.eval_append_rename_right 60 = K.eval_append_rename_right 49 := hK.scale_pow_mul_shift rfl
  have e2 : (K.Q : ℝ) ^ 11 * K.eval_append_rename_right 19 = K.eval_append_rename_right 8 := hK.scale_pow_mul_shift rfl
  have spe_100 : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.eval_append_rename_right 19 := by
    rw [div_le_iff₀ (hK.prime_pow_pos 15)]
    have : (K.Q : ℝ) ^ 15 * K.eval_append_rename_right 19 = K.eval_append_rename_right 4 := hK.scale_pow_mul_shift rfl
    linarith
  have finite_prime_condition_of_max_valuation_diff : K.lam * K.S.trdeg_of_independent_coordinate_polynomials ≤ K.eval_append_rename_right 60 :=
    calc K.lam * K.S.trdeg_of_independent_coordinate_polynomials ≤ K.lam * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hK.tr.1 homogeneous_pred.le
      _ = K.eval_append_rename_right 60 := by rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]; ring
  have f1 := mul_le_mul_of_nonneg_left spe_100 (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.lam)
  have f2 := mul_le_mul_of_nonneg_left finite_prime_condition_of_max_valuation_diff (hK.prime_pow_pos 11).le
  have map_ring_bifiltration_exp_mul_exp : (K.Q : ℝ) ^ 11 * K.lam * (2 * K.eval_append_rename_right 19) = 2 * K.lam * K.eval_append_rename_right 8 := by rw [← e2]; ring
  have lie_bracket_matrix_intertwine : (K.Q : ℝ) ^ 11 * K.lam * (K.eval_append_rename_right 60 + k / (K.Q : ℝ) ^ 15 + K.S.trdeg_of_independent_coordinate_polynomials) =
      K.lam * ((K.Q : ℝ) ^ 11 * K.eval_append_rename_right 60) + (K.Q : ℝ) ^ 11 * K.lam * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.lam * K.S.trdeg_of_independent_coordinate_polynomials) := by ring
  have frame_sub_ne_zero := (hK.scale_function_pos 10).le
  have a1 := mul_le_mul_of_nonneg_left hny frame_sub_ne_zero
  have a2 := mul_le_mul_of_nonneg_left hnx frame_sub_ne_zero
  have h_le_6935 : (K.Q : ℝ) * K.eval_append_rename_right 10 = K.eval_append_rename_right 9 := hK.scale_mul_successor 9
  have a3 : K.eval_append_rename_right 10 * (K.Q * K.lam) = K.eval_append_rename_right 9 * K.lam := by rw [← h_le_6935]; ring
  have le_one_sub_inv_mul := mul_le_mul_of_nonneg_left hk₂ matrix_comparison_of_local_data
  have evr_100 : 1 / (K.Q : ℝ) ^ 60 ≤ K.eval_append_rename_right 60 := by
    rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]; gcongr; exact hK.eventually_one_le_scale_1
  have c1 := mul_le_mul_of_nonneg_left (hK.hundred_mul_later_le_earlier (show 3 < 4 by norm_num)) matrix_comparison_of_local_data
  have c2 := mul_le_mul_of_nonneg_left (hK.hundred_mul_later_le_earlier (show 3 < 10 by norm_num)) matrix_comparison_of_local_data
  have curve_point_vanishing_of_fiber_hypotheses := mul_le_mul_of_nonneg_left (hK.hundred_mul_later_le_earlier (show 8 < 9 by norm_num)) homogeneous_pred.le
  have integer_ring_criterion_of_saturation := mul_le_mul_of_nonneg_left (hK.hundred_mul_later_le_earlier (show 7 < 8 by norm_num)) homogeneous_pred.le
  have curve_point_bound_of_auxiliary_bounds := mul_le_mul_of_nonneg_left (hK.hundred_mul_later_le_earlier (show 7 < 49 by norm_num)) homogeneous_pred.le
  have valuation_extension_of_approximation := hK.hundred_mul_later_le_earlier (show 7 < 40 by norm_num)
  have polynomial_reduction_of_finite_count := hK.hundred_mul_later_le_earlier (show 7 < 49 by norm_num)
  have polynomial_criterion_of_valuation_bounds := hK.hundred_mul_later_le_earlier (show 7 < 60 by norm_num)
  have polynomial_elimination_of_local_criteria : K.eval_append_rename_right 7 ≤ K.lam * K.eval_append_rename_right 7 := le_mul_of_one_le_left (hK.scale_function_pos 7).le hK.eventually_one_le_scale_1
  have p1 : K.eval_append_rename_right 4 * K.eval_append_rename_right 3 = K.eval_append_rename_right 7 * K.lam := BlockMatrixModel.ScaleSeparationBounds_1.scale_product_identity 4 3
  have p2 := mul_le_mul_of_nonneg_right hk₁ (hK.scale_function_pos 3).le
  have rational_representation_exists : 0 ≤ K.lam * K.eval_append_rename_right 7 := mul_nonneg homogeneous_pred.le (hK.scale_function_pos 7).le
  rw [lie_bracket_matrix_intertwine, e1]
  linarith

theorem logarithmic_bound_holds : core_analytic_condition_2 := by
  intro h_mem_2526 hMk h_loc_23653 h_loc_8291 h_loc_2730 A n ι _ _ K dep τ a hK hS V ω p x hω hp h_lt_44 hx log_height_le_of_size_bound
  have hM := hMk K hK
  have hR := h_loc_23653 K hK a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep))
  have special_linear := h_mem_2526 K.S a.F
  obtain ⟨-, hrp, -, hnx, hne_103⟩ := V.rep 0 (fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.fin 0 (fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β))
  generalize V.x 0 (fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) = y at hrp hnx hne_103 hfin ⊢
  obtain ⟨h_loc_15221, h_loc_24393, h_arg_1688⟩ := h_loc_8291 a hK hS V x hx log_height_le_of_size_bound
  generalize x.eval V.val = T at h_loc_15221 h_loc_24393 h_arg_1688 ⊢
  obtain ⟨hk₁, hk₂, hk₀, h_loc_15566⟩ := hK.ceiling_scale_bounds
  generalize ⌈K.eval_append_rename_right 4⌉₊ = k at hk₁ hk₂ hk₀ h_loc_15566
  have h_le_5239 : 1 ≤ K.Q ^ 10 := hK.one_le_q_pow 10
  have h_loc_7261 : K.sequence_level_condition 1 y := hrp.1
  have hei_109 : K.S.wit_100 y := hM.polynomial_subspace_of_projector _ (hM.mid 1 y h_loc_7261 h_le_5239)
  have hind := hM.ind k T y h_loc_15221 h_loc_24393 h_loc_15566 h_loc_7261
  have h_loc_24274 : K.S.wit_100 ((k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) := hM.polynomial_subspace_of_projector _ hind.1
  have h_loc_14881 : K.LieRepresentationData a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (G.wt dep 0 fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) y (K.eval_append_rename_right 50) 10
      (K.Q ^ 10) :=
    hR.mono _ y _ _ _ _ _ _ hrp (hK.weighted_valuation_bound (by norm_num : 50 ≤ 60)) (by norm_num) h_le_5239
  obtain ⟨hdist, hb⟩ := h_lt_44 y h_loc_14881
  have hπ : 0 ≤ K.π := hK.analytic_component_size.1.le
  have hμ := hK.first_scale_nonneg
  have h_loc_1870 := special_linear.mono y _ _ _ (K.eval_append_rename_right 60) (10 * K.π) K.μ (hR.rescaled_level_condition _ y _ _ _ hrp) le_rfl
    (by push_cast; linarith) (by simp)
  have h_loc_16724 := special_linear.mono _ _ _ _ ((k : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (h_arg_1688 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.S.prime_density_constant ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (hK.mul_pow_le_of_mul_le (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (hK.one_le_relation_prime_pow 9) hμ
    have h₃ := mul_le_mul_of_nonneg_right (hK.one_le_relation_prime_pow 20) hK.prime_density_constant.1
    linarith [hK.prime_density_constant.2.1]
  have h_loc_20222 := special_linear.mono _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (special_linear.box y _ _ _ _ _ _ h_loc_1870 h_loc_16724 hei_109 h_loc_24274) le_rfl le_rfl hm
  have he0 : 0 ≤ K.eval_append_rename_right 60 + (k : ℝ) / (K.Q : ℝ) ^ 15 + K.S.trdeg_of_independent_coordinate_polynomials :=
    add_nonneg (add_nonneg (hK.scale_function_pos 60).le (by positivity)) (Real.sqrt_nonneg _)
  have htop := a.top _ _ hind.2 he0 h_loc_20222
  have h_loc_23798 : k ≤ K.S.ThetaAdditionLaw :=
    h_loc_15566.trans ((Nat.le_mul_of_pos_left _ (hK.one_le_q_pow 200)).trans hK.low.1)
  have valuation_polynomial_data := h_loc_2730 K.S.c₀ K.J (K.eval_append_rename_right 10) _ _ a.q a.Λ p y T K.S.ThetaAdditionLaw k K.S.exists_bihomogeneous_coordinates.twist K.S.one_le h_loc_23798 hfin
    hei_109.2.1 h_loc_15221 a.compact_chart_density_gluing hp hK.scale_j_pos.le (hK.scale_function_pos 10).le hdist (hb y) htop hne_103
  have hC : K.S.c₀ * (K.S.ThetaAdditionLaw : ℝ) * Real.log (2 * K.S.ThetaAdditionLaw) ≤ K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR1 : (1 : ℝ) ≤ K.S.ThetaAdditionLaw := by exact_mod_cast K.S.one_le
    have exh_100 : Real.log (2 * K.S.ThetaAdditionLaw) ≤ 2 * K.S.ThetaAdditionLaw :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.S.c₀ * (K.S.ThetaAdditionLaw : ℝ) * Real.log (2 * K.S.ThetaAdditionLaw) ≤ K.S.c₀ * K.S.ThetaAdditionLaw * (2 * K.S.ThetaAdditionLaw) :=
          mul_le_mul_of_nonneg_left exh_100 (mul_nonneg K.S.exists_bihomogeneous_coordinates.nonneg (by linarith))
      _ = 2 * K.S.c₀ * (K.S.ThetaAdditionLaw : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := hK.scaled_observable_preserves_invariant_tensors
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (iteration_linear_estimate hK k _ _ hk₁ hk₂ hnx
    (projected_degree_bound y T k)) hK.scale_j_pos.le
  have h_lt_380 : (0 : ℝ) < k := Nat.cast_pos.2 hk₀
  refine le_of_mul_le_mul_left ?_ h_lt_380
  linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
