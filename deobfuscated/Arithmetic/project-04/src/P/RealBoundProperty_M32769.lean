import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

theorem real_bound_property : disjoint_blocks_core_comparison := by
  intro logarithmic_bound_data sequence_level_and_generated_sublattice exists_finite_level_representatives A d n ι _ _ K dep τ a hK _ w x b hx h_loc_6445 hD
  have signed_level_action_growth_bounds := sequence_level_and_generated_sublattice K hK
  have repeated_block_matrix := exists_finite_level_representatives K hK (NormalizedWeightCoordinates dep)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h_loc_13884, hComp⟩ := logarithmic_bound_data.eventually_transfer_to_alg_closed_fields
  obtain ⟨h_loc_16413, hL2, h_loc_11313, h_loc_1812⟩ := hK.ceiling_scale_bounds
  set L : ℕ := ⌈K.eval_append_rename_right 4⌉₊
  have hx1 : K.sequence_level_condition 1 x := hx.1
  obtain ⟨hfin, outside_exceptional_primes, hne_103⟩ := hx1
  obtain ⟨hrf, h_loc_14562, h_loc_7313, hrn, -, c, hc1, nor_101, h_loc_11894⟩ :=
    logarithmic_bound_data.exact.valuation_of_lie_reduction_1 A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.compact_chart_density_gluing hfin outside_exceptional_primes h_loc_11313
  set r := number_field_zeta_condition.NumberFieldApproximationData.com_108 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have rea_104 : K.sequence_level_condition 2 r := by
    unfold BlockMatrixModel.sequence_level_condition
    refine ⟨hrf, h_loc_14562.mono (by omega), ?_⟩
    have h0 := hK.base_constant_pos
    push_cast at hne_103 ⊢
    linarith
  have h_le_2327 : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (hK.hundred_le_Q.trans (Nat.le_self_pow (by norm_num) _))
  have h_loc_4049 : K.AdjointInvariantProjector r := signed_level_action_growth_bounds.mid 2 r rea_104 h_le_2327
  have h_loc_2769 := repeated_block_matrix.rescaled_level_condition a.F w x (K.eval_append_rename_right 60) 100 1 hx
  have h_loc_6955 := hComp K.S a.F x (K.eval_append_rename_right 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ) (NumberFieldApproximationData.real_scale_profile ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0))
    (NumberFieldApproximationData.polynomial_backward_orbit_real_scale_profile _ _) (NumberFieldApproximationData.scale_map_lipschitz_one _ _) h_loc_2769
  have hπ := hK.analytic_component_size.1
  have hμ := hK.first_scale_nonneg
  have h_le_5239 := hK.one_le_relation_prime_pow 10
  have h_loc_21398 : IntegralZeroSetBounds.algebraic_coordinate_polynomial_condition K.S a.F r (K.eval_append_rename_right 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    h_loc_13884 K.S a.F r _ _ _ _ _ _ h_loc_6955 le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.eval_append_rename_right 60) h_loc_4049 (hK.scale_function_pos 60).le h_loc_21398
  have blo_104 := hK.scale_j_pos
  have homogeneous_pred := hK.eventually_one_le_scale_1
  have h_le_2706 : 0 ≤ K.lam * K.J := by positivity
  have field_condition_of_matrix_valuation : (K.Q : ℝ) * K.eval_append_rename_right 10 = K.eval_append_rename_right 9 := hK.scale_mul_successor 9
  have h_loc_21769 : (K.Q : ℝ) ^ 11 * K.eval_append_rename_right 60 = K.eval_append_rename_right 49 := hK.scale_pow_mul_shift (a := 11) (i := 49) (j := 60) rfl
  have differential_control_of_integrality : K.eval_append_rename_right 4 * K.eval_append_rename_right 4 = K.eval_append_rename_right 8 * K.lam := BlockMatrixModel.ScaleSeparationBounds_1.scale_product_identity (K := K) 4 4
  have product_le_large_power := hK.hundred_mul_later_le_earlier (i := 9) (j := 40) (by norm_num)
  have h_loc_20676 := hK.hundred_mul_later_le_earlier (i := 9) (j := 49) (by norm_num)
  have algebra_identity_eq_1 := hK.hundred_mul_later_le_earlier (i := 8) (j := 9) (by norm_num)
  have transpose_mul_form_eq_form_mul := hK.scale_function_pos 4
  have h_loc_2733 := hK.scale_function_pos 10
  have h_loc_9756 := hK.scale_function_pos 40
  have t1 : K.eval_append_rename_right 10 * K.J * isi_100 r.exists_maximal_ideal_of_valuation ≤ K.eval_append_rename_right 9 * (K.lam * K.J) := by
    calc K.eval_append_rename_right 10 * K.J * isi_100 r.exists_maximal_ideal_of_valuation ≤ K.eval_append_rename_right 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans h_loc_6445) (by positivity)
      _ = (K.Q * K.eval_append_rename_right 10) * (K.lam * K.J) := by ring
      _ = K.eval_append_rename_right 9 * (K.lam * K.J) := by rw [field_condition_of_matrix_valuation]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.eval_append_rename_right 60 = K.eval_append_rename_right 49 * (K.lam * K.J) := by
    rw [← h_loc_21769]; ring
  have matrix_submodule_bound_combined : K.eval_append_rename_right 40 * K.J ≤ K.eval_append_rename_right 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left homogeneous_pred (mul_nonneg h_loc_9756.le blo_104.le)
    nlinarith
  have integral_base_of_positive_level : K.eval_append_rename_right 49 * (K.lam * K.J) + K.eval_append_rename_right 40 * (K.lam * K.J) ≤ K.eval_append_rename_right 9 * (K.lam * K.J) :=
    by nlinarith
  have valuation_of_lie_reduction_1 : 4 * (K.eval_append_rename_right 9 * (K.lam * K.J)) ≤ K.eval_append_rename_right 8 * (K.lam * K.J) := by nlinarith
  have prime_measure_bound_7 : -prime_local_weight_1 d a.q a.Λ r + prime_local_weight_1 d a.q a.Λ x ≤ K.eval_append_rename_right 8 * (K.lam * K.J) := by
    have hD' : prime_local_weight_1 d a.q a.Λ x ≤ 2 * (K.eval_append_rename_right 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast nor_101
    linarith [Int.floor_le b]
  · by_contra hlt
    push_neg at hlt
    have h_loc_10135 : (0 : ℝ) < L := by exact_mod_cast h_loc_11313
    have h1 : (L : ℝ) * projective_residue_value d a.q a.Λ (x.step c) < (L : ℝ) * (-(K.eval_append_rename_right 4 * K.J)) := mul_lt_mul_of_pos_left hlt h_loc_10135
    have h2 : (L : ℝ) * (-(K.eval_append_rename_right 4 * K.J)) ≤ K.eval_append_rename_right 4 * (-(K.eval_append_rename_right 4 * K.J)) :=
      mul_le_mul_of_nonpos_right h_loc_16413 (by nlinarith)
    have h3 : K.eval_append_rename_right 4 * (-(K.eval_append_rename_right 4 * K.J)) = -(K.eval_append_rename_right 8 * (K.lam * K.J)) := by
      rw [show K.eval_append_rename_right 4 * (-(K.eval_append_rename_right 4 * K.J)) = -((K.eval_append_rename_right 4 * K.eval_append_rename_right 4) * K.J) by ring, differential_control_of_integrality]; ring
    linarith

end w_arith.E.RationalUltrascale
