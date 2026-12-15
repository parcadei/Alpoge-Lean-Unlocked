import P.UniformDifferentialCardinalityBound_M95433
import P.PrimePowerBound_M02305
import P.PrimeParameterGrowthBound_M98521

namespace w_arith.ArithmeticCoordinates
def degree_growth_bound_1 (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def finite_weight_bound_1 (c n E k : ℕ) : ℕ := (k + 1) * PrimeSumEstimates.prime_power_bound_1 c n E ^ 2
def finite_sum_bound_1 (a s n k : ℕ) : ℕ :=
  finite_weight_bound_1 ((2 * s + 3) * a) n (PrimeSumEstimates.residue_level_bound s k) (weighted_order_bound.log_card_bound a s n k)
def finite_count_bound_2 (a s n k : ℕ) : ℕ := (degree_growth_bound_1 (finite_sum_bound_1 a s n k) + 1) * weighted_order_bound.log_card_bound a s n k
end w_arith.ArithmeticCoordinates

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ArithmeticCoordinates
open PrimeSumEstimates

section
open Ari_102 Ari_102.number_field_zeta_condition E E.PrimeResidueEstimates

theorem prime_count_bound_of_log_bound (T : FiniteVariableData) (field_tower_polynomial_criterion : T.V → ℝ) (s : Pri_101.RationalUltrascale) (m : ℕ) (J : ℝ) (hyp : PrimeListAlgorithms.CubicSplittingHeightData T s m)
    (hl : ∀ r ∈ T.rules, 0 ≤ field_tower_polynomial_criterion r.z ∧ field_tower_polynomial_criterion r.z ≤ T.k) (blo_104 : log_count_bound T.n m ≤ J) :
    ultrascale_parameter_bound T field_tower_polynomial_criterion s m (degree_growth_bound_1 m) J :=
  log_count_estimate exists_power_bounded_log_majorant (finite_log_sum_condition_holds @prime_residue_condition_holds_7) hyp hl blo_104 le_rfl
end

section
open Ari_102 Ari_102.number_field_zeta_condition E

theorem prime_count_bound_specialized (T : FiniteVariableData) (field_tower_polynomial_criterion : T.V → ℝ) (c E : ℕ) (wf : T.AdmissibleHeightParameters) (hτ : ∀ l, T.τ l ≤ 1)
    (hc : Fintype.card T.ι ≤ c) (hE : 4 ≤ E) (sp : residue_error_condition T field_tower_polynomial_criterion (1 / E)) :
    prime_scale_condition T field_tower_polynomial_criterion (1 / E) (log_count_bound T.n (finite_weight_bound_1 c T.n E T.k)) (degree_growth_bound_1 (finite_weight_bound_1 c T.n E T.k)) := by
  intro J blo_104 M hM h_loc_9014
  obtain ⟨s, coordinate_row_pairing, h_arg_1582, finite_sequence_average, sF, exists_bihomogeneous_coordinates⟩ := prime_power_bound T.dep T.n c E wf.ne wf.dep hc hE
  have dedekind_weierstrass_of_integrality : 4 ≤ prime_power_bound_1 c T.n E := by
    have pos : 0 < prime_power_bound_1 c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold finite_weight_bound_1 at blo_104 ⊢
  generalize prime_power_bound_1 c T.n E = F at *
  have finitary_prime_condition : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have lie_bracket_eq_zero_of_ne : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) finitary_prime_condition
  generalize (1 : ℝ) / E = e at *
  have com_109 : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have h_loc_17112 : (4 : ℝ) ≤ F := by exact_mod_cast dedekind_weierstrass_of_integrality
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have fintype_matrix_fiber : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have OrthogonalTripotentDecomposition : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have complex_block_matrix : 0 ≤ J := (Nat.cast_nonneg _).trans blo_104
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, hy⟩ :=
    prime_count_bound_of_log_bound (rescale_variable_data e T) (fun v => (1 - e) * field_tower_polynomial_criterion v - e) s ((T.k + 1) * F ^ 2) J
    ⟨perturbation_preserves_height_parameters wf he lie_bracket_eq_zero_of_ne sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), coordinate_row_pairing.trans OrthogonalTripotentDecomposition, h_arg_1582, finite_sequence_average,
      sF.trans (mul_le_mul_of_nonneg_right OrthogonalTripotentDecomposition s.period_index_pos.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact adjusted_weight_mem_interval he lie_bracket_eq_zero_of_ne (sp r hr).1 (sp r hr).2.1)
    blo_104 M hM (h_loc_9014.trans (mul_le_mul_of_nonneg_right (by linarith) complex_block_matrix))
  refine ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, h_loc_18412, ex, un, h_arg_7422, h_arg_11408, rules⟩ := hy y a (perturbation_preserves_exponent_data hV)
  have σ1 : 1 ≤ σ := by linarith
  have is_compatible_lie_extension := s.period_index_pos
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ h_arg_7422) is_compatible_lie_extension.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) finite_sequence_average
  refine ⟨p, hp, (1 - e) * (s.N * σ), h_loc_18412, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans h_arg_7422).trans ((le_self_pow₀ σ1 (by norm_num)).trans h_arg_11408)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans h_arg_11408
  · have law := exists_bihomogeneous_coordinates p W ζ σ X y' T.k wf.card.2.2 ex un h_arg_7422 h_arg_11408
    refine ⟨_, law, perturbed_length_estimate he lie_bracket_eq_zero_of_ne (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) com_109, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
end

end w_arith.ArithmeticCoordinates
