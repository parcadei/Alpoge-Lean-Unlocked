import P.ExistsEquivariantResidueModels_M26685
import P.PrimeParameterGrowthBound_M98521
import P.LogExpPolynomialBound_M74499
import P.ParameterPowLeCutoff_M67426
import P.UniformBoxBounds_M41443

namespace w_arith.AllDegreesForm_1
open Ari_102 w_arith.E

theorem number_field_prime_of_finset_condition (h_loc_9028 : exists_equivariant_residue_models) :
    exists_prime_cutoff_with_exact_fibre_bounds := by
  intro A d n J t 𝔖 hn hT hK exh_100 h𝔖 h_arg_2860
  have hc := w_arith.E.RealEstimates_1.uniform_box_bounds d
  have hB := PrimeSumEstimates.prime_sum_parameters_of_log_le hT hK (PrimeSumEstimates.log_le_of_power_bound hn hT hK exh_100)
  have ht : (20 : ℝ) ≤ t := by linarith [hB.two_le_order.2.1, Nat.cast_nonneg (α := ℝ) n]
  have ten_101 : ∀ k ≤ PrimeResidueEstimates.residue_index n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hlifts := PrimeResidueEstimates.moment_bound_of_size_estimates @PrimeResidueEstimates.residue_prime_bound_holds_1 d hc n J t
      (Q := fun p _ _ _ 𝒥 => normalized_moment_condition_2 (p := p) 𝒥)
    (fun p η Λ => h_loc_9028 p (A.res p) n η Λ hn) hn hT hK exh_100
  have hη : 3 * PrimeSums.weight_pairing_of_twisted_conjugacy t < 1 - 1 / 2 := by
    have : PrimeSums.weight_pairing_of_twisted_conjugacy t ≤ (20 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ht) 2
    linarith
  obtain ⟨ζ, ζ', ξ, residue_weight_bounds_2, hζ⟩ := flat_model_prime_measure_estimate (θ := 1 / 2) le_rfl (by norm_num)
    (by have := hB.twenty_le_exponent; omega) (by linarith) hη (ten_101 _ (by unfold PrimeResidueEstimates.residue_index; omega))
    (by linarith [hB.scale_power_mul_succ_le]) hlifts
  let W : PrimeSums.FlatUltrafilterModel d n :=
    ⟨_, _, 2000, J, t, hc, hB, ζ, ζ', residue_weight_bounds_2, fun P h h' => (hζ P h h').1⟩
  obtain ⟨S, hnum, h_le_4076, hc₀, -, hζ', -, hκ', homogeneous_pred⟩ :=
    flat_model_finite_set_bound (w_arith.E.FlatUltrafilterModel.InseparableResidueComparison.prime_residue_condition_holds_12 w_arith.E.FlatUltrafilterModel.InseparableResidueComparison.prime_residue_condition_holds_2)
      (PrimeSums.FlatUltrafilterModel.prime_modular_bound PrimeSums.FlatUltrafilterModel.prime_residue_condition_holds_16)
      (PrimeSums.FlatUltrafilterModel.prime_modular_relation_1 w_arith.E.FlatUltrafilterModel.prime_reduction_condition_holds_1)
      PrimeSums.FlatUltrafilterModel.finite_residue_criterion_2 PrimeSums.FlatUltrafilterModel.complex_embedding_condition.modular_prime_condition_holds_1 W 𝔖 h𝔖 h_arg_2860
  refine ⟨S, hnum, by rw [hc₀]; exact hB, h_le_4076, hc₀, ξ, fun P hP => ?_⟩
  obtain ⟨hlo, hhi⟩ := hnum.exists_group_factorization P hP
  rw [hζ', hκ', homogeneous_pred]
  exact (hζ P hlo hhi).2

theorem prime_bound_over_number_field : number_field_prime_condition_46 := number_field_prime_of_finset_condition

end w_arith.AllDegreesForm_1
