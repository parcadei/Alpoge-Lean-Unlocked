import P.ArithmeticPolynomialSpecialization_M02618
import P.PolynomialHeightBoundsOfSizeConstraint_M35785
import P.LevelOperatorEntry_M54061

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)
open translated_modular_norm

private theorem log_residue_norm_nonneg {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ log_residue_norm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem mv_polynomial_total_degree_map_le {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem arithmetic_bound_of_vojta (hT : dedekind_factorial_bound_context_condition) (h1 : number_field_coefficient_condition_7) (h_loc_7839 : has_polynomial_parametrization) (h1f : weight_filtration_submodule_inclusion) (h2 : number_field_polynomial_property)
    (h_arg_3365 : polynomial_reduction_condition_37) (h_arg_8352 : polynomial_specialization_condition_11) (h_loc_102 : number_field_polynomial_condition_17) (hlo_156 : arithmetic_polynomial_specialization_1) (h_loc_3669 : local_polynomial_criterion) (h_loc_5274 : encoding_polynomial_degree_hypothesis)
    (hτ1 : E.finsupp_integer_weight_compatibility.paired_variable_tau_le_one) (pri_108 : paired_variable_data_finite) (exists_bounded_automorphy_factor_1 : integral_eval_height_bound) (hV : polynomial_height_bounds_of_size_constraints) (hR : frobenius_level_entries_and_common_zero) :
    number_field_coefficient_condition_5 := by
  intro B hM F _ _ ι κ _ _ n s k J hι hκ hn hnk hs blo_104 pl w g τ γ M hτ mat_106 first_period_eq h_loc_9014
  have val_151 : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using val_151
  obtain ⟨hk, hwf⟩ := h_arg_3365 ι κ Unit n s k hι hκ hU hn hnk hs
  have h_le_7021 : 1 ≤ constantSizeC_1 k := le_trans val_151 hk.le
  have h_loc_4405 : ((E.constantC_1 B k : ℕ) : ℝ) ≤ J := le_trans ((hT F).2.2.1 _) blo_104
  have h_loc_7132 : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < E.constantC_1 B k from Nat.mul_pos (Nat.succ_pos _) h_le_7021)) h_loc_4405
  obtain ⟨x, hA, hG, -⟩ := h_arg_8352 ι Unit s k hι hU val_151 hs (fun j _ => g j) τ γ (fun j _ => log_residue_norm (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(mat_106 j hj).1, div_nonneg (log_residue_norm_nonneg _) h_loc_7132.le, by rw [div_le_iff₀ h_loc_7132]; linarith [(mat_106 j hj).2.2.1]⟩,
      (mat_106 j hj).2.2.2.1, by simpa using (mat_106 j hj).2.2.2.2⟩)
  have h_loc_22652 : B (constantSizeC_1 k) ≤ E.constantC_1 B k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_le_7021)
  have h_loc_16021 : recursive_complexity_bound (B (paired_variable_data ι κ Unit n s k x).k) F ≤ J := le_trans ((hT F).2.1 _ _ h_loc_22652) blo_104
  have hM' : log_residue_norm M ≤ ((paired_variable_data ι κ Unit n s k x).k : ℝ) * J :=
    h_loc_9014.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_loc_7132.le)
  obtain ⟨q, hq, h_le_6852, szp_100⟩ := hM F _ J (hwf x) (pri_108 ι κ n s k x) (hτ1 ι κ Unit n s k x val_151) h_loc_16021 M first_period_eq hM'
  refine ⟨q, hq, h_le_6852, ?_⟩
  intro y e ρ h_loc_11337 hρ h_arg_4358
  obtain ⟨p, hp, σ, N, hpq, h_mem_1472, hkp, h_loc_21313, size_le_theta_pow, h_arg_13839⟩ := szp_100 _ _
    (hV exists_bounded_automorphy_factor_1 h_loc_5274 F ι κ n s k hι hκ hn hnk hs (B (constantSizeC_1 k)) J pl w g τ γ M q y e ρ x h_loc_4405 hτ
      (fun j hj => ⟨(mat_106 j hj).1, (mat_106 j hj).2.1, (mat_106 j hj).2.2.1⟩) h_loc_11337 (fun i => (hρ i).1) h_arg_4358 hA)
  refine ⟨p, hp, σ, hpq, h_mem_1472, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, scaled_root_bound⟩ := hR F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact h_loc_3669 h1 h_loc_7839 h1f h2 h_loc_102 hlo_156 h_loc_5274 ι κ n s k hι hκ hn hnk hs p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => log_residue_norm (level_operator_entry_1 (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => log_residue_norm (w i) / J)
    (fun c => ⟨(mv_polynomial_total_degree_map_le σ (ρ c)).trans (hρ c).1.1, scaled_root_bound c⟩) hkp h_loc_21313 size_le_theta_pow
    (fun i => by show log_residue_norm (y (pl i)) / J = log_residue_norm (w i) / J; rw [h_arg_4358 i i.2]) hG (h_arg_13839 _ hrep) hA

end w_arith.AllDegreesForm_1.DifferentialHypotheses
