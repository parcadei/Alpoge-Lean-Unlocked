import P.PolynomialBoundCondition_M45695
import P.LieHomMapZero_M40846
import P.MonomialEvaluationOfSizeBounds_M32224
import P.MemLocalPolynomialSubmoduleIff_M25967
import P.MemLocalPolynomialSubmoduleIff_M88330
import P.GrowthBoundPos_M21579
import P.SizePos_M57320
import P.HomCongruenceOfTraceNondegenerate_M55066
import P.UniformTernaryBoundMinComplexityFueter_M39032
import P.FinrankCastMono_M47799
import P.PolynomialParametrizationExists_M31159
import P.ArithmeticPolynomialConditionHolds_M37763
import P.WittPolynomialFiltrationBound_M63200
import P.HouseLeExpOfHeightBound_M28650
import P.HomogeneousEvalMapEqZeroIff_M53985
import P.CountingScaleEstimate_M60106
import P.LogarithmicSumBound_M25515

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.DifferentialHypotheses w_arith.AllDegreesForm_1.LieFactorIsomorphism translated_modular_norm

private theorem log_residue_norm_nonneg {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ log_residue_norm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem mv_polynomial_total_degree_map_le {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem local_polynomial_weight_bound_1 (flat : dedekind_ideal_condition_4) {n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hM : iteration_bound_condition (polynomial_height_bound_2 n) n (5 * a ^ 2) (B (5 * a ^ 2))) :
    Flat.polynomial_bound_condition_7 (polynomial_height_bound_2 n) n a (local_polynomial_weight n B a) := by
  intro F _ _ ι κ _ _ s k J h_le_3730 h_loc_9485 hsa hak blo_104 pl w g τ γ M hF hτ' mat_106 first_period_eq h_loc_9014
  have coefficient_norm_4 : 1 ≤ (1 + Real.log (Module.finrank ℚ F)) ^ polynomial_height_bound_2 n :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have hF0 : 0 ≤ number_field_bound_1 n F := mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (div_nonneg (Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg _)))
  letI := weighted_order_bound.specialization_degree_bound a a n
  have a1 : 1 ≤ a := hn.trans_le hna
  have hL : CountingScaleBounds ι κ Unit n s k := weighted_order_bound.level_operator_size_bound h_le_3730 h_loc_9485 (by simpa using a1) a1 hak hn (hna.trans hak)
    (hsa.trans hak) (E := (4 * a + 14) * ((2 * a + 3) * a * n) + 10 * (a + 2)) rfl (by gcongr)
    (min_le_left (MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound (Fintype.card ι) n (polynomial_size_bound_5 k s)) (fueter_polya_parameter_bound (Fintype.card ι) n (polynomial_size_bound_5 k s)))
  have card : Fintype.card (CompatibleLevelOperators ι κ Unit s) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hsa h_le_3730]
  have hι := h_le_3730.trans hak
  have hκ := h_loc_9485.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  have val_151 : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using val_151
  obtain ⟨hk, hwf⟩ := finite_type_condition_holds_2 ι κ Unit n s k hι hκ hU hn hnk hL
  have h_le_7021 : 1 ≤ Pol_100.sz k := le_trans val_151 hk.le
  have h_loc_4405 : ((local_polynomial_weight n B a k : ℕ) : ℝ) ≤ J := (le_mul_of_one_le_right (Nat.cast_nonneg _) coefficient_norm_4).trans blo_104
  have h_loc_7132 : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < local_polynomial_weight n B a k from Nat.mul_pos (Nat.succ_pos _) h_le_7021)) h_loc_4405
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨nonneg_of_mul_nonneg_left (hF0.trans (hτ' l).1) h_loc_7132, (hτ' l).2⟩
  obtain ⟨x, hA, hG, -⟩ := finite_index_condition_holds_1 ι Unit s k hι hU val_151 hs (fun j _ => g j) τ γ (fun j _ => log_residue_norm (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(mat_106 j hj).1, div_nonneg (log_residue_norm_nonneg _) h_loc_7132.le, by rw [div_le_iff₀ h_loc_7132]; linarith [(mat_106 j hj).2.2.1]⟩,
      (mat_106 j hj).2.2.2.1, by simpa using (mat_106 j hj).2.2.2.2⟩)
  have h_loc_22652 : B (5 * a ^ 2) (Pol_100.sz k) ≤ local_polynomial_weight n B a k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_le_7021)
  have h_loc_16021 : hom_congruence_of_trace_nondegenerate (polynomial_height_bound_2 n) (B (5 * a ^ 2) (paired_variable_data ι κ Unit n s k x).k) F ≤ J := number_field_height_bound_iff.2
    ⟨(mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_loc_22652) (zero_le_one.trans coefficient_norm_4)).trans blo_104, by linarith⟩
  have hM' : log_residue_norm M ≤ ((paired_variable_data ι κ Unit n s k x).k : ℝ) * J :=
    h_loc_9014.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_loc_7132.le)
  obtain ⟨q, hq, h_le_6852, szp_100⟩ := hM F _ J (hwf x) (finite_list_condition_holds_1 ι κ n s k x) (fintype_property ι κ Unit n s k x val_151) rfl card h_loc_16021 M first_period_eq hM'
  refine ⟨q, hq, h_le_6852, ?_⟩
  intro y e ρ₀ h_loc_11337 h_le_1312 h_arg_4358
  obtain ⟨ρ, h_loc_24581⟩ : ∃ ρ : κ → MvPolynomial ι (𝓞 F), ∀ i, ρ i = MvPolynomial.map (Int.castRingHom _) (ρ₀ i) := ⟨_, fun _ => rfl⟩
  have hρ : ∀ i, integral_polynomial_height_condition k (local_polynomial_weight n B a k) J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0 := fun i => by
    rw [h_loc_24581]
    refine ⟨⟨(mv_polynomial_total_degree_map_le _ _).trans (h_le_1312 i).1.1, fun c => ?_⟩, (aeval_map_algebraMap (𝓞 F) _ _).trans (h_le_1312 i).2⟩
    rw [coeff_map, eq_intCast, polynomial_height_bounds_of_size_constraints.log_height_int_cast]
    exact (h_le_1312 i).1.2 c
  obtain ⟨p, hp, σ, N, hpq, h_mem_1472, hkp, h_loc_21313, size_le_theta_pow, h_arg_13839⟩ := szp_100 _ _
    (number_field_polynomial_condition_139 flat integral_eval_height_bound_holds F ι κ n s k hι hκ hn hnk hL (B (5 * a ^ 2) (Pol_100.sz k)) J pl w g τ γ M q y e ρ x h_loc_4405 hτ
      (fun j hj => ⟨(mat_106 j hj).1, (mat_106 j hj).2.1, (mat_106 j hj).2.2.1⟩) (fun l => (h_loc_11337 l).2) (fun i => (hρ i).1) h_arg_4358 hA
      (by linarith) (fun l => ⟨(hτ' l).1, (h_loc_11337 l).1⟩) fun i => ⟨_, h_loc_24581 i⟩)
  refine ⟨p, hp, σ, hpq, h_mem_1472, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, scaled_root_bound⟩ := integer_poly_relation F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  have exceptional_map : (fun i => MvPolynomial.map (Int.castRingHom (witt_vector_ring p)) (ρ₀ i)) = fun c => MvPolynomial.map σ (ρ c) :=
    funext fun c => by rw [h_loc_24581, map_map, RingHom.ext_int (σ.comp _) (Int.castRingHom _)]
  rw [exceptional_map]
  exact local_polynomial_criterion_holds arithmetic_coefficient_condition_holds polynomial_parametrization_exists arithmetic_polynomial_condition_holds_10 uniform_ternary_bound_min_complexity_fueter_polya
    (differential_height_criterion_holds arithmetic_polynomial_condition_holds_10 arithmetic_growth_condition_holds_1 monomial_eval_mem monomial_evaluation_of_size_bounds polynomial_zero_of_size_bounds number_field_bound_of_polynomial_size) arithmetic_polynomial_specialization_holds ι κ n s k hι hκ hn hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => log_residue_norm (level_operator_entry_1 (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => log_residue_norm (w i) / J)
    (fun c => ⟨(mv_polynomial_total_degree_map_le σ (ρ c)).trans (hρ c).1.1, scaled_root_bound c⟩) hkp h_loc_21313 size_le_theta_pow
    (fun i => by show log_residue_norm (y (pl i)) / J = log_residue_norm (w i) / J; rw [h_arg_4358 i i.2]) hG (h_arg_13839 _ hrep) hA

end w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over
