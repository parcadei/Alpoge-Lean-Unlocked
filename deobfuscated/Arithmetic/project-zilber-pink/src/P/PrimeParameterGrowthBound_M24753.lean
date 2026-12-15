import P.ModelLiftingPrinciples_M89658
import P.PrimeResidueConditionHolds_M46179
import P.ResidueMeasureTheorem_M77512

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField

private theorem paired_integrals_le_card_mul_sum {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    number_field_zeta_condition.paired_integrals_eq_diagonal n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold number_field_zeta_condition.paired_integrals_eq_diagonal
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

private theorem card_filter_primes_le (h_loc_6447 : prime_splitting_condition_1) {A : MaskedCoefficientBounds} (W : Finset A.IntegralFieldRealization)
    (B : Finset Nat.Primes) : ((W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim := by
  classical
  have key : (W.filter fun P => P.1 ∈ B).card ≤ B.card * Module.finrank ℚ A.F := by
    have hmaps : ((W.filter fun P => P.1 ∈ B : Finset A.IntegralFieldRealization) : Set A.IntegralFieldRealization).MapsTo Sigma.fst B :=
      fun P hP => (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ B, ((W.filter fun P => P.1 ∈ B).filter fun P => P.1 = q).card
        ≤ ∑ _q ∈ B, Module.finrank ℚ A.F := Finset.sum_le_sum fun q _ => ?_
      _ = B.card * Module.finrank ℚ A.F := by rw [Finset.sum_const, smul_eq_mul]
    have hinj : Function.Injective (Sigma.mk q : _ → A.IntegralFieldRealization) := sigma_mk_injective
    refine le_trans (Finset.card_le_card (t := (W.preimage (Sigma.mk q)
      (hinj.injOn)).map ⟨Sigma.mk q, hinj⟩) ?_) ?_
    · rintro ⟨q', τ⟩ hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨⟨hW, -⟩, rfl⟩ := hx
      exact Finset.mem_map_of_mem _ (Finset.mem_preimage.2 hW)
    · rw [Finset.card_map]
      exact (h_loc_6447 A.F).1 q _
  unfold MaskedCoefficientBounds.dim
  exact_mod_cast key

private theorem exp_decay_le_rpow {t J : ℝ} (blo_104 : 100 ≤ J) (parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-t) ≤ J⁻¹) :
    100 * Real.exp (-10 * t) ≤ J ^ (-1 / 3 : ℝ) := by
  have h_loc_7132 : 0 < J := by linarith
  have h_le_436 : 0 ≤ J⁻¹ := inv_nonneg.2 h_loc_7132.le
  have hJi : J⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) blo_104
  have e1 : Real.exp (-10 * t) = Real.exp (-t) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-t) ^ 10 ≤ J⁻¹ ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le parabolic_lie_automorphism_exp_of_nilpotent_ad 10
  have spe_100 : 100 * J⁻¹ ^ 10 ≤ J⁻¹ :=
    calc 100 * J⁻¹ ^ 10 = 100 * (J⁻¹ * J⁻¹ ^ 9) := by ring
      _ ≤ 100 * (J⁻¹ * (1 / 100) ^ 9) := by gcongr
      _ ≤ J⁻¹ := by linarith
  have finite_prime_condition_of_max_valuation_diff : J⁻¹ ≤ J ^ (-1 / 3 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [e1]
  linarith

private theorem succ_pow_five_le_majorant {J : ℝ} (blo_104 : 4 ≤ J) : J ^ 5 ≤ J ^ (11 / 2 : ℝ) / 2 := by
  have h_loc_7132 : 0 < J := by linarith
  have h_le_3003 : 2 ≤ √J := (Real.le_sqrt (by norm_num) h_loc_7132.le).2 (by linarith)
  have e : J ^ (11 / 2 : ℝ) = J ^ 5 * √J := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add h_loc_7132]
    congr 1
    norm_num
  rw [e]
  nlinarith [pow_pos h_loc_7132 5]

private theorem exists_discriminant_log_bound {t U n : ℝ} (hU : 100 ≤ U) (h_le_4658 : 10 * n ≤ U) (hUt : U ^ 60 ≤ t) :
    4 / t ^ 3 + 2 / t ^ 4 + √(2 * n) / t ^ 2 ≤ 1 / (2 * U ^ 5) := by
  have h_loc_7893 : 0 < U := by linarith
  have dedekind_valuation : 1 ≤ U := by linarith
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := (one_le_pow₀ dedekind_valuation).trans hUt
  have h_lt_269 : 0 < t := by linarith
  have hsq : √(2 * n) ≤ U :=
    Real.sqrt_le_iff.2
      ⟨h_loc_7893.le, (show 2 * n ≤ U by linarith).trans (le_self_pow₀ dedekind_valuation (by norm_num))⟩
  have e1 : 4 / t ^ 3 ≤ 4 / t :=
    div_le_div_of_nonneg_left (by norm_num) h_lt_269 (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
  have e2 : 2 / t ^ 4 ≤ 2 / t :=
    div_le_div_of_nonneg_left (by norm_num) h_lt_269 (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
  have spe_100 : √(2 * n) / t ^ 2 ≤ U / t :=
    div_le_div₀ h_loc_7893.le hsq h_lt_269 (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
  have h_loc_5311 : (4 : ℝ) ≤ U ^ 54 := by linarith [le_self_pow₀ dedekind_valuation (by norm_num : 54 ≠ 0)]
  have h5 : 0 < U ^ 5 := pow_pos h_loc_7893 5
  have f1 : (6 + U) * (2 * U ^ 5) ≤ 4 * U ^ 6 := by
    have e : U ^ 6 = U * U ^ 5 := by ring
    rw [e]
    nlinarith
  have f2 : 4 * U ^ 6 ≤ U ^ 60 :=
    calc 4 * U ^ 6 ≤ U ^ 54 * U ^ 6 := mul_le_mul_of_nonneg_right h_loc_5311 (by positivity)
      _ = U ^ 60 := by ring
  have finite_prime_condition_of_max_valuation_diff : (6 + U) / t ≤ 1 / (2 * U ^ 5) := by
    rw [div_le_div_iff₀ h_lt_269 (by positivity)]
    linarith
  have integral_polynomial_hypothesis_of_aux_conditions : 4 / t + 2 / t + U / t = (6 + U) / t := by ring
  linarith

private theorem prime_parameter_growth_bound {t U n κ l J V z M : ℝ} (hU : 100 ≤ U) (h_le_4658 : 10 * n ≤ U) (hUt : U ≤ t)
    (h_loc_8506 : 0 ≤ κ) (hκ : κ ≤ 2 / 5 * l ^ 2) (blo_104 : 0 ≤ J) (hV : 1 ≤ V) (h_loc_8439 : 0 ≤ z)
    (h_loc_11508 : z ≤ V * J / U ^ 4) (hM : M ≤ n * κ * z) :
    (1 + 3 / √t) * M + l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 := by
  have h_loc_7893 : 0 < U := by linarith
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by linarith
  have h_lt_269 : 0 < t := by linarith
  have h_mem_788 : l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / t ^ 13 := by
    gcongr
    nlinarith
  suffices h : (1 + 3 / √t) * M + l ^ 2 * (V * J) / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 by linarith
  have blo_104 : 0 ≤ V * J := by positivity
  set X : ℝ := l ^ 2 * (V * J) with hX
  have h_loc_24386 : 0 ≤ X := by positivity
  have h_mem_1528 : 0 ≤ X / U ^ 3 := by positivity
  have h_loc_24654 : 3 ≤ √t := (Real.le_sqrt (by norm_num) h_lt_269.le).2 (by linarith)
  have h_le_6572 : 0 ≤ 1 + 3 / √t := by positivity
  have hfac : 1 + 3 / √t ≤ 2 := by
    have : 3 / √t ≤ 1 := (div_le_one (by linarith)).2 h_loc_24654
    linarith
  have h_le_4369 : n * κ * z ≤ 1 / 25 * (X / U ^ 3) :=
    calc n * κ * z ≤ (U / 10 * (2 / 5 * l ^ 2)) * (V * J / U ^ 4) :=
          mul_le_mul (mul_le_mul (by linarith) hκ h_loc_8506 (by positivity)) h_loc_11508 h_loc_8439 (by positivity)
      _ = 1 / 25 * (X / U ^ 3) := by rw [hX]; field_simp; ring
  have h_le_4474 : 50 * U ^ 3 ≤ t ^ 13 :=
    calc 50 * U ^ 3 ≤ U * U ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U ^ 4 := by ring
      _ ≤ t ^ 4 := pow_le_pow_left₀ h_loc_7893.le hUt 4
      _ ≤ t ^ 13 := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)
  have h_le_3595 : X / t ^ 13 ≤ 1 / 50 * (X / U ^ 3) :=
    calc X / t ^ 13 ≤ X / (50 * U ^ 3) := div_le_div_of_nonneg_left h_loc_24386 (by positivity) h_le_4474
      _ = 1 / 50 * (X / U ^ 3) := by ring
  have h1 : (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_left (hM.trans h_le_4369) h_le_6572
  have h2 : (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) ≤ 2 * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_right hfac (by positivity)
  linarith

theorem number_field_prime_principle : core_uniqueness_2 := by
  classical
  intro h_loc_6447 h_arg_14732 polynomial_product_bound_holds A n S₀ S b C Q V U p j₀ J t G Ω hpre z hz j Z int_109
  dsimp only [arithmetic_scale, ArithmeticScaleData.h, ArithmeticScaleData.ε]
  obtain ⟨-, -, parabolic_lie_automorphism_exp_of_nilpotent_ad, ⟨h_arg_3286, -, -⟩, -, -, -, -, -, -, -, -⟩ := polynomial_product_bound_holds hpre
  obtain ⟨hzt, -, h_loc_11508⟩ := (h_arg_14732 A.F n Q V U p j₀ J t G hpre.par).1 z hz
  obtain ⟨h_le_8450, -, h_le_2579, h_le_1175, hUt⟩ := hpre.par.hundred_le_Q
  have h_loc_3196 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans h_arg_3286
  have h_le_4658 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) h_le_2579
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ U := h_loc_3196
  have h_mem_608 : Q ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
  have h_loc_270 : (100 : ℝ) ≤ U := by exact_mod_cast (show 100 ≤ U by omega)
  have dedekind_valuation : (1 : ℝ) ≤ U := by linarith
  have h_loc_19908 : 10 * (n : ℝ) ≤ U := by exact_mod_cast h_le_4658
  have h_loc_16967 : (U : ℝ) ≤ t := (le_self_pow₀ dedekind_valuation (by norm_num)).trans hUt
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := by linarith
  have hKW : E.PrimeResidueEstimates.residue_index n * 530 ≠ 0 := by unfold E.PrimeResidueEstimates.residue_index; omega
  have htJ : t ≤ J := (le_self_pow₀ mem_base_of_mem_dvr_localizations hKW).trans hpre.par.level.2.1
  have h_loc_12725 : (100 : ℝ) ≤ J := by linarith
  have h_loc_7132 : (0 : ℝ) < J := by linarith
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1 with ha
  have hsum : ∑ x, (a x : ℝ) = 1 := by
    rw [← NNReal.coe_sum, ha, Finset.sum_pi_single']
    simp
  have uniform_point_valuation_bound : (Fintype.card Unit : ℝ) * n ≤ t ^ 7 := by
    rw [Fintype.card_unit, Nat.cast_one, one_mul]
    exact (show (n : ℝ) ≤ t by linarith).trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
  have hst : ∑ x, (a x : ℝ) ≤ t ^ 3 := by rw [hsum]; exact one_le_pow₀ mem_base_of_mem_dvr_localizations
  have h_mem_233 : z ∈ S₀.sizes := by rw [hpre.sizes]; exact hz
  obtain ⟨y₀, filtered_interpolant, h_le_3634, -, hD, h_loc_4793⟩ := E.SubmoduleLimitModel.prime_residue_condition_holds_13.2 S₀ b C J t Z (fun _ => z) 0 a hpre.num
    hpre.exi_138 (fun _ => ⟨h_mem_233, E.residue_measure_theorem.2.1 Z _ 0 int_109 ()⟩) (Real.rpow_nonneg h_loc_7132.le _) uniform_point_valuation_bound hst
  obtain ⟨h_arg_14152, h_arg_935, hD'⟩ := S.exists_bihomogeneous_coordinates.box.ext y₀ _ filtered_interpolant h_le_3634
  have homogeneous_pred : S.lam = S₀.lam := hpre.above.eq.2.2.2.1
  refine ⟨A.B.extend_derivation_fraction_field y₀, _, ⟨h_arg_14152, h_arg_935, hD'.trans ?_⟩, ?_⟩
  · rw [homogeneous_pred]
    have h_loc_8439 : 0 ≤ z := (sq_nonneg t).trans hzt
    have h_loc_18941 : ∑ α : Unit, number_field_zeta_condition.paired_integrals_eq_diagonal n S₀.κ (fun j' => a (α, j')) * z ≤ n * S₀.κ * z := by
      rw [Fintype.sum_unique]
      have h1 : ∑ j', (a ((default : Unit), j') : ℝ) = 1 := by
        rw [← hsum, Fintype.sum_prod_type, Fintype.sum_unique fun x : Unit => ∑ y, (a (x, y) : ℝ)]
      have h2 := paired_integrals_le_card_mul_sum S₀.parameter_nonneg_4 (fun j' => a ((default : Unit), j'))
      rw [h1, mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 h_loc_8439
    have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
    exact hD.trans (prime_parameter_growth_bound h_loc_270 h_loc_19908 h_loc_16967 S₀.parameter_nonneg_4
      (hpre.num.exists_integral_lift_of_integer.2.1.trans hpre.num.exists_integral_lift_of_integer.2.2.2) h_loc_7132.le hV1 h_loc_8439 h_loc_11508 h_loc_18941)
  · obtain ⟨B, h_le_2768, hB⟩ := h_loc_4793
    refine ⟨S.W.filter fun P => P.1 ∈ B, ?_, fun P hP h_loc_24806 => ⟨?_, fun H hH => ?_⟩⟩
    · have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.one_le_dim
      calc ((S.W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim :=
            card_filter_primes_le h_loc_6447 S.W B
        _ ≤ J ^ 5 * A.dim := mul_le_mul_of_nonneg_right h_le_2768 hdim
        _ ≤ J ^ (11 / 2 : ℝ) / 2 * A.dim :=
            mul_le_mul_of_nonneg_right (succ_pow_five_le_majorant (by linarith)) hdim
    · unfold projective_direction_relation IntegralDifferentialBasis
      rw [linearIndependent_unique_iff]
      intro h
      have h1 := congrFun h ()
      simp at h1
    · have hP₀ : P.1 ∈ S₀.W := hpre.above.mem P hP
      have h_loc_13053 : P.1 ∉ B := fun h => h_loc_24806 (Finset.mem_filter.2 ⟨hP, h⟩)
      have h_loc_3059 : E.modular_observable_condition ((P.1 : ℕ) ^ n) Z H (J ^ (-1 / 3 : ℝ)) :=
        ⟨hH.1, hH.2.trans (exp_decay_le_rpow h_loc_12725 parabolic_lie_automorphism_exp_of_nilpotent_ad)⟩
      have h1 : dist (A.A₀.map_105 P.1 y₀) (S₀.ζ P.1 H a) ≤
          S₀.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4) :=
        hB P.1 hP₀ h_loc_13053 H h_loc_3059
      have h2 : dist (S₀.ζ' P.1 H a) (S₀.ζ P.1 H a) ≤ S₀.residue_coordinate_1 * ∑ x, (a x : ℝ) :=
        S₀.mab_100 P.1 hP₀ H a hH.1
      have exists_ad_nilpotent_eigenvector_of_row_pairings : S.field_range_le_of_ratios_generate (fun _ _ => (1 : A.Pol_101)) a P H = S₀.ζ' P.1 H a := by
        have h_loc_21243 : (Matrix.of fun (_ : Unit) (_ : Unit) => P.2 (1 : A.Pol_101)) = 1 := by
          ext
          simp
        rw [SubobjectIntervalQuotient.field_range_le_of_ratios_generate, h_loc_21243, (S.cont P hP).exists_nonsingular_derivative_matrix.base H a hH.1, hpre.above.zeta]
      rw [MaskedCoefficientBounds.residue_map_extend, exists_ad_nilpotent_eigenvector_of_row_pairings, homogeneous_pred]
      have h_loc_21736 : dist (A.A₀.map_105 P.1 y₀) (S₀.ζ P.1 H a) ≤ S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) :=
        h1.trans_eq (by rw [← Finset.sum_div, hsum]; ring)
      rw [hsum, mul_one] at h2
      have hX : S₀.residue_coordinate_1 ≤ √(2 * n) * S₀.lam / t ^ 2 := hpre.num.residue_coordinate_1.2
      have h_lt_325 : (0 : ℝ) ≤ S₀.lam := S₀.lam.2
      have key := mul_le_mul_of_nonneg_left (exists_discriminant_log_bound h_loc_270 h_loc_19908 hUt) h_lt_325
      have e : (S₀.lam : ℝ) * (4 / t ^ 3 + 2 / t ^ 4 + √(2 * (n : ℝ)) / t ^ 2) =
          S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) + √(2 * n) * S₀.lam / t ^ 2 := by ring
      have e' : (S₀.lam : ℝ) * (1 / (2 * (U : ℝ) ^ 5)) = S₀.lam / (U : ℝ) ^ 5 / 2 := by ring
      have h3 := dist_triangle (A.A₀.map_105 P.1 y₀) (S₀.ζ P.1 H a) (S₀.ζ' P.1 H a)
      rw [dist_comm (S₀.ζ P.1 H a)] at h3
      linarith only [h_loc_21736, h2, hX, key, e, e', h3]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
