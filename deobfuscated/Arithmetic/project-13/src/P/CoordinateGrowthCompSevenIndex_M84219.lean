import P.LogResidueNormAndArithmeticBounds_M47644
import P.ExistsAlgebraicPoint_M17004
import P.SevenIndexWeightEvaluation_M57476
import P.ExpBoundOfScaleSeparation_M08771
import P.AevalTernarySpecialization_M10020
import P.ModularSizeMulLe_M70271
import P.TotalDegreeMulVarsLeTwo_M96667
import P.InfinitePlaceApplyLeHouse_M36672
import P.WeightSingle_M69619
import P.RecursiveDegreeEstimate_M16624
import P.WittCoefficientConditionOfVariables_M48805
import P.HomCongruenceOfTraceNondegenerate_M55066

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.LieFactorIsomorphism
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.translated_modular_norm w_arith.ridout_form_condition CommonFormallyEtaleHypersurfaceChart

private def coordinate_growth_bound (q r : ℕ) (h o A J c : ℝ) (x : polynomial_parameter_space_1 r) : ℝ :=
  if x = .inl 0 ∨ x = .inl 1 then (h + o) / J
  else if x = .inl 2 then (q * h - A + o) / (r * J)
  else if x = .inl 3 then (A + o) / J else c

private theorem coordinate_growth_comp_seven_index (q r : ℕ) (h o A J c : ℝ) :
    coordinate_growth_bound q r h o A J c ∘ seven_constraint_index r = seven_index_weight q r h o A J (fun _ => c) := by
  funext x
  rcases x with i | j
  · fin_cases i <;> simp (config := {decide := true}) [coordinate_growth_bound, seven_index_weight, seven_constraint_index]
  · simp [coordinate_growth_bound, seven_index_weight, seven_constraint_index]

private theorem seven_weight_bound {r q K : ℕ} (hr : 1 ≤ r) {h o A J : ℝ} {ℓ : polynomial_parameter_space_1 r → ℝ}
    (ho : 0 ≤ o)
    (h_le_5712 : o ≤ h) (hA : 0 ≤ A) (h_le_5948 : A ≤ q * h + o) (h_loc_16021 : 0 < J) (blo_104 : 8 * ((K + q + 1) * h) ≤ J)
    (ha : ℓ (.inl 0) ≤ h + o) (hb : ℓ (.inl 1) ≤ h + o) (hβ : r * ℓ (.inl 2) ≤ q * h - A + o)
    (hc : ℓ (.inl 3) ≤ A + o) (szp_100 : ∀ x, ℓ x ≤ (K + q + 1) * (h + o)) (x : polynomial_parameter_space_1 r) :
    ℓ x ≤ coordinate_growth_bound q r h o A J ((K + q + 1) * (h + o) / J) x * J ∧
      coordinate_growth_bound q r h o A J ((K + q + 1) * (h + o) / J) x ≤ 1 / 4 ∧
      0 ≤ coordinate_growth_bound q r h o A J ((K + q + 1) * (h + o) / J) x := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hh : 0 ≤ h := ho.trans h_le_5712
  have h_le_3097 : 0 ≤ q * h := mul_nonneg hq hh
  have h_le_4577 : 0 ≤ K * h := mul_nonneg hK hh
  have hJ' : 8 * (K * h) + 8 * (q * h) + 8 * h ≤ J := by linarith
  unfold coordinate_growth_bound
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ h_loc_16021.ne']
      rcases h1 with rfl | rfl <;> assumption
    · rw [div_le_iff₀ h_loc_16021]
      linarith
  · subst h2
    refine ⟨?_, ?_, div_nonneg (by linarith) (by positivity)⟩
    · have e : (q * h - A + o) / (r * J) * J = (q * h - A + o) / r := by field_simp
      rw [e, le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr') h_loc_16021.le]
  · subst h3
    refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ h_loc_16021.ne']
      exact hc
    · rw [div_le_iff₀ h_loc_16021]
      linarith
  · refine ⟨by rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact szp_100 x, ?_, by positivity⟩
    rw [div_le_iff₀ h_loc_16021]
    have : (K + q + 1) * (h + o) ≤ (K + q + 1) * (2 * h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

theorem matrix_coordinate_complexity_bound {e₀ : ℕ} (he : 1 ≤ e₀) (h_finite_24 : auxiliary_number_field_polynomial_condition) (B : ℕ → ℕ) (s : ℕ)
    (matrix_coordinate_polynomial_of_nondegenerate kf : ℕ → ℕ) (q n : ℕ) (hq : 3 ≤ q)
    (h_loc_16015 : prime_sequence_growth q s matrix_coordinate_polynomial_of_nondegenerate kf) (hB : uniform_number_field_estimate (fun F _ _ ι κ _ _ => arithmetic_polynomial_bound_condition_1 F ι κ) e₀
        (matrix_coordinate_polynomial_of_nondegenerate (six_mul_shifted_parameter_product s q n) + 1)
      (max (marked_ideal_order q n ^ 2 + 11) (matrix_coordinate_polynomial_of_nondegenerate (six_mul_shifted_parameter_product s q n) + 1)) B) :
    polynomial_height_estimate q (1 / (n + 1)) e₀ (matrix_degree_bound_1 B s matrix_coordinate_polynomial_of_nondegenerate kf q n) := by
  intro F _ _ G H hG hsq hH hHG a b hb hy h_loc_3150
  by_contra hcon
  unfold matrix_degree_bound_1 polynomial_complexity_bound_of_functions at h_loc_3150
  obtain ⟨hgk, -, h_le_7234, valuation_condition_of_analytic_hypotheses, uniform_intermediate_valuation_condition_1, exists_weighted_homogeneous_monic_relation, rea_104, h_mem_945, h_loc_12468⟩ :=
    exists_algebraic_point s (matrix_coordinate_polynomial_of_nondegenerate (six_mul_shifted_parameter_product s q n)) (kf (six_mul_shifted_parameter_product s q n)) 1 q n le_rfl hq
  set l := six_mul_shifted_parameter_product s q n
  set m := matrix_coordinate_polynomial_of_nondegenerate l
  set κ := kf l
  set r := marked_ideal_order q n
  set k := combined_polynomial_complexity_bound s m κ 1 q n
  set Q := B k
  set Φ := 100 * (q + r) ^ 5 * (3 * lifting_degree_bound q s l m + 9 + Q) + Q with hΦ
  set hgt := AbcStatement_1.ht ((a : F) / b)
  set N := local_polynomial_height_1 q G a b
  set o := number_field_height_bound_3 q r F H
  obtain ⟨hlo_118, hmono, -, ten_101, -⟩ := discriminant_and_growth_bounds e₀ F
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hL : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := by linarith [Real.log_nonneg exists_normalized_moment_derivative]
  have h_loc_16342 : 1 ≤ (1 + Real.log (Module.finrank ℚ F) + log_discriminant F) := by linarith
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hqr : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h_loc_10754 : o = 100 * ((q : ℝ) + r) ^ 5 *
      (H + (1 + Real.log (Module.finrank ℚ F) + log_discriminant F)) := rfl
  have h_le_1058 : 100 ≤ o := by
    have hX : 1 ≤ H + (1 + Real.log (Module.finrank ℚ F) + log_discriminant F) := by linarith
    have := mul_le_mul hqr hX zero_le_one (by linarith)
    rw [h_loc_10754]
    linarith
  have h_le_2507 := ten_101 Φ 1 he
  have h_loc_22864 : (Φ : ℝ) = 100 * ((q : ℝ) + r) ^ 5 * (3 * lifting_degree_bound q s l m + 9 + Q) + Q := by
    rw [hΦ]
    push_cast
    ring
  have h_ne_zero_368 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h_mem_2379 : (0 : ℝ) ≤ lifting_degree_bound q s l m := Nat.cast_nonneg _
  have h_loc_23015 : (3 * (lifting_degree_bound q s l m : ℝ) + 9 + Q) * o ≤ hgt := by
    have e : (Φ : ℝ) * H + Φ * ((1 + Real.log (Module.finrank ℚ F)) ^ 1 + log_discriminant F) =
        (3 * (lifting_degree_bound q s l m : ℝ) + 9 + Q) * o + Q *
            (H + (1 + Real.log (Module.finrank ℚ F) + log_discriminant F)) := by
      rw [h_loc_22864, h_loc_10754]
      ring
    have : (0 : ℝ) ≤ Q * (H + (1 + Real.log (Module.finrank ℚ F) + log_discriminant F)) :=
      mul_nonneg h_ne_zero_368 (by linarith)
    linarith
  have h_le_2100 : hom_congruence_of_trace_nondegenerate e₀ Q F ≤ hgt := by
    have h1 := hmono Q Φ (Nat.le_add_left _ _)
    have h2 : (0 : ℝ) ≤ Φ * H := mul_nonneg (Nat.cast_nonneg _) hH
    linarith
  have h_le_1001 : 0 ≤ o := by linarith
  have h_le_5712 : o ≤ hgt := (le_mul_of_one_le_left h_le_1001 (by linarith)).trans h_loc_23015
  have h_loc_18297 : (3 * (lifting_degree_bound q s l m : ℝ) + 8) * o ≤ hgt :=
      (mul_le_mul_of_nonneg_right (by linarith) h_le_1001).trans h_loc_23015
  have h_loc_1754 : (Q : ℝ) * o ≤ hgt := (mul_le_mul_of_nonneg_right (by linarith) h_le_1001).trans h_loc_23015
  have log_height_linear_family : 0 < hgt := by linarith
  obtain ⟨j, A, z, s₀, n₀, M, fd⟩ := h_finite_24 F q r (arithmetic_growth_bound q m) G H a b rea_104 hG hH hHG hb hy h_le_5712
  set G' := binary_polynomial_component j G
  replace fd : AuxiliaryPolynomialRelations_1 q r (arithmetic_growth_bound q m) G' hgt N A o z s₀ n₀ M := fd
  have h_loc_23757 : G'.IsHomogeneous q := (ridout_polynomial_bound_1 (𝓞 F) (j : 𝓞 F) G).1 q hG
  obtain ⟨h_loc_24364, u₀, w₀, h_loc_20836, h_loc_9115, h_arg_14345⟩ :=
      derivative_bezout_constant_bound F q j G o (by omega) hG hsq fd.lead h_le_1001 fd.negligible_height_of_weight_bound.2.2.2
  set J := binary_monomial_value 1 q m hgt with blo_104
  have h_loc_19144 : J = 10 * (2 * (arithmetic_growth_bound q m : ℝ) + 9 * q) * hgt := by
    rw [blo_104, binary_monomial_value]
    push_cast
    ring
  have hK0 : (0 : ℝ) ≤ arithmetic_growth_bound q m := Nat.cast_nonneg _
  have h_le_4577 : 0 ≤ (arithmetic_growth_bound q m : ℝ) * hgt := mul_nonneg hK0 log_height_linear_family.le
  have h_le_3097 : 3 * hgt ≤ q * hgt := mul_le_mul_of_nonneg_right hq' log_height_linear_family.le
  have h_loc_16021 : 0 < J := by rw [h_loc_19144]; positivity
  have h_loc_275 : 8 * (((arithmetic_growth_bound q m : ℝ) + q + 1) * hgt) ≤ J := by rw [h_loc_19144]; linarith
  have h_le_1107 : 90 * q * hgt ≤ J := by rw [h_loc_19144]; linarith
  have hJ2 : 2 * hgt ≤ J := by linarith
  set c := ((arithmetic_growth_bound q m : ℝ) + q + 1) * (hgt + o) / J
  set τ := coordinate_growth_bound q r hgt o A J c
  have hwt := seven_weight_bound (K := arithmetic_growth_bound q m) (ℓ := fun x => lie_hom_of_commutator (z x))
      (by omega : 1 ≤ r) h_le_1001 h_le_5712
    fd.range.1 fd.range.2 h_loc_16021 h_loc_275 fd.point.1 fd.point.2.1 fd.unit.1 fd.unit.2 fd.all
  have h_loc_487 : τ ∘ seven_constraint_index r = seven_index_weight q r hgt o A J (fun _ => c) :=
      coordinate_growth_comp_seven_index q r hgt o A J c
  set γ := recursive_weight_bound_1 1 q r s l m κ (τ ∘ seven_constraint_index r)
  have hN' : N ≤ ((q : ℝ) - 2 - 1 / (n + 1)) * hgt := (not_le.1 hcon).le
  obtain ⟨symmetric_shear_conjugation, g1⟩ := arithmetic_degree_estimate 1 q n s m κ hgt o A N (fun _ => c) le_rfl hq log_height_linear_family h_le_1001
    (by rw [Nat.cast_one, mul_one]; exact h_loc_18297) fd.range.1 fd.range.2 hN'
  obtain ⟨g2, lift_compatibility_of_intertwining⟩ := finite_polynomial_family_bound 1 q n s m κ hgt o A (fun _ => c) le_rfl hq log_height_linear_family h_le_1001
    (by rw [Nat.cast_one, mul_one]; exact (mul_le_mul_of_nonneg_right (by linarith) h_le_1001).trans h_loc_23015)
    fd.range.1 fd.range.2 1 le_rfl le_rfl
  rw [← h_loc_487] at symmetric_shear_conjugation g1 g2 lift_compatibility_of_intertwining
  have hcard : r ^ 2 + 11 ≤ k := by
    have h4 : 2 * 2 ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul rea_104 rea_104
    have e : r ^ 4 = r ^ 2 * r ^ 2 := by ring
    have : 4 * r ^ 2 ≤ r ^ 2 * r ^ 2 := Nat.mul_le_mul_right _ h4
    rw [e] at exists_weighted_homogeneous_monic_relation
    omega
  have hC := hB F (polynomial_parameter_space_1 r) (Fin 5) 2 k J
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
        (by simp only [Fintype.card_fin]; omega) (by omega)
    (max_le hcard uniform_intermediate_valuation_condition_1)
    (by linarith)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have h_le_7537 : ∀ x, lie_hom_of_commutator (z x) ≤ τ x * J ∧ τ x ≤ 1 / 4 := fun x => ⟨(hwt x).1, (hwt x).2.1⟩
  have h_loc_11949 : ∀ i, integral_polynomial_height_condition k Q J (witt_lift_of_bivariate_polynomial r (arithmetic_growth_bound q m) G' s₀ n₀ M i) ∧
      eval z (witt_lift_of_bivariate_polynomial r (arithmetic_growth_bound q m) G' s₀ n₀ M i) = 0 := fun i => by
    obtain ⟨d1, d2⟩ := cone_polynomial_height_bound F q r
        (arithmetic_growth_bound q m) G' s₀ n₀ M o rea_104 h_loc_23757 h_le_1001 fd.negligible_height_of_weight_bound.2.2.2 fd.negligible_height_of_weight_bound.1 fd.negligible_height_of_weight_bound.2.1
      fd.negligible_height_of_weight_bound.2.2.1 i
    refine ⟨⟨d1.trans exists_weighted_homogeneous_monic_relation, fun e => ?_⟩, fd.rel i⟩
    have := mul_le_mul_of_nonneg_left (d2 e) h_ne_zero_368
    linarith
  have h_mem_1151 : ∀ i < 2, polynomial_stage_bound_1 q s l m κ i ≤ k ∧ z (parameter_index_sequence r i) ≠ 0 ∧ 0 ≤ γ i ∧
      γ i + 1 / (k : ℝ) ≤ polynomial_stage_bound_1 q s l m κ i * (log_residue_norm (z (parameter_index_sequence r i)) / J) := by
    intro i hi
    interval_cases i
    · have hg : ((1 : ℕ) : ℝ) * ((arithmetic_growth_bound q m : ℝ) * (hgt - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤
          log_residue_norm (z (parameter_index_sequence r 0)) := by
        have h_loc_4271 : (arithmetic_growth_bound q m : ℝ) * (hgt - o) + ((1 - 2 / (r : ℝ)) * A - N - o) ≤
            log_residue_norm (z (.inl 7)) :=
          fd.local_exponent_sum_sub_correction
        show _ ≤ log_residue_norm (z (.inl 7))
        rw [Nat.cast_one, one_mul]
        linarith
      exact ⟨hgk 0 (by omega), fd.ne.2.2.2.2, symmetric_shear_conjugation,
        g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg h_loc_16021.le)
            (Nat.cast_nonneg _))⟩
    · have hg : ((1 : ℕ) : ℝ) * (hgt - o) ≤ log_residue_norm (z (parameter_index_sequence r 1)) := by
        rw [Nat.cast_one, one_mul]
        exact fd.point.2.2
      exact ⟨hgk 1 le_rfl, fd.ne.2.2.2.1, g2,
        lift_compatibility_of_intertwining.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg h_loc_16021.le)
            (Nat.cast_nonneg _))⟩
  have h_ne_zero_5 : s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * h_loc_24364 ≠ 0 := by
    obtain ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, -⟩ := fd.ne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero e1 e2) spe_100) finite_prime_condition_of_max_valuation_diff)
        fd.lead) h_loc_20836
  have h_le_4522 : log_residue_norm (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * h_loc_24364) ≤ k * J := by
    have e0 := (prime_norm_bound_holds_1 F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * h_loc_24364) 1).2
    have e1 := (prime_norm_bound_holds_1 F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G') h_loc_24364).1
    have e2 := (prime_norm_bound_holds_1 F (s₀ * n₀ * M * z (.inl 0)) (eval ![0, 1] G')).1
    have spe_100 := (prime_norm_bound_holds_1 F (s₀ * n₀ * M) (z (.inl 0))).1
    have finite_prime_condition_of_max_valuation_diff := (prime_norm_bound_holds_1 F (s₀ * n₀) M).1
    have integral_polynomial_hypothesis_of_aux_conditions := (prime_norm_bound_holds_1 F s₀ n₀).1
    have hs0 : lie_hom_of_commutator s₀ ≤ o := (le_mul_of_one_le_left (integer_invariant_nonneg _) hr1).trans fd.negligible_height_of_weight_bound.1
    have hei_103 : lie_hom_of_commutator (eval ![0, 1] G') ≤ o := by
      rw [show eval ![0, 1] G' = G'.coeff
          (Finsupp.single 1 q) from log_norm_lower_bound.eval_bivariate_zero_one h_loc_23757]
      exact fd.negligible_height_of_weight_bound.2.2.2 _
    have h_loc_753 : (90 : ℝ) * q ≤ k := by
      have : 90 * q ≤ k := by omega
      exact_mod_cast this
    have rat_norm_inv_two_le_one : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by
      rw [sq]
      linarith [mul_le_mul hq' hq' (by norm_num) (by linarith)]
    have t1 : 90 * q * J ≤ k * J := mul_le_mul_of_nonneg_right h_loc_753 h_loc_16021.le
    have t2 : 90 * q * (90 * q * hgt) ≤ 90 * q * J := mul_le_mul_of_nonneg_left h_le_1107 (by positivity)
    have matrix_submodule_bound_combined : 9 * hgt ≤ (q : ℝ) ^ 2 * hgt := mul_le_mul_of_nonneg_right rat_norm_inv_two_le_one log_height_linear_family.le
    have integral_base_of_positive_level : 8 * (q : ℝ) ^ 2 * (o + 1) ≤ 8 * (q : ℝ) ^ 2 * (2 * hgt) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [fd.negligible_height_of_weight_bound.2.1, fd.negligible_height_of_weight_bound.2.2.1, fd.point.1]
  obtain ⟨p, hp, σ, h_loc_23582, hkp, h_loc_5765⟩ := hC z (witt_lift_of_bivariate_polynomial r (arithmetic_growth_bound q m) G' s₀ n₀ M) (parameter_index_sequence r)
    (polynomial_stage_bound_1 q s l m κ) τ γ _ h_le_7537 h_loc_11949 h_mem_1151 h_ne_zero_5 h_le_4522
  simp only [map_mul, IsUnit.mul_iff] at h_loc_23582
  obtain ⟨⟨⟨⟨⟨us, un⟩, matrix_sequence_hom⟩, transform_germ_index⟩, h_loc_9417⟩, h_arg_8227⟩ := h_loc_23582
  obtain ⟨θ, hθ, h_arg_9348⟩ := polynomial_evaluation_estimate_1 F p σ q G' h_loc_24364 u₀ w₀ (by omega) h_loc_23757 h_loc_9115 h_loc_9417 h_arg_8227
  obtain ⟨E, hE⟩ := NaturalScalarFamilyCondition.number_field_polynomial_prime_estimate q s l m κ r k (h_loc_16015 l) (by omega) rea_104 h_mem_945 le_rfl p hkp
      (σ (eval ![0, 1] G')) θ (σ s₀)
    (σ n₀) (σ M) h_loc_9417 hθ us un matrix_sequence_hom τ (fun x => (hwt x).2.2)
  have hρ : (fun i => MvPolynomial.map σ (witt_lift_of_bivariate_polynomial r (arithmetic_growth_bound q m) G' s₀ n₀ M i)) =
      witt_lift_of_bivariate_polynomial r (arithmetic_growth_bound q m) (prime_polynomial_atlas (σ (eval ![0, 1] G')) θ) (σ s₀) (σ n₀) (σ M) := by
    funext i
    rw [arithmetic_polynomial_family_holds, h_arg_9348]
  rw [← hρ] at hE
  exact unit_power_eval_nonvanishing p (m + 1) (fun x => σ (z x)) (.inl 0) E (Nat.succ_pos m) transform_germ_index (h_loc_5765 _ hE)

end w_arith.AllDegreesForm_1.LieFactorIsomorphism
