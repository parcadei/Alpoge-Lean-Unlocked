import P.ExistsColumnChoiceForDetProduct_M07758
import P.PeriodSeriesRelation_M40390
import P.TangentMinorCrossIdentity_M06116
import P.EffectiveBoundConditionHolds_M35572
import P.ZeroFamilyAdmissible_M37779
import P.IterateAckLeSucc_M12325
import P.DedekindHeightEstimate_M52863
import P.EffectiveFormOfLift_M02982
import P.ContDiffClmApplyOfContDiff_M33586
import P.MajorantIterateMono_M46960
import P.NumberFieldExtensionPrinciple_M57434
import P.CombineIterateBounds_M53218
import P.ExistsQuadraticCongruenceSolution_M84602
import P.MapProductLeDegreeFiltration_M38354
import P.ExistsQuarticDuplicationMatrix_M55367
import P.ExistsColumnChoiceForDetProduct_M60259
import P.ExistsQuarticDecomposition_M62908
import P.ExistsQuarticDecomposition_M04591
import P.ConstantZero_M26683
import P.SecondCoordinateMapMul_M29548
import P.ValuationEqLexOfFirstZero_M39045
import P.ExistsCommonNumberField_M82770
import P.IsIntegralOfPrimeLocalTests_M01668
import P.MapMatrixUp_M00936
import P.PeriodSeriesRelation_M12869
import P.HeightOneValuationIntCastLeOne_M18986
import P.PresentationSupportRestriction_M23275
import P.DegreeBudgetBounds_M59884

namespace w_arith.CoprimeSumHypotheses
open w_arith.V.EffectiveForm_1 Corollaries_1 w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field VojtaEffective_1.Closed_1 NumberField IsDedekindDomain Height Module

theorem sum_eq_zero_of_field_tower {R : Type} [Field R] {u : Fin 4 → R} (h : ValueGroupArithmetic.field_tower_principle_1 u) : ∑ i, u i = 0 := by
  obtain ⟨σ, α, A, B, C, E, a, h0, h1, h2, h3, e, e'⟩ := h
  have p : ∀ x y : R, x ^ 8 + y ^ 8 =
      (x ^ 2 + y ^ 2) ^ 4 - 4 * (x * y) ^ 2 * (x ^ 2 + y ^ 2) ^ 2 + 2 * (x * y) ^ 4 := fun x y => by ring
  have p1 := p A B
  have p2 := p C E
  rw [e] at p1
  rw [e'] at p2
  rw [← Equiv.sum_comp σ, Fin.sum_univ_four]
  linear_combination p1 - p2 - h0 - h1 + h2 + h3 + ((C * E) ^ 4 - (A * B) ^ 4) * a

def logarithmic_error_term : ℕ → ℕ := jump_1^[2] fun b => (b + 2) ^ (b + 2)

theorem log_error_le_ack (b : ℕ) : logarithmic_error_term b ≤ ack 12 b :=
  (iterate_jump_le_ack ExplicitInequalities_1.pow_le_ack_of_lt 2 b).trans ((ExplicitInequalities_1.iterate_ack_le 6 5 b).trans (ExplicitInequalities_1.ack_add_le_shift 7 b 5))

theorem double_jump_growth {G : ℕ → ℕ} (h : Num_100 G) :
    ExplicitInequalities_1.bombieri_lang_growth_condition (jump_1^[2] G) ∧ four_term_growth_condition fun m => jump_1^[2] G m * (2 * m + 3) :=
  have eventually_eq_of_equal_invariants : theta_locus_at 1 G (jump_1^[1] G) := ⟨h, fun _ => le_rfl⟩
  have derivation_coordinate_eq_sum : theta_locus_at 1 (jump_1^[1] G) (jump_1^[2] G) := ⟨h.prime_power_window_iterate_jump_1 1, fun _ => le_rfl⟩
  ⟨PolynomialAdjoin.absolute_value_bound_of_theta_locus _ _ derivation_coordinate_eq_sum (Curves_1.lift_bound _ _ eventually_eq_of_equal_invariants.lift) (PolynomialAdjoin.effective_form_of_lift _ _ eventually_eq_of_equal_invariants.lift),
    valuation_bound_of_field_bound (h.prime_power_window_iterate_jump_1 2).1 (Curves_1.lift_bound _ _ derivation_coordinate_eq_sum.lift)⟩

theorem sharp_mordell_all_nested_bound_iff_growth : four_term_bounds ack_add_five (faltings_coset_bound ack_add_five) logarithmic_error_term (fun m => logarithmic_error_term m * (2 * m + 3))
    (arithmetic_complexity_bound_2 ramification_height_degree_bound dedekind_height_bound_3 E.exists_preimage_of_mem_degree_zero) :=
  have j := double_jump_growth (G := fun b => (b + 2) ^ (b + 2)) ⟨fun a b h =>
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)), fun _ => le_rfl⟩
  number_field_polynomial_criterion_27 _ _ _ _ _ (effective_form_transfer arithmetic_growth_bound_spec.2.2.1) (polynomial_bound_of_corollary (dedekind_height_estimate etale_solution_reciprocal_1)) j.1 j.2 number_field_extension_principle_2
    uniform_polynomial_criterion_holds polynomial_condition_of_integral_corrections modular_generator_bound_holds adjoint_spectral_condition_of_local (integral_specialization_cases local_derivation_defect valuation_geometry_estimate field_valuation_condition_holds_2) valuation_extension
    number_field_polynomial_integral_matrix_witness size_hypothesis_holds finite_prefix_permutation number_field_structure scalar_congruence number_field_abs_value_property

theorem growth_bound_eq_ack : ack_add_five 3 = ack 12 8 := congrArg (ack 12) (rfl : 3 + 5 = 8)

theorem integer_quadruple : number_field_finiteness_condition_2 :=
  logarithmic_bound_of_four_term_bounds log_error_le_ack (fun d n => (E.degree_preimage_bound_le_tower d n).trans (tower_le_ack 9 _)) growth_bound_eq_ack
    (fun d => congrArg (ack 12) (by omega : 3 + d + 5 = d + 8)) sharp_mordell_all_nested_bound_iff_growth

theorem height_one_prime_criterion_2 : finite_exceptional_height_one_valuations := number_field_finiteness_condition_holds _ (polynomial_bound_of_corollary (dedekind_height_estimate etale_solution_reciprocal_1))

theorem four_term_height_alternative (F : Type) [Field F] [NumberField F] (s : Fin 4 → F) (h : system_label_condition s) :
    (ValueGroupArithmetic.field_tower_principle_1 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
      logHeight s ≤ ack 13 28 * four_term_height s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) :=
  integer_quadruple F s h

theorem field_valuation_extension : Field.valuation_extension_condition_2 := ring_of_integers_valuation_bound _ _ _ _ _ sharp_mordell_all_nested_bound_iff_growth height_one_prime_criterion_2

theorem field_tower_or_height_bound (F : Type) [Field F] [NumberField F] (N : ℕ) (hN : 7 ≤ N) (c x : Fin 4 → F)
    (h : system_label_condition fun i => c i * x i ^ N) :
    (ValueGroupArithmetic.field_tower_principle_1 fun i => algebraMap F (AlgebraicClosure F) (c i * x i ^ N)) ∨ logHeight (fun i => c i * x i ^ N) ≤
      ack 13 28 * (count_1 fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c i) ≠ 1) +
        ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) :=
  (four_term_height_alternative F _ h).imp_right fun a => a.trans (add_le_add (mul_le_mul_of_nonneg_left (by
    simpa only [div_one] using finite_nonunit_places_1 (t := 1) hN fun i => (div_one _).trans_ne (h.2.1 i))
      (Nat.cast_nonneg _)) le_rfl)

theorem finite_normalized_power_solutions (F : Type) [Field F] [NumberField F] (N : ℕ) (hN : 7 ≤ N) (h_loc_9582 : N ≠ 8) (c : Fin 4 → F) :
    {x : Fin 4 → F | x 0 = 1 ∧ system_label_condition fun i => c i * x i ^ N}.Finite :=
  finite_quadruples_of_height_bound (Nat.cast_nonneg _) height_one_prime_criterion_2 hN h_loc_9582 (four_term_height_alternative F)

theorem rational_log_height_bound {A : ℕ} {B : ℕ → ℕ} {s : Fin 4 → ℚ} (p : system_label_condition s)
    (h : (ValueGroupArithmetic.field_tower_principle_1 fun i => algebraMap ℚ (AlgebraicClosure ℚ) (s i)) ∨
      logHeight s ≤ A * four_term_height s + B (finrank ℚ ℚ + 28) * (1 + Real.log |(discr ℚ : ℝ)|)) :
    logHeight s ≤ A * four_term_height s + B 29 := by
  simpa [discr_rat] using h.resolve_left (by simpa only [eq_ratCast] using ExplicitInequalities_1.finite_field_extension_property _ s p)

theorem exists_uniform_power_bound {A B R n : ℕ} (hA : A ≤ B) (hR : R ≠ 0) (h : n ≤ 3 ^ B * R ^ A) : n ≤ (3 * R) ^ B :=
  h.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hR) hA)).trans_eq (mul_pow 3 R B).symm)

theorem nat_abs_coordinate_le_ackermann (s : Fin 4 → ℤ) (h : system_label_condition s) (hg : Finset.univ.gcd s = 1) (i : Fin 4) :
    (s i).natAbs ≤ (3 * ExplicitInequalities_1.tendsto_inner_completion_zero s) ^ ack 13 29 :=
  exists_uniform_power_bound (ack_mono_right 13 (Nat.le_succ 28)) (Finset.prod_ne_zero_iff.2 fun l hl =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter l hl)).ne_zero)
    (nat_abs_le_height_pow (fun s p => rational_log_height_bound (B := ack 13) p (four_term_height_alternative ℚ s p)) s h hg i)

theorem nat_abs_weighted_power_le_ackermann (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ) (hk : ∀ i, 7 ≤ k i) (h : system_label_condition fun i => c i * x i ^ k i)
    (hg : Finset.univ.gcd x = 1) (i : Fin 4) : (c i * x i ^ k i).natAbs ≤ (3 * (∏ j, c j).natAbs) ^ ack 13 29 :=
  exists_uniform_power_bound (Nat.succ_le_of_lt (ack_strictMono_right 13 (Nat.lt_succ_self 28)))
    (Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => left_ne_zero_of_mul (h.2.1 j)))
    (nat_abs_mul_pow_le (fun s p => rational_log_height_bound (B := ack 13) p (four_term_height_alternative ℚ s p)) c x k hk h hg i)

end w_arith.CoprimeSumHypotheses
