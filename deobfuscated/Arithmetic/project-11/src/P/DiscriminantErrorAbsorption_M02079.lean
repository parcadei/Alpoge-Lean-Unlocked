import P.GraphCoordinates_M05058
import P.EtaleSolutionCombinedBound_M98778
import P.FiniteFamilyBoundOfListBound_M74175

section

noncomputable section
namespace ExplicitBounds_1.PolynomialSubstitution_21
open w_arith w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem log_coeff_mass_nonneg (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (CompatibleTorsionAction Φ) := by
  rcases Finset.eq_empty_or_nonempty Φ.support with h | ⟨m, hm⟩
  · simp [CompatibleTorsionAction, h]
  · apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ |(Φ.coeff m : ℝ)| := by
      have h0 : Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
    unfold CompatibleTorsionAction
    exact h1.trans
        (Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun i _ => abs_nonneg _) hm)

theorem weighted_pair_height_nonneg_1 (a b : ℕ) (x y : ℤ) : 0 ≤ weighted_pair_height a b x y :=
  le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem discriminant_error_absorption {a b δ : ℕ} {β β' C0 C1 : ℝ} {Φ : MvPolynomial (Fin 2) ℤ} (hβ : β' ≤ β)
    (analytic_geometry : 1 ≤ C0)
    (integral_finset : 0 ≤ C1) (h : derivation_scalar_integrality a b δ β' C0 C1 Φ) : derivation_scalar_integrality a b δ β C0 C1 Φ := by
  intro x y hm hX
  have hL := log_coeff_mass_nonneg Φ
  have exh_100 : 1 ≤ Real.log (weighted_pair_height a b x y) := le_trans (by nlinarith [mul_nonneg integral_finset hL]) hX
  have hpos : 0 < weighted_pair_height a b x y := by
    rcases (weighted_pair_height_nonneg_1 a b x y).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at exh_100; linarith
  have hX1 : 1 ≤ weighted_pair_height a b x y := by
    by_contra hc
    push_neg at hc
    have := Real.log_neg hpos hc
    linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (h x y hm hX)

theorem differential_polynomial_implication (h : derivation_scalar_integrality_criterion) : mv_polynomial_degree_condition_5 := by
  intro a b δ β hβ hβ' Φ hΦ
  obtain ⟨C0, C1, hC⟩ := h a b δ β hβ hβ'
  refine ⟨C0 + C1 * Real.log (CompatibleTorsionAction Φ), fun x y hxy hX => hC Φ hΦ x y hxy ?_⟩
  simpa using hX

theorem exists_differential_parameters_1 (hC : exists_symplectic_action_with_shift.Core.finite_family_finiteness_condition) (k : ℕ) (hk : 3 ≤ k) :
    ∃ J₀ Q : ℕ, DifferentialHypotheses (Fin 3) Unit Unit 2 1 k J₀ Q :=
  hC (Fin 3) Unit Unit 2 1 k (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega)
    (by omega)

theorem polynomial_condition_of_differential_hypotheses (hP : size_and_degree_parameter_existence) (hL : polynomial_filtration_property_1)
    (hk : ∀ k : ℕ, 3 ≤ k → ∃ J₀ Q : ℕ, DifferentialHypotheses (Fin 3) Unit Unit 2 1 k J₀ Q) : derivation_scalar_integrality_criterion := by
  intro a b δ β hβ h_le_4106
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hβ
  by_cases hd : 0 < a ∧ a ≤ b ∧ a + b < δ
  · obtain ⟨K, e, μ, hG, hN⟩ := hP a b δ n hd.1 hd.2.1 hd.2.2 (by linarith)
    obtain ⟨J₀, Q, hC⟩ := hk _ hG.1
    refine ⟨(J₀ : ℝ) + 1, (Q : ℝ) + 1, fun Φ hΦ => discriminant_error_absorption hn.le ?_ (by positivity)
      (hL a b δ n _ K J₀ Q e μ hd.1 hd.2.1 hd.2.2 hG hN hC Φ hΦ)⟩
    have := (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)
    linarith
  · exact ⟨0, 0, fun Φ hΦ => absurd ⟨hΦ.pos, hΦ.le, hΦ.exi_138⟩ hd⟩

theorem auxiliary_derivation_integrality {B : ℕ → ℕ} (hB : polynomial_bound_condition B) (hP : size_and_degree_parameter_existence) (hL : polynomial_filtration_property_1)
    {a b δ n : ℕ}
    (hn : 1 / ((n : ℝ) + 1) ≤ δ - derivation_compatibility_transform a b δ) (Φ : MvPolynomial (Fin 2) ℤ) (hΦ : Data_1 a b δ Φ) :
    derivation_scalar_integrality a b δ (1 / ((n : ℝ) + 1)) (polynomial_degree_budget B a b δ n) (polynomial_coefficient_budget B a b δ n) Φ := by
  obtain ⟨K, e, μ, hG, hN⟩ := hP a b δ n hΦ.pos hΦ.le hΦ.exi_138 hn
  have prime_measure_eq_4 : 3 ≤ degree_dimension_bound δ n := hG.1
  have hC := hB (Fin 3) Unit Unit 2 1 (degree_dimension_bound δ n) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega)
        (by omega)
  have := hL a b δ n _ K _ _ e μ hΦ.pos hΦ.le hΦ.exi_138 hG hN hC Φ hΦ
  simpa [polynomial_degree_budget, polynomial_coefficient_budget] using this

theorem auxiliary_polynomial_pair_condition {B : ℕ → ℕ} (hB : polynomial_bound_condition B) (hP : size_and_degree_parameter_existence)
    (hL : polynomial_filtration_property_1) : paired_bound_condition (polynomial_degree_budget B) (polynomial_coefficient_budget B) :=
  fun _ _ _ _ hn Φ hΦ => auxiliary_derivation_integrality hB hP hL hn Φ hΦ

theorem computable_bound_last_pair : Computable fun q : ℕ × ℕ × ℕ × ℕ => degree_dimension_bound q.2.2.1 q.2.2.2 := by
  have hδ : Computable fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hn : Computable fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  exact cartier_operator_pow_sub_pow (add_residue_representatives (add_residue_representatives hδ (coeff_mul_sub_extremes_mem (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 3) hδ) (computable_const_nat 4)) (add_residue_representatives hn (computable_const_nat 1)))) (computable_const_nat 2))
      (computable_const_nat 8)

theorem computable_degree_dimension_bound_uncurry : Computable fun q : ℕ × ℕ => degree_dimension_bound q.1 q.2 :=
  cartier_operator_pow_sub_pow (add_residue_representatives (add_residue_representatives Computable.fst (coeff_mul_sub_extremes_mem (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 3) Computable.fst) (computable_const_nat 4))
    (add_residue_representatives Computable.snd (computable_const_nat 1)))) (computable_const_nat 2)) (computable_const_nat 8)

theorem polynomial_condition_of_pair {B : ℕ → ℕ} (coordinate_transform : Computable B) (h : paired_bound_condition (polynomial_degree_budget B) (polynomial_coefficient_budget B)) : mv_polynomial_support_condition := by
  have c0 : Computable fun q : ℕ × ℕ × ℕ × ℕ => polynomial_degree_budget B q.1 q.2.1 q.2.2.1 q.2.2.2 := add_residue_representatives
      (coordinate_transform.comp computable_bound_last_pair) (computable_const_nat 1)
  have c1 : Computable fun q : ℕ × ℕ × ℕ × ℕ => polynomial_coefficient_budget B q.1 q.2.1 q.2.2.1 q.2.2.2 := add_residue_representatives
      (coordinate_transform.comp computable_bound_last_pair) (computable_const_nat 1)
  exact ⟨_, _, c0, c1, fun a b δ n hn Φ hΦ => h a b δ n hn Φ hΦ⟩

theorem computable_bound_of_polynomial_pair {B : ℕ → ℕ} (coordinate_transform : Computable B)
    (h : bivariate_bounds_condition (initial_degree_bound (polynomial_degree_budget B)) (secondary_degree_bound (polynomial_coefficient_budget B))) : mv_polynomial_coefficient_condition := by
  have c0 : Computable fun q : ℕ × ℕ => initial_degree_bound (polynomial_degree_budget B) q.1 q.2 :=
    add_residue_representatives (add_residue_representatives (add_residue_representatives (coordinate_transform.comp computable_degree_dimension_bound_uncurry) (computable_const_nat 1)) (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 4) Computable.fst)
        (add_residue_representatives Computable.snd (computable_const_nat 1))))
      (computable_const_nat 4)
  have c1 : Computable fun q : ℕ × ℕ => secondary_degree_bound (polynomial_coefficient_budget B) q.1 q.2 :=
    add_residue_representatives (add_residue_representatives (coordinate_transform.comp computable_degree_dimension_bound_uncurry) (computable_const_nat 1))
        (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 4) (add_residue_representatives Computable.fst (computable_const_nat 1)))
      (add_residue_representatives Computable.snd (computable_const_nat 1)))
  exact ⟨_, _, c0, c1, fun d n hd hn => h d n hd hn⟩

theorem six_sub_twice_parameter (β : ℝ) : 6 - 2 * weight_threshold β = 6 - Real.sqrt 30 - β := by
  unfold weight_threshold
  have h : Real.sqrt 30 = 2 * Real.sqrt (15 / 2) := by
    rw [show (30 : ℝ) = 2 ^ 2 * (15 / 2) by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
  linarith

theorem finite_exponent_condition_of_polynomial {β first_variable_not_mem_ideal : ℝ} (hX : weighted_cubic_square_gap β first_variable_not_mem_ideal) : real_pair_condition β first_variable_not_mem_ideal := by
  intro c x y hD hF h_loc_24386
  have hs := binary_cubic_syzygy c x y
  have eva_108 : 4 * binary_cubic_covariant c x y ^ 3 ≠ assemble_complex_blocks c x y ^ 2 := by
    intro he
    have h0 : 27 * integer_four_form c * binary_cubic_value_1 c x y ^ 2 = 0 := by rw [← hs, he]; ring
    rcases mul_eq_zero.1 h0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · norm_num at h2
      · exact hD h2
    · exact hF (pow_eq_zero_iff (by norm_num) |>.1 h1)
  have key := (hX (binary_cubic_covariant c x y) (assemble_complex_blocks c x y)).2 eva_108 h_loc_24386
  have e2 : ((4 * binary_cubic_covariant c x y ^ 3 - assemble_complex_blocks c x y ^ 2 : ℤ) : ℝ) = 27 * (integer_four_form c : ℝ) *
      (binary_cubic_value_1 c x y : ℝ) ^ 2 := by
    rw [hs]; push_cast; ring
  rw [six_sub_twice_parameter]
  refine lt_of_lt_of_eq key ?_
  rw [e2, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (binary_cubic_value_1 c x y : ℝ)),
      abs_of_pos (by norm_num : (0 : ℝ) < 27)]

theorem real_bound_reduction (h : weighted_polynomial_conclusion) : weighted_polynomial_reduction_1 :=
  fun β hβ hβ' => (h β hβ hβ').imp fun _ hX => finite_exponent_condition_of_polynomial hX

theorem real_bound_and_independence {first_variable_not_mem_ideal : ℕ → ℕ} (hH : univariate_bound_condition first_variable_not_mem_ideal)
    (projective_scalar_extension : polynomial_growth_condition_15) : effective_independence_condition first_variable_not_mem_ideal ∧ uniform_real_polynomial_bound first_variable_not_mem_ideal := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have hf := finite_exponent_condition_of_polynomial (hH n hn)
    exact ⟨hf, (projective_scalar_extension _ _ (by positivity) hn hf).1⟩
  · exact (projective_scalar_extension _ _ (by positivity) hn (finite_exponent_condition_of_polynomial (hH n hn))).2

theorem joint_real_bounds (h : weighted_polynomial_reduction_1) (projective_scalar_extension : polynomial_growth_condition_15) : polynomial_family_growth_condition ∧ real_polynomial_bound_condition :=
  ⟨fun β hβ hβ' => (h β hβ hβ').imp fun first_variable_not_mem_ideal hX => (projective_scalar_extension β first_variable_not_mem_ideal hβ hβ' hX).1,
   fun β hβ hβ' => (h β hβ hβ').imp fun first_variable_not_mem_ideal hX => (projective_scalar_extension β first_variable_not_mem_ideal hβ hβ' hX).2⟩

end ExplicitBounds_1.PolynomialSubstitution_21
