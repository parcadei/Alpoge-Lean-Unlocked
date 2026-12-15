import P.PolynomialTransformMap_M15602
import P.FgAdjoinAndIsTranscendenceBasis_M73731
import P.OptionEquivLeftRenameSome_M40437
import P.EffectiveFormBoundMono_M66836

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open w_arith
namespace companion_polynomial_absolute_value_bound
open Polynomial w_arith.V.EffectiveForm_1 PolynomialRelations_5

theorem tuple_polynomial_coeff_bound (D d : ℕ) (i : ℕ) :
    is_admissible_polynomial D 0 (3 * d + 2) ((polynomial_of_tuple (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).coeff
        i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * MvPolynomial.X none ^ (j : ℕ)
  have hQ : w_arith.V.EffectiveForm_1.Bounded_1 (3 * d + 2) Q := by
    refine MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (g := 2 * d + 1)
        (by omega) (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_add_2 (g := 2 * d)
      (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (g := d * 1) (by omega) ?_)
      (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (g := d + (Finset.univ : Finset (Fin d)).card)
          (by simp; omega)
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_sum_of_card_le_pow_two _ _ fun j _ => ?_)))
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_pow_1 (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable (σ :=
        Option (Fin d)) none) d
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (g := 1 + (j : ℕ) * 1)
        (by have := j.2; omega)
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _)
            (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_pow_1
                (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _) _))
  have is_unit_of_matrix_base_change : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
          polynomial_of_tuple (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) := by
    simp [Q, polynomial_of_tuple, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
        Polynomial.map_sum]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.height_bound_option_equiv_left_1 hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← is_unit_of_matrix_base_change, coeff_map]

theorem reflected_tuple_coeff_bound (D d : ℕ) (i : ℕ) :
    is_admissible_polynomial D 0 (3 * d + 2) (((-1) ^ d *
      (polynomial_of_tuple (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ := MvPolynomial.C ((-1 : ℤ) ^ d) *
    ((1 - MvPolynomial.X none) ^ d + ∑ j : Fin d,
        MvPolynomial.X (some j) * (1 - MvPolynomial.X none) ^ (j : ℕ))
  have h1 : w_arith.V.EffectiveForm_1.Bounded_1 2 (1 - MvPolynomial.X none : MvPolynomial (Option (Fin d)) ℤ) := by
    rw [sub_eq_add_neg, ← MvPolynomial.C_1]
    exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_add_2 (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_int_const
        (by norm_num)) (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_neg
            (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _))
  have hQ : w_arith.V.EffectiveForm_1.Bounded_1 (3 * d + 2) Q := by
    refine MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (g := 0 + (3 * d + 2)) (by omega)
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (g := 0) (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_int_const
            (by simp)) ?_)
    refine MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_add_2 (g := 3 * d + 1)
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (g := d * 2) (by omega) ?_)
      (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (g := 2 * d + 1 + (Finset.univ : Finset (Fin
          d)).card) (by simp; omega)
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_sum_of_card_le_pow_two _ _ fun j _ => ?_))
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_pow_1 h1 d
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (g := 1 + (j : ℕ) * 2)
        (by have := j.2; omega)
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _)
            (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_pow_1 h1 _))
  have is_unit_of_matrix_base_change : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
          (-1) ^ d * (polynomial_of_tuple (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X) := by
    simp [Q, polynomial_of_tuple, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.map_sum, Polynomial.sum_comp]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.height_bound_option_equiv_left_1 hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← is_unit_of_matrix_base_change, coeff_map]

theorem exists_bounded_nested_representation {σ : Type} {b : ℕ} {F : MvPolynomial σ ℤ} (h : w_arith.V.EffectiveForm_1.Bounded_1 b F) :
    IntegralPolynomialModel.projective_point_field_condition 2 b F := h

theorem thirteen_pow_le_factorial_sq (d : ℕ) : 13 ^ d ≤ (d + 3).factorial ^ 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by ring, Nat.factorial_succ, mul_pow, pow_succ, mul_comm]
    exact Nat.mul_le_mul (le_trans (by norm_num)
        (Nat.pow_le_pow_left (show 4 ≤ d + 3 + 1 by omega) 2)) ih

theorem factorial_expression_le_degree_cutoff (d x' : ℕ) :
    d.factorial * ((d + 1).factorial ^ 2 - x') + 13 ^ d * d.factorial ^ 2 *
      (3 * d + 2 + d.factorial) ≤ degree_cutoff d := by
  set G := (d + 3).factorial
  have h1 : d.factorial ≤ G := Nat.factorial_le (by omega)
  have h2 : (d + 1).factorial ≤ G := Nat.factorial_le (by omega)
  have abv_100 : 6 ≤ G := by
    have h := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    have h3 : Nat.factorial 3 = 6 := rfl
    omega
  have h3 : 3 * d + 2 ≤ G := by
    have hf : d + 2 ≤ (d + 2).factorial := Nat.self_le_factorial _
    have hG : G = (d + 3) * (d + 2).factorial := Nat.factorial_succ (d + 2)
    nlinarith
  have hA : d.factorial * ((d + 1).factorial ^ 2 - x') ≤ G * G ^ 2 :=
    Nat.mul_le_mul h1 ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left h2 2))
  have hB : 13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial) ≤ G ^ 2 * G ^ 2 * (G + G) :=
    Nat.mul_le_mul (Nat.mul_le_mul (thirteen_pow_le_factorial_sq d) (Nat.pow_le_pow_left h1 2))
        (Nat.add_le_add h3 h1)
  have hG : G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) ≤ G ^ 6 := by
    have h5 : G ^ 3 ≤ G ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    calc G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) = G ^ 3 + 2 * G ^ 5 := by ring
      _ ≤ 3 * G ^ 5 := by omega
      _ ≤ G * G ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = G ^ 6 := by ring
  exact (Nat.add_le_add hA hB).trans hG

end companion_polynomial_absolute_value_bound

open companion_polynomial_absolute_value_bound PolynomialRelations_5 in
theorem polynomial_absolute_value_bound_holds : companion_polynomial_absolute_value_bound := by
  refine ⟨fun R S _ _ _ _ φ d t => PolynomialDeterminant.tuple_to_list_map φ t, fun d => ?_⟩
  intro 𝒮
  refine ⟨PolynomialDeterminant.length_tuple_to_list_le _, fun f hf =>
    ⟨PolynomialIdeal_2.variable_list_degree_le_factorial_sq d f hf, ?_⟩⟩
  have hD0 : 0 < d.factorial := Nat.factorial_pos d
  have key : ∃ x', x' + 1 ≤ d.factorial ^ 2 * (0 + 1) ∧
      is_admissible_polynomial d.factorial x' (13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial)) f := by
    simp only [𝒮, tuple_to_list, List.mem_append] at hf
    rcases hf with hf | hf
    · exact exists_admissible_polynomial_factorial_bound hD0 d 0 _ _ dvd_rfl (PolynomialIdeal_2.exponent_condition_variable_tuple d).1 (by simp)
        (tuple_polynomial_coeff_bound _ d) f hf
    · exact exists_admissible_polynomial_factorial_bound hD0 d 0 _ _ dvd_rfl (PolynomialIdeal_2.reflected_polynomial_bounds d).1 (by simp)
        (reflected_tuple_coeff_bound _ d) f hf
  obtain ⟨x', hx', hs⟩ := key
  have hE : x' ≤ (d + 1).factorial ^ 2 := by
    have := Nat.pow_le_pow_left (Nat.factorial_le (show d ≤ d + 1 by omega)) 2
    omega
  obtain ⟨F, hF, hb⟩ := hs.scale_data_of_finite_set ((d + 1).factorial ^ 2 - x')
  rw [Nat.add_sub_cancel' hE] at hF
  refine ⟨F, exists_bounded_nested_representation (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (factorial_expression_le_degree_cutoff d x')
      hb), ?_⟩
  rw [hF, MvPolynomial.smul_eq_C_mul]

end ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
