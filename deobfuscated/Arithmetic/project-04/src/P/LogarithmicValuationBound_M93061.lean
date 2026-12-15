module
public import P.IntegralDifferentialBasis_M66931
public import P.ExistsPolynomialOfIndependentRatios_M54371

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open AbcStatement_1 NumberField Height Module MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1 w_arith.NumberFieldProjectiveHeights
  w_arith.NumberFieldProjectiveHeights.ArithmeticPolynomials_1

namespace lifted_basis_valuation_bound

theorem bombieri_lang_height_of_valuation_bound {G G' : ℕ → ℕ} (hL : Lift G G') (hS : Lang_1.prime_power_specialization_condition G)
    (hV : height_comparison_principle G) : bombieri_lang_height_condition_5 G' := by
  intro g P T m f h_le_6850 h_le_5518 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := exists_polynomial_of_independent_ratios hS h_le_6850 hind
  obtain ⟨g', hg', hgg', h_le_8053⟩ := exists_bounded_polynomial_parameter hL.1 g
  have exists_homogeneous_specialization : m ≤ g := by have := h_le_6850.2.1; omega
  obtain ⟨e1, e2, -, -, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq⟩ := large_degree_power_bounds (d := finrank ℚ F) hL exists_homogeneous_specialization hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (exceptional_mono_1 e1 hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (height_pair_condition_mono hgg' h_le_6850) h_le_5518
      (fun i => effective_form_bound_mono h_le_8053 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl (exceptional_mono_1 e2 hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := prime_power_window_sq hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (linear_bound_of_coupled_inequalities (G' g) hA (pair_height_nonneg P y) hX hY (by exact_mod_cast integral_polynomial_hypothesis_of_aux_conditions)).trans ?_
  have h_lt_325 := log_abs_discr_nonneg_2 F
  have h_loc_10774 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast eval_zero_combination_eq_sq
  have h7 := mul_le_mul_of_nonneg_right h_loc_10774 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have h_loc_9582 : (0 : ℝ) ≤ G (2 * g) * Real.log |(discr F : ℝ)| := mul_nonneg hA.le h_lt_325
  nlinarith

theorem valuation_bound_of_degree_height_1 {G G' : ℕ → ℕ} (hL : Lift G G') (hS : Lang_1.prime_power_specialization_condition G)
    (hV : degree_height_condition_1 G) : bombieri_lang_height_condition_1 G' := by
  intro g P T m f h_le_6850 h_le_5518 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := exists_polynomial_of_independent_ratios hS h_le_6850 hind
  obtain ⟨g', hg', hgg', h_le_8053⟩ := exists_bounded_polynomial_parameter hL.1 g
  have exists_homogeneous_specialization : m ≤ g := by have := h_le_6850.2.1; omega
  obtain ⟨-, -, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq⟩ := large_degree_power_bounds (d := finrank ℚ F) hL exists_homogeneous_specialization hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (exceptional_mono_1 (show G (2 * g) ≤ faltings_coset_bound G' g (finrank ℚ F) from spe_100) hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (height_pair_condition_mono hgg' h_le_6850) h_le_5518
      (fun i => effective_form_bound_mono h_le_8053 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl
      (exceptional_mono_1 (show faltings_coset_bound G g' (finrank ℚ F) ≤ faltings_coset_bound G' g (finrank ℚ F) from finite_prime_condition_of_max_valuation_diff) hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := prime_power_window_sq hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (linear_bound_of_coupled_inequalities (G' g) hA (pair_height_nonneg P y) hX hY (by exact_mod_cast integral_polynomial_hypothesis_of_aux_conditions)).trans ?_
  have hd : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| / finrank ℚ F :=
    div_nonneg (log_abs_discr_nonneg_2 F) (Nat.cast_nonneg _)
  have h_loc_1147 : (2 * G (2 * g) * m : ℝ) ≤ G' g := by exact_mod_cast integral_polynomial_hypothesis_of_aux_conditions
  have h_loc_10774 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast eval_zero_combination_eq_sq
  have h7 := mul_le_mul_of_nonneg_right h_loc_1147 hd
  nlinarith

end lifted_basis_valuation_bound

theorem logarithmic_valuation_bound : lifted_basis_valuation_bound := fun _ _ hL hS => ⟨lifted_basis_valuation_bound.bombieri_lang_height_of_valuation_bound hL hS, lifted_basis_valuation_bound.valuation_bound_of_degree_height_1 hL hS⟩

end w_arith.polynomial_submodule_integrality_condition
