import P.DegreeGrowthBound_M10391
import P.ComputableSub_M45235
import P.EtaleSolutionCombinedBound_M98778
import P.DiscriminantErrorAbsorption_M02079

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1

theorem dimension_bound_lower_estimates (n d t : ℕ) : n ≤ dimension_bound n d t ∧ 3 ≤ dimension_bound n d t ∧ 4 * (d + 2) ≤ dimension_bound n d
    t := by
  unfold dimension_bound auxiliary_dimension_bound_2
  generalize size_bound_3 (2 * (n - 1)) (polynomial_degree_bound_three_params n d t) = a
  generalize polynomial_complexity_bound_5 n d t = b
  generalize polynomial_degree_bound_three_params n d t = c
  omega

theorem shift_parameter_to_error {d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    (h : binary_polynomial_growth d (κ + β) 0 C F) :
    binary_polynomial_growth d κ β C F := by
  intro x y hxy hm hH
  have e : (d : ℝ) - κ - β = d - (κ + β) - 0 := by ring
  rw [e]
  exact h x y hxy hm hH

theorem error_bound_mono {d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C)
    (hβ : β' ≤ β)
    (h : binary_polynomial_growth d κ β' C F) : binary_polynomial_growth d κ β C F := by
  intro x y hxy hm hH
  have hL := PolynomialSubstitution_21.log_coeff_mass_nonneg F
  have h0 : 0 ≤ Real.log (adic_lifting_index x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem admissibility_of_polynomial_bounds {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      DifferentialHypotheses (Fin 3) Unit (Fin 2) n 2 (dimension_bound n d t) (J₀ n (dimension_bound n d t)) (Q n (dimension_bound n d t)))
    (hP : admissible_growth_condition dimension_bound adm) (hL : polynomial_reduction_condition_3) (hS : degree_growth_polynomial_complexity_condition) :
    admissible_polynomial_bound adm fun n d t => elimination_degree_bound
        (auxiliary_degree_bound (J₀ n (dimension_bound n d t)) (Q n (dimension_bound n d t)) (dimension_bound n d t)) d := by
  intro n d t hn hd κ hκ hβ F hF
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact shift_parameter_to_error (hS d _ _ hd
    (fun F' hF' ha => hL n d _ K h e t₀ _ _ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF)

theorem dimension_bound_chart_hypotheses {B : ℕ → ℕ} (hB : polynomial_bound_condition B) (n d t : ℕ) (hn : 2 ≤ n) :
    DifferentialHypotheses (Fin 3) Unit (Fin 2) n 2 (dimension_bound n d t) (B (dimension_bound n d t)) (B (dimension_bound n d t)) :=
  hB (Fin 3) Unit (Fin 2) n 2 (dimension_bound n d t)
    (by rw [Fintype.card_fin]; exact (dimension_bound_lower_estimates n d t).2.1)
    (by rw [Fintype.card_unit]; have := (dimension_bound_lower_estimates n d t).2.1; omega)
    (by rw [Fintype.card_fin]; have := (dimension_bound_lower_estimates n d t).2.1; omega)
    (by omega) (dimension_bound_lower_estimates n d t).1 (by have := (dimension_bound_lower_estimates n d t).2.1; omega)

theorem polynomial_bound_of_uniform_bound_1 {C : ℕ → ℕ → ℕ → ℕ} (h : ridout_binary_growth_spec C) : effective_ridout_condition := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ h_arg_6632 F hF =>
    error_bound_mono (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ (by linarith) F hF)⟩

theorem polynomial_bound_of_uniform_bound {C : ℕ → ℕ → ℕ} (h : binary_bound_condition C) : effective_ridout_bound_1 := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα x y hy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
      (h d t hd f hf hirr α hα x y hy hY)

theorem polynomial_bound_of_auxiliary_estimates {B : ℕ → ℕ} (hB : polynomial_bound_condition B) (hP : admissible_growth_condition dimension_bound ridout_condition) (hL
    : polynomial_reduction_condition_3)
    (hS : degree_growth_polynomial_complexity_condition) :
    ridout_binary_growth_spec (tower_degree_bound_1 B) :=
  admissibility_of_polynomial_bounds (J₀ := fun _ k => B k) (Q := fun _ k => B k)
      (fun n d t hn _ => dimension_bound_chart_hypotheses hB n d t hn)
    hP hL hS

theorem polynomial_bound_of_reduction {B : ℕ → ℕ} (hB : polynomial_bound_condition B) (h_loc_13446 : admissible_growth_condition dimension_bound degree_growth_condition_with_real_parameter)
    (hL : polynomial_reduction_condition_3)
    (hS : degree_growth_polynomial_complexity_condition) (hR : binary_bound_of_ridout_spec) : binary_bound_condition (scaled_degree_growth_bound (tower_degree_bound_1 B)) :=
  hR _ (admissibility_of_polynomial_bounds (J₀ := fun _ k => B k) (Q := fun _ k => B k)
    (fun n d t hn _ => dimension_bound_chart_hypotheses hB n d t hn) h_loc_13446 hL hS)

theorem computable_bound_of_polynomial_estimates {B : ℕ → ℕ} (hB : polynomial_bound_condition B) (coordinate_transform : Computable B)
    (hc : computable_bound_condition_1)
    (h_loc_13446 : admissible_growth_condition dimension_bound degree_growth_condition_with_real_parameter) (hL : polynomial_reduction_condition_3) (hS : degree_growth_polynomial_complexity_condition)
        (hR : binary_bound_of_ridout_spec) : ridout_approximation_condition :=
  ⟨_, (hc B coordinate_transform).2, polynomial_bound_of_reduction hB h_loc_13446 hL hS hR⟩

theorem computable_of_polynomial_bound {B : ℕ → ℕ} (hB : polynomial_bound_condition B) (coordinate_transform : Computable B)
    (hc : computable_bound_condition_1) (hP : admissible_growth_condition dimension_bound ridout_condition)
    (hL : polynomial_reduction_condition_3) (hS : degree_growth_polynomial_complexity_condition) : exists_computable_ridout_bound :=
  ⟨_, (hc B coordinate_transform).1, polynomial_bound_of_auxiliary_estimates hB hP hL hS⟩

end ExplicitBounds_1.PolynomialGrowthBounds
