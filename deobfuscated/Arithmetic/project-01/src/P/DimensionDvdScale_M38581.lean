import P.EightDvdMatrixDimensionBound_M33226
import P.ProjectiveTorusEmbedding_M12102

namespace NumberFieldEmbeddings_1

open NumberFieldPolynomials_2 ArithmeticAnalysis

def exponent_growth_bound (e : ℕ → ℕ) (g : ℕ) : ℕ := sequence_bound_1 e g * differential_dimension_bound g

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem dimension_dvd_scale (e : ℕ → ℕ) (g : ℕ) : differential_dimension_bound g ∣ exponent_growth_bound e g := dvd_mul_left _ _

theorem polynomial_growth_of_scale (h : degree_coefficient_bounds e C) :
    polynomial_growth_bounds_compatible (exponent_growth_bound e) fun g => uniform_degree_bound_2 e C g (exponent_growth_bound e g) := fun g =>
  have z : exponent_growth_bound e g ≠ 0 :=
    mul_ne_zero (sequence_bound_ne_zero e g) (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _))
  ⟨z, ((eight_dvd_matrix_dimension_bound g).mul_right _).mul_right _, uniform_degree_of_sequence_dvd h z (dvd_mul_right _ _)⟩

theorem computable_ring_bound (he : Computable e) : Computable (exponent_growth_bound e) := by
  have h : Computable fun g => genus_level_degree_bound g 2 := computable_genus_degree_bound.comp .id (.const 2)
  have h' : Computable differential_dimension_bound := by
    unfold differential_dimension_bound
    exact ind_102.val_166.mul (.const 2) (ind_102.val_166.counting_profile_condition_factorial (ind_102.val_166.mul (by fun_prop) h))
  unfold exponent_growth_bound
  exact ind_102.val_166.mul (computable_sequence_bound he) h'

theorem computable_finset_family (he : Computable e) (hC : Computable₂ C) {M : ℕ → ℕ} (hM : Computable M) :
    Computable₂ fun g => uniform_degree_bound_2 e C g (M g) := by
  have h₁ : Computable fun x : ℕ × ℕ => polynomial_complexity_bound_7 e x.1 := (computable_finite_sequence_bound he).comp .fst
  have h₂ : Computable fun g => cone_polynomial_complexity_bound (three_parameter_matrix_size_bound g (M g) (4 * (g + 1).factorial)) :=
    computable_polynomial_complexity.comp (computable_matrix_size_bound_1 .id hM (by fun_prop))
  exact ind_102.val_166.add (ind_102.val_166.mul (ind_102.val_166.mul h₁ (ind_102.val_166.add (h₂.comp .fst) (.const 1))) .snd)
    (ind_102.val_166.computable_list_sum_3 (ind_102.val_166.map (ind_102.val_166.exists_preimage_of_polynomial_relation h₁) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

theorem exists_polynomial_growth_multiple (h : number_field_polynomial_condition_19) :
    ∃ M C', Computable M ∧ Computable₂ C' ∧ polynomial_growth_bounds_compatible M C' ∧ ∀ g, differential_dimension_bound g ∣ M g :=
  have ⟨e, _, he, hC, h⟩ := h
  ⟨_, _, computable_ring_bound he, computable_finset_family he hC (computable_ring_bound he), polynomial_growth_of_scale h,
    dimension_dvd_scale e⟩

end NumberFieldEmbeddings_1
