import P.PeriodGrowthBounds_M06183
import P.SmoothMollifierCommutatorDerivBound_M82774
import P.PadicComplexValuation_M67588
import P.ContDiffAndPolynomialOfLinearGenerator_M90223

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.weight_submonoid.coordinate_degree_condition
open PolynomialMethods.K finite_scale_index.N.IntermediateFieldIntegrality_2 IntermediateField
variable {s : Sc} {i j k : ℕ} {f g : ℕ → ℕ}
def is_admissible_sequence (s : Sc) (j : ℕ) (f : ℕ → ℕ) : Prop := ∀ W, 2 ≤ W → f W ≤ W ^ s.arithmetic_function_family_of_intertwining j
def scale_growth_condition (s : Sc) (j : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, ScaleDominates s c j ∧ ∀ W, 2 ≤ W → f W ≤ W ^ c
theorem is_admissible_sequence.ex (h : is_admissible_sequence s j f) : scale_growth_condition s j f := ⟨_, ScaleDominates.arithmetic_function_family_of_intertwining, h⟩
theorem is_admissible_sequence.le (h : ∀ W, 2 ≤ W → f W ≤ W ^ k) (l : k ≤ s.arithmetic_function_family_of_intertwining j) : is_admissible_sequence s j f :=
  fun W w => (h W w).trans (Nat.pow_le_pow_right (by omega) l)
theorem is_admissible_sequence.up (h : is_admissible_sequence s i f) (l : i ≤ j) : is_admissible_sequence s j f := .le h (s.up l)
theorem is_admissible_sequence.const (h : k ≤ s.arithmetic_function_family_of_intertwining j) : is_admissible_sequence s j fun _ => k := .le (fun _ w => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left w k)) h
theorem is_admissible_sequence.analytic_at_matrix_of : is_admissible_sequence s j fun W => W := .le (fun _ _ => (pow_one _).ge) (o097893 s 1 _)
theorem is_admissible_sequence.mul (a : is_admissible_sequence s j f) (b : is_admissible_sequence s j g) : is_admissible_sequence s (j + 1) fun W => f W * g W :=
  .le (fun W w => (Nat.mul_le_mul (a W w) (b W w)).trans_eq (pow_add _ _ _).symm) (o097893 s _ _)
theorem is_admissible_sequence.add (a : is_admissible_sequence s j f) (b : is_admissible_sequence s j g) : is_admissible_sequence s (j + 1) fun W => f W + g W :=
  .le (k := s.arithmetic_function_family_of_intertwining j + 1) (fun W w => ((Nat.add_le_add (a W w) (b W w)).trans_eq (mul_two _).symm).trans (Nat.mul_le_mul_left _ w)) (o097893 s _ _)
theorem is_admissible_sequence.pow (a : is_admissible_sequence s j f) (h : k ≤ s.arithmetic_function_family_of_intertwining j) : is_admissible_sequence s (j + 1) fun W => f W ^ k :=
  .le (fun W w => (Nat.pow_le_pow_left (a W w) k).trans_eq (pow_mul _ _ _).symm) ((Nat.mul_le_mul_left _ h).trans (o097893 s _ _))

theorem killing_pairing_ne_zero : cyclotomic_lifting_and_integral_generator := fun R b => by
  obtain ⟨-, -, θ, t1, t2, e, -, fr⟩ := box_parametrization_principle.exists_bounded_conjugate_fields R {z | is_dependent_over_set R z} b fun _ h => h
  have inu_100 : IsIntegral ℚ θ := t2.tower_top
  have fd : FiniteDimensional ℚ (adjoin ℚ {z : ℂ | is_dependent_over_set R z}) := e ▸ adjoin.finiteDimensional inu_100
  have : NumberField (adjoin ℚ {z : ℂ | is_dependent_over_set R z}) := ⟨⟩
  have sd : ∀ {R D : ℕ} {z : ℂ}, is_dependent_over_set R z → R + 1 ≤ D → ∀ τ : ℂ ≃+* ℂ, ‖τ z‖ ≤ D := fun h l τ =>
    (box_parametrization_principle.arithmetic_valuation_condition_holds _ _ ((box_parametrization_principle.arithmetic_valuation_condition_holds _ _ h).2.2.2.1 τ)).1.trans (by exact_mod_cast l)
  have matrix_submodule_bound_combined : finite_scale_index.N.IntermediateFieldIntegrality_2.HeightGrowthBounds (CyclotomicBaseField R) (A 1 R + 1) θ := ⟨e.le (mem_adjoin_simple_self ℚ θ), (is_integral_nat_cast_complex_1 _).mul t2, sd t1 le_rfl⟩
  refine ⟨⟨fd, fr.1.trans (NumberFieldPolynomials_5.level_bound_mono (by decide)), (A 1 R + 1) ^ A 1 R, o097893 (coordinate_row_pairing b) (((coordinate_row_pairing b).arithmetic_function_family_of_intertwining 1 + 1) ^ (coordinate_row_pairing b).arithmetic_function_family_of_intertwining 1) 9, by positivity,
    fun z m => frobenius_semilinear_generation inu_100 (fun i l => (matrix_submodule_bound_combined.pow i).le (Nat.succ_pos _) (l.trans (e ▸ fr.1))) z (e.ge m)⟩, exists_independent_descent fun z ⟨P, p0, p1, p2, projection_eq_of_bracket_eq_zero⟩ => ?_,
    fun z h => ⟨subset_adjoin ℚ _ h, ?_, sd h (Nat.self_le_factorial _)⟩, θ, t1, t2, e⟩
  · refine ⟨((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨P, p0, projection_eq_of_bracket_eq_zero⟩).isIntegral, fun w o => ⟨P, p0, p1, p2, ?_⟩⟩
    rw [← Polynomial.aeval_map_algebraMap ℚ] at projection_eq_of_bracket_eq_zero ⊢
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ z projection_eq_of_bracket_eq_zero) o
  · rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    exact (is_integral_nat_cast_complex_1 _).mul (box_parametrization_principle.arithmetic_valuation_condition_holds _ _ h).2.2.2.2.1
end PolynomialMethods.weight_submonoid.coordinate_degree_condition
