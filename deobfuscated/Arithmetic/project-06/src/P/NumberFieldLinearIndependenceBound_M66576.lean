module
public import P.GenusBound_M70335
public import P.CosetUniformErrorBound_M37426

@[expose] public section

noncomputable section
namespace w_arith.HeightOneArithmetic
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.polynomial_submodule_integrality_condition w_arith.LogarithmicHeights_1

def polynomial_system_condition_4 : Prop := coset_uniform_error_bound genus_degree_bound_3

def multivariate_polynomial_hypothesis_12 : Prop := uniform_error_bound_1 (fun g _ => genus_degree_bound_3 g) fun g r L _ =>
  genus_degree_bound_3 g * (L / r + (1 + Real.log (g * r)) ^ genus_degree_bound_3 g)

def number_field_linear_independence_bound_1 (g : ℕ) : ℕ := 2 ^ (3 * (g + 2) ^ 3)

def algebraic_parameter_bound : Prop := ∀ (g : ℕ) (K τ : Type) [Field K] [CharZero K] (t : τ → K) (θ : K), AlgebraicIndependent ℚ t →
  IsAlgebraic ℚ θ → Alg_102 g t θ → Exceptional_1 g fun _ : Unit => θ

def specialization_complexity_bound : Prop := ∀ (g : ℕ) (K F : Type) [Field K] [CharZero K] [Field F] (n s : ℕ) (x : Fin s → K)
  (T : Fin n → Fin s) (p : MvPolynomial (Fin s) ℤ) (y : Fin s → F), s ≤ g → gen x = ⊤ → AlgebraicIndependent ℚ (x ∘ T) →
  (∀ b, Alg_102 g (x ∘ T) (x b)) → Bounded_1 g p → aeval x p ≠ 0 → Specialises_1 x y → aeval y p = 0 →
    Exceptional_1 (tower_1 2 (10 ^ 6 * (g + 1))) (y ∘ T)

def extension_bound_for_linear_independence : Prop := exceptional_generator_arithmetic_bounds number_field_linear_independence_bound_1
def polynomial_elimination_condition_14 : Prop := ∀ G, exceptional_generator_arithmetic_bounds G → intermediate_field_height_bound_4 fun g => g * G g
def polynomial_system_and_hypothesis_reduction : Prop := number_field_extension_condition_11 → exists_integral_homogeneous_separator → regular_differential_of_divisor_condition →
  (∀ (P : Pair) (k : ℕ) (f : P.K), P.is_regular_differential 1 k f → height_pair_condition P 1 k f) → algebraic_parameter_bound → specialization_complexity_bound →
  extension_bound_for_linear_independence → (intermediate_field_height_bound_4 fun g => g * number_field_linear_independence_bound_1 g) →
    (genus_degree_height_condition → polynomial_system_condition_4) ∧ (logarithmic_bound_condition_3 → multivariate_polynomial_hypothesis_12)

end w_arith.HeightOneArithmetic
