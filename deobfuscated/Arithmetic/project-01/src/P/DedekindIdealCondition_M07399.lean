module
public import P.UniformArithmeticBounds_M05453
public import P.PermutedQuarticNormLowerBound_M27219
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1

open AbcStatement_1 w_arith.uniform_boundedness_of_preperiodic_points IsDedekindDomain NumberField Real Module Height

def dedekind_ideal_condition_7 : Prop :=
  ∀ E C : ℕ → ℕ → ℕ, uniform_arithmetic_bounds_2 E C → homogeneous_nonvanishing_transfer → elliptic_point_field_discriminant_control → dedekind_arithmetic_condition_62 →
    five_point_pair_height_and_place_bounds 50400 → quartic_log_height_radical_inequality 9 → weighted_discriminant_bound_off_hypersurface (diagonal_exponent_bound E) (three_pow_degree_threshold_sum C)

def dedekind_prime_condition_41 : Prop :=
  ∀ E C : ℕ → ℕ, weighted_discriminant_bound_off_hypersurface E C →
    height_exponent_condition (fun m => E (2 * m + 1)) (fun m => 923521 * C (2 * m + 1) ^ 2)

def dedekind_valuation_condition_15 : Prop := ∀ E C : ℕ → ℕ, weighted_discriminant_bound_off_hypersurface E C → lang_silverman_condition

def dedekind_height_condition_27 : Prop := ∀ E C : ℕ → ℕ, height_exponent_condition E C → lang_silverman_condition_1

def dedekind_uniform_bound_1 : Prop :=
  ∀ E C : ℕ → ℕ → ℕ → ℕ, Computable (fun p : ℕ × ℕ × ℕ => E p.1 p.2.1 p.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) →
      Computable (specialized_exponent_bound E) ∧ Computable (specialized_constant_bound C) ∧
        Computable (extension_bound_of_ternary_estimate E) ∧ Computable (conductor_bound_of_ternary_estimate C)

end w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1
