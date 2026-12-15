module
public import P.ThreePowDegreeThresholdSum_M50497

@[expose] public section

noncomputable section

namespace w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1

open AbcStatement_1 w_arith.uniform_boundedness_of_preperiodic_points IsDedekindDomain NumberField Real Module Height

def uniform_arithmetic_bounds_2 (E C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ), e ≤ E d n ∧ G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ t : Fin 4 → F, Function.Injective t → MvPolynomial.aeval t G ≠ 0 →
        logHeight (permuted_quartic_term t) ≤ pair_family_height_1 (five_point_configuration t) +
          1 / ((n : ℝ) + 1) * pair_family_height (five_point_configuration t) + log |(discr F : ℝ)| + (C d n : ℝ)

def dedekind_extension_hypothesis : Prop :=
  ∀ E C : ℕ → ℕ → ℕ → ℕ, ExplicitInequalities_1.arithmetic_bound_condition_5 E C → uniform_arithmetic_bounds_2 (fun d n => 4 * E 5 d n) (C 5)

end w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1
