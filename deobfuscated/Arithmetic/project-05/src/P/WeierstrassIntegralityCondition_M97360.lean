module
public import P.HomogeneousBinaryMap_M53531

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def weierstrass_integrality_condition_4 : Prop :=
  ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), binary_form_degree_condition G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, pair_family_condition x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (permuted_coordinate_product x) ≤ pair_family_height_1 x + ε * pair_family_height x + log |(discr F : ℝ)| + C

def weierstrass_global_bound_1 : Prop := AbcStatement_1.chart_fiber_height_condition → weierstrass_integrality_condition_4

end w_arith.uniform_boundedness_of_preperiodic_points
