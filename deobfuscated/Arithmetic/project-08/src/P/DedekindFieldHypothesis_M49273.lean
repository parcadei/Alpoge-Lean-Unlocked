module
public import P.HomogeneousBinaryMap_M53531

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def dedekind_field_hypothesis : Prop :=
  ∀ k, 13 ≤ k → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F), pair_family_condition x →
    pair_family_height x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (permuted_coordinate_product x) - pair_family_height_1 x) +
      10 * k ^ 2 * pair_family_height_1 x + C * finrank ℚ F

end w_arith.uniform_boundedness_of_preperiodic_points
