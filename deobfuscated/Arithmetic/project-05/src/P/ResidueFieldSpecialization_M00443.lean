module
public import P.HomogeneousBinaryMap_M53531

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def ResidueFieldSpecialization : Prop :=
  (∀ δ, 2 ≤ δ → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : HomogeneousBinaryMap F δ, f.RelatedMatrixImages → f.binary_map_bound_condition B) → dedekind_number_field_condition_26

end w_arith.uniform_boundedness_of_preperiodic_points
