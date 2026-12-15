module
public import P.HomogeneousBinaryMap_M53531

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def IntegralZeroSetBounds : Prop :=
  ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousBinaryMap F δ),
    f.RelatedMatrixImages → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.projective_iterates_proportional (u i)) →
      (∀ s, pair_family_condition (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ pair_family_height (choice f u s)

def DifferentialCoordinateSystem : Prop :=
  ∀ δ, 1 ≤ δ → ∀ k e, ∃ B : ℕ, ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, binary_form_degree_condition G e →
    ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousBinaryMap F δ), ¬ f.binary_map_bound_condition B → ∃ u : Fin k → Fin 2 → F,
      (∀ i, f.projective_iterates_proportional (u i)) ∧ ∀ s, pair_family_condition (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0

end w_arith.uniform_boundedness_of_preperiodic_points
