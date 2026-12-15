import P.PolynomialAtlasHypotheses_M38138
import P.ValuationPowDegreeLeOfTotalDegreeLe_M16581

open scoped NNReal
noncomputable section
namespace w_arith.G
open Ari_102 Ari_102.number_field_zeta_condition

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def coordinate_translation {A : Type} [CommRing A] (y : ι → A) : (NormalizedWeightCoordinates dep → A) →+ (NormalizedWeightCoordinates dep → A) where
  toFun := exists_fraction_of_adjoin_eq dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [exists_fraction_of_adjoin_eq]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [exists_fraction_of_adjoin_eq, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem witt_coordinate_hom_surjective {A : Type} [CommRing A] (y : ι → A) :
    Function.Surjective (coordinate_translation (dep := dep) y) := fun v =>
  ⟨exists_fraction_of_adjoin_eq dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [coordinate_translation, exists_fraction_of_adjoin_eq]⟩

end Frames

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem generator_depth_lt (hd : ∀ l, dep l ≤ n) (β : FilteredNilpotentGenerators dep) : FilteredNilpotentGenerators.mul_mem_of_compatible_extension β < n := lt_of_lt_of_le β.2 (hd _)

end Weights

end w_arith.G
