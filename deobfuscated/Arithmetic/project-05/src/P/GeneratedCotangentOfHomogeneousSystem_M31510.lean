module
public import P.IntermediateFieldCondition_M54019
public import P.LeSizeParameter_M94570
import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial GeneratedCotangent_1
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

@[reducible] def HomogeneousCoefficientSystem.generated_cotangent_of_homogeneous_system (ω : HomogeneousCoefficientSystem ρ) :
    HomogeneousMatrixFamily fun _ : Unit => (1 : MvPolynomial (Fin (r + 1)) k) where
  M := ω.M
  g := ω.g
  c := ω.c
  homogeneous := ω.homogeneous
  glue _ _ _ _ _ h := absurd (h.2 ()).1 (by simp)
  exists_index_of_distinct_coordinates _ _ _ _ _ h := absurd (h.2 ()).1 (by simp)

theorem effective_coset_condition_1.generated_cotangent_of_homogeneous_system {g : ℕ} [NumberField k] {θ : k} [Fintype ι] {ω : HomogeneousCoefficientSystem ρ}
    (h : effective_coset_condition_1 g θ ρ ω) : GeneratedCotangent_1.effective_coset_condition_1 g θ _ ω.generated_cotangent_of_homogeneous_system := by
  obtain ⟨h1, h2, -, h4, h5, abv_100, -, h_loc_9582⟩ := h
  refine ⟨h1, h2, ?_, h4, h5, abv_100, fun _ => ⟨1, w_arith.V.EffectiveForm_1.bounded_of_variable_or_constant g, map_one _⟩, h_loc_9582⟩
  simp only [Fintype.card_unit]
  omega

def cubic_scaled_iterate_bound (G : ℕ → ℕ) (m : ℕ) : ℕ := 4 * (m + 1) ^ 3 * (EffectiveForm_1.iterate_bound G m + 1)

end Corollaries_1.LogCotangent_1
