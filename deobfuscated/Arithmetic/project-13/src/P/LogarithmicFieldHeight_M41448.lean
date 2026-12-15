import P.AdmissibleVertexLabels_M47063
import P.SmallIntegralBasis_M83699

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module translated_modular_norm

def logarithmic_field_height (F : Type) [Field F] [NumberField F] : ℝ :=
  1 + Real.log (finrank ℚ F) + log_discriminant F

def logarithmic_height_finite_place_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : Finset ι)
    (x : ι → F),
  ∃ (m : 𝓞 F) (y : ι → 𝓞 F), m ≠ 0 ∧ lie_hom_of_commutator m ≤ ∑ i ∈ s, AbcStatement_1.ht (x i) + 2 * logarithmic_field_height F ∧
    ∀ i ∈ s, (y i : F) = m * x i ∧ lie_hom_of_commutator (y i) ≤ ∑ i ∈ s, AbcStatement_1.ht (x i) + 2 * logarithmic_field_height F

def number_field_finite_sum_condition : Prop := integral_basis_linear_independence_condition → logarithmic_height_finite_place_condition

end w_arith.AllDegreesForm_1
