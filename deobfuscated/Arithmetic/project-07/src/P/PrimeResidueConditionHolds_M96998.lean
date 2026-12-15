module
public import P.MatrixFourierInversion_M26143
public import P.CharacterSumSpanIndicator_M89027

@[expose] public section

namespace Corollaries_1

theorem prime_residue_condition_holds_17 : matrix_fourier_inversion_and_hyperplane_sum := by
  intro p _
  exact ⟨matrix_fourier_inversion, fun ψ hψ X => character_sum_span_indicator hψ X⟩

end Corollaries_1
