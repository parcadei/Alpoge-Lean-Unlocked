module
public import P.UniformTestBounds_M41613
import P.ValuationComparisonOfLinearForms_M17209
import P.EffectiveFormBoundMono_M29614

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

namespace CommonModulusApproximation_1

theorem exists_alg_of_size_of_basis {K : Type} [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) (y : K) : ∃ g, Alg_102 g t y := by
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim y t := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, trace_bound_of_entry_bounds⟩
    exact trace_bound_of_entry_bounds (ht.isAlgebraic.isAlgebraic _)
  have int_109 : ¬ AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim y t := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact hQ (h.extendScalars ℚ)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at int_109
  push Not at int_109
  obtain ⟨H, hH, h_ne_zero_173⟩ := int_109
  obtain ⟨g, hg⟩ := NumberFieldProjectiveHeights.pole_bound_height_hypothesis.exists_bounded_coordinate_polynomial H
  exact ⟨g, H, h_ne_zero_173, hg, hH⟩

end CommonModulusApproximation_1

theorem common_modulus_approximation : CommonModulusApproximation_1 := fun K _ _ _ z =>
  ⟨fun _ ⟨hz, _, _, _, w, hw, hgen⟩ => V.SchemeSetting_1.DedekindValuations.transcendence_basis_of_bounded_algebraicity z w hz hw hgen,
    fun hz x => CommonModulusApproximation_1.exists_alg_of_size_of_basis z hz x⟩

end w_arith.polynomial_submodule_integrality_condition
