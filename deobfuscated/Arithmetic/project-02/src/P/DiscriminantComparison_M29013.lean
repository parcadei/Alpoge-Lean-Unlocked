import P.ModelLiftingPrinciples_M83199
import P.EncardBoundedPolynomialPairsLe_M60493
import P.EqZeroOfNonpositiveCoeffVanish_M92543
import P.SumSmulEqZeroIffExistsLift_M12682
import P.LaurentCoeffConstMul_M07165

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1

open DifferentialIntegration.curve_open_pair_data.EtaleChartCoefficients

section Domain

variable {D : Type} [CommRing D] [IsDomain D]

private lemma span_coefficient_range_eq_top (hB : number_field_absolute_value_comparison_2) (hK : integral_field_extension_condition_2) {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart D} {X : Fin 3 → D⸨X⸩}
    (hP : chart_series_condition δ G X) {E : ℕ → CommonFormallyEtaleHypersurfaceChart D} (hE : laurent_chart_condition δ X E) (hD : IsField D) :
    Submodule.span D (Set.range (chart_sequence_coordinates δ E)) = ⊤ := by
  let := hD.toField
  exact DifferentialIntegration.curve_open_pair_data.MvPolynomialIntegrality.span_of_principal_parts hB hK hP hE fun c =>
    (DifferentialIntegration.curve_open_pair_data.PolynomialCoefficients_2.sum_smul_eq_zero_iff_exists_lift hB hK hP hE c).mp

end Domain

theorem discriminant_comparison : discriminant_condition_7 := by
  intro hB hK δ R _ G X hP
  refine ⟨chart_sequence_coordinates δ (fun n => refine_singular_chart hP (n + 1)), fun R' _ _ φ => ?_⟩
  have hP' := chart_series_map hB hP φ
  have hE := series_condition_map_1 hB hP φ
  simp only [← coefficient_family_map hP φ]
  exact ⟨DifferentialIntegration.curve_open_pair_data.PolynomialCoefficients_2.sum_smul_eq_zero_iff_exists_lift hB hK hP' hE,
    DifferentialIntegration.curve_open_pair_data.PolynomialInOneVariable.eq_zero_of_nonpositive_coeff_vanish hB hK hP' hE, span_coefficient_range_eq_top hB hK hP' hE⟩

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
