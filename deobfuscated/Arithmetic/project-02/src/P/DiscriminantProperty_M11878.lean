import P.ModelLiftingPrinciples_M83199
import P.CoeffMemRing_M42369
import P.ExistsHomogeneousDotProduct_M72157
import P.BivariateToIteratedRoundtrip_M87601
import P.ConeConditionOfPrimeWindows_M45088

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
open Genus_1 Genus_1.OppositeUnipotentFactorization PolynomialHomogenization_1 DifferentialIntegration.global_abs_value_bound

theorem discriminant_property_1 : discriminant_condition_11 := by
  intro hC R _ _ _ g D hg hs hD hdisc
  have hcop : (4 * g + 1).Coprime (4 * g) := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hrel : ∀ (t : Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) (u : Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)),
      ∃ F, matrix_local_bound (4 * g + 1) (4 * g) (pair_decomposition_series D t) (homogeneous_polynomial_window_estimate D u) F := fun t u =>
    (hC.specializes_to_endomorphism_polynomial.relation R (4 * g + 1) (4 * g) _ _ (by omega) (by omega) hcop (pair_series_satisfies_laurent_condition hD t)
      (homogeneous_window_laurent_condition hD u)).2.2.2 g D inferInstance hD (pair_series_mem t) (polynomial_window_mem_ring u)
  choose F hF using hrel
  have hlo_136 := IntegralMvPolynomial_1.independent_derivation_frame hC hD hg hs hdisc F hF
  rw [← RingHom.smooth_algebraMap]
  refine RingHom.Smooth.ofLocalizationSpanTarget _ _ hlo_136 ?_
  rintro ⟨_, ⟨l, rfl⟩⟩
  have eval2_smul_of_is_homogeneous := EtaleCoordinateChart.laurent_pair_polynomial_bound hC.specializes_to_endomorphism_polynomial (by omega) (by omega) hcop (pair_series_mem l.1) (polynomial_window_mem_ring l.2)
    (pair_series_satisfies_laurent_condition hD l.1) (homogeneous_window_laurent_condition hD l.2) (hF l.1 l.2) fun x hx =>
      MvPolynomialIntegrality_1.separable_extension_lemma hC.specializes_to_endomorphism_polynomial hD (by omega) (by omega) hcop (pair_series_mem l.1) (polynomial_window_mem_ring l.2)
        (pair_series_satisfies_laurent_condition hD l.1) (homogeneous_window_laurent_condition hD l.2) (hF l.1 l.2) hx
  rw [← IsScalarTower.algebraMap_eq, RingHom.smooth_algebraMap]
  exact eval2_smul_of_is_homogeneous

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
