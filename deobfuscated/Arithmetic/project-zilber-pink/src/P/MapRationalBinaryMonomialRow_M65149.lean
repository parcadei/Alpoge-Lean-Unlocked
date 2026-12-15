module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.SubmoduleValueEqLimit_M62837
public import P.BinaryMonomialAtInfinity_M69799

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis
namespace ArithmeticMeasures
namespace AdelicMeasure_9
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ}

theorem map_rational_binary_monomial_row (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.WeightedSublatticeFiltration E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    int_102.Sub.map (weighted_atlas_transform.binary_monomial_row ((0 : L), (1 : L)) (e + ∑ v, s v)) (unimodular_tuple_subspace E s (n + 1) (e + ∑ v, s v)) =
      int_102.Sub.map (weighted_atlas_transform.binary_monomial_row ((0 : L), (1 : L)) e) (unimodular_tuple_subspace E s n e) := by
  have he0 : 0 < e := by omega
  have lie_103 : 0 < e + ∑ v, s v := by omega
  have hc := GaloisPolynomials.lift_polynomial_coeff_zero_ne_zero E h₀ (s := s)
  apply le_antisymm
  · rw [← GaloisPolynomials.weighted_derivative_subspace E h₀ hW n he, int_102.Sub.ring_map_comp_compatible, int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.le_iff_pointwise]
    intro z hz
    rw [int_102.Sub.mem_sum_index_submodule_iff] at hz
    rw [int_102.Sub.mem_matrix_preimage_iff, matrix_mul_action_eq_comp_apply, GaloisPolynomials.indexed_kernel_sum_expansion, map_add, map_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
    · rw [GaloisPolynomials.binary_monomial_at_infinity lie_103, GaloisPolynomials.coefficient_matrix_mul_vec_zero _ he0 lie_103]
      refine int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨(GaloisPolynomials.lift_polynomial_2 E s).coeff 0 • (fun j => z (Sum.inl j)),
        Submodule.smul_mem _ _ hz.1, ?_⟩
      rw [map_smul, GaloisPolynomials.binary_monomial_at_infinity he0]
      funext u
      simp
    · have hy := GaloisPolynomials.step_mem_previous_subspace E hW n p ((weighted_atlas_transform.mem_coordinate_product_iff _ _).1 hz.2 p)
      have hm := Submodule.smul_mem _ ((com_125.PolynomialLinearAlgebra.indexed_sum_kernel s e (GaloisPolynomials.rational_coordinate_pair E) p).coeff 0)
        (int_102.Sub.le_iff_pointwise.1 (GaloisPolynomials.filtration_le_map_binary_monomial_row E h₀ hW n he) hy)
      rw [GaloisPolynomials.binary_monomial_at_infinity lie_103]
      convert hm using 1
      funext u
      simp [GaloisPolynomials.polynomial_vector_tuple]
  · rw [int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.le_iff_pointwise]
    intro x hx
    rw [int_102.Sub.mem_matrix_preimage_iff]
    have h1 := hx
    rw [← GaloisPolynomials.lift_matrix_tuple_subspace E s n e] at h1
    refine int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨((GaloisPolynomials.lift_polynomial_2 E s).coeff 0)⁻¹ •
        arithmeticAction_1 h.W.M.W (weighted_atlas_transform.rectangular_polynomial_matrix (GaloisPolynomials.lift_polynomial_2 E s) e (e + ∑ v, s v)) x,
      Submodule.smul_mem _ _ (int_102.Sub.mem_matrix_preimage_iff.1 h1), ?_⟩
    rw [map_smul, GaloisPolynomials.binary_monomial_at_infinity lie_103, GaloisPolynomials.binary_monomial_at_infinity he0,
      GaloisPolynomials.coefficient_matrix_mul_vec_zero _ he0 lie_103]
    funext u
    simp [smul_smul, inv_mul_cancel₀ hc]

end AdelicMeasure_9
end ArithmeticMeasures
end com_125.Field
