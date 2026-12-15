module
public import P.DerivationExpansionComparison_M85044
public import P.ReductionFiltrationLe_M48255
public import P.BoundAfterSpecialization_M96062
public import P.GeneratedSublatticeWeightedProduct_M32847
public import P.UnimodularTupleEstimate_M26796
public import P.GeneratedSublatticeOfLifts_M68689
public import P.MatrixNormScalingSmul_M79814
public import P.ExistsBoundAfterMatrixMap_M80787
public import P.OnePointFactorNeZero_M86677
public import P.ExistsFiniteFiberOffExceptionalSet_M49581
public import P.IsUnitOfSpecializedBlockMatrix_M20613
public import P.ArithmeticCompatibilityOfThreeComparis_M54693

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field.AdelicMeasure_6.GaloisMeasure_2.GaloisIntegration
open Ari_102 MetricCone Had_100

namespace GaloisMeasure_6

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

def matrix_family_polynomial {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) : (𝓞 L)[X] :=
  ∏ v, weighted_atlas_transform.matrix_row_polynomial (exists_factorial_unit_threshold_of_std v) 0 ^ (2 * R v)

theorem map_matrix_row_polynomial_zero {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) :
    (weighted_atlas_transform.matrix_row_polynomial g 0).map φ = weighted_atlas_transform.matrix_row_polynomial (g.map φ) 0 := by
  simp [weighted_atlas_transform.matrix_row_polynomial, Matrix.map_apply]

theorem unimodular_coefficient_matrix_bound {k : ℕ} (E : h.IntegralUnimodularLifts k) (e e' : ℕ) :
    weighted_atlas_transform.rectangular_polynomial_matrix E.composite_factor_eq_mul e e' = toF (weighted_atlas_transform.rectangular_polynomial_matrix (matrix_family_polynomial E.exists_factorial_unit_threshold_of_std E.R) e e') := by
  show _ = (weighted_atlas_transform.rectangular_polynomial_matrix (matrix_family_polynomial E.exists_factorial_unit_threshold_of_std E.R) e e').map (algebraMap (𝓞 L) L)
  rw [weighted_atlas_transform.map_polynomial_coefficient_matrix]
  congr 1
  simp only [weighted_atlas_transform.Data_1.composite_factor_eq_mul, matrix_family_polynomial, Polynomial.map_prod, Polynomial.map_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [E.cast v, map_matrix_row_polynomial_zero]

theorem coefficient_matrix_composite {k : ℕ} (E : h.IntegralUnimodularLifts k) (q : PadicComplexValuation L) (E' : weighted_atlas_transform.Data_1 (h.A.res q.1.P).M k)
    (hE : E.IsValuationRingSpecialization q E') (e e' : ℕ) :
    (weighted_atlas_transform.rectangular_polynomial_matrix (matrix_family_polynomial E.exists_factorial_unit_threshold_of_std E.R) e e').map q.1.ι = weighted_atlas_transform.rectangular_polynomial_matrix E'.composite_factor_eq_mul e e' := by
  obtain ⟨hg, -, hR⟩ := hE
  rw [weighted_atlas_transform.map_polynomial_coefficient_matrix]
  congr 1
  simp only [weighted_atlas_transform.Data_1.composite_factor_eq_mul, matrix_family_polynomial, Polynomial.map_prod, Polynomial.map_pow, hR]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hg v, map_matrix_row_polynomial_zero]

theorem integer_matrix_to_field_1 {κ κ' : Type} (t : Matrix κ' κ ℤ) :
    (toF (toPol_101 t : Matrix κ' κ (𝓞 L)) : Matrix κ' κ L) = cast_int_matrix L t := by
  ext i j
  simp [toF, toPol_101, cast_int_matrix]

theorem integer_matrix_to_residue {P : Nat.Primes} (ι : 𝓞 L →+* prime_field_alg_closure P) {κ κ' : Type} (t : Matrix κ' κ ℤ) :
    (toPol_101 t : Matrix κ' κ (𝓞 L)).map ι = cast_int_matrix (prime_field_alg_closure P) t := by
  ext i j
  simp [toPol_101, cast_int_matrix]

theorem coordinate_product_filtration_le {k : ℕ} (E : h.IntegralUnimodularLifts k) (q : PadicComplexValuation L) (E' : weighted_atlas_transform.Data_1 (h.A.res q.1.P).M k)
    (hE : E.IsValuationRingSpecialization q E') (e : ℕ) (J : Type) [Fintype J] [DecidableEq J] :
    (h.res q).red (int_102.Sub.wei_100 fun _ : J => E.map_111 e) ≤ int_102.Sub.wei_100 fun _ : J => E'.map_111 e := by
  rw [int_102.Sub.coordinate_product_eq_inf, int_102.Sub.coordinate_product_eq_inf]
  refine Finset.le_inf fun j _ => ?_
  have h1 : (h.res q).red (Finset.univ.inf fun j : J => (E.map_111 e).exi_108 (complexity_select_option L fun i : Fin e => (i, j))) ≤
      (h.res q).red ((E.map_111 e).exi_108 (complexity_select_option L fun i : Fin e => (i, j))) :=
    (h.res q).red.monotone (Finset.inf_le (Finset.mem_univ j))
  have h2 : (complexity_select_option L fun i : Fin e => (i, j)) = toF (complexity_select_option (𝓞 L) fun i : Fin e => (i, j)) := by
    rw [toF, modular_condition_map]
  rw [h2] at h1
  refine h1.trans (((h.res q).bound_after_specialization _ _).trans ?_)
  rw [modular_condition_map]
  exact int_102.Sub.monotone_setoid_comap _ (h.reduction_filtration_le E q E' hE e)

theorem generated_sublattice_of_weight_parity {k : ℕ} (E : h.IntegralUnimodularLifts k) (e : ℕ) : h.W.GeneratedSublattice (E.map_111 e) := by
  unfold weighted_atlas_transform.Data_1.map_111
  exact weighted_atlas_transform.PolynomialMatrices_2.generated_sublattice_finset_inf fun v =>
    int_102.GeneratedSublattice.map _ (weighted_atlas_transform.PolynomialMatrixFamilies.generated_sublattice_product fun _ => (E.fin v).2 _)

theorem matrix_norm_scaling_bound {k : ℕ} (E : h.IntegralUnimodularLifts k) (e : ℕ) (he : e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons) (q : PadicComplexValuation L)
    (E' : weighted_atlas_transform.Data_1 (h.A.res q.1.P).M k) (hE : E.IsValuationRingSpecialization q E')
    (hfin : (h.eval_sum_elim_eq_algebra_map_mul q).local_component_lifting (toPol_101 (PrimeMatrixEstimates.matrix_norm_scaling_smul e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) : Matrix _ _ (𝓞 L))
      (int_102.Sub.wei_100 fun _ : Fin (e + 2 * E.arithmetic_compatibility_of_three_comparisons - e + 1) => E.map_111 e) ≠ ∞) :
    Con_101.rel ((h.res q).red (E.map_product_le_add_degree_1 e e)) (E'.map_product_le_add_degree_1 e e) ≤
      ((h.eval_sum_elim_eq_algebra_map_mul q).local_component_lifting (toPol_101 (PrimeMatrixEstimates.matrix_norm_scaling_smul e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) : Matrix _ _ (𝓞 L))
        (int_102.Sub.wei_100 fun _ : Fin (e + 2 * E.arithmetic_compatibility_of_three_comparisons - e + 1) => E.map_111 e)).toReal := by
  have h_loc_4634 : E'.arithmetic_compatibility_of_three_comparisons = E.arithmetic_compatibility_of_three_comparisons := by
    show ∑ v, E'.R v = ∑ v, E.R v
    rw [hE.2.2]
  have hm : min e (2 * E.arithmetic_compatibility_of_three_comparisons + 1) = e := by omega
  have hF : E.map_product_le_add_degree_1 e e = (E.map_product_le_add_degree e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)).exi_108 (weighted_atlas_transform.rectangular_polynomial_matrix E.composite_factor_eq_mul e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) := by
    unfold weighted_atlas_transform.Data_1.map_product_le_add_degree_1
    rw [hm]
  have hF' : E'.map_product_le_add_degree_1 e e = (E'.map_product_le_add_degree e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)).exi_108 (weighted_atlas_transform.rectangular_polynomial_matrix E'.composite_factor_eq_mul e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) := by
    unfold weighted_atlas_transform.Data_1.map_product_le_add_degree_1
    rw [h_loc_4634, hm]
  have blo_104 : E.map_product_le_add_degree e (e + 2 * E.arithmetic_compatibility_of_three_comparisons) = (int_102.Sub.wei_100 fun _ : Fin (e + 2 * E.arithmetic_compatibility_of_three_comparisons - e + 1) => E.map_111 e).map
      (toF (toPol_101 (PrimeMatrixEstimates.matrix_norm_scaling_smul e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) : Matrix _ _ (𝓞 L))) := by
    rw [PrimeMatrixEstimates.product_filtration_eq_matrix_map, integer_matrix_to_field_1]
  have s1 : (h.res q).red (E.map_product_le_add_degree_1 e e) ≤
      ((h.res q).red (E.map_product_le_add_degree e (e + 2 * E.arithmetic_compatibility_of_three_comparisons))).exi_108 (weighted_atlas_transform.rectangular_polynomial_matrix E'.composite_factor_eq_mul e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) := by
    rw [hF, unimodular_coefficient_matrix_bound, ← coefficient_matrix_composite h E q E' hE]
    exact (h.res q).bound_after_specialization _ _
  have s2 : Con_101.rel ((h.res q).red (E.map_product_le_add_degree_1 e e)) (E'.map_product_le_add_degree_1 e e) ≤
      Con_101.rel ((h.res q).red (E.map_product_le_add_degree e (e + 2 * E.arithmetic_compatibility_of_three_comparisons))) (E'.map_product_le_add_degree e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) := by
    rw [hF']
    refine (Con_101.rel_monotone_left s1 _).trans ?_
    have := RelativeSubmoduleMeasure.rel_comap_le _ (weighted_atlas_transform.rectangular_polynomial_matrix E'.composite_factor_eq_mul e (e + 2 * E.arithmetic_compatibility_of_three_comparisons))
      ((h.res q).red (E.map_product_le_add_degree e (e + 2 * E.arithmetic_compatibility_of_three_comparisons))) (E'.map_product_le_add_degree e (e + 2 * E.arithmetic_compatibility_of_three_comparisons))
    rw [← Fin_101.rel_to_real_eq_sub, ← Fin_101.rel_to_real_eq_sub]
    exact ENNReal.toReal_mono (Fin_101.rel_ne_top_of_generic_fiberwise _ _) this
  have mul_vec_eq_zero_of_det_ne_zero : ((h.res q).red (int_102.Sub.wei_100 fun _ : Fin (e + 2 * E.arithmetic_compatibility_of_three_comparisons - e + 1) => E.map_111 e)).map
      ((toPol_101 (PrimeMatrixEstimates.matrix_norm_scaling_smul e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) : Matrix _ _ (𝓞 L)).map q.1.ι) ≤ E'.map_product_le_add_degree e (e + 2 * E.arithmetic_compatibility_of_three_comparisons) := by
    rw [PrimeMatrixEstimates.product_filtration_eq_matrix_map, integer_matrix_to_residue]
    exact int_102.Sub.map_monomial_1 _ (coordinate_product_filtration_le h E q E' hE e _)
  have determinant_product_equations_of_pos := (h.res q).integral_matrix_action (toPol_101 (PrimeMatrixEstimates.matrix_norm_scaling_smul e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) : Matrix _ _ (𝓞 L))
    (int_102.Sub.wei_100 fun _ : Fin (e + 2 * E.arithmetic_compatibility_of_three_comparisons - e + 1) => E.map_111 e)
  refine s2.trans ((Con_101.rel_antitone_right_1 _ mul_vec_eq_zero_of_det_ne_zero).trans ?_)
  rw [← Fin_101.rel_to_real_eq_sub, blo_104]
  exact ENNReal.toReal_mono hfin determinant_product_equations_of_pos

end GaloisMeasure_6

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

open GaloisMeasure_6 in
theorem exists_uniform_place_bound_1 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons →
    ∃ g : PadicComplexValuation L → ℝ, (∀ q, 0 ≤ g q) ∧ (∀ s : Finset (PadicComplexValuation L), ∑ q ∈ s, g q * h.log_place_weight q ≤ unimodular_lift_bound_3 h c E 1) ∧
      ∀ (q : PadicComplexValuation L) (E' : weighted_atlas_transform.Data_1 (h.A.res q.1.P).M k), E.IsValuationRingSpecialization q E' →
        Con_101.rel ((h.res q).red (E.map_product_le_add_degree_1 e e)) (E'.map_product_le_add_degree_1 e e) ≤ g q := by
  obtain ⟨c, hc, wed_100⟩ := coordinate_product_estimate h
  refine ⟨c, hc, fun {k} E e he1 intertwine_transformed_operator => ?_⟩
  have hX : h.W.GeneratedSublattice (int_102.Sub.wei_100 fun _ : Fin (e + 2 * E.arithmetic_compatibility_of_three_comparisons - e + 1) => E.map_111 e) :=
    generated_sublattice_weighted_product_1 h _ fun _ => generated_sublattice_of_weight_parity h E e
  obtain ⟨hfin, hsum⟩ := unimodular_tuple_estimate h (toPol_101 (PrimeMatrixEstimates.matrix_norm_scaling_smul e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) : Matrix _ _ (𝓞 L)) _ hX
  exact ⟨fun q => _, fun q => ENNReal.toReal_nonneg, fun s => (hsum s).trans (wed_100 E e he1 intertwine_transformed_operator),
    fun q E' hE => matrix_norm_scaling_bound h E e intertwine_transformed_operator q E' hE (hfin q)⟩

end com_125.Field.AdelicMeasure_6.GaloisMeasure_2.GaloisIntegration
