module
public import P.MapPolynomialFamilyComp_M57794
public import P.MatrixRowPowerShift_M73053
public import P.InfinitePlaceLogSum_M76010
public import P.PolynomialExpressionBoundMapOfMonomial_M22454
public import P.OnePointFactorNeZero_M86677

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring

open Ari_102 com_125 com_125.Field MetricCone

namespace NumberFieldMeasure_16

open weighted_atlas_transform
open scoped Matrix

variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem homogeneous_eval_coeff_sum (l l' f : K[X]) {d e j : ℕ} (hf : f.natDegree ≤ d) (hj : j < e) :
    ∑ m : Fin (e + d), C ((f * X ^ j).coeff (m : ℕ)) * (l ^ (m : ℕ) * l' ^ (e + d - 1 - m)) =
      (∑ i : Fin (d + 1), C (f.coeff i) * (l ^ (i : ℕ) * l' ^ (d + 1 - 1 - i))) *
        (l ^ j * l' ^ (e - 1 - j)) := by
  have e1 : ∑ m : Fin (e + d), C ((f * X ^ j).coeff (m : ℕ)) * (l ^ (m : ℕ) * l' ^ (e + d - 1 - m)) =
      ∑ m ∈ Finset.range (e + d), C ((f * X ^ j).coeff m) * (l ^ m * l' ^ (e + d - 1 - m)) :=
    Fin.sum_univ_eq_sum_range (fun m => C ((f * X ^ j).coeff m) * (l ^ m * l' ^ (e + d - 1 - m))) (e + d)
  have e2 : ∑ i : Fin (d + 1), C (f.coeff i) * (l ^ (i : ℕ) * l' ^ (d + 1 - 1 - i)) =
      ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * (l ^ i * l' ^ (d + 1 - 1 - i)) :=
    Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * (l ^ i * l' ^ (d + 1 - 1 - i))) (d + 1)
  rw [e1, e2, Finset.sum_mul, ← Finset.sum_range_add_sum_Ico _ (show j ≤ e + d by omega),
    Finset.sum_eq_zero (s := Finset.range j), zero_add, Finset.sum_Ico_eq_sum_range]
  · beta_reduce
    refine (Finset.sum_subset (Finset.range_mono (show d + 1 ≤ e + d - j by omega)) ?_).symm.trans
      (Finset.sum_congr rfl fun i hi => ?_)
    · intro i _ hi
      rw [Finset.mem_range, not_lt] at hi
      rw [coeff_mul_X_pow', if_pos (by omega), show j + i - j = i by omega,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), C_0, zero_mul]
    · rw [Finset.mem_range] at hi
      rw [coeff_mul_X_pow', if_pos (by omega), show j + i - j = i by omega,
        show e + d - 1 - (j + i) = (d + 1 - 1 - i) + (e - 1 - j) by omega]
      ring
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [coeff_mul_X_pow', if_neg (by omega), C_0, zero_mul]

theorem row_substitution_eq_sum (g : Matrix (Fin 2) (Fin 2) K) {q : K[X]} {d : ℕ} (hq : q.natDegree ≤ d) (e : ℕ) :
    symmetric_power_matrix g (e + d) * rectangular_polynomial_matrix q e (e + d) =
      rectangular_polynomial_matrix (∑ i : Fin (d + 1), C (q.coeff i) * (matrix_row_polynomial g 0 ^ (i : ℕ) * matrix_row_polynomial g 1 ^ (d + 1 - 1 - i)))
        e (e + d) * symmetric_power_matrix g e := by
  have hcols : symmetric_power_matrix g e =
      PolynomialMatrixAction.exists_independent_test_columns (fun j : Fin e => matrix_row_polynomial g 0 ^ (j : ℕ) * matrix_row_polynomial g 1 ^ (e - 1 - j)) e := by
    have h1 := PolynomialMatrixAction.matrix_row_power_expansion g e e
    rwa [PolynomialMatrixAction.trunc_eq_of_coeff_vanish, PolynomialMatrixAction.coefficient_matrix_one_diag, Matrix.one_mul] at h1
  rw [hcols, PolynomialMatrixAction.matrix_mul_test_columns _ (fun j => PolynomialMatrixAction.row_product_nat_degree_lt g j)]
  ext r j
  have hcol : (symmetric_power_matrix g (e + d) * rectangular_polynomial_matrix q e (e + d)) r j =
      (symmetric_power_matrix g (e + d) *ᵥ PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients (e + d) (q * X ^ (j : ℕ))) r := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, rectangular_polynomial_matrix, PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients]
  rw [hcol, PolynomialMatrices_1.matrix_row_polynomial_expansion]
  simp only [PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients, PolynomialMatrixAction.exists_independent_test_columns]
  rw [homogeneous_eval_coeff_sum _ _ _ hq j.2]

theorem exists_unimodular_evaluation {U : ℕ → M.Sub Unit} (hU : Monotone U) {q : K[X]} (hq : q.coeff 0 ≠ 0)
    (e d : ℕ) :
    (PolynomialMatrices_2.exists_unimodular_of_eval_independent U (e + d)).exi_108 (rectangular_polynomial_matrix q e (e + d)) = PolynomialMatrices_2.exists_unimodular_of_eval_independent U e := by
  apply le_antisymm
  · rw [int_102.Sub.le_iff_pointwise]
    intro x hx
    rw [int_102.Sub.mem_matrix_preimage_iff] at hx
    have hx' := com_125.mem_product_subspace_iff.1 hx
    refine com_125.mem_product_subspace_iff.2 ?_
    have key : ∀ n : ℕ, ∀ m : Fin e, (m : ℕ) = n → (fun _ : Unit => x m) ∈ (U m).1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro m hm
        have hlt : (m : ℕ) < e + d := by omega
        have hout := hx' ⟨m, hlt⟩
        have hsum : (fun _ : Unit => arithmeticAction_1 M.W (rectangular_polynomial_matrix q e (e + d)) x ⟨m, hlt⟩) =
            ∑ i : Fin e, (q * X ^ (i : ℕ)).coeff m • (fun _ : Unit => x i) := by
          funext u
          rw [Finset.sum_apply]
          rfl
        rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hout
        have h_mem_588 : ∑ i ∈ Finset.univ.erase m, (q * X ^ (i : ℕ)).coeff m • (fun _ : Unit => x i) ∈
            (U m).1 := by
          refine Submodule.sum_mem _ fun i hi => ?_
          by_cases hi' : (i : ℕ) < m
          · exact Submodule.smul_mem _ _
              (int_102.Sub.le_iff_pointwise.1 (hU (le_of_lt hi')) (ih i (by omega) i rfl))
          · have eva_108 : (i : ℕ) ≠ m := fun h' => (Finset.ne_of_mem_erase hi) (Fin.ext h')
            rw [coeff_mul_X_pow', if_neg (by omega), zero_smul]
            exact Submodule.zero_mem _
        have hm0 : (q * X ^ (m : ℕ)).coeff m = q.coeff 0 := by
          rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self]
        have hdiff := Submodule.sub_mem _ hout h_mem_588
        rw [add_sub_cancel_right, hm0] at hdiff
        exact (Submodule.smul_mem_iff _ hq).1 hdiff
    exact fun m => key m m rfl
  · rw [← int_102.Sub.map_le_iff_le_comap_2]
    refine PolynomialMatrices_2.map_subspace_le hU fun i j hij => ?_
    show (q * X ^ (j : ℕ)).coeff i = 0
    rw [coeff_mul_X_pow', if_neg (by omega)]

theorem coordinate_monomial_sum_ne_zero {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) {f : K[X]} {d : ℕ} (hf : f.natDegree ≤ d)
    (h0 : ∑ i ∈ Finset.range (d + 1), f.coeff i * (matrix_coordinate_pair g).1 ^ i * (matrix_coordinate_pair g).2 ^ (d - i) ≠ 0) (e : ℕ) :
    (PolynomialMatrices_2.prime_ideal_extension_step g U (e + d)).exi_108 (rectangular_polynomial_matrix f e (e + d)) = PolynomialMatrices_2.prime_ideal_extension_step g U e := by
  classical
  obtain ⟨y, hy⟩ := PolynomialMatrices_1.symmetric_power_mul_vec_surjective hg (PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients (d + 1) f)
  obtain ⟨q, h_loc_14663, rfl⟩ := PolynomialMatrices_1.exists_polynomial_of_coefficients y
  have h_loc_3709 : q.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN =>
    (Polynomial.degree_lt_iff_coeff_zero q (d + 1)).1 h_loc_14663 N (by omega)
  have hfd : f.degree < ((d + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_le_of_natDegree_le hf).trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_self d))
  have tan_101 : q.coeff 0 ≠ 0 := by
    intro tan_101
    apply h0
    have hL : (binary_monomial_row (matrix_coordinate_pair g) (d + 1) *ᵥ PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients (d + 1) f) () =
        ∑ i ∈ Finset.range (d + 1), f.coeff i * (matrix_coordinate_pair g).1 ^ i * (matrix_coordinate_pair g).2 ^ (d - i) := by
      rw [Finset.sum_range]
      simp only [Matrix.mulVec, dotProduct, binary_monomial_row, PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hp : (g 0 0 * (matrix_coordinate_pair g).1 + g 0 1 * (matrix_coordinate_pair g).2, g 1 0 * (matrix_coordinate_pair g).1 + g 1 1 * (matrix_coordinate_pair g).2) =
        ((0 : K), g.det) := by
      simp only [matrix_coordinate_pair, Matrix.det_fin_two, Prod.mk.injEq]
      constructor <;> ring
    rw [← hL, hy, Matrix.mulVec_mulVec, weighted_atlas_transform.binary_monomial_row_mul_symmetric_power, hp]
    simp only [Matrix.mulVec, dotProduct, binary_monomial_row, PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients]
    rw [Fin.sum_univ_succ]
    simp [tan_101]
  have bracket_cartan_lowering : f = ∑ i : Fin (d + 1), C (q.coeff i) * (matrix_row_polynomial g 0 ^ (i : ℕ) * matrix_row_polynomial g 1 ^ (d + 1 - 1 - i)) := by
    have hy' := hy
    rw [PolynomialMatrices_1.matrix_row_polynomial_expansion] at hy'
    exact PolynomialMatrices_1.eq_of_truncated_polynomial_eq hfd (PolynomialMatrices_1.row_monomial_degree_lt g _) hy'
  have hF : ∀ n, IsUnit (symmetric_power_matrix g n).det := fun n => (det_symmetric_power_ne_zero hg n).isUnit
  have key : symmetric_power_matrix g (e + d) * rectangular_polynomial_matrix q e (e + d) = rectangular_polynomial_matrix f e (e + d) * symmetric_power_matrix g e := by
    rw [row_substitution_eq_sum g h_loc_3709 e, ← bracket_cartan_lowering]
  have commutator_of_weight_vector : (symmetric_power_matrix g (e + d))⁻¹ * rectangular_polynomial_matrix f e (e + d) = rectangular_polynomial_matrix q e (e + d) * (symmetric_power_matrix g e)⁻¹ := by
    calc (symmetric_power_matrix g (e + d))⁻¹ * rectangular_polynomial_matrix f e (e + d)
        = (symmetric_power_matrix g (e + d))⁻¹ * (rectangular_polynomial_matrix f e (e + d) * symmetric_power_matrix g e) * (symmetric_power_matrix g e)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hF e), Matrix.mul_one]
      _ = rectangular_polynomial_matrix q e (e + d) * (symmetric_power_matrix g e)⁻¹ := by
          rw [← key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hF (e + d)), Matrix.one_mul]
  simp only [PolynomialMatrices_2.prime_ideal_extension_step]
  rw [int_102.Sub.map_eq_comap_of_inverse_2 (Matrix.mul_nonsing_inv _ (hF (e + d))) (Matrix.nonsing_inv_mul _ (hF (e + d))),
    int_102.Sub.map_eq_comap_of_inverse_2 (Matrix.mul_nonsing_inv _ (hF e)) (Matrix.nonsing_inv_mul _ (hF e)),
    int_102.Sub.matrix_pullback_comp, commutator_of_weight_vector, ← int_102.Sub.matrix_pullback_comp, exists_unimodular_evaluation hU tan_101]

end NumberFieldMeasure_16

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)
variable {k : ℕ}

theorem coefficient_matrix_transition (E : h.IntegralUnimodularLifts k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e d : ℕ)
    (F : (𝓞 L)[X]) (hF : F.natDegree ≤ d) (h0 : eval_bivariate F d (weighted_atlas_transform.matrix_coordinate_pair (E.g v)) ≠ 0) :
    int_102.Sub.exi_108 (toF (weighted_atlas_transform.rectangular_polynomial_matrix F e (e + d))) (unimodular_lift_subspace E z v a (e + d)) = unimodular_lift_subspace E z v a e := by
  have hU : Monotone fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ)) := by
    intro i j hij
    apply (z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have is_unit_of_matrix_base_change : (toF (weighted_atlas_transform.rectangular_polynomial_matrix F e (e + d)) : Matrix (Fin (e + d)) (Fin e) L) =
      weighted_atlas_transform.rectangular_polynomial_matrix (F.map (algebraMap (𝓞 L) L)) e (e + d) := by
    rw [toF, weighted_atlas_transform.map_polynomial_coefficient_matrix]
  have exists_weighted_homogeneous_monic_relation : (F.map (algebraMap (𝓞 L) L)).natDegree ≤ d := Polynomial.natDegree_map_le.trans hF
  have h_loc_23187 : ∑ i ∈ Finset.range (d + 1), (F.map (algebraMap (𝓞 L) L)).coeff i *
      (weighted_atlas_transform.matrix_coordinate_pair (E.g v)).1 ^ i * (weighted_atlas_transform.matrix_coordinate_pair (E.g v)).2 ^ (d - i) ≠ 0 := by
    convert h0 using 1
    unfold eval_bivariate
    simp only [Polynomial.coeff_map]
  rw [is_unit_of_matrix_base_change]
  exact NumberFieldMeasure_16.coordinate_monomial_sum_ne_zero (E.det v) hU exists_weighted_homogeneous_monic_relation h_loc_23187 e

theorem coefficient_matrix_succ (E : h.IntegralUnimodularLifts k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) :
    int_102.Sub.exi_108 (toF (weighted_atlas_transform.rectangular_polynomial_matrix (exists_monic_annihilator_of_commute E v) e (e + 1))) (unimodular_lift_subspace E z v (a + 1) (e + 1)) = unimodular_lift_subspace E z v a e := by
  have is_unit_of_matrix_base_change : (toF (weighted_atlas_transform.rectangular_polynomial_matrix (exists_monic_annihilator_of_commute E v) e (e + 1)) : Matrix (Fin (e + 1)) (Fin e) L) =
      weighted_atlas_transform.rectangular_polynomial_matrix (weighted_atlas_transform.matrix_row_polynomial (E.g v) 0 ^ 1) e (e + 1) := by
    rw [toF, weighted_atlas_transform.map_polynomial_coefficient_matrix, pow_one, exists_monic_annihilator_of_commute, weighted_atlas_transform.PolynomialMatrices_1.matrix_row_polynomial_map, E.cast v]
  rw [is_unit_of_matrix_base_change]
  have hs := com_125.matrix_row_power_shift (M := h.W.M) (E.det v) 1
    (fun j : ℕ => (z v).step ((((a + 1 : ℤ)) : ℝ) - (j : ℝ))) e (e + 1) rfl
  have h_loc_9715 : (fun j : ℕ => (z v).step ((((a + 1 : ℤ)) : ℝ) - ((j + 1 : ℕ) : ℝ))) =
      fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ)) := by
    funext j
    congr 1
    push_cast
    ring
  beta_reduce at hs
  rw [h_loc_9715] at hs
  exact hs

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring
