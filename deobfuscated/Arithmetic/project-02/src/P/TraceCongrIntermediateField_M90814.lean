module
public import P.ExistsEtaleFactorization_M42218
public import P.ValuationScalarEqResTrace_M51759
public import P.ValuationAevalLePowTotalDegree_M89072

@[expose] public section

noncomputable section

open Ari_102 has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module w_arith.scalar_extension_condition_1.prime_poly_ring
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {s : WeightedBasisData} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime] {b : BranchCoordinateData s A} {x : WittCoordinatePoint p A}

omit [Fact p.Prime] in
private theorem witt_polynomial_degree_le_prime {R : Type} [CommRing R] (w : WittVector p R) :
    (FramePoleData.witt_vector_polynomial p w).natDegree ≤ p := by
  unfold FramePoleData.witt_vector_polynomial FramePoleData.compare_local_sections
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  rw [natDegree_neg]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hm' := (Finset.mem_Ioo.1 hm).2
  refine natDegree_mul_le.trans ?_
  have h1 : (((p.choose m / p : ℕ) : (R)[X]) * (X - C (w.coeff 0)) ^ m).natDegree ≤ m := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_natCast, zero_add]
    refine natDegree_pow_le.trans ?_
    have := natDegree_X_sub_C_le (w.coeff 0)
    nlinarith
  have h2 : (C (w.coeff 0) ^ (p - m)).natDegree = 0 := by rw [← C_pow, natDegree_C]
  omega

private theorem truncated_witt_eval_eq {k K : Type} [Field k] [Field K] [Algebra k K] (w : WittVector p k) (t : K) :
    eval_prime_polynomial (trunc w) t = aeval t (FramePoleData.witt_vector_polynomial p w) := by
  simp only [eval_prime_polynomial, FramePoleData.witt_vector_polynomial, FramePoleData.compare_local_sections, w_arith.scalar_extension_condition_1.compare_local_sections, prime_eval_trunc, residue_eval_trunc, map_add,
    map_neg, map_sum, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_natCast]
  congr 2
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem trace_congr_intermediate_field_3 {k K : Type} [Field k] [Field K] [Algebra k K] {M M' : IntermediateField k K}
    (e : M = M') (y : K) : algebraMap M K (Algebra.trace M K y) = algebraMap M' K (Algebra.trace M' K y) := by
  subst e
  rfl

namespace BranchCoordinateAlgebra

variable (C : BranchCoordinateAlgebra b x)

abbrev affine_line_coordinate : C.has_100.K := (b.map_abelian_variety_points x.exists_surjective_residue_map_1).coordinate_element C.has_100

def affine_coordinate_element (u : PrimeLocalAnalysis.padic_matrix_set_transform p) (i j : chart_finite_index s.σ.g) (m : ℕ) : (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯ :=
  Algebra.trace (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯ C.has_100.K
    (u • (C.exists_etale_factorization_1 i ^ m * C.exists_etale_factorization_1 j) / rat_func_derivation (PrimeLocalAnalysis.padic_matrix_set_transform p) C.has_100.ξ C.affine_line_coordinate ^ (p + 1))

variable (hb : b.IsNormalizedClassScaling)
include hb

theorem affine_line_valuation_condition : valuation_tuple_condition (PrimeLocalAnalysis.padic_matrix_set_transform p) C.affine_line_coordinate :=
  ((hb.map x.exists_surjective_residue_map_1).polynomial_coefficient_relation C.has_100).valuation_growth_of_transcendental

theorem res_trace_of_large_prime (hp : s.σ.eight_times_genus_sub_one * s.β.d < p)
    {res : PrimeLocalAnalysis.padic_matrix_set_transform p → (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯ →ₗ[PrimeLocalAnalysis.padic_matrix_set_transform p] PrimeLocalAnalysis.padic_matrix_set_transform p}
    (hres : ∀ a g, valuation_scalar_value (PrimeLocalAnalysis.padic_matrix_set_transform p) C.affine_line_coordinate (local_rational_function C.affine_line_coordinate a g) =
      res a (Algebra.trace (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯ C.has_100.K g))
    (u : PrimeLocalAnalysis.padic_matrix_set_transform p) {i j : chart_finite_index s.σ.g} {m : ℕ} (hm : i.1.1 * m + j.1.1 = p + 1) (l₀ : Fin s.β.r) :
    u * C.padic_matrix_coefficient i j m = ∑ l, res ((x (b.value_1 l)).coeff 0) (C.affine_coordinate_element u i j m *
      aeval (AdjoinSimple.gen (PrimeLocalAnalysis.padic_matrix_set_transform p) C.affine_line_coordinate)
        (FramePoleData.witt_vector_polynomial p (x (b.value_1 l)) - FramePoleData.witt_vector_polynomial p (x (b.value_1 l₀)))) := by
  classical
  have hk : polynomial_ring_condition (PrimeLocalAnalysis.padic_matrix_set_transform p) (s.σ.eight_times_genus_sub_one * s.β.d) := polynomial_condition_of_lt_char _ hp
  have factorial_smul_divided_power : s.β.d < p := by
    have h_loc_9582 : 8 ≤ s.σ.eight_times_genus_sub_one := by
      have := s.σ.two_le
      unfold ValuativeRankOneBounds.eight_times_genus_sub_one
      omega
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hp
  have hd : ((s.β.d : ℕ) : PrimeLocalAnalysis.padic_matrix_set_transform p) ≠ 0 := polynomial_condition_of_lt_char _ factorial_smul_divided_power _ s.β.d_pos le_rfl
  have hf := C.branch_coordinate_weight_bound hm
  have hW := C.point_core_condition.witt_coordinate_valuation (hb.map x.truncated_coefficient_matrix).branch hk C.family (C.fiber_of_bijective_sections ▸ hf)
  rw [branch_eq_of_base_change, C.fiber_of_bijective_sections] at hW
  have com_102 : ∀ l, PolynomialDegreeParameters.fin_indexed_coefficient (b.map_abelian_variety_points x.truncated_coefficient_matrix).branch l = trunc (x (b.value_1 l)) :=
    fun _ => rfl
  simp only [com_102, prime_eval_trunc, truncated_witt_eval_eq] at hW
  have h0 := ((hb.map x.exists_surjective_residue_map_1).polynomial_coefficient_relation C.has_100).power_span_polynomial_bound
    ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).valuation_condition_of_reconstruction C.has_100) hd hf (witt_polynomial_degree_le_prime (x (b.value_1 l₀)))
  have h_loc_5683 : ∀ l, (b.map_abelian_variety_points x.exists_surjective_residue_map_1).value_1 l = (x (b.value_1 l)).coeff 0 := fun _ => rfl
  simp only [h_loc_5683] at h0
  have trace_bound_of_entry_bounds : ∀ (g : C.has_100.K) (E : (PrimeLocalAnalysis.padic_matrix_set_transform p)[X]),
      Algebra.trace (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯ C.has_100.K (g * aeval C.affine_line_coordinate E) =
        Algebra.trace (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯ C.has_100.K g *
          aeval (AdjoinSimple.gen (PrimeLocalAnalysis.padic_matrix_set_transform p) C.affine_line_coordinate) E := by
    intro g E
    have hE : aeval C.affine_line_coordinate E = algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯ C.has_100.K
        (aeval (AdjoinSimple.gen (PrimeLocalAnalysis.padic_matrix_set_transform p) C.affine_line_coordinate) E) := by
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    rw [hE, mul_comm g, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hmt : C.affine_coordinate_element u i j m = u • Algebra.trace (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯ C.has_100.K
      (C.exists_etale_factorization_1 i ^ m * C.exists_etale_factorization_1 j / rat_func_derivation (PrimeLocalAnalysis.padic_matrix_set_transform p) C.has_100.ξ C.affine_line_coordinate ^ (p + 1)) := by
    rw [affine_coordinate_element, smul_div_assoc, LinearMap.map_smul_of_tower]
  simp only [hres, trace_bound_of_entry_bounds] at h0
  rw [padic_matrix_coefficient, hW, hmt]
  simp only [hres, trace_bound_of_entry_bounds]
  have key : ∀ l, res ((x (b.value_1 l)).coeff 0) (u • Algebra.trace (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯ C.has_100.K
      (C.exists_etale_factorization_1 i ^ m * C.exists_etale_factorization_1 j / rat_func_derivation (PrimeLocalAnalysis.padic_matrix_set_transform p) C.has_100.ξ C.affine_line_coordinate ^ (p + 1)) *
        aeval (AdjoinSimple.gen (PrimeLocalAnalysis.padic_matrix_set_transform p) C.affine_line_coordinate)
          (FramePoleData.witt_vector_polynomial p (x (b.value_1 l)) - FramePoleData.witt_vector_polynomial p (x (b.value_1 l₀)))) =
      u * res ((x (b.value_1 l)).coeff 0) (Algebra.trace (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯ C.has_100.K
        (C.exists_etale_factorization_1 i ^ m * C.exists_etale_factorization_1 j / rat_func_derivation (PrimeLocalAnalysis.padic_matrix_set_transform p) C.has_100.ξ C.affine_line_coordinate ^ (p + 1)) *
          aeval (AdjoinSimple.gen (PrimeLocalAnalysis.padic_matrix_set_transform p) C.affine_line_coordinate) (FramePoleData.witt_vector_polynomial p (x (b.value_1 l)))) -
      u * res ((x (b.value_1 l)).coeff 0) (Algebra.trace (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯ C.has_100.K
        (C.exists_etale_factorization_1 i ^ m * C.exists_etale_factorization_1 j / rat_func_derivation (PrimeLocalAnalysis.padic_matrix_set_transform p) C.has_100.ξ C.affine_line_coordinate ^ (p + 1)) *
          aeval (AdjoinSimple.gen (PrimeLocalAnalysis.padic_matrix_set_transform p) C.affine_line_coordinate) (FramePoleData.witt_vector_polynomial p (x (b.value_1 l₀)))) := by
    intro l
    simp only [map_sub, mul_sub, smul_mul_assoc, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0,
    mul_zero, sub_zero]

theorem trace_polynomial_relation (sc : dimension_indexed_polynomial_indices s.σ.g → PrimeLocalAnalysis.padic_matrix_set_transform p) {i j : chart_finite_index s.σ.g} {m : ℕ}
    (hm : i.1.1 * m + j.1.1 = p + 1) (v : polynomial_index_space (Fin s.β.r)) {Q : (PrimeLocalAnalysis.padic_matrix_set_transform p)[X]}
    (hQ : Algebra.trace (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮(b.map_abelian_variety_points x.exists_surjective_residue_map_1).normalized_coordinate_value C.has_100 (.inr v)⟯ C.has_100.K
        ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).transformed_coordinate_bound C.has_100 sc (.inr v) (.inl i) ^ m *
          (b.map_abelian_variety_points x.exists_surjective_residue_map_1).transformed_coordinate_bound C.has_100 sc (.inr v) (.inl j)) =
      aeval (AdjoinSimple.gen (PrimeLocalAnalysis.padic_matrix_set_transform p) ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).normalized_coordinate_value C.has_100 (.inr v))) Q)
    {a : Fin s.β.r → PrimeLocalAnalysis.padic_matrix_set_transform p} (ha : a = fun l => (x (b.value_1 l)).coeff 0) {T : (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯}
    (hT : T = (AdjoinSimple.gen (PrimeLocalAnalysis.padic_matrix_set_transform p) C.affine_line_coordinate - algebraMap _ _ (a v.1.2.1)) /
      algebraMap _ _ (a v.1.2.2 - a v.1.2.1)) :
    C.affine_coordinate_element (sc (.inl i) ^ m * sc (.inl j)) i j m * algebraMap _ _ (a v.1.2.2 - a v.1.2.1) ^ (p + 1) *
      aeval T (polynomial_of_indexed_coefficients (FramePoleData.cross_ratio a) v) ^ (p + 1) = aeval T Q := by
  subst ha
  beta_reduce at hT ⊢
  have hb' := hb.map x.exists_surjective_residue_map_1
  have hinj := (hb'.polynomial_coefficient_relation C.has_100).injective
  have hρ : (x (b.value_1 v.1.2.2)).coeff 0 - (x (b.value_1 v.1.2.1)).coeff 0 ≠ 0 :=
    sub_ne_zero.2 fun e => v.2.1 (hinj e).symm
  have h_loc_9004 : algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) C.has_100.K
      ((x (b.value_1 v.1.2.2)).coeff 0 - (x (b.value_1 v.1.2.1)).coeff 0) ≠ 0 :=
    (_root_.map_ne_zero _).2 hρ
  have h_loc_8788 : (b.map_abelian_variety_points x.exists_surjective_residue_map_1).normalized_coordinate_value C.has_100 (.inr v) =
      (C.affine_line_coordinate - algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) C.has_100.K ((x (b.value_1 v.1.2.1)).coeff 0)) /
        algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) C.has_100.K ((x (b.value_1 v.1.2.2)).coeff 0 - (x (b.value_1 v.1.2.1)).coeff 0) :=
    hb'.normalized_coordinate_eq_ratio C.has_100 v
  have htT : C.affine_line_coordinate = (b.map_abelian_variety_points x.exists_surjective_residue_map_1).normalized_coordinate_value C.has_100 (.inr v) *
      algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) C.has_100.K ((x (b.value_1 v.1.2.2)).coeff 0 - (x (b.value_1 v.1.2.1)).coeff 0) +
        algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) C.has_100.K ((x (b.value_1 v.1.2.1)).coeff 0) := by
    rw [h_loc_8788, div_mul_cancel₀ _ h_loc_9004, sub_add_cancel]
  have hadj : (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮(b.map_abelian_variety_points x.exists_surjective_residue_map_1).normalized_coordinate_value C.has_100 (.inr v)⟯ =
      (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯ := by
    refine le_antisymm ((adjoin_simple_le_iff).2 ?_) ((adjoin_simple_le_iff).2 ?_)
    · rw [h_loc_8788]
      exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _))
        (IntermediateField.algebraMap_mem _ _)
    · rw [htT]
      exact add_mem (mul_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _))
        (IntermediateField.algebraMap_mem _ _)
  have h_loc_10516 : algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯ C.has_100.K T =
      (b.map_abelian_variety_points x.exists_surjective_residue_map_1).normalized_coordinate_value C.has_100 (.inr v) := by
    rw [hT, map_div₀, map_sub, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, h_loc_8788]
  have h_loc_22779 : rat_func_derivation (PrimeLocalAnalysis.padic_matrix_set_transform p) C.has_100.ξ ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).normalized_coordinate_value C.has_100 (.inr v)) ≠ 0 :=
    (parameter_iff_derivation_ne_zero ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).valuation_condition_of_reconstruction C.has_100)).1 (hb'.normalized_coordinate_valuation_condition C.has_100 _)
  have h_loc_9617 : rat_func_derivation (PrimeLocalAnalysis.padic_matrix_set_transform p) C.has_100.ξ C.affine_line_coordinate =
      algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) C.has_100.K ((x (b.value_1 v.1.2.2)).coeff 0 - (x (b.value_1 v.1.2.1)).coeff 0) *
        rat_func_derivation (PrimeLocalAnalysis.padic_matrix_set_transform p) C.has_100.ξ ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).normalized_coordinate_value C.has_100 (.inr v)) := by
    conv_lhs => rw [htT]
    rw [map_add, Derivation.leibniz, Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
  have hμ : (b.map_abelian_variety_points x.exists_surjective_residue_map_1).frame_pole_value C.has_100 (.inr v) = algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯ C.has_100.K
      (aeval T (polynomial_of_indexed_coefficients (FramePoleData.cross_ratio fun l => (x (b.value_1 l)).coeff 0) v)) := by
    rw [hb'.cross_ratio_polynomial_evaluation, ← aeval_algebraMap_apply, h_loc_10516]
    rfl
  have small_range_measure_transfer := eq_div_of_mul_eq (pow_ne_zero _ h_loc_22779) (hb'.transformed_coordinate_inl_mul_den C.has_100 sc (.inr v) i)
  have general_position_polynomial_transform := eq_div_of_mul_eq (pow_ne_zero _ h_loc_22779) (hb'.transformed_coordinate_inl_mul_den C.has_100 sc (.inr v) j)
  have hK : (b.map_abelian_variety_points x.exists_surjective_residue_map_1).transformed_coordinate_bound C.has_100 sc (.inr v) (.inl i) ^ m *
      (b.map_abelian_variety_points x.exists_surjective_residue_map_1).transformed_coordinate_bound C.has_100 sc (.inr v) (.inl j) =
      ((sc (.inl i) ^ m * sc (.inl j)) • (C.exists_etale_factorization_1 i ^ m * C.exists_etale_factorization_1 j) /
        rat_func_derivation (PrimeLocalAnalysis.padic_matrix_set_transform p) C.has_100.ξ C.affine_line_coordinate ^ (p + 1)) *
      algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯ C.has_100.K
        (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯
          ((x (b.value_1 v.1.2.2)).coeff 0 - (x (b.value_1 v.1.2.1)).coeff 0) ^ (p + 1) *
          aeval T (polynomial_of_indexed_coefficients (FramePoleData.cross_ratio fun l => (x (b.value_1 l)).coeff 0) v) ^ (p + 1)) := by
    rw [map_mul, map_pow, map_pow, ← hμ, ← IsScalarTower.algebraMap_apply, h_loc_9617, small_range_measure_transfer, general_position_polynomial_transform, Algebra.smul_def, ← hm]
    simp only [div_pow, mul_pow, ← pow_mul, pow_add, map_mul, map_pow, exists_etale_factorization_1]
    field_simp
  have trace_bound_of_entry_bounds : Algebra.trace (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯ C.has_100.K
      ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).transformed_coordinate_bound C.has_100 sc (.inr v) (.inl i) ^ m *
        (b.map_abelian_variety_points x.exists_surjective_residue_map_1).transformed_coordinate_bound C.has_100 sc (.inr v) (.inl j)) =
      C.affine_coordinate_element (sc (.inl i) ^ m * sc (.inl j)) i j m *
        (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯
          ((x (b.value_1 v.1.2.2)).coeff 0 - (x (b.value_1 v.1.2.1)).coeff 0) ^ (p + 1) *
          aeval T (polynomial_of_indexed_coefficients (FramePoleData.cross_ratio fun l => (x (b.value_1 l)).coeff 0) v) ^ (p + 1)) := by
    rw [hK, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rfl
  apply (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮C.affine_line_coordinate⟯ C.has_100.K).injective
  rw [mul_assoc, ← trace_bound_of_entry_bounds, trace_congr_intermediate_field_3 hadj.symm, hQ, ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen, ← aeval_algebraMap_apply, h_loc_10516]

end BranchCoordinateAlgebra

end w_arith.scalar_extension_condition_1
