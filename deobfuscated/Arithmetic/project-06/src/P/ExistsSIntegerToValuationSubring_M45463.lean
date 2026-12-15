module
public import P.IsPolynomialMap_M46160

public section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

namespace is_polynomial_map_1

section DifferentialExactness
variable {K : Type} [Field K] {d r : ℕ}

def exists_s_integer_to_valuation_subring (mem_of_pow_mem_2 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) (i : Fin d) :
    MvPolynomial (SevenIndexConstraint r × Fin d) K :=
  if j ≤ (i : ℕ) then indexed_bivariate_polynomial_1 K d r mem_of_pow_mem_2 h i else distinguished_coordinate_monomial K d r mem_of_pow_mem_2 (E ((i : ℕ) + 1)) δ i

theorem specialized_polynomial_eq_prod (mem_of_pow_mem_2 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) :
    auxiliary_coefficient_polynomial_1 K d r mem_of_pow_mem_2 E h δ j = ∏ i, exists_s_integer_to_valuation_subring (r := r) mem_of_pow_mem_2 E h δ j i := by
  unfold auxiliary_coefficient_polynomial_1 exists_s_integer_to_valuation_subring
  rw [Finset.prod_ite]
  congr 2
  ext i
  simp [not_le]

theorem auxiliary_coefficient_succ (mem_of_pow_mem_2 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) {j : ℕ}
    (hj : j < d) :
    auxiliary_coefficient_polynomial_1 K d r mem_of_pow_mem_2 E h δ j = indexed_bivariate_polynomial_1 K d r mem_of_pow_mem_2 h ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, exists_s_integer_to_valuation_subring (r := r) mem_of_pow_mem_2 E h δ j i ∧
      auxiliary_coefficient_polynomial_1 K d r mem_of_pow_mem_2 E h δ (j + 1) = distinguished_coordinate_monomial K d r mem_of_pow_mem_2 (E (j + 1)) δ ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, exists_s_integer_to_valuation_subring (r := r) mem_of_pow_mem_2 E h δ j i := by
  refine ⟨?_, ?_⟩ <;> rw [specialized_polynomial_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
  · simp [exists_s_integer_to_valuation_subring]
  · congr 1
    · simp [exists_s_integer_to_valuation_subring]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have eva_108 : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [exists_s_integer_to_valuation_subring]
      by_cases h1 : j ≤ (i : ℕ)
      · simp [h1, show j + 1 ≤ (i : ℕ) by omega]
      · simp [h1, show ¬j + 1 ≤ (i : ℕ) by omega]

theorem total_degree_mul_le_add_1 {σ : Type} {x y : MvPolynomial σ K} {m n : ℕ} (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem total_degree_const_pow_le {σ : Type} (c : K) (n : ℕ) : (C c ^ n : MvPolynomial σ K).totalDegree ≤ 0 := by
  rw [← map_pow, totalDegree_C]

theorem total_degree_indexed_coordinate_le (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (i : Fin d)
    (hh : (h i).IsHomogeneous (δ i)) : (enlarged_index_coordinate_polynomial K d r h i).totalDegree ≤ δ i := by
  have e : enlarged_index_coordinate_polynomial K d r h i = rename ![(SevenIndexConstraint.auxiliary_variable_polynomial_transform, i), (SevenIndexConstraint.exists_common_polynomial_denominator, i)] (h i) := by
    unfold enlarged_index_coordinate_polynomial
    congr 1
    exact algHom_ext fun k => by fin_cases k <;> simp
  rw [e]
  refine (totalDegree_rename_le _ _).trans ?_
  by_cases h0 : h i = 0
  · simp [h0]
  · exact (hh.totalDegree h0).le

theorem total_degree_auxiliary_le (s : Finset (Fin d)) :
    (∏ i ∈ s, (X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) : MvPolynomial (SevenIndexConstraint r × Fin d) K)).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_
  · rw [totalDegree_X]
  · simpa using Finset.card_le_univ s

theorem total_degree_shifted_coordinate_le (mem_of_pow_mem_2 : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (i : Fin d)
    (hh : (h i).IsHomogeneous (δ i)) : (indexed_bivariate_polynomial_1 K d r mem_of_pow_mem_2 h i).totalDegree ≤ mem_of_pow_mem_2 + δ i :=
  total_degree_mul_le_add_1 (totalDegree_X_pow _ _).le (total_degree_indexed_coordinate_le h δ i hh)

theorem total_degree_auxiliary_coordinate_le (mem_of_pow_mem_2 e : ℕ) (δ : Fin d → ℕ) (i : Fin d) :
    (distinguished_coordinate_monomial K d r mem_of_pow_mem_2 e δ i).totalDegree ≤ mem_of_pow_mem_2 + δ i + e * d :=
  total_degree_mul_le_add_1 (totalDegree_X_pow _ _).le
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (total_degree_auxiliary_le _)))

end DifferentialExactness

theorem mem_weight_filtration_of_degree_le {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {n : ℕ} (hf : f.totalDegree ≤ n) :
    disjoint_average_norm_dist_bounds p dep K f ∈ weight_filtration_1 p dep K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_iff_support_weight_le.2 fun b hb => ?_
  rw [mem_weighted_polynomial_subspace_iff.1 (homogeneous_transform_mem (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem degree_bound_lower_estimates (q s l m κ d r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) {j : ℕ} (hj : j < d) :
    lifting_degree_bound q s l m ≤ arithmetic_growth_bound_1 q s l m κ ∧ κ + 1 ≤ arithmetic_growth_bound_1 q s l m κ ∧
      arithmetic_growth_bound_1 q s l m κ ≤ geometric_stage_bound d q s l m κ (j + 1) ∧
      (∀ i < j, geometric_stage_bound d q s l m κ (i + 1) ≤ geometric_stage_bound d q s l m κ (j + 1)) ∧
      8 * d * geometric_stage_bound d q s l m κ (j + 1) ≤ geometric_stage_bound d q s l m κ (d + 1) ∧
      50 * d * geometric_stage_bound d q s l m κ (d + 1) ≤ theta_table_size d q r s l m κ / 2 := by
  have h_loc_9582 : 1 ≤ 8 * d := by omega
  refine ⟨by unfold arithmetic_growth_bound_1; omega, by unfold arithmetic_growth_bound_1; omega, ?_, fun i hi => ?_, ?_, ?_⟩
  · simp only [geometric_stage_bound]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos h_loc_9582)
  · simp only [geometric_stage_bound]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h_loc_9582 (by omega))
  · simp only [geometric_stage_bound]
    calc 8 * d * ((8 * d) ^ (j + 1) * arithmetic_growth_bound_1 q s l m κ) = (8 * d) ^ (j + 2) * arithmetic_growth_bound_1 q s l m κ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h_loc_9582 (by omega))
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    unfold theta_table_size
    calc 50 * d * geometric_stage_bound d q s l m κ (d + 1) * 2 = 100 * d * 1 * geometric_stage_bound d q s l m κ (d + 1) := by ring
      _ ≤ 100 * d * (q * r ^ 4) * (arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound d q s l m κ (d + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hqr) (Nat.le_add_left _ _)
      _ = _ := by ring

theorem padic_polynomial_disjointness (lattice_period_condition_holds : mapped_polynomial_mem_witt_relation_span) (h_arg_9568 : mv_polynomial_expansion) (p : ℕ) [Fact p.Prime] (d q r m k K' : ℕ)
    (hk : 1 ≤ k) (L : BlowupSequenceOpenCover p (PrimeLocalAnalysis.padic_matrix_set_transform p) d q) (i : Fin d) :
    disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) _ (scalar_coordinate_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) d r (semilinear_degree_transfer p (PrimeLocalAnalysis.padic_matrix_set_transform p) m (L.witt_triples i 2)) i) ∈
      witt_polynomial_span p (PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k (L.witt_constraint_polynomials r K') := by
  obtain ⟨is_unit_of_matrix_base_change, h_loc_16210, -⟩ := h_arg_9568 p (PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k (L.witt_constraint_polynomials r K') i
  have e : scalar_coordinate_polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p) d r (semilinear_degree_transfer p (PrimeLocalAnalysis.padic_matrix_set_transform p) m (L.witt_triples i 2)) i =
      rename (fun y => (y, i)) (map (semilinear_degree_transfer p (PrimeLocalAnalysis.padic_matrix_set_transform p) m) (L.witt_constraint_polynomials r K' i 4)) := by
    simp [scalar_coordinate_polynomial, BlowupSequenceOpenCover.witt_constraint_polynomials, rational_shadow_estimate]
  rw [e, ← h_loc_16210]
  exact is_unit_of_matrix_base_change (Submodule.mem_map_of_mem (lattice_period_condition_holds p (PrimeLocalAnalysis.padic_matrix_set_transform p) r m k (L.witt_constraint_polynomials r K' i) 4 hk))

end is_polynomial_map_1

open is_polynomial_map_1 in
theorem polynomiality : is_polynomial_map_1 := by
  intro lattice_period_condition_holds h_arg_9568 h_lt_325 q s l m κ d r k hd hq hr hk p _ hkp L h δ hh j hj
  obtain ⟨h_le_6544, h_arg_6368, h_lt_646, h_loc_24041, h_le_5658, hN⟩ := degree_bound_lower_estimates q s l m κ d r hd hq hr hj
  set i0 : Fin d := ⟨j, hj⟩
  set padic_matrix_set_transform := PrimeLocalAnalysis.padic_matrix_set_transform p
  set relation_witness_weight := lifting_degree_bound q s l m
  set E := geometric_stage_bound d q s l m κ (j + 1)
  set G' := geometric_stage_bound d q s l m κ (d + 1)
  set B := arithmetic_growth_bound_1 q s l m κ
  set N := theta_table_size d q r s l m κ / 2
  set c := semilinear_degree_transfer p padic_matrix_set_transform m (L.witt_triples i0 2)
  have hc : c ≠ 0 := ((L.valuation_algebra_map_eq_one_of_ne_zero i0 2).map (semilinear_degree_transfer p padic_matrix_set_transform m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := h_lt_325 padic_matrix_set_transform d r h δ E c i0 (hh i0).1 (hh i0).2.1 hc
  obtain ⟨h_le_4490, h_loc_18682⟩ := auxiliary_coefficient_succ (K := padic_matrix_set_transform) (r := r) relation_witness_weight (geometric_stage_bound d q s l m κ) h δ hj
  set R := ∏ i ∈ Finset.univ.erase i0, exists_s_integer_to_valuation_subring (K := padic_matrix_set_transform) (r := r) relation_witness_weight (geometric_stage_bound d q s l m κ) h δ j i
  set P := ∏ i ∈ Finset.univ.erase i0, (X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) : MvPolynomial (SevenIndexConstraint r × Fin d) padic_matrix_set_transform) with hP
  set a := (X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i0) : MvPolynomial (SevenIndexConstraint r × Fin d) padic_matrix_set_transform) with ha
  set u := (C c⁻¹ ^ E : MvPolynomial (SevenIndexConstraint r × Fin d) padic_matrix_set_transform) with hu
  have height_bound_prod : (∏ i, (X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) : MvPolynomial (SevenIndexConstraint r × Fin d) padic_matrix_set_transform)) ^ E = a ^ E * P ^ E := by
    rw [← mul_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  have hu1 : u * C c ^ E = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : auxiliary_coefficient_polynomial_1 padic_matrix_set_transform d r relation_witness_weight (geometric_stage_bound d q s l m κ) h δ (j + 1) =
      auxiliary_coefficient_polynomial_1 padic_matrix_set_transform d r relation_witness_weight (geometric_stage_bound d q s l m κ) h δ j * (u * P ^ E * Q₁) +
        (∏ i, (X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) : MvPolynomial (SevenIndexConstraint r × Fin d) padic_matrix_set_transform)) ^ E * (u * a ^ relation_witness_weight * R * Q₂) +
        scalar_coordinate_polynomial padic_matrix_set_transform d r c i0 * (u * a ^ relation_witness_weight * P ^ E * R * Q₃) := by
    rw [h_loc_18682, h_le_4490, height_bound_prod]
    simp only [distinguished_coordinate_monomial, indexed_bivariate_polynomial_1]
    rw [← hP, ← ha]
    linear_combination (u * (a ^ relation_witness_weight * P ^ E * R)) * hE - (a ^ δ i0 * (a ^ relation_witness_weight * P ^ E * R)) * hu1
  have hδ : δ i0 ≤ κ := (hh i0).2.2
  have hfac : ∀ i : Fin d, (exists_s_integer_to_valuation_subring (K := padic_matrix_set_transform) (r := r) relation_witness_weight (geometric_stage_bound d q s l m κ) h δ j i).totalDegree ≤
      2 * B + E * d := by
    intro i
    have hi := (hh i).2.2
    unfold exists_s_integer_to_valuation_subring
    split_ifs with hji
    · have := total_degree_shifted_coordinate_le (r := r) relation_witness_weight h δ i (hh i).2.1
      nlinarith
    · have e1 := total_degree_auxiliary_coordinate_le (K := padic_matrix_set_transform) (r := r) relation_witness_weight (geometric_stage_bound d q s l m κ ((i : ℕ) + 1)) δ i
      have e2 := Nat.mul_le_mul_right d (h_loc_24041 i (by omega))
      omega
  have h_loc_13445 : R.totalDegree ≤ 2 * (d * B) + d * (E * d) := by
    rw [show 2 * (d * B) + d * (E * d) = d * (2 * B + E * d) by ring]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hfac i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have h_loc_13041 : (P ^ E).totalDegree ≤ E * d :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (total_degree_auxiliary_le _))
  have haK : (a ^ relation_witness_weight).totalDegree ≤ relation_witness_weight := (totalDegree_X_pow _ _).le
  have hu0 : u.totalDegree ≤ 0 := total_degree_const_pow_le _ _
  have h_le_4777 : E ≤ G' := (Nat.le_mul_of_pos_left E (by omega)).trans h_le_5658
  have h_le_1164 : B ≤ G' := h_lt_646.trans h_le_4777
  have h_le_3797 : E * d ≤ G' :=
    ((Nat.mul_le_mul_left E (show d ≤ 8 * d by omega)).trans (le_of_eq (by ring))).trans h_le_5658
  have h_le_3399 : d * (E * d) ≤ d * G' := Nat.mul_le_mul_left d h_le_3797
  have h_loc_15222 : d * B ≤ d * G' := Nat.mul_le_mul_left d h_le_1164
  have h_le_5580 : G' ≤ d * G' := Nat.le_mul_of_pos_left _ hd
  have hN' : 50 * (d * G') ≤ N := (le_of_eq (by ring)).trans hN
  have h0 : ∀ y : SevenIndexConstraint r × Fin d, 1 ≤ polynomial_multi_index d r m y := fun _ => Nat.succ_pos m
  have hD : ∀ y : MvPolynomial (SevenIndexConstraint r × Fin d) padic_matrix_set_transform, y.totalDegree ≤ N →
      disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) _ y ∈ weight_filtration_1 p (polynomial_multi_index d r m) _ 1 (N : ℝ) := fun y hy => mem_weight_filtration_of_degree_le h0 y hy
  have val_151 : 1 ≤ k := by
    have : 1 ≤ B := by omega
    have : 1 ≤ G' := by omega
    have : 50 * d * G' ≤ theta_table_size d q r s l m κ := hN.trans (Nat.div_le_self _ _)
    have : 1 ≤ d * G' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have : 50 * d * G' = 50 * (d * G') := by ring
    omega
  rw [key, map_add, map_add]
  refine add_mem (add_mem ?_ ?_) ?_ <;> rw [map_mul] <;> refine Submodule.mul_mem_mul ?_ (hD _ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := total_degree_mul_le_add_1 (total_degree_mul_le_add_1 hu0 h_loc_13041) h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow, map_prod]
    exact Submodule.mem_span_singleton_self _
  · have := total_degree_mul_le_add_1 (total_degree_mul_le_add_1 (total_degree_mul_le_add_1 hu0 haK) h_loc_13445) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (padic_polynomial_disjointness lattice_period_condition_holds h_arg_9568 p d q r m k _ val_151 L i0))
  · have := total_degree_mul_le_add_1 (total_degree_mul_le_add_1 (total_degree_mul_le_add_1 (total_degree_mul_le_add_1 hu0 haK) h_loc_13041) h_loc_13445) h3
    omega

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
