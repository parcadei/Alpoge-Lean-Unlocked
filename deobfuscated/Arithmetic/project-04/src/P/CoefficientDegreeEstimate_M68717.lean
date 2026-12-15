import Mathlib
import P.LogProductRatioLeMatrixBound_M49818
import P.SumMapProductsFactor_M05466
import P.PolynomialNormMulLe_M72770
import P.ExistsEmbeddingOfDvdDiscr_M95921
import P.BoundedLatticePairs_M71648
import P.StableUnderFiberExtension_M15053
import P.LargeDegreePowerBounds_M42878
import P.CubicSplittingBound_M41009
import P.PadicIsometricAction_M60442

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.DedekindPolynomial

open MvPolynomial NumberField IsDedekindDomain residue_matrix_condition_6.G residue_matrix_condition_6.E

noncomputable section

theorem coefficient_degree_estimate (δ z D1 T' : ℕ) (hδ : 1024 ≤ δ) (h_le_5012 : z ≤ 10) (h_arg_9455 : D1 ≤ δ ^ 673) (hD1 : 1 ≤ D1)
    (h_le_8506 : T' ≤ δ ^ 673) (deriv_eq_sub_base_value w : Fin 10) (c1 c2 : Fin 10 → ℕ) (hc1 : ∀ i, c1 i ≤ δ ^ 14 + 1)
    (nor_101 : ∀ i, c2 i ≤ δ ^ 62 + 1) (v : (Fin z → Fin D1) → ℤ)
    (hvb : ∀ ι, |v ι| ≤ 2 ^ ((Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10) *
      (2 * δ ^ 1534 + (Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10)))) :
    BoundedCoefficientFamily (bind₁ (triangular_coordinate_shear w c1) (bind₁ (triangular_coordinate_shear deriv_eq_sub_base_value c2) (∑ ι, v ι • monomial (definable_exists z D1 ι) (1 : ℤ))))
      (reindexed_weighted_element δ) := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  set h_loc_9043 : LocalScaleSystem := ∑ ι, v ι • monomial (definable_exists z D1 ι) (1 : ℤ) with h_loc_24208
  have hD0 : 10 * D1 ≤ δ ^ 674 := by
    calc 10 * D1 ≤ δ * δ ^ 673 := Nat.mul_le_mul (by omega) h_arg_9455
      _ = δ ^ 674 := by rw [← pow_succ']
  have h_loc_23264 : h_loc_9043.totalDegree ≤ δ ^ 674 := (linear_combination_total_degree_le z D1 v).trans hD0
  have h_loc_7735 : D1 ^ z ≤ δ ^ 6730 :=
    calc D1 ^ z ≤ D1 ^ 10 := Nat.pow_le_pow_right hD1 h_le_5012
      _ ≤ (δ ^ 673) ^ 10 := Nat.pow_le_pow_left h_arg_9455 10
      _ = δ ^ 6730 := by rw [← pow_mul]
  have h_le_634 : Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 ≤ δ ^ 8045 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h_loc_22604 : δ ^ 63 * T' ≤ δ ^ 736 := by
      calc _ ≤ δ ^ 63 * δ ^ 673 := Nat.mul_le_mul le_rfl h_le_8506
        _ = δ ^ 736 := by rw [← pow_add]
    have curve_point_vanishing_of_fiber_hypotheses : 10 * D1 + δ ^ 63 * T' + 1 ≤ δ ^ 737 := by
      have a1 : δ ^ 674 ≤ δ ^ 736 := Nat.pow_le_pow_right h1 (by norm_num)
      have a2 : 1 ≤ δ ^ 736 := Nat.one_le_pow _ _ (by omega)
      have a3 : 3 * δ ^ 736 ≤ δ ^ 737 := by
        calc 3 * δ ^ 736 ≤ δ * δ ^ 736 := Nat.mul_le_mul_right _ (by omega)
          _ = δ ^ 737 := by rw [← pow_succ']
      omega
    have integer_ring_criterion_of_saturation : 10 * T' ≤ δ ^ 674 := by
      calc 10 * T' ≤ δ * δ ^ 673 := Nat.mul_le_mul (by omega) h_le_8506
        _ = δ ^ 674 := by rw [← pow_succ']
    have curve_point_bound_of_auxiliary_bounds : 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 ≤ δ ^ 8044 := by
      calc _ ≤ δ ^ 674 * (δ ^ 737) ^ 10 := Nat.mul_le_mul integer_ring_criterion_of_saturation (Nat.pow_le_pow_left curve_point_vanishing_of_fiber_hypotheses 10)
        _ = δ ^ 8044 := by rw [← pow_mul, ← pow_add]
    exact (Nat.add_le_add h_loc_7735 curve_point_bound_of_auxiliary_bounds).trans (pow_add_pow_le_pow h2 (by norm_num) (by norm_num))
  set h_loc_22586 := Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 with h_arg_9283
  have hE : h_loc_22586 * (2 * δ ^ 1534 + h_loc_22586) ≤ δ ^ 16091 := by
    have : 2 * δ ^ 1534 + h_loc_22586 ≤ δ ^ 8046 := by
      have : 2 * δ ^ 1534 ≤ δ ^ 1535 := by
        calc 2 * δ ^ 1534 ≤ δ * δ ^ 1534 := Nat.mul_le_mul_right _ h2
          _ = δ ^ 1535 := by rw [← pow_succ']
      exact (Nat.add_le_add this h_le_634).trans (pow_add_pow_le_pow h2 (by norm_num) (by norm_num))
    calc _ ≤ δ ^ 8045 * δ ^ 8046 := Nat.mul_le_mul h_le_634 this
      _ = δ ^ 16091 := by rw [← pow_add]
  have h_loc_16412 : ∀ ι, (v ι).natAbs ≤ 2 ^ δ ^ 16091 := fun ι => by
    have h4 : (2 : ℤ) ^ (h_loc_22586 * (2 * δ ^ 1534 + h_loc_22586)) ≤ 2 ^ δ ^ 16091 :=
      pow_le_pow_right₀ (by norm_num) hE
    have h5 := (hvb ι).trans h4
    rw [← Int.natCast_natAbs] at h5
    exact_mod_cast h5
  have h_le_7964 : δ ^ 62 + 1 + 1 ≤ δ ^ 63 := by
    have : 2 ≤ δ ^ 62 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 62 + 1 + 1 ≤ δ ^ 62 + δ ^ 62 by omega).trans (pow_add_pow_le_pow h2 (by norm_num) (by norm_num))
  have h_lt_190 : δ ^ 14 + 1 + 1 ≤ δ ^ 15 := by
    have : 2 ≤ δ ^ 14 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 14 + 1 + 1 ≤ δ ^ 14 + δ ^ 14 by omega).trans (pow_add_pow_le_pow h2 (by norm_num) (by norm_num))
  have dimension_eq : coefficient_complexity h_loc_9043 ≤ 2 ^ δ ^ 16092 :=
    (complexity_digit_sum_le z D1 v _ h_loc_16412).trans (tensor_sum_mem_of_mul_left h2 (le_two_pow_of_le_pow h_loc_7735) le_rfl (by norm_num) (by norm_num))
  have dimension_eq_1 : coefficient_complexity (bind₁ (triangular_coordinate_shear deriv_eq_sub_base_value c2) h_loc_9043) ≤ 2 ^ δ ^ 16093 :=
    (complexity_coordinate_substitution_le deriv_eq_sub_base_value c2 _ nor_101 h_loc_9043).trans (tensor_sum_mem_of_mul_left h2 dimension_eq (pow_le_double_pow h1 (le_two_pow_of_le_pow h_le_7964) h_loc_23264 (show 63 + 674 ≤ 737 by norm_num))
      (by norm_num) (by norm_num))
  have h_le_3173 : (bind₁ (triangular_coordinate_shear deriv_eq_sub_base_value c2) h_loc_9043).totalDegree ≤ δ ^ 674 := by
    rw [total_degree_coordinate_substitution_1 deriv_eq_sub_base_value c2 _ nor_101]; exact h_loc_23264
  refine ⟨?_, ?_⟩
  · rw [total_degree_coordinate_substitution_1 w c1 _ hc1]
    refine h_le_3173.trans ?_
    unfold reindexed_weighted_element; exact Nat.pow_le_pow_right h1 (by norm_num)
  · refine (complexity_coordinate_substitution_le w c1 _ hc1 _).trans ((tensor_sum_mem_of_mul_left h2 dimension_eq_1 (pow_le_double_pow h1 (le_two_pow_of_le_pow h_lt_190) h_le_3173
      (show 15 + 674 ≤ 689 by norm_num)) (show 16093 < 16094 by norm_num) (by norm_num)).trans ?_)
    unfold reindexed_weighted_element; exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right h1 (by norm_num))

set_option maxHeartbeats 400000 in
theorem number_field_polynomial_estimate_38 : arithmetic_ideal_condition_1 := by
  intro F _ _ y q z δ K ξ lam mu m hK h_le_6700 hS w hw c1 hc1 c N subset_polynomial α β' hc lie_103 h_loc_1758 h_loc_11437 h_mem_1051 h_loc_13041 h_mem_1963
    h_loc_3241 h_loc_23535 h_loc_24502 h_loc_17078 h_le_4205 h_loc_13390 hbv analytic_polynomial_condition_of_special_linear noe_100 h_loc_18748
  obtain ⟨h_le_5012, hLP, h_arg_13014, h_loc_1905, h_ne_zero_1072⟩ := hS
  have hδ : 1024 ≤ δ := hK.trans h_le_6700
  have hK1 : 1 ≤ K := by omega
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  obtain ⟨h_le_8506, hsum, -, h_arg_9455⟩ := large_degree_power_bounds δ K hδ hK1 h_le_6700
  set b' := α * N.coeff 0 + β' * subset_polynomial.leadingCoeff with hb'
  have h_ne_zero_594 : b' ≠ 0 := by
    intro h; rw [h, totalDegree_zero] at analytic_polynomial_condition_of_special_linear; exact lt_irrefl _ analytic_polynomial_condition_of_special_linear
  have hz2 : 2 ≤ z := by
    by_contra hz
    have e : digit_indices (z - 1) = ∅ := by ext i; simp [digit_indices]; omega
    rw [e, Finset.subset_empty] at hbv
    have e2 := (vars_eq_empty_iff_eq_C).1 hbv
    rw [e2, totalDegree_C] at analytic_polynomial_condition_of_special_linear; exact lt_irrefl _ analytic_polynomial_condition_of_special_linear
  set deriv_eq_sub_base_value : Fin 10 := ⟨z - 2, by omega⟩ with hj2
  have h_lt_1121 : deriv_eq_sub_base_value < w := by rw [Fin.lt_def]; simp only [deriv_eq_sub_base_value]; omega
  have h_subset_130 : b'.vars ⊆ rank_preserving_evaluation_bound deriv_eq_sub_base_value := hbv.trans (by
    intro i; simp only [digit_indices, rank_preserving_evaluation_bound, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, deriv_eq_sub_base_value]; omega)
  obtain ⟨c2, h_le_605, -, -, h_arg_11378⟩ := complex_basic_locus_finite_and_descends 10 deriv_eq_sub_base_value b' h_ne_zero_594 h_subset_130 ℚ 1 0 (Or.inl one_ne_zero)
  have nor_101 : ∀ i, c2 i ≤ δ ^ 62 + 1 := fun i => (h_le_605 i).trans (by omega)
  set paired_coordinate_locus_1 : LocalScaleSystem →+* LocalScaleSystem := (bind₁ (finite_polynomial_system_estimate deriv_eq_sub_base_value c2) : LocalScaleSystem →ₐ[ℤ] LocalScaleSystem).toRingHom with hS2
  set D1 := δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1 with hD1
  set T' := K * (10 * D1) with hT'
  set μ := valuation_degree_cutoff δ with hμ
  set k := subset_polynomial.natDegree with hk'
  have hk : k ≤ δ ^ 43 := le_trans (Nat.le_add_left _ _) (h_loc_13041 k le_rfl)
  have h_loc_19122 : ∀ n, (subset_polynomial.coeff n).totalDegree ≤ δ ^ 43 := fun n => by
    by_cases hn : n ≤ k
    · exact le_trans (Nat.le_add_right _ _) (h_loc_13041 n hn)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have h_le_5226 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => total_degree_le_one_of_homogeneous _ (hLP.1 i).1
  have hbd' : ∀ p : LocalScaleSystem, (((bind₁ lam : LocalScaleSystem →ₐ[ℤ] LocalScaleSystem) : LocalScaleSystem →+* LocalScaleSystem) p).totalDegree ≤ p.totalDegree :=
    fun p => (effective_valuation_condition_holds _ _ p lam).2 h_le_5226
  have hX1 : BoundedLatticePairs (Polynomial.X * (local_scale_polynomial μ (T' + μ) c).map (bind₁ lam)) 0 (2 * μ + 5) :=
    bounded_lattice_pairs_mono (lattice_bound_of_constant_zero (bounded_lattice_pairs_mul (bounded_lattice_pairs_variable 2) (bounded_pairs_map _ hbd' (local_scale_polynomial_bound μ (T' + μ) c)))
      (Polynomial.coeff_X_mul_zero _)) le_rfl (by omega)
  have h_loc_24386 : BoundedLatticePairs (Polynomial.X * (local_scale_polynomial μ (T' + μ) c).map (bind₁ lam)) (0 + 2 * (T' + μ)) 0 :=
    bounded_lattice_pairs_mul (bounded_lattice_pairs_variable 0) (bounded_pairs_map _ hbd' (bounded_lattice_pairs_local_scale μ (T' + μ) c))
  have h_loc_12515 : BoundedLatticePairs N (δ ^ 14) 0 := fun n => by simpa using (h_loc_11437 n).2.1
  have h_loc_10256 := local_scale_coefficient_degree_bound lam μ T' c N subset_polynomial α β' 0 (2 * μ + 5) (δ ^ 62) (δ ^ 62) (δ ^ 14) (δ ^ 43)
    hX1 h_loc_24502 h_loc_17078 h_loc_12515 h_loc_19122
  have h_loc_22946 := local_scale_coefficient_degree_bound lam μ T' c N subset_polynomial α β' (0 + 2 * (T' + μ)) 0 (δ ^ 62) (δ ^ 62) (δ ^ 14) (δ ^ 43)
    h_loc_24386 h_loc_24502 h_loc_17078 h_loc_12515 h_loc_19122
  have hT := cubic_splitting_bound δ T' hδ h_le_8506

  have h_loc_18273 : δ * δ ^ 674 = δ ^ 675 := by rw [← pow_succ']
  have h_le_7677 : δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * (0 + 2 * (T' + μ)))) ≤ δ ^ 720 := by
    have e1 : k * (0 + 2 * (T' + μ)) ≤ δ ^ 718 := by
      calc _ ≤ δ ^ 43 * (δ * δ ^ 674) := Nat.mul_le_mul hk (by nlinarith)
        _ = δ ^ 718 := by rw [← pow_succ', ← pow_add]
    have a1 : δ ^ 62 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a2 : δ ^ 14 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a3 : δ ^ 43 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have le_one_sub_inv_mul : 5 * δ ^ 718 ≤ δ ^ 720 := by
      have : δ ^ 720 = δ ^ 2 * δ ^ 718 := by rw [← pow_add]
      rw [this]; exact Nat.mul_le_mul_right _ (by nlinarith)
    omega
  have h_le_3175 : ∀ i, coefficient_complexity (lam i) ≤ 2 ^ (δ ^ 2) := fun i => (hLP.1 i).2
  have h_loc_5131 := local_scale_complexity_le δ T' c hδ h_le_8506 hc lam h_le_3175 N subset_polynomial α β' h_loc_1758 (fun i => (h_loc_11437 i).2.2) hk h_mem_1963 h_le_4205 h_loc_13390
  have hN := factorial_unit_bound_le δ hδ N h_loc_1758 (fun i => (h_loc_11437 i).2.2)
  have h_le_7964 : δ ^ 62 + 1 + 1 ≤ δ ^ 63 := by
    have : 2 ≤ δ ^ 62 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 62 + 1 + 1 ≤ δ ^ 62 + δ ^ 62 by omega).trans (pow_add_pow_le_pow h2 (by norm_num) (by norm_num))
  have h_loc_10247 : ∀ p : LocalScaleSystem, (paired_coordinate_locus_1 p).totalDegree = p.totalDegree := fun p => vector_covector_operator_mem deriv_eq_sub_base_value c2 _ nor_101 p
  have h_loc_22414 : ∀ p : LocalScaleSystem, coefficient_complexity (paired_coordinate_locus_1 p) ≤ coefficient_complexity p * (δ ^ 62 + 1 + 1) ^ p.totalDegree :=
    fun p => exponential_approximation_bound deriv_eq_sub_base_value c2 _ nor_101 p
  have h_lt_1076 : ∀ j', deriv_eq_sub_base_value < j' → ∀ H : LocalScaleSystem, polynomial_variable_condition_1 j' H → polynomial_variable_condition_1 j' (paired_coordinate_locus_1 H) :=
    fun j' h H hH => variable_condition_inverse_bind deriv_eq_sub_base_value c2 _ nor_101 j' h H hH
  set base : Fin 10 → Polynomial LocalScaleSystem := fun j =>
    if j = deriv_eq_sub_base_value then local_scale_polynomial_1 lam μ T' c N subset_polynomial α β' else if j = w then N else Polynomial.C (m j) with hbase
  set Rel : Fin 10 → Polynomial LocalScaleSystem := fun j => (base j).map paired_coordinate_locus_1 with lattice_period_condition_holds
  have h_mem_2233 : ∀ j : Fin 10, z - 2 ≤ j.val → j = deriv_eq_sub_base_value ∨ j = w ∨ (z ≤ j.val ∧ j ≠ deriv_eq_sub_base_value ∧ j ≠ w) := by
    intro j hj
    by_cases a : j = deriv_eq_sub_base_value
    · exact Or.inl a
    · by_cases b : j = w
      · exact Or.inr (Or.inl b)
      · refine Or.inr (Or.inr ⟨?_, a, b⟩)
        have a' : j.val ≠ z - 2 := fun h => a (Fin.ext h)
        have b' : j.val ≠ w.val := fun h => b (Fin.ext h)
        omega
  have hb2 : base deriv_eq_sub_base_value = local_scale_polynomial_1 lam μ T' c N subset_polynomial α β' := by simp [hbase]
  have hbw : base w = N := by simp [hbase, (ne_of_lt h_lt_1121).symm]
  have hbo : ∀ j, j ≠ deriv_eq_sub_base_value → j ≠ w → base j = Polynomial.C (m j) := fun j a b => by simp [hbase, a, b]
  have h_loc_5009 : ((((T' + μ).factorial ^ k : ℕ) : ℤ)) ≠ 0 := by positivity
  have hlo_118 : (Rel deriv_eq_sub_base_value).coeff 0 = C (((T' + μ).factorial ^ k : ℕ) : ℤ) * bind₁ (finite_polynomial_system_estimate deriv_eq_sub_base_value c2) b' := by
    show (Polynomial.map paired_coordinate_locus_1 (base deriv_eq_sub_base_value)).coeff 0 = _
    rw [Polynomial.coeff_map, hb2, constant_coeff_factorial_identity, map_mul, hS2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, bind₁_C_right, b', hk']

  have h_loc_17401 : ∀ j : Fin 10, z - 2 ≤ j.val → polynomial_variable_condition_1 j ((Rel j).coeff 0) := by
    intro j hj
    rcases h_mem_2233 j hj with h | h | ⟨h_loc_6635, a, b⟩
    · rw [h, hlo_118]; exact variable_condition_const_mul deriv_eq_sub_base_value _ h_loc_5009 _ ⟨h_arg_11378, by rw [vector_covector_operator_mem deriv_eq_sub_base_value c2 _ nor_101]; exact analytic_polynomial_condition_of_special_linear⟩
    · rw [h]; show polynomial_variable_condition_1 w ((Polynomial.map paired_coordinate_locus_1 (base w)).coeff 0)
      rw [Polynomial.coeff_map, hbw]; exact h_lt_1076 w h_lt_1121 _ lie_103
    · show polynomial_variable_condition_1 j ((Polynomial.map paired_coordinate_locus_1 (base j)).coeff 0)
      rw [Polynomial.coeff_map, hbo j a b, Polynomial.coeff_C_zero]
      exact h_lt_1076 j (by rw [Fin.lt_def]; simp only [deriv_eq_sub_base_value]; omega) _ (h_loc_1905 j h_loc_6635).1
  have h_loc_23078 : δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * 0)) + (2 * μ + 5) ≤ δ ^ 63 := by
    have a1 : δ ^ 14 ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a2 : δ ^ 43 ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a3 : μ ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have le_one_sub_inv_mul : 5 ≤ δ ^ 62 := (show 5 ≤ δ by omega).trans (Nat.le_self_pow (by norm_num) δ)
    have iterate_two_pow_le_ack : 7 * δ ^ 62 ≤ δ ^ 63 := by rw [pow_succ]; nlinarith
    simp only [mul_zero, add_zero]; omega
  have exists_weighted_homogeneous_monic_relation : ∀ j : Fin 10, z - 2 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ δ ^ 63 * i := by
    intro j hj i hi
    show ((Polynomial.map paired_coordinate_locus_1 (base j)).coeff i).totalDegree ≤ _
    rw [Polynomial.coeff_map]
    rcases h_mem_2233 j hj with h | h | ⟨h_loc_6635, a, b⟩
    · rw [h, hb2, h_loc_10247]
      refine (h_loc_10256 i).trans ?_
      calc _ ≤ (δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * 0))) * i + (2 * μ + 5) * i :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hi) _
        _ = _ := by ring
        _ ≤ δ ^ 63 * i := Nat.mul_le_mul_right _ h_loc_23078
    · rw [h, hbw, h_loc_10247]
      refine (h_loc_11437 i).2.1.trans ?_
      exact (Nat.pow_le_pow_right h1 (by norm_num)).trans (Nat.le_mul_of_pos_right _ hi)
    · rw [hbo j a b, Polynomial.coeff_C, if_neg (by omega)]; simp
  have h_loc_16279 : ∀ j : Fin 10, z - 2 ≤ j.val →
      ∑ i ∈ (Rel j).support, coefficient_complexity ((Rel j).coeff i) ≤ 2 ^ (δ ^ 1534) := by
    intro j hj
    show exists_factorial_unit_bound (Polynomial.map paired_coordinate_locus_1 (base j)) ≤ _
    rcases h_mem_2233 j hj with h | h | ⟨h_loc_6635, a, b⟩
    · rw [h, hb2]
      exact (factorial_bound_coordinate_map_le deriv_eq_sub_base_value c2 _ nor_101 _ (δ ^ 720) (bounded_lattice_pairs_mono h_loc_22946 h_le_7677 le_rfl)).trans
        (tensor_sum_mem_of_mul_left h2 h_loc_5131 (pow_le_double_pow h1 (le_two_pow_of_le_pow h_le_7964) le_rfl (show 63 + 720 ≤ 783 by norm_num)) (by norm_num) (by norm_num))
    · rw [h, hbw]
      exact (factorial_bound_coordinate_map_le deriv_eq_sub_base_value c2 _ nor_101 _ (δ ^ 14) h_loc_12515).trans (double_power_bound_mono h1 (tensor_sum_mem_of_mul_left (e := 315) h2 hN
        (pow_le_double_pow h1 (le_two_pow_of_le_pow h_le_7964) le_rfl (show 63 + 14 ≤ 77 by norm_num)) (by norm_num) (by norm_num)) (by norm_num))
    · rw [hbo j a b, Polynomial.map_C]
      refine (constant_complexity_le _).trans ((h_loc_22414 (m j)).trans (double_power_bound_mono h1 (tensor_sum_mem_of_mul_left (e := 65) h2 (h_loc_1905 j h_loc_6635).2.2
        (pow_le_double_pow h1 (le_two_pow_of_le_pow h_le_7964) ((h_loc_1905 j h_loc_6635).2.1.trans (pow_one δ).symm.le) (show 63 + 1 ≤ 64 by norm_num))
        (by norm_num) (by norm_num)) (by norm_num)))

  have hρ : ∏ j ∈ selected_indices_1 (n := 10) (z - 2), ((Rel j).coeff 0).totalDegree ≤ δ ^ 86 := by
    have height_linear_forms_le : selected_indices_1 (n := 10) (z - 2) = insert deriv_eq_sub_base_value (insert w (selected_indices_1 z)) := by
      ext j; simp only [selected_indices_1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, deriv_eq_sub_base_value, Fin.ext_iff]
      omega
    have hn1 : deriv_eq_sub_base_value ∉ insert w (selected_indices_1 (n := 10) z) := by
      simp only [selected_indices_1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, deriv_eq_sub_base_value, Fin.ext_iff]; omega
    have hn2 : w ∉ selected_indices_1 (n := 10) z := by
      simp only [selected_indices_1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [height_linear_forms_le, Finset.prod_insert hn1, Finset.prod_insert hn2]
    have e1 : ((Rel deriv_eq_sub_base_value).coeff 0).totalDegree ≤ δ ^ 62 := by
      rw [hlo_118, total_degree_const_mul _ h_loc_5009, vector_covector_operator_mem deriv_eq_sub_base_value c2 _ nor_101]; exact noe_100
    have e2 : ((Rel w).coeff 0).totalDegree ≤ δ ^ 14 := by
      show ((Polynomial.map paired_coordinate_locus_1 (base w)).coeff 0).totalDegree ≤ _
      rw [Polynomial.coeff_map, hbw, h_loc_10247]; exact (h_loc_11437 0).2.1
    have hcard : (selected_indices_1 (n := 10) z).card ≤ 8 :=
      (Finset.card_le_card (fun j hj => by
        simp only [selected_indices_1, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega :
          selected_indices_1 (n := 10) z ⊆ selected_indices_1 (n := 10) 2)).trans (by decide)
    have spe_100 : ∏ j ∈ selected_indices_1 (n := 10) z, ((Rel j).coeff 0).totalDegree ≤ δ ^ 8 := by
      refine (Finset.prod_le_pow_card _ _ δ fun j hj => ?_).trans (Nat.pow_le_pow_right h1 hcard)
      have h_loc_6635 : z ≤ j.val := by simpa [selected_indices_1] using hj
      have a : j ≠ deriv_eq_sub_base_value := fun h => by rw [h] at h_loc_6635; simp only [deriv_eq_sub_base_value] at h_loc_6635; omega
      have b : j ≠ w := fun h => by rw [h] at h_loc_6635; omega
      show ((Polynomial.map paired_coordinate_locus_1 (base j)).coeff 0).totalDegree ≤ _
      rw [Polynomial.coeff_map, hbo j a b, Polynomial.coeff_C_zero, h_loc_10247]; exact (h_loc_1905 j h_loc_6635).2.1
    calc _ ≤ δ ^ 62 * (δ ^ 14 * δ ^ 8) := Nat.mul_le_mul e1 (Nat.mul_le_mul e2 spe_100)
      _ = δ ^ 84 := by rw [← pow_add, ← pow_add]
      _ ≤ δ ^ 86 := Nat.pow_le_pow_right h1 (by norm_num)
  have h_loc_18314 : T' * (∏ j ∈ selected_indices_1 (n := 10) (z - 2), ((Rel j).coeff 0).totalDegree) *
      (10 * D1 + δ ^ 63 * T' + 1) ^ (z - 2) < Fintype.card (Fin z → Fin D1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact valuation_product_estimate δ K z _ hδ hK1 h_le_6700 hz2 h_le_5012 hρ
  obtain ⟨v, height_cons_one_le_sum, hvb, matrix_pair_compatibility_1, -, -, hcong⟩ := number_field_valuation_condition_holds_21 10 (z - 2) T' (δ ^ 63) (10 * D1) (δ ^ 1534) Rel
    (Fin z → Fin D1) (fun ι => monomial (definable_exists z D1 ι) (1 : ℤ)) h_loc_17401 exists_weighted_homogeneous_monic_relation (fun ι => monomial_total_degree_le z D1 ι)
    (fun ι => (monomial_complexity_le_one_1 _).trans Nat.one_le_two_pow) h_loc_16279 h_loc_18314

  beta_reduce at hcong
  set h_loc_9043 : LocalScaleSystem := ∑ ι, v ι • monomial (definable_exists z D1 ι) (1 : ℤ) with h_loc_24208
  refine ⟨T', 10 * D1, by omega, rfl, h_le_8506, bind₁ (triangular_coordinate_shear deriv_eq_sub_base_value c2) h_loc_9043, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨h_loc_25129, h_loc_22390⟩ := Function.ne_iff.1 height_cons_one_le_sum
    have e := inverse_bind_coordinate_substitution deriv_eq_sub_base_value c2 _ nor_101 h_loc_9043
    rw [h0, map_zero] at e
    have := coeff_digit_sum z D1 h_le_5012 v h_loc_25129
    rw [← h_loc_24208, ← e, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact h_loc_22390 this.symm
  · classical
    refine (vars_bind₁ _ _).trans (Finset.biUnion_subset.2 fun i hi => (vars_coordinate_substitution_subset deriv_eq_sub_base_value c2 i).trans ?_)
    have hi' := vars_digit_sum_subset z D1 v hi
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi'
    · simp only [digit_indices, Finset.mem_filter, Finset.mem_univ, true_and, deriv_eq_sub_base_value]; omega
  · rw [total_degree_coordinate_substitution_1 deriv_eq_sub_base_value c2 _ nor_101]; exact linear_combination_total_degree_le z D1 v
  · exact coefficient_degree_estimate δ z D1 T' hδ h_le_5012 h_arg_9455 (by omega) h_le_8506 deriv_eq_sub_base_value w c1 c2 hc1 nor_101 v hvb
  · intro p hp hR
    have h_le_6385 : ∀ i, Core.finite_place_absolute_value p (ξ i) ≤ 1 := fun i => finite_abs_le_one_of_valuation_le_one p _ (hp i)
    have h_loc_22405 : ∀ i, Core.finite_place_absolute_value p ((fun i => aeval ξ (triangular_coordinate_shear deriv_eq_sub_base_value c2 i)) i) ≤ 1 :=
      fun i => finite_place_aeval_le_one_1 p ξ h_le_6385 _
    have hxa : ∀ i, Core.finite_place_absolute_value p (coordinate_combination y q i) ≤ 1 := fun i => by
      rw [← h_arg_13014 i]; exact finite_place_aeval_le_one_1 p ξ h_le_6385 _
    have ht : Core.finite_place_absolute_value p (q 0 - y 0) ≤ 1 := by rw [← aeval_local_eq_sub y q]; exact finite_place_aeval_le_one_1 p _ hxa _
    rw [aeval_bind₁]
    refine finite_place_local_scale_bound p _ h_loc_22405 _ ht T' h_loc_9043 Rel matrix_pair_compatibility_1 (selected_indices_1 (z - 2)) hcong ?_
    have exi_115 : ∀ P : Polynomial LocalScaleSystem, ((P.map paired_coordinate_locus_1).map (ev fun i => aeval ξ (triangular_coordinate_shear deriv_eq_sub_base_value c2 i))).eval
        (q 0 - y 0) = (P.map (ev ξ)).eval (q 0 - y 0) := by
      intro P; rw [Polynomial.map_map, hS2, eval_comp_bind _ ξ (finite_polynomial_system_estimate deriv_eq_sub_base_value c2) (aeval_inverse_coordinate_substitution deriv_eq_sub_base_value c2 _ nor_101 ξ)]
    intro j hj
    show Core.finite_place_absolute_value p (((Polynomial.map paired_coordinate_locus_1 (base j)).map _).eval _) ≤ _
    rw [exi_115]
    have hpos : 0 ≤ Core.finite_place_absolute_value p (q 0 - y 0) ^ T' := pow_nonneg (AbsoluteValue.nonneg _ _) _
    have hj' : z - 2 ≤ j.val := by simpa [selected_indices_1] using hj
    rcases h_mem_2233 j hj' with h | h | ⟨h_loc_6635, a, b⟩
    · rw [h, hb2]; exact hR
    · rw [h, hbw, h_loc_18748]; simpa using hpos
    · rw [hbo j a b, Polynomial.map_C, Polynomial.eval_C]
      show Core.finite_place_absolute_value p (aeval ξ (m j)) ≤ _
      rw [(h_ne_zero_1072 j h_loc_6635).1]; simpa using hpos

end
end residue_matrix_condition_6.X.DedekindPolynomial

namespace residue_matrix_condition_6.X

theorem modular_polynomial_estimate : residue_matrix_condition_6.X.arithmetic_ideal_condition_1 := residue_matrix_condition_6.X.DedekindPolynomial.number_field_polynomial_estimate_38

end residue_matrix_condition_6.X
