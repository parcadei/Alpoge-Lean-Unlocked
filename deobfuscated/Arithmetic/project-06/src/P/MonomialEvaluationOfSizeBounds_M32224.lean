import P.WittMonomialEvaluationCondition_M04705
import P.WittConditionUniversalPolynomial_M62585
import P.SummandDegreeLeSucc_M26569

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

open w_arith.AllDegreesForm_1.DifferentialHypotheses.monomial_evaluation_condition in
theorem monomial_evaluation_of_size_bounds [Pol_100] : monomial_evaluation_condition := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ i B A ana_102 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (CompatibleLevelOperators ι κ Unit s)) l, 0 ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T l := fun T l => by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> norm_num
  rw [← eval_witt_lift_monomial (s := s) p ρ B, sum_map_products_factor _ _ A (fun a => period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (tagged_indices κ)) a)]
  set G := ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (polynomial_atlas_witt_coordinate_lift_1 κ n p) (monomial B 1) with hG
  set σ := ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (binary_index_degree κ n) (tagged_witt_lift (n := n) s p ρ) with hσ
  set y := witt_operator_eval (s := s) (k := k) n z ρ pl with hy
  have exists_weighted_homogeneous_monic_relation : ∀ a ∈ G.support, finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset (Bool × κ))) a = finrank_adjoin_le_card_of_galois_labels p 1 B := fun a ha => by
    have e1 : finrank_adjoin_le_card_of_galois_labels p (1 : κ → ℝ) B = finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    rw [e1, adjoint_weight_eq_scaled_weight (p := p) (dep := binary_index_degree κ n) (n := n) (fun _ => le_rfl) _ a,
      adjoint_weight_eq_scaled_weight (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, weight_of_mem_witt_support p B a ha]
  have h_loc_22810 : ∀ S : Finset (Mat_100 (binary_index_degree κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ uniform_projective_property p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := eval_tagged_witt_lift_of_pos (s := s) p hn hk ρ hρ a
      rw [exists_weighted_homogeneous_monic_relation a (hS ha)] at h1
      have h2 := mul_mem_weight_filtration_add_2 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_weighted_submodule_iff_support.2 fun b hb => (mem_iff_support_weight_le.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (tagged_indices κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        weight_filtration_submodule (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (y (.inl ()))
          (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (compatible_level_operator_set (ι := ι) (φ := Unit) (s := s) κ)) (period_point_functional k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, zero_lift_eq_weighted_space]
    refine Submodule.sum_mem _ fun a ha => ?_
    have polynomial_differentiation := (Finset.mem_filter.1 ha).2
    have h1 := eval_tagged_witt_lift (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ weighted_polynomial_space p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (compatible_level_operator_set (ι := ι) (φ := Unit) (s := s) κ)) (period_point_functional k s * N) :=
      mem_weight_submodule_iff.2 fun b hb => polynomial_differentiation.trans_le (mem_filtration_iff_support.1 h1 b hb)
    have h3 := mul_mem_weighted_polynomial_space h2 (mem_filtration_iff_support.2 fun b _ => degree_nonneg_of_effective (hω _) b : A ∈ weighted_polynomial_submodule_1 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have h_lt_654 : ∀ g : ι → Fin (derivation_pairing ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (tagged_indices κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        weight_filtration_submodule (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (y (.inr (.inr (i, g))))
          (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family (ι := ι) (φ := Unit) κ i)) (2 * period_point_functional k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨harnack_imaginary_part, polynomial_differentiation⟩ := Finset.mem_filter.1 ha
    have hsplit : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset (Bool × κ))) a =
        finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (tagged_indices κ)) a + finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (tagged_variable_set κ)) a := by
      rw [← weight_add_1]; congr 1; funext eval_eq_zero_of_aeval_eq_zero_of_indep
      rcases eval_eq_zero_of_aeval_eq_zero_of_indep with ⟨b, c⟩; cases b <;> simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, tagged_indices, tagged_variable_set]
    have hE : 2 * period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (tagged_variable_set κ)) a := by
      have := exists_weighted_homogeneous_monic_relation a harnack_imaginary_part; push Not at polynomial_differentiation; linarith
    have h1 := witt_summand_degree_bound (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ weight_filtration_submodule (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (y (.inr (.inr (i, g))))
        (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family (ι := ι) (φ := Unit) κ i)) (2 * period_point_functional k s * N) :=
      Submodule.mem_comap.2 (mem_weight_submodule_iff.2 fun b hb => hE.trans_le (mem_filtration_iff_support.1 h1 b hb))
    have h3 := mul_mem_weight_filtration_of_left_mem (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold lattice_polynomial_condition
  refine ⟨add_mem (h_loc_22810 _ (Finset.filter_subset _ _)) (h_loc_22810 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ dual_lattice_submodule_1 p (summand_degree ι κ Unit n s) N y (map_111 κ n i) ⊔ dual_lattice_submodule_1 p (summand_degree ι κ Unit n s) N y (level_operator_lattice_pairs κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, h_loc_22810 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, h_loc_22810 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold map_111
  refine lattice_pair_list_bound p _ N y _ _ (h_lt_654 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_lt_654 _

open Ari_102.Pri_101.PolynomialElimination_2.Alg_101 (meb_100 coefficient_bound_nonneg) in
theorem number_field_bound_of_polynomial_size [Pol_100] : witt_monomial_evaluation_condition := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N i C A bounded_automorphy_condition ana_102 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have h_loc_8952 : exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p (m + 1) C =
      ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support,
        summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) := by
    rw [← PolynomialMaps.eval_summand_witt_lift (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← PolynomialMaps.summand_reindex (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i,
      exists_eval_sub_eq_sum _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [PolynomialMaps.exists_uniform_level_reindexing]
  have exists_weighted_homogeneous_monic_relation : ∀ J : Mat_100 (fun _ : ι => m + 1),
      summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        weight_filtration_1 p _ _ 1 bounded_automorphy_condition := by
    intro J
    have hB := PolynomialMaps.weight_filtration_of_degree (DifferentialHypotheses.witt_monomial_evaluation_condition.summand_degree_le_succ (ι := ι) (κ := κ) (s := s)) zero_le_one
      (PolynomialMaps.summand_witt_coeff_bound (p := p) i) (derivative_mem_weight_filtration_2 J hC)
    have hH := PolynomialMaps.eval_monomial_mem_filtration (DifferentialHypotheses.witt_monomial_evaluation_condition.summand_degree_le_succ (ι := ι) (κ := κ) (s := s))
      (PolynomialMaps.level_operator_weight_bound (p := p) Finset.univ i) J 1
    rw [PolynomialMaps.exists_uniform_level_reindexing, Ari_102.Pri_101.PolynomialElimination_2.Alg_101.univ_coefficient_eq_one] at hB
    rw [Ari_102.Pri_101.PolynomialElimination_2.Alg_101.univ_coefficient_eq_one] at hH
    exact meb_100 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mul_mem_weight_filtration_add_2 hB hH)
  have hoff : ∀ J : Mat_100 (fun _ : ι => m + 1), finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N → ∀ i' : Fin s, i' < i →
      summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i')) (2 * period_point_functional k s * N) := by
    intro J blo_104 i' hi'
    have hB := PolynomialMaps.weight_filtration_of_degree (DifferentialHypotheses.witt_monomial_evaluation_condition.summand_degree_le_succ (ι := ι) (κ := κ) (s := s)) le_rfl
      (PolynomialMaps.summand_witt_coeff_bound_of_lt (p := p) hi') (derivative_mem_weight_filtration_2 J hC)
    have hH := PolynomialMaps.eval_monomial_mem_filtration (DifferentialHypotheses.witt_monomial_evaluation_condition.summand_degree_le_succ (ι := ι) (κ := κ) (s := s))
      (PolynomialMaps.level_operator_weight_bound (p := p) (valuation_test_family κ i') i) J 1
    rw [PolynomialMaps.exists_uniform_level_reindexing] at hB
    exact meb_100 (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact blo_104) (mul_mem_weight_filtration_add_2 hB hH)
  refine ⟨(eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter (fun J => finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
    fun J blo_104 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 blo_104).2
    exact ⟨hJ', exists_weighted_homogeneous_monic_relation J, hoff J hJ'⟩
  ·
    have hsplit : exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A -
        ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter
            (fun J => finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
          summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter
            (fun J => ¬ finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
          summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A := by
      rw [h_loc_8952, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support (fun J => finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have h_loc_22810 : ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter
            (fun J => ¬ finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
          summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        uniform_projective_property p (summand_degree ι κ Unit (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N :=
      Submodule.sum_mem _ fun J _ => mem_weighted_submodule_iff_support.2 fun a ha => (mem_iff_support_weight_le.1 (mul_mem_weight_filtration_add_2 (exists_weighted_homogeneous_monic_relation J) hA) a ha).trans_lt hN
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ g : ι → Fin (derivation_pairing ι (m + 1) s k + 1),
        ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter
            (fun J => ¬ finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
          summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        weight_filtration_submodule (summand_degree ι κ Unit (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (witt_operator_eval (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) (2 * period_point_functional k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J blo_104 => ?_
      have hJ' : 2 * period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p 1 J := not_le.1 (Finset.mem_filter.1 blo_104).2
      have hI := PolynomialMaps.witt_complexity_of_weight_bound (DifferentialHypotheses.witt_monomial_evaluation_condition.summand_degree_le_succ (ι := ι) (κ := κ) (s := s))
        (DifferentialHypotheses.witt_monomial_evaluation_condition.padic_transform_successor (p := p) i _ (DifferentialHypotheses.witt_monomial_evaluation_condition.witt_operator_eval_coordinate (m + 1) z ρ pl i g)) hJ'
      have := mul_mem_weight_filtration_of_left_mem (coefficient_bound_nonneg _) hI (summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) * A)
      convert this using 1
      ring
    refine ⟨h_loc_22810, ?_⟩
    unfold map_111
    refine DifferentialHypotheses.witt_monomial_evaluation_condition.lattice_pair_list_bound _ _ (exists_ad_nilpotent_eigenvector_of_row_pairings _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact exists_ad_nilpotent_eigenvector_of_row_pairings _

end w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over
