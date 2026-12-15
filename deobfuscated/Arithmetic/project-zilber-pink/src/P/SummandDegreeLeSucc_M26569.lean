import P.WittMonomialEvaluationCondition_M04642
import P.DefinableExistsOfReindexing_M11191

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

namespace witt_monomial_evaluation_condition

theorem lattice_pair_list_bound {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → witt_vector_ring p} {q : uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N} (x₀ : BoundedLatticePairs (SevenIndexConstraint ι V)) (l : List (BoundedLatticePairs (SevenIndexConstraint ι V)))
    (h0 : q ∈ dual_lattice_submodule_1 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ dual_lattice_submodule_1 p dep N y w) : q ∈ dual_lattice_submodule_1 p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ dual_lattice_submodule_1 p dep N y a ⊓ dual_lattice_submodule_1 p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem summand_degree_le_succ : ∀ t : CompatibleLevelOperators ι κ Unit s, summand_degree ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold summand_degree
  split <;> omega

theorem padic_transform_successor [Fintype ι] [Fintype κ] (i : Fin s) (y : WittCoordinateLift p (CompatibleLevelOperators ι κ Unit s) (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration (summand_degree ι κ Unit (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (valuation_test_family κ i) y) (-1) m
      (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := witt_coordinate_difference (dep := summand_degree ι κ Unit (m + 1) s) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := m + 1) (valuation_test_family κ i)
    y (.inl l : CompatibleLevelOperators ι κ Unit s) (show m < summand_degree ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := witt_coordinate_difference (dep := summand_degree ι κ Unit (m + 1) s) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := m + 1) (valuation_test_family κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : CompatibleLevelOperators ι κ Unit s)
    (show m < summand_degree ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [PolynomialMaps.inl_mem_valuation_family, PolynomialMaps.indexed_mem_valuation_family, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - summand_degree ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - summand_degree ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := m + 1) p i l =
      (exists_universal_support_polynomial p (summand_degree ι κ Unit (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl l) -
          WittCoordinateLift.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit (m + 1) s)) y (.inl l)) -
        (exists_universal_support_polynomial p (summand_degree ι κ Unit (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inr (.inr (.inr (.inl (i, l))))) -
          WittCoordinateLift.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [exists_uniform_relation_bounds, summand_level_hypotheses, WittCoordinateLift.map, hy]
    abel
  rw [key]
  exact PolynomialMaps.witt_coefficient_condition_sub hm hc

theorem witt_operator_eval_coordinate [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (derivation_pairing ι n s k + 1)) (l : ι) :
    witt_operator_eval (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      witt_operator_eval (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [witt_operator_eval, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, witt_level_entries, summand_degree]

end witt_monomial_evaluation_condition

open Ari_102.Pri_101.PolynomialElimination_2.Alg_101 (meb_100 coefficient_bound_nonneg) in
theorem number_field_bound_of_polynomial_size : witt_monomial_evaluation_condition := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N _ _ i C A bounded_automorphy_condition ana_102 _ hC hA hN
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
    have hB := PolynomialMaps.weight_filtration_of_degree (witt_monomial_evaluation_condition.summand_degree_le_succ (ι := ι) (κ := κ) (s := s)) zero_le_one
      (PolynomialMaps.summand_witt_coeff_bound (p := p) i) (derivative_mem_weight_filtration_2 J hC)
    have hH := PolynomialMaps.eval_monomial_mem_filtration (witt_monomial_evaluation_condition.summand_degree_le_succ (ι := ι) (κ := κ) (s := s))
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
    have hB := PolynomialMaps.weight_filtration_of_degree (witt_monomial_evaluation_condition.summand_degree_le_succ (ι := ι) (κ := κ) (s := s)) le_rfl
      (PolynomialMaps.summand_witt_coeff_bound_of_lt (p := p) hi') (derivative_mem_weight_filtration_2 J hC)
    have hH := PolynomialMaps.eval_monomial_mem_filtration (witt_monomial_evaluation_condition.summand_degree_le_succ (ι := ι) (κ := κ) (s := s))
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
      have hI := PolynomialMaps.witt_complexity_of_weight_bound (witt_monomial_evaluation_condition.summand_degree_le_succ (ι := ι) (κ := κ) (s := s))
        (witt_monomial_evaluation_condition.padic_transform_successor (p := p) i _ (witt_monomial_evaluation_condition.witt_operator_eval_coordinate (m + 1) z ρ pl i g)) hJ'
      have := mul_mem_weight_filtration_of_left_mem (coefficient_bound_nonneg _) hI (summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) * A)
      convert this using 1
      ring
    refine ⟨h_loc_22810, ?_⟩
    unfold map_111
    refine witt_monomial_evaluation_condition.lattice_pair_list_bound _ _ (exists_ad_nilpotent_eigenvector_of_row_pairings _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact exists_ad_nilpotent_eigenvector_of_row_pairings g

end w_arith.AllDegreesForm_1.DifferentialHypotheses
