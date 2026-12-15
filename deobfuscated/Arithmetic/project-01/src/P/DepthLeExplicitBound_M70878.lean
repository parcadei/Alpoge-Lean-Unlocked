import P.BoundedSpecialization_M39848
import P.WittConditionUniversalPolynomial_M78817
import P.UniversalPolynomialCoeffZero_M79082
import P.DefinableExistsOfReindexing_M11191

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.Sized_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

private theorem bounded_lattice_pair_condition {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N} (x₀ : BoundedLatticePairs (SevenIndexConstraint ι V)) (l : List (BoundedLatticePairs (SevenIndexConstraint ι V)))
    (h0 : q ∈ dual_lattice_submodule p dep N y x₀) (hl : ∀ w ∈ l, q ∈ dual_lattice_submodule p dep N y w) : q ∈ dual_lattice_submodule p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ dual_lattice_submodule p dep N y a ⊓ dual_lattice_submodule p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

private theorem depth_le_explicit_bound {ι κ φ : Type} {m s : ℕ} : ∀ t, summand_degree ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold summand_degree
  split <;> omega

open PolynomialElimination in
theorem polynomial_system_criterion_holds : witt_evaluation_of_elimination := by
  intro h_arg_7647 ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A ana_102 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (CompatibleLevelOperators ι κ φ s)) l, 0 ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T l := fun T l => by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> norm_num
  have orbit_height : ∀ v l, integer_constraint_entry (s := s) (k := k) n z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ summand_degree ι κ φ n s l] := fun v l =>
    ((hcong v l).symm).of_dvd (pow_dvd_pow _ (prime_family_index_le hn l))
  rw [← witt_lift_monomial_initial_term p ρ B, sum_map_products_factor _ _ A (fun a => period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (signed_indices κ)) a)]
  set G := ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (witt_lift_binary_variable_weight κ n p) (monomial B 1) with hG
  set σ := ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (binary_variable_weight κ n) (witt_polynomial_lift_1 (n := n) φ s p ρ) with hσ
  have exists_weighted_homogeneous_monic_relation : ∀ a ∈ G.support, finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset (Bool × κ))) a = finrank_adjoin_le_card_of_galois_labels p 1 B := fun a ha => by
    have e1 : finrank_adjoin_le_card_of_galois_labels p (1 : κ → ℝ) B = finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    rw [e1, weighted_degree_eq_scaled_weight (p := p) (dep := binary_variable_weight κ n) (n := n) (fun _ => le_rfl) _ a,
      weighted_degree_eq_scaled_weight (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, weight_univ_binary_variables p B a ha]
  have h_loc_22810 : ∀ S : Finset (Mat_100 (binary_variable_weight κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ uniform_projective_property p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := binary_polynomial_weight_bound (φ := φ) (s := s) p hn hk ρ hρ a
      rw [exists_weighted_homogeneous_monic_relation a (hS ha)] at h1
      have h2 := mul_mem_weight_filtration_add_2 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_weighted_submodule_iff_support.2 fun b hb => (mem_iff_support_weight_le.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (signed_indices κ)) a), G.coeff a • σ (monomial a 1) * A ∈
      weight_filtration_submodule (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (y' (.inl ())))
        (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (compatible_level_operator_set (ι := ι) (φ := φ) (s := s) κ)) (period_point_functional k s * N) := by
    refine h_arg_7647 p (summand_degree ι κ φ n s) (integer_constraint_entry (s := s) (k := k) n z ρ u (.inl ())) (y' (.inl ())) _ _ (period_point_functional k s * N)
      (fun l _ => orbit_height _ l) subset_rfl ?_
    have h0 : integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (integer_constraint_entry (s := s) (k := k) n z ρ u (.inl ())) = 0 :=
      funext fun l => by simp [integer_witt_lift, integer_constraint_entry]
    rw [h0, zero_lift_eq_weighted_space]
    refine Submodule.sum_mem _ fun a ha => ?_
    have polynomial_differentiation := (Finset.mem_filter.1 ha).2
    have h1 := binary_polynomial_weight_equality (φ := φ) (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ weighted_polynomial_space p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (compatible_level_operator_set (ι := ι) (φ := φ) (s := s) κ)) (period_point_functional k s * N) :=
      mem_weight_submodule_iff.2 fun b hb => polynomial_differentiation.trans_le (mem_filtration_iff_support.1 h1 b hb)
    have h3 := mul_mem_weighted_polynomial_space h2 (mem_filtration_iff_support.2 fun b _ => degree_nonneg_of_effective (hω _) b : A ∈ weighted_polynomial_submodule_1 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have h_lt_654 : ∀ g : ι → Fin (derivation_pairing ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (signed_indices κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        weight_filtration_submodule (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (y' (.inr (.inr (i, g)))))
          (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family (ι := ι) (φ := φ) κ i)) (2 * period_point_functional k s * N) := by
    intro g
    refine h_arg_7647 p (summand_degree ι κ φ n s) (integer_constraint_entry (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) (y' (.inr (.inr (i, g)))) _ _
      (2 * period_point_functional k s * N) (fun l _ => orbit_height _ l) subset_rfl ?_
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨harnack_imaginary_part, polynomial_differentiation⟩ := Finset.mem_filter.1 ha
    have hsplit : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset (Bool × κ))) a =
        finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (signed_indices κ)) a + finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (adjoin_complex_parameters κ)) a := by
      rw [← monomial_weight_add_2]; congr 1; funext eval_eq_zero_of_aeval_eq_zero_of_indep
      rcases eval_eq_zero_of_aeval_eq_zero_of_indep with ⟨b, c⟩; cases b <;> simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, signed_indices, adjoin_complex_parameters]
    have hE : 2 * period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (adjoin_complex_parameters κ)) a := by
      have := exists_weighted_homogeneous_monic_relation a harnack_imaginary_part; push_neg at polynomial_differentiation; linarith
    have h1 := summand_weight_bound (p := p) (φ := φ) (s := s) hn z ρ u i g a
    have h2 : σ (monomial a 1) ∈ weight_filtration_submodule (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (integer_constraint_entry (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family (ι := ι) (φ := φ) κ i)) (2 * period_point_functional k s * N) :=
      Submodule.mem_comap.2 (mem_weight_submodule_iff.2 fun b hb => hE.trans_le (mem_filtration_iff_support.1 h1 b hb))
    have h3 := mul_mem_weight_filtration_of_left_mem (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold lattice_atlas_compatible
  refine ⟨add_mem (h_loc_22810 _ (Finset.filter_subset _ _)) (h_loc_22810 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ dual_lattice_submodule p (summand_degree ι κ φ n s) N y' (map_111 κ n i) ⊔ dual_lattice_submodule p (summand_degree ι κ φ n s) N y' (level_operator_lattice_pairs κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, h_loc_22810 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, h_loc_22810 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold map_111
  refine lattice_pair_membership p _ N y' _ _ (h_lt_654 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_lt_654 g

section
open submodule_growth_condition
open Place_1

theorem polynomial_elimination_bound_holds : lattice_compatibility_of_initial_term_power := by
  intro h1f ι κ φ _ _ _ n s k _ _ _ integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds _ z ρ u p _ N y' hu hy i f gg E A ana_102 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have symplectic_phase_eq : ∀ v l, integer_constraint_entry (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ summand_degree ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold summand_degree; split <;> omega))
  have matrix_relation_complexity_bound := (mixed_polynomial_estimate ι κ φ (m + 1) s k (fun _ => 0) u p integer_ring_criterion_of_saturation (fun _ => by simp) hu).1 i i.2 f
  have iU := fun y : CompatibleLevelOperators ι κ φ s → ℤ => initial_term_map_int_cast (p := p) (m := m) (T := valuation_test_family (ι := ι) (φ := φ) κ i)
    (fun l => by simp [valuation_test_family]) y (u i f)
  generalize exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p (m + 1) (disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U
    at matrix_relation_complexity_bound iU ⊢
  have h0 : 0 < summand_degree ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have h_loc_13174 := fun y => valuation_translation_variable (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) y _ h0
  have h_loc_11248 := fun ω j => var_pow_mem_weight_filtration (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at h_loc_11248
  generalize (X (constant_arity_term _ h0) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ (m + 1) s)) = π at h_loc_13174 h_loc_11248
  have h_loc_3936 : π ∈ weight_filtration_1 p _ _ 1 k := by
    have := MultivariatePolynomials_1.mem_weight_filtration_of_mem_unit_submodule (h_loc_11248 1 1)
    rw [pow_one] at this
    exact wef_100 (by simpa using hk) this
  refine mem_weighted_polynomial_submodule_iff.1 ?_
  have log_104 : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [weighted_submodule_sup, log_104, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h_le_5530 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have h_loc_22810 : π ^ j * (U - π) ^ (E - j) * A ∈ uniform_projective_property p (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N :=
    MultivariatePolynomials_1.mem_weight_filtration_of_lt_1 (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_loc_3936 j) (pow_mem_weight_filtration_4 (Submodule.sub_mem _ matrix_relation_complexity_bound h_loc_3936) _)) hA) (by
      rw [Nat.cast_sub h_le_5530]
      linarith)
  by_cases hj' : (gg + period_point_functional k s) * N < j
  · refine Submodule.mem_sup_right (mem_weighted_polynomial_submodule_iff.2 ⟨h_loc_22810, h1f p _ _ _ _ _ _ (fun l _ => symplectic_phase_eq (.inl ()) l) subset_rfl ?_⟩)
    have e : integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (integer_constraint_entry (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    show π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, zero_lift_eq_weighted_space, mul_assoc]
    refine MultivariatePolynomials_1.weighted_polynomial_space_mul (MultivariatePolynomials_1.coefficient_bound_nonneg _)
      (MultivariatePolynomials_1.mem_filtration_of_lt (MultivariatePolynomials_1.mem_weighted_space_of_strong_bound (h_loc_11248 _ j)) ?_) _
    rwa [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, if_pos (Finset.mem_singleton_self _), mul_one]
  · have idx : ∀ y : CompatibleLevelOperators ι κ φ s → ℤ, y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f) →
        π ^ j * (U - π) ^ (E - j) * A ∈ weight_filtration_submodule (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) y)
          (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) (2 * period_point_functional k s * N) := fun y e => by
      have h1 := MultivariatePolynomials_1.mem_weighted_space_of_strong_bound (h_loc_11248 (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) 1)
      rw [pow_one, Nat.cast_one, one_mul, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, if_pos (by simp [valuation_test_family])] at h1
      refine mul_pow_mul_mem_weight_filtration_1 (MultivariatePolynomials_1.coefficient_bound_nonneg _) ?_ ?_ _ _
      · rw [map_sub, h_loc_13174, ← sub_sub, e]
        exact Submodule.sub_mem _ (iU y) h1
      · rw [Nat.cast_sub h_le_5530]
        linarith
    have eq_zero_of_grid_vanishing : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ weighted_polynomial_submodule_of_lattice_pairs p (summand_degree ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (valuation_test_family κ i) (2 * period_point_functional k s))) := fun g =>
      mem_weighted_polynomial_submodule_iff.2 ⟨h_loc_22810, h1f p _ _ _ _ _ _ (fun l _ => symplectic_phase_eq (.inr (.inr (i, g))) l) subset_rfl
        (idx _ (by simp only [integer_constraint_entry]))⟩
    refine Submodule.mem_sup_left (mem_weighted_submodule_fold (eq_zero_of_grid_vanishing _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact eq_zero_of_grid_vanishing g

end

open Ari_102.Pri_101.PolynomialElimination_2.Alg_101 (meb_100 coefficient_bound_nonneg) in
theorem polynomial_size_condition_holds : lattice_compatibility_of_monomial_remainder := by
  intro h_arg_12042 ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A bounded_automorphy_condition ana_102 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have h_loc_8952 : exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p (m + 1) C =
      ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support,
        summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) := by
    rw [← PolynomialMaps.eval_summand_witt_lift (κ := κ) (φ := φ) (m := m) (s := s) (p := p) C,
      ← PolynomialMaps.summand_reindex (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      exists_eval_sub_eq_sum _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [PolynomialMaps.exists_uniform_level_reindexing]
  have exists_weighted_homogeneous_monic_relation : ∀ J : Mat_100 (fun _ : ι => m + 1),
      summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        weight_filtration_1 p _ _ 1 bounded_automorphy_condition := by
    intro J
    have hB := PolynomialMaps.weight_filtration_of_degree (depth_le_explicit_bound (ι := ι) (κ := κ) (φ := φ) (s := s)) zero_le_one
      (PolynomialMaps.summand_witt_coeff_bound (p := p) i) (derivative_mem_weight_filtration_2 J hC)
    have hH := PolynomialMaps.eval_monomial_mem_filtration (depth_le_explicit_bound (ι := ι) (κ := κ) (φ := φ) (s := s))
      (PolynomialMaps.level_operator_weight_bound (p := p) Finset.univ i) J 1
    rw [PolynomialMaps.exists_uniform_level_reindexing, Ari_102.Pri_101.PolynomialElimination_2.Alg_101.univ_coefficient_eq_one] at hB
    rw [Ari_102.Pri_101.PolynomialElimination_2.Alg_101.univ_coefficient_eq_one] at hH
    exact meb_100 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mul_mem_weight_filtration_add_2 hB hH)
  have hoff : ∀ J : Mat_100 (fun _ : ι => m + 1), finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N → ∀ i' : Fin s, i' < i →
      summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i')) (2 * period_point_functional k s * N) := by
    intro J blo_104 i' hi'
    have hB := PolynomialMaps.weight_filtration_of_degree (depth_le_explicit_bound (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (PolynomialMaps.summand_witt_coeff_bound_of_lt (p := p) hi') (derivative_mem_weight_filtration_2 J hC)
    have hH := PolynomialMaps.eval_monomial_mem_filtration (depth_le_explicit_bound (ι := ι) (κ := κ) (φ := φ) (s := s))
      (PolynomialMaps.level_operator_weight_bound (p := p) (valuation_test_family κ i') i) J 1
    rw [PolynomialMaps.exists_uniform_level_reindexing] at hB
    exact meb_100 (fun _ => le_rfl) (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact blo_104)
      (mul_mem_weight_filtration_add_2 hB hH)
  refine ⟨(eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter (fun J => finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
    fun J blo_104 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 blo_104).2
    exact ⟨hJ', exists_weighted_homogeneous_monic_relation J, hoff J hJ'⟩
  ·
    have hsplit : exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
        ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter
            (fun J => finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
          summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter
            (fun J => ¬ finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
          summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A := by
      rw [h_loc_8952, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support (fun J => finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have h_loc_22810 : ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter
            (fun J => ¬ finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
          summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        uniform_projective_property p (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N :=
      Submodule.sum_mem _ fun J _ => mem_weighted_submodule_iff_support.2 fun a ha => (mem_iff_support_weight_le.1 (mul_mem_weight_filtration_add_2 (exists_weighted_homogeneous_monic_relation J) hA) a ha).trans_lt hN
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ g : ι → Fin (derivation_pairing ι (m + 1) s k + 1),
        ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter
            (fun J => ¬ finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
          summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        weight_filtration_submodule (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (integer_witt_lift p _ (y' (.inr (.inr (i, g))))) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i))
          (2 * period_point_functional k s * N) := by
      intro g
      have hy : ∀ l, y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
          y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
        intro l
        have h1 := hcong (.inr (.inr (i, g))) (.inl l)
        have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
        have e : integer_constraint_entry (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
            integer_constraint_entry (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inl l) := by
          simp [integer_constraint_entry]
        rw [e] at h2
        exact h2.trans h1.symm
      refine Submodule.sum_mem _ fun J blo_104 => ?_
      have hJ' : 2 * period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p 1 J := not_le.1 (Finset.mem_filter.1 blo_104).2
      have hI := PolynomialMaps.witt_complexity_of_weight_bound (depth_le_explicit_bound (ι := ι) (κ := κ) (φ := φ) (s := s))
        (PolynomialMaps.padic_transform_successor (p := p) i _ hy) hJ'
      have := mul_mem_weight_filtration_of_left_mem (coefficient_bound_nonneg _) hI (summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) * A)
      convert this using 1
      ring
    refine ⟨h_loc_22810, ?_⟩
    unfold map_111
    refine bounded_lattice_pair_condition _ _ (exists_ad_nilpotent_eigenvector_of_row_pairings _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact exists_ad_nilpotent_eigenvector_of_row_pairings g

end w_arith.ConstantTuple_1.Sized_1
