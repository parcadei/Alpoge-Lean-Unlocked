import P.FinrankCastMono_M06141
import P.CardCommonZerosLeOfNotDvd_M61888
import P.WittConditionUniversalPolynomial_M37100
import P.HouseLeExpOfHeightBound_M37811
import P.UniversalPolynomialCoeffZero_M79082

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.AllDegreesForm_1
  w_arith.AllDegreesForm_1.DifferentialHypotheses translated_modular_norm
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

variable [Pol_100]

def monomial_evaluation_condition : Prop := weight_filtration_submodule_inclusion → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) →
    ∀ (i : Fin s) (B : Mat_100 (fun _ : κ => n)) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) (ana_102 : ℝ),
      3 * period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p 1 B → A ∈ weight_filtration_1 p _ _ 1 ana_102 → k * finrank_adjoin_le_card_of_galois_labels p 1 B + ana_102 < N →
      lattice_polynomial_condition p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl) (map_111 κ n i ⊓ level_operator_lattice_pairs κ n)
        (exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n
          (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (witt_polynomial_lift p n ρ) (monomial B 1)) * A)

def polynomial_zero_condition : Prop := weight_filtration_submodule_inclusion → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) (ana_102 : ℝ),
      0 ≤ gg → (gg + 3 * period_point_functional k s) * N < E → A ∈ weight_filtration_1 p _ _ 1 ana_102 → k * (E : ℝ) + ana_102 < N →
      lattice_polynomial_condition p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl)
        (map_111 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + period_point_functional k s)))
        (exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n (disjoint_average_norm_dist_bounds p _ _ (X (pl i))) ^ E * A)

def witt_monomial_evaluation_condition : Prop := weight_filtration_submodule_inclusion → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (C : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n))
        (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) (bounded_automorphy_condition ana_102 : ℝ),
      0 < (i : ℕ) → C ∈ weight_filtration_1 p _ _ 1 bounded_automorphy_condition → A ∈ weight_filtration_1 p _ _ 1 ana_102 → bounded_automorphy_condition + ana_102 < N →
      ∃ S : Finset (Mat_100 (fun _ : ι => n)), (∀ J ∈ S, finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N ∧
          summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) ∈
              weight_filtration_1 p _ _ 1 bounded_automorphy_condition ∧
          ∀ i' : Fin s, i' < i → summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) ∈
              weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i')) (2 * period_point_functional k s * N)) ∧
        lattice_polynomial_condition p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl) (map_111 κ n i)
            (exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) * A)

def number_field_polynomial_condition_17 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → CountingScaleBounds ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι)
      (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : PairedCoordinateIndices ι Unit s k) (N : ℝ),
    paired_weight_condition x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    Pol_100.sz k < p → (Pol_100.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (polynomial_scale_index k s (i + 1) N) → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)),
      (∀ a, P a ∈ witt_coordinate_submodule_1 p n k (witt_polynomial_lift p n ρ) τ γ (fun j (_ : Unit) => disjoint_average_norm_dist_bounds p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s),
          R ∈ weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) (degree_weight_2 k s (i + 1) * N) →
        R ∈ weight_filtration_1 p _ _ 1 (polynomial_weight k s (i + 1) * N) →
        lattice_polynomial_condition p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl) (coordinate_lattice_pair κ n x i)
          ((∏ a, exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def differential_height_criterion : Prop := weight_filtration_submodule_inclusion → arithmetic_growth_condition_1 → monomial_evaluation_membership → monomial_evaluation_condition → polynomial_zero_condition → witt_monomial_evaluation_condition → number_field_polynomial_condition_17

def arithmetic_polynomial_specialization_1 : Prop := number_field_coefficient_condition_7 → weight_filtration_submodule_inclusion → uniform_ternary_bound Pol_100.eq_zero_of_grid_vanishing →
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → CountingScaleBounds ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι)
    (x : PairedCoordinateIndices ι Unit s k) (N : ℝ) (dp : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ Unit s → ℝ)
    (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    Pol_100.sz k < p → (Pol_100.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → BoundedSpecialization x dq →
    E.lattice_length_condition (paired_variable_data ι κ Unit n s k x) (lattice_pair_comparison p (summand_degree ι κ Unit n s) N
        (witt_operator_eval (s := s) (k := k) n z ρ pl)) dp (1 / (Pol_100.sz k : ℝ)) →
    ∀ i : Fin s, lattice_pair_comparison p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl) (level_lattice_pair κ n i)
        (coordinate_lattice_pair κ n x i) ≤ degree_weight_3 k s i / Pol_100.sz k

def local_polynomial_criterion : Prop := number_field_coefficient_condition_7 → has_polynomial_parametrization → weight_filtration_submodule_inclusion → uniform_ternary_bound Pol_100.eq_zero_of_grid_vanishing → number_field_polynomial_condition_17 →
    arithmetic_polynomial_specialization_1 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → CountingScaleBounds ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : PairedCoordinateIndices ι Unit s k) (N : ℝ)
    (dp : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    Pol_100.sz k < p → (Pol_100.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → BoundedSpecialization x dq →
    E.lattice_length_condition (paired_variable_data ι κ Unit n s k x) (lattice_pair_comparison p (summand_degree ι κ Unit n s) N
        (witt_operator_eval (s := s) (k := k) n z ρ pl)) dp (1 / (Pol_100.sz k : ℝ)) →
    paired_weight_condition x (fun j _ => g j) τ γ → witt_polynomial_weight_condition p n s k z ρ pl g τ γ

def paired_variable_data_finite : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : PairedCoordinateIndices ι Unit s k),
  finite_variable_condition (paired_variable_data ι κ Unit n s k x)

def polynomial_height_bounds_of_size_constraints : Prop := integral_eval_height_bound → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type)
    [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k →
        CountingScaleBounds ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : PairedCoordinateIndices ι Unit s k),
    (((Q + 1) * Pol_100.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ log_residue_norm (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * Pol_100.sz k : ℕ) : ℝ) *
        (lie_hom_of_commutator (y l) - e l * Real.log q) ≤ J) →
    (∀ i, integral_polynomial_height_condition k ((Q + 1) * Pol_100.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) →
        paired_weight_condition x (fun j _ => g j) τ γ →
    AdmissibleVertexLabels (paired_variable_data ι κ Unit n s k x) Q J q M (level_operator_entry_1 (s := s) (k := k) n y ρ pl)
      (level_exponent (s := s) (k := k) n e pl)

end w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over

end

end

section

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
  have hω : ∀ (T : Finset (CompatibleLevelOperators ι κ Unit s)) l, 0 ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T l := fun T l => by
    unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> norm_num
  rw [← eval_witt_lift_monomial (s := s) p ρ B, sum_map_products_factor _ _ A
      (fun a => period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (tagged_indices κ)) a)]
  set G := ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (polynomial_atlas_witt_coordinate_lift_1 κ n p) (monomial B 1) with hG
  set σ := ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (binary_index_degree κ n) (tagged_witt_lift (n := n) s p ρ) with hσ
  set y := witt_operator_eval (s := s) (k := k) n z ρ pl with hy
  have exists_weighted_homogeneous_monic_relation : ∀ a ∈ G.support, finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset (Bool × κ))) a = finrank_adjoin_le_card_of_galois_labels p 1 B :=
      fun a ha => by
    have e1 : finrank_adjoin_le_card_of_galois_labels p (1 : κ → ℝ) B = finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    rw [e1, adjoint_weight_eq_scaled_weight (p := p) (dep := binary_index_degree κ n) (n := n) (fun _ => le_rfl) _ a,
      adjoint_weight_eq_scaled_weight (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B,
          weight_of_mem_witt_support p B a ha]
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
  refine Submodule.mem_sup.2 ⟨⟨_, h_loc_22810 _ (Finset.filter_subset _ _)⟩, ?_,
      ⟨_, h_loc_22810 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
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
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := m + 1) p i)
              (monomial J 1) := by
    rw [← PolynomialMaps.eval_summand_witt_lift (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← PolynomialMaps.summand_reindex (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i,
      exists_eval_sub_eq_sum _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [PolynomialMaps.exists_uniform_level_reindexing]
  have exists_weighted_homogeneous_monic_relation : ∀ J : Mat_100 (fun _ : ι => m + 1),
      summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := m + 1) p i)
            (monomial J 1) ∈
        weight_filtration_1 p _ _ 1 bounded_automorphy_condition := by
    intro J
    have hB := PolynomialMaps.weight_filtration_of_degree (DifferentialHypotheses.witt_monomial_evaluation_condition.summand_degree_le_succ (ι := ι) (κ := κ) (s := s)) zero_le_one
      (PolynomialMaps.summand_witt_coeff_bound (p := p) i) (derivative_mem_weight_filtration_2 J hC)
    have hH := PolynomialMaps.eval_monomial_mem_filtration (DifferentialHypotheses.witt_monomial_evaluation_condition.summand_degree_le_succ (ι := ι) (κ := κ) (s := s))
      (PolynomialMaps.level_operator_weight_bound (p := p) Finset.univ i) J 1
    rw [PolynomialMaps.exists_uniform_level_reindexing, Ari_102.Pri_101.PolynomialElimination_2.Alg_101.univ_coefficient_eq_one] at hB
    rw [Ari_102.Pri_101.PolynomialElimination_2.Alg_101.univ_coefficient_eq_one] at hH
    exact meb_100 (fun _ => le_rfl) (by
        simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mul_mem_weight_filtration_add_2 hB hH)
  have hoff : ∀ J : Mat_100 (fun _ : ι => m + 1), finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N → ∀ i' : Fin s, i' < i →
      summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := m + 1) p i)
            (monomial J 1) ∈
        weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i')) (2 * period_point_functional k s * N) := by
    intro J blo_104 i' hi'
    have hB := PolynomialMaps.weight_filtration_of_degree (DifferentialHypotheses.witt_monomial_evaluation_condition.summand_degree_le_succ (ι := ι) (κ := κ) (s := s)) le_rfl
      (PolynomialMaps.summand_witt_coeff_bound_of_lt (p := p) hi') (derivative_mem_weight_filtration_2 J hC)
    have hH := PolynomialMaps.eval_monomial_mem_filtration (DifferentialHypotheses.witt_monomial_evaluation_condition.summand_degree_le_succ (ι := ι) (κ := κ) (s := s))
      (PolynomialMaps.level_operator_weight_bound (p := p) (valuation_test_family κ i') i) J 1
    rw [PolynomialMaps.exists_uniform_level_reindexing] at hB
    exact meb_100 (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact blo_104)
          (mul_mem_weight_filtration_add_2 hB hH)
  refine ⟨(eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter
      (fun J => finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
    fun J blo_104 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 blo_104).2
    exact ⟨hJ', exists_weighted_homogeneous_monic_relation J, hoff J hJ'⟩
  ·
    have hsplit : exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A -
        ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter
            (fun J => finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
          summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A =
        ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter
            (fun J => ¬ finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
          summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A := by
      rw [h_loc_8952, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support
            (fun J => finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have h_loc_22810 : ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter
            (fun J => ¬ finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
          summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A ∈
        uniform_projective_property p (summand_degree ι κ Unit (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N :=
      Submodule.sum_mem _ fun J _ => mem_weighted_submodule_iff_support.2 fun a ha =>
          (mem_iff_support_weight_le.1 (mul_mem_weight_filtration_add_2 (exists_weighted_homogeneous_monic_relation J) hA) a ha).trans_lt hN
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ g : ι → Fin (derivation_pairing ι (m + 1) s k + 1),
        ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter
            (fun J => ¬ finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
          summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A ∈
        weight_filtration_submodule (summand_degree ι κ Unit (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (witt_operator_eval (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) (2 * period_point_functional k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J blo_104 => ?_
      have hJ' : 2 * period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p 1 J := not_le.1 (Finset.mem_filter.1 blo_104).2
      have hI := PolynomialMaps.witt_complexity_of_weight_bound (DifferentialHypotheses.witt_monomial_evaluation_condition.summand_degree_le_succ (ι := ι) (κ := κ) (s := s))
        (DifferentialHypotheses.witt_monomial_evaluation_condition.padic_transform_successor (p := p) i _ (DifferentialHypotheses.witt_monomial_evaluation_condition.witt_operator_eval_coordinate (m + 1) z ρ pl i g)) hJ'
      have := mul_mem_weight_filtration_of_left_mem (coefficient_bound_nonneg _) hI
          (summand_algebra_map (κ := κ) (φ := Unit) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) * A)
      convert this using 1
      ring
    refine ⟨h_loc_22810, ?_⟩
    unfold map_111
    refine DifferentialHypotheses.witt_monomial_evaluation_condition.lattice_pair_list_bound _ _ (exists_ad_nilpotent_eigenvector_of_row_pairings _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact exists_ad_nilpotent_eigenvector_of_row_pairings _

end w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.DifferentialHypotheses
  ConstantTuple_1.Place_1 ConstantTuple_1.submodule_growth_condition
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

section differential_membership_iff
variable {L V : Type} [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → witt_vector_ring p}

variable (p dep N y) in
private def lattice_pair_polynomial_space (w : Ari_102.Pri_101.BoundedLatticePairs (SevenIndexConstraint L V)) :
    Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep) :=
  (dual_lattice_submodule_1 p dep N y w).map (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype

private theorem mem_local_polynomial_submodule_iff {w : Ari_102.Pri_101.BoundedLatticePairs (SevenIndexConstraint L V)} {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep} :
    Q ∈ lattice_pair_polynomial_space p dep N y w ↔ lattice_polynomial_condition p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

private theorem submodule_inf_eq_sup_1 (w w' : Ari_102.Pri_101.BoundedLatticePairs (SevenIndexConstraint L V)) :
    lattice_pair_polynomial_space p dep N y (w ⊓ w') = lattice_pair_polynomial_space p dep N y w ⊔ lattice_pair_polynomial_space p dep N y w' :=
  Submodule.map_sup _ _ _

private theorem mem_polynomial_space_of_mem {w : Ari_102.Pri_101.BoundedLatticePairs (SevenIndexConstraint L V)}
    {l : List (Ari_102.Pri_101.BoundedLatticePairs (SevenIndexConstraint L V))}
    {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep} (h : Q ∈ lattice_pair_polynomial_space p dep N y w)
    (hl : ∀ x ∈ l, Q ∈ lattice_pair_polynomial_space p dep N y x) :
    Q ∈ lattice_pair_polynomial_space p dep N y (.fold_lattice_pairs w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := mem_local_polynomial_submodule_iff.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := mem_local_polynomial_submodule_iff.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact mem_local_polynomial_submodule_iff.2 ⟨h1, h2, h3⟩

private theorem mem_lattice_pair_space {v : V} {T : Finset L} {θ : ℝ} {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep}
    (h : Q ∈ uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N)
    (hQ : Q ∈ weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p) (y v) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ * N)) :
    Q ∈ lattice_pair_polynomial_space p dep N y (.atom (.t v T θ)) :=
  mem_local_polynomial_submodule_iff.2 ⟨h, hQ⟩
end differential_membership_iff

private theorem translate_coordinate_variable {L : Type} {dep : L → ℕ} {p : ℕ} [Fact p.Prime]
    (y : WittCoordinateLift p L (PrimeLocalAnalysis.padic_matrix_set_transform p)) (l : L)
    (h : 0 < dep l) : trdeg_of_independent_coordinate_polynomials dep (PrimeLocalAnalysis.padic_matrix_set_transform p) y (X (constant_arity_term l h)) =
        C ((y l).coeff 0) + X (constant_arity_term l h) := by
  rw [trdeg_of_independent_coordinate_polynomials, ev, aeval_X]
  show ((WittCoordinateLift.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep) y + exists_universal_support_polynomial p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) :
      WittCoordinateLift p L _) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, universal_polynomial_coeff_zero l h]
  rfl

private theorem frobenius_fixed_coeff_zero_pow {p : ℕ} [Fact p.Prime] {w : witt_vector_ring p}
    (hw : WittVector.frobenius w = w) (j : ℕ) :
    w.coeff 0 ^ p ^ j = w.coeff 0 := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ← WittVector.coeff_frobenius_charP, hw]

theorem polynomial_zero_of_size_bounds [Pol_100] : polynomial_zero_condition := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N i gg E A ana_102 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < summand_degree ι κ Unit (m + 1) s (.inl (pl i)) := Nat.succ_pos m
  have h0 : 0 < summand_degree ι κ Unit (m + 1) s (.inr (.inr (.inl (i, ())))) := Nat.one_pos
  have log_104 : exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p (m + 1) (disjoint_average_norm_dist_bounds p _ _ (X (pl i))) =
      X (constant_arity_term _ hm0) ^ p ^ m := by
    rw [disjoint_average_norm_dist_bounds, aeval_X, map_pow, universal_polynomial_coeff_zero (pl i) (Nat.succ_pos m), Nat.add_sub_cancel]
    exact congrArg (· ^ p ^ m) (rename_X _ _)
  rw [log_104]
  have matrix_relation_complexity_bound := fun ω j => var_pow_mem_weight_filtration (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ω := ω) hm0 rfl j
  have h_loc_11248 := fun ω j => var_pow_mem_weight_filtration (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at h_loc_11248
  have h_loc_3936 : (X (constant_arity_term _ h0) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit (m + 1) s)) ∈ weight_filtration_1 p _ _ 1 k := by
    have := MultivariatePolynomials_1.mem_weight_filtration_of_mem_unit_submodule (h_loc_11248 1 1)
    rw [pow_one] at this
    exact wef_100 (by simpa using hk) this
  have h_loc_5994 : (X (constant_arity_term _ hm0) ^ p ^ m : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit (m + 1) s)) ∈ weight_filtration_1 p _ _
      1 k := by
    have := MultivariatePolynomials_1.mem_weight_filtration_of_mem_unit_submodule (matrix_relation_complexity_bound 1 1)
    rw [pow_one] at this
    exact wef_100 (by simpa using hk) this
  have iU : ∀ g : ι → Fin (derivation_pairing ι (m + 1) s k + 1), trdeg_of_independent_coordinate_polynomials (summand_degree ι κ Unit (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (witt_operator_eval (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
      (X (constant_arity_term _ hm0) ^ p ^ m - X (constant_arity_term _ h0)) ∈ weighted_polynomial_submodule_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) 1 := fun g => by
    have weighted_irreducibility_bounds : witt_operator_eval (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inl (pl i)) =
        ((g (pl i) : ℕ) : witt_vector_ring p) := by
      show (⇑WittVector.frobenius)^[m + 1 - (m + 1)] _ = _
      rw [Nat.sub_self]
      rfl
    have pri_110 : witt_operator_eval (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g)))
        (.inr (.inr (.inl (i, ())))) =
        ((g (pl i) : ℕ) : witt_vector_ring p) :=
      Function.iterate_fixed (map_natCast _ _) _
    have hw : WittVector.frobenius ((g (pl i) : ℕ) : witt_vector_ring p) = ((g (pl i) : ℕ) : witt_vector_ring p) :=
        map_natCast _ _
    rw [map_sub, map_pow, translate_coordinate_variable, translate_coordinate_variable, weighted_irreducibility_bounds, pri_110, add_pow_char_pow, ← map_pow,
        frobenius_fixed_coeff_zero_pow hw,
      add_sub_add_left_eq_sub]
    have h1 := MultivariatePolynomials_1.mem_weighted_space_of_strong_bound (matrix_relation_complexity_bound (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) 1)
    have h2 := MultivariatePolynomials_1.mem_weighted_space_of_strong_bound (h_loc_11248 (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) 1)
    rw [pow_one, Nat.cast_one, one_mul, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, ite_eq_left (by simp [valuation_test_family])] at h1 h2
    exact Submodule.sub_mem _ h1 h2
  have frame_residual : witt_operator_eval (s := s) (k := k) (m + 1) z ρ pl (.inl ()) = 0 :=
    funext fun _ => Function.iterate_fixed (map_zero _) _
  generalize (X (constant_arity_term _ hm0) ^ p ^ m : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit (m + 1) s)) =
      U at h_loc_5994 iU ⊢
  generalize (X (constant_arity_term _ h0) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit (m + 1) s)) = π at h_loc_11248 h_loc_3936 iU ⊢
  refine mem_local_polynomial_submodule_iff.1 ?_
  have log_104 : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [submodule_inf_eq_sup_1, log_104, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h_le_5530 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have h_loc_22810 : π ^ j * (U - π) ^ (E - j) * A ∈ uniform_projective_property p (summand_degree ι κ Unit (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N :=
    MultivariatePolynomials_1.mem_weight_filtration_of_lt_1 (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_loc_3936 j)
        (pow_mem_weight_filtration_4 (Submodule.sub_mem _ h_loc_5994 h_loc_3936) _)) hA) (by
      rw [Nat.cast_sub h_le_5530]
      linarith)
  by_cases hj' : (gg + period_point_functional k s) * N < j
  · refine Submodule.mem_sup_right (mem_lattice_pair_space h_loc_22810 ?_)
    rw [frame_residual, zero_lift_eq_weighted_space, mul_assoc]
    refine MultivariatePolynomials_1.weighted_polynomial_space_mul (MultivariatePolynomials_1.coefficient_bound_nonneg _)
      (MultivariatePolynomials_1.mem_filtration_of_lt (MultivariatePolynomials_1.mem_weighted_space_of_strong_bound (h_loc_11248 _ j)) ?_) _
    rwa [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  · have eq_zero_of_grid_vanishing : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ lattice_pair_polynomial_space p _ N
        (witt_operator_eval (s := s) (k := k) (m + 1) z ρ pl)
        (.atom (.t (.inr (.inr (i, g))) (valuation_test_family κ i) (2 * period_point_functional k s))) := fun g =>
      mem_lattice_pair_space h_loc_22810 (mul_pow_mul_mem_weight_filtration_1 (MultivariatePolynomials_1.coefficient_bound_nonneg _) (iU g) (by
        rw [Nat.cast_sub h_le_5530]
        linarith) _ _)
    refine Submodule.mem_sup_left (mem_polynomial_space_of_mem (eq_zero_of_grid_vanishing _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact eq_zero_of_grid_vanishing _

end w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over

end

end
