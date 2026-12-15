module
public import P.RelationCoeffWeightFiltration_M56690
public import P.UnivariateSpecializationCondition_M85885

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.exists_symplectic_action_with_shift.Core

theorem polynomial_relation_in_prime_char (hE : witt_shift_product_teichmuller_condition) (hD : monomial_relation_condition) (hR : relation_coeff_weight_filtration) (hW : weighted_witt_coordinate_span_bound)
    (hC : witt_coeff_filtration_of_monomial_relations) (hT : monomial_vanishing_of_elimination) (hP : witt_operator_pull_mul) (h1 : witt_operator_one_eq_den_pow)
    (h_loc_13804 : polynomial_elimination_property_6) (hRT : witt_filtration_condition_1) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), finite_pair_condition p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum h_loc_16210
  exact ⟨exists_uniform_growth_exponent p K n den num t, fun N A => hP p K n α β den num t N A, h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => h_loc_13804 hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum h_loc_16210 b A hb hA hV⟩

theorem valuation_criterion_of_polynomial_bounds_1
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), finite_pair_condition p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), witt_weight_filtration_derivative_bound p K n) (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), witt_coordinate_filtered_span_condition p K n) (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), polynomial_elimination_condition_8 p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), chart_good_locus p K n) : GrowthDualityHypotheses :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n, hC p K n⟩

theorem polynomial_bound_of_specialization (hRE : univariate_specialization_condition) (h_loc_22387 : polynomial_model_le_weight_filtration) (special_linear : filtered_congruence_after_clearing_denominators)
    (hSC : cleared_pull_mem_filtered_product) (h_loc_5202 : exists_homogeneous_filtered_witness) (h_mem_1968 : w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.polynomial_interpolation_condition) (hT : GrowthDualityHypotheses)
    (s n k a κ : ℕ) (hn : 0 < n) (hκ : homogeneous_witness_in_threshold_ideal (s * (n - 1)) ((a + pullback_polynomial_size_bound s n) * k) κ)
    (p : ℕ) [Fact p.Prime] (hp : κ < p) (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type)
    [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α) (P : AnalyticCoordinateData K n (α ⊕ β))
    (hs : Fintype.card σ ≤ s) (he : Function.Injective e) (hden : den.totalDegree ≤ k)
    (hnum : ∀ l, (num l).totalDegree ≤ k) (h_loc_16210 : sum_coordinate_data p K n (β := β) den ≠ 0)
    (hIn : FilteredLocalRepresentation p K n den num e u k P) :
    ∃ 𝒳, FilteredCoordinateSubspace p K n den num e u a ((2 * k + n * k + 1) * pullback_polynomial_size_bound s n) κ (pullback_elimination_degree_bound n k (pullback_polynomial_size_bound s n) a + degree_weight_bound_1 n k (pullback_polynomial_size_bound s n) a)
      (finite_place_index_1 n k (pullback_polynomial_size_bound s n) a + polynomial_degree_bound_7 n k (pullback_polynomial_size_bound s n) a + polynomial_degree_parameter n k (pullback_polynomial_size_bound s n) a + k * (pullback_elimination_degree_bound n k (pullback_polynomial_size_bound s n) a + degree_weight_bound_1 n k (pullback_polynomial_size_bound s n) a) + κ) P 𝒳 := by
  have hθ : 0 < pullback_polynomial_size_bound s n := Nat.succ_pos _
  obtain ⟨T, h_mem_894, pol_110, h_loc_10579, h_loc_10696⟩ := (hT p K n).1 α β den num k (pullback_polynomial_size_bound s n) hn hθ hden hnum h_loc_16210
  have hspec : PullbackLinearOperator p K n den num T k (pullback_polynomial_size_bound s n) := ⟨h_mem_894, pol_110, h_loc_10579, h_loc_10696⟩
  obtain ⟨exists_weighted_homogeneous_monic_relation, h_loc_6126⟩ := h_loc_22387 p K n α β den num T k (pullback_polynomial_size_bound s n) a P hspec hIn.deg
  obtain ⟨Q, γ, A, j, hj, h_ne_zero_368, hQ, hγ, hA, hV⟩ := hIn.top
  refine ⟨polynomial_model_submodule p K n T (pullback_polynomial_size_bound s n) a P, ⟨exists_weighted_homogeneous_monic_relation _ (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)), fun τ t₀ γ' h0 hτ hγ' hP => h_loc_6126 τ t₀ γ' h0 hτ hγ' hP, ?_, ?_⟩⟩
  · intro f X hX
    obtain ⟨R, hR, h_loc_18732⟩ := hIn.loc f
    exact special_linear n k (pullback_polynomial_size_bound s n) a p K α β den num T P R (u f) hRE hT h_mem_1968 hn hθ hden hnum h_loc_16210 hspec hIn.deg hR h_loc_18732 _ _
      (Nat.le_add_right _ _) ((Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _).trans
        (Nat.le_add_right _ _)) X hX
  · exact h_loc_5202 s n k (pullback_polynomial_size_bound s n) a κ hκ p hp K α β den num σ e _ _ _ _ Q γ hn hs le_rfl he (hT p K n).2.2.2.1 h_ne_zero_368 hQ hγ
      le_rfl fun I hI => hSC n k (pullback_polynomial_size_bound s n) a p K α β den num σ e T P Q γ A j hRE hT h_mem_1968 hn hθ he hden hnum h_loc_16210 hspec
        hIn.deg hj hQ hγ hA hV _ _ _ (Nat.le_add_left _ _)
        (Nat.add_le_add_right ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) _) (Nat.le_add_right _ _) I hI

theorem polynomial_bound_of_interpolation (hRE : univariate_specialization_condition) (h_loc_22387 : polynomial_model_le_weight_filtration) (special_linear : filtered_congruence_after_clearing_denominators)
    (hSC : cleared_pull_mem_filtered_product) (h_loc_5202 : exists_homogeneous_filtered_witness) (h_mem_1968 : w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.polynomial_interpolation_condition) : filtered_coordinates_of_growth_duality := by
  intro hT s n k hn
  refine ⟨(2 * k + n * k + 1) * pullback_polynomial_size_bound s n, fun a => ?_⟩
  obtain ⟨κ, hκ⟩ := exists_large_prime_threshold (s * (n - 1)) ((a + pullback_polynomial_size_bound s n) * k)
  exact ⟨κ, _, _, fun p _ hp K _ _ _ α β σ φ _ _ _ _ den num e u P hs he hden hnum h_loc_16210 hIn =>
    polynomial_bound_of_specialization hRE h_loc_22387 special_linear hSC h_loc_5202 h_mem_1968 hT s n k a κ hn hκ p hp K α β σ φ den num e u P hs he hden hnum h_loc_16210 hIn⟩

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
