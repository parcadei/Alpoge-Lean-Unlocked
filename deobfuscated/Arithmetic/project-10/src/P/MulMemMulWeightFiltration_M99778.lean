module
public import P.UnivariateSpecializationCondition_M85885

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

private theorem mul_mem_mul_weight_filtration {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}
    (M : Submodule K (AnalyticCoordinateData K n ι)) {k₁ κ k₂ : ℝ} (hk : k₁ + κ ≤ k₂) {x y : AnalyticCoordinateData K n ι}
    (hx : x ∈ M * weight_filtration_1 p (fun _ : ι => n) K 1 k₁) (hy : y ∈ weight_filtration_1 p (fun _ : ι => n) K 1 κ) :
    x * y ∈ M * weight_filtration_1 p (fun _ : ι => n) K 1 k₂ := by
  have hle : M * weight_filtration_1 p (fun _ : ι => n) K 1 k₁ * weight_filtration_1 p (fun _ : ι => n) K 1 κ ≤
      M * weight_filtration_1 p (fun _ : ι => n) K 1 k₂ := by
    rw [mul_assoc]
    refine Submodule.mul_le.2 fun m hm z hz => Submodule.mul_mem_mul hm ?_
    exact (Submodule.mul_le.2 fun u hu v wed_100 =>
      mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 (mul_mem_weight_filtration_add_2 hu wed_100) b hb).trans hk) hz
  exact hle (Submodule.mul_mem_mul hx hy)

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition in
theorem w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.indicator_decomposition_support_bound : w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.exists_homogeneous_filtered_witness := by
  intro s n k θ a κ h_arg_9786 p _ h_lt_653 K _ _ _ α β _ _ den num σ _ _ e M E k₁ k₂ Q γ hn hcard hθ he h_loc_22416 h_ne_zero_368 hQ hγ hk hH
  classical
  have lie_bracket_eq_zero_of_ne : Function.Injective fun x : σ => (Sum.inl (e x) : α ⊕ β) := Sum.inl_injective.comp he
  have h1 : ∀ _ : σ, 1 ≤ n := fun _ => hn
  have hsum : ∑ _l : σ, (n - 1) ≤ s * (n - 1) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hcard
  have hγ' : ((a + θ : ℕ) : ℝ) * γ ≤ (((a + θ) * k : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg _)
  obtain ⟨h₀, δ, hh₀, hhom, hδ, h_loc_11879⟩ := h_arg_9786 p h_lt_653 K σ (fun _ => n) (Q ^ (a + θ)) ((a + θ : ℕ) * γ) h1 hsum
    (pow_ne_zero _ h_ne_zero_368) (pow_mem_weighted_polynomial_subspace hQ _) hγ'
  have h_loc_16210 : disjoint_average_norm_dist_bounds p (fun _ : σ => n) K h₀ ∈ weighted_polynomial_subspace p (fun _ : σ => n) K 1 δ := homogeneous_transform_mem h1 hhom
  have hG := exists_filtered_derivative_representation (pow_mem_weighted_polynomial_subspace hQ _) h_loc_16210 h_loc_11879
  obtain ⟨s₀⟩ := ‹Nonempty σ›
  set B := disjoint_average_norm_dist_bounds p (fun _ : σ => n) K (X s₀ ^ (κ - δ)) with h_arg_4920
  have hB : B ∈ weight_filtration_1 p (fun _ : σ => n) K 1 (κ - δ : ℕ) :=
    mem_iff_support_weight_le.2 fun b hb => (mem_weighted_polynomial_subspace_iff.1 (homogeneous_transform_mem h1 (isHomogeneous_X_pow s₀ (κ - δ))) b hb).le
  have h_le_6975 : ((κ - δ : ℕ) : ℝ) + δ = κ := by rw [← Nat.cast_add, Nat.sub_add_cancel hδ]
  have h_loc_10794 : (2 * ((s * (n - 1) : ℕ) : ℝ)) ≤ (θ : ℝ) - 1 := by
    have h2 : ((2 * (s * (n - 1)) + 1 : ℕ) : ℝ) ≤ θ := by
      exact_mod_cast (show 2 * (s * (n - 1)) + 1 ≤ θ by rw [← mul_assoc]; exact hθ)
    push_cast at h2 ⊢
    linarith
  let Φ : AnalyticCoordinateData K n σ →ₗ[K] AnalyticCoordinateData K n (α ⊕ β) :=
    (LinearMap.mulLeft K (sum_coordinate_data p K n (β := β) den ^ E)).comp
      ((pull p K n fun x : σ => (Sum.inl (e x) : α ⊕ β)).toLinearMap.comp (LinearMap.mulLeft K B))
  have hΦ : Φ (disjoint_average_norm_dist_bounds p (fun _ : σ => n) K h₀) ∈ M * weight_filtration_1 p _ K 1 (k₂ : ℝ) := by
    refine (Submodule.span_le (p := (M * weight_filtration_1 p _ K 1 (k₂ : ℝ)).comap Φ)).2 ?_ hG
    rintro x ⟨I, hI, A, hA, rfl⟩
    have h_loc_10835 : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (θ : ℝ) - 1 := by
      push_cast at hI h_loc_10794 ⊢
      linarith
    have hBA : B * A ∈ weight_filtration_1 p (fun _ : σ => n) K 1 κ := by
      have := mul_mem_weight_filtration_add_2 hB hA
      rwa [h_le_6975] at this
    have positive_matrix_family_data := (h_loc_22416 _ lie_bracket_eq_zero_of_ne).1 1 κ (B * A) hBA
    have hk' : (k₁ : ℝ) + κ ≤ k₂ := by exact_mod_cast hk
    have hmem := mul_mem_mul_weight_filtration M hk' (hH I h_loc_10835) positive_matrix_family_data
    show Φ (D p K I (Q ^ (a + θ)) * A) ∈ M * weight_filtration_1 p _ K 1 (k₂ : ℝ)
    simp only [Φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
    convert hmem using 1
    rw [map_mul, map_mul, map_mul]
    ring
  refine ⟨X s₀ ^ (κ - δ) * h₀, mul_ne_zero (pow_ne_zero _ (X_ne_zero s₀)) hh₀, ?_, ?_⟩
  · have := (isHomogeneous_X_pow s₀ (κ - δ)).mul hhom
    rwa [Nat.sub_add_cancel hδ] at this
  · rw [← (h_loc_22416 _ lie_bracket_eq_zero_of_ne).2.2.2.1, map_mul]
    exact hΦ
