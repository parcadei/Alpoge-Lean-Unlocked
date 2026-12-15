module
public import P.ExistsUniformPlaceBound_M16865
public import P.DisjointAverageNormDistBounds_M58801

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

theorem exists_nonzero_homogeneous_auxiliary : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ),
      h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      disjoint_average_norm_dist_bounds p _ K h ∈ perturbed_joint_filtration p K m r l (8 * (m + 1) ^ 2 : ℕ) s₀ δ := by
  obtain ⟨s, hs⟩ := exists_uniform_place_bound
  refine ⟨s + 1, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hs l
  have h_linIndep_45 : ∀ i : Fin 2, 1 ≤ exponent_vector 2 (m + 1) i := fun _ => Nat.succ_pos m
  obtain ⟨κ, hκ⟩ := exists_large_prime_threshold (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s)))
  refine ⟨m, κ, fun p _ K _ _ _ r hr h_lt_653 => ?_⟩
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨Q, γ, h_ne_zero_368, hQ, h_arg_13429⟩ := exists_nonzero_weight_component hP hP0
  have hγ : γ ≤ ((2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h_ne_zero_368
    have hle := mem_iff_support_weight_le.1 (adjoint_filtration_le_weight_filtration hQ) a ha
    have heq := mem_weighted_polynomial_subspace_iff.1 h_arg_13429 a ha
    push_cast at hle ⊢
    linarith
  obtain ⟨h, δ, log_height_linear_family, hh, hδ, hI⟩ :=
    hκ p h_lt_653 K (Fin 2) (exponent_vector 2 (m + 1)) Q γ h_linIndep_45 (by simp) h_ne_zero_368 h_arg_13429 hγ
  refine ⟨h, δ, log_height_linear_family, hh, hδ, Submodule.span_mono ?_ (exists_filtered_derivative_representation h_arg_13429 (homogeneous_transform_mem h_linIndep_45 hh) hI)⟩
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  have hI' : 2 * (m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ ((8 * (m + 1) ^ 2 : ℕ) : ℝ) := by
    push_cast at hIc ⊢
    have hm0 : (0 : ℝ) ≤ 2 * (m + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hIc hm0]
  have hD := deriv_mem_joint_filtration hQ hI'
  exact ⟨_, by exact_mod_cast hD, A, hA, rfl⟩

end Ari_102.Pri_101.PolynomialElimination_2
