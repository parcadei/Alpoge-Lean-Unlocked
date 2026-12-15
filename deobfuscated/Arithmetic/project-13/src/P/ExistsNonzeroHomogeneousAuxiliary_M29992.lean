module
public import P.ExistsUniformPlaceBound_M16865
public import P.DisjointAverageNormDistBounds_M58801

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

theorem exists_nonzero_homogeneous_auxiliary : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r : ℕ), r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      disjoint_average_norm_dist_bounds p _ K h ∈ perturbed_joint_filtration p K m r l (8 * (m + 1) ^ 2 : ℕ) s₀ δ := by
  obtain ⟨s₀, hs⟩ := exists_uniform_place_bound
  refine ⟨s₀ + 1, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hs l
  obtain ⟨κ, hκ⟩ := exists_large_prime_threshold (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s₀)))
  refine ⟨m, κ, fun p _ K _ _ _ r hr hp => ?_⟩
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := exists_nonzero_weight_component hP hP0
  have h_le_479 : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s₀)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_iff_support_weight_le.1 (adjoint_filtration_le_weight_filtration h1) a ha
    rw [mem_weighted_polynomial_subspace_iff.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, log_height_linear_family, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (exponent_vector 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ h_le_479
  refine ⟨h, δ, log_height_linear_family, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (exists_filtered_derivative_representation hγ (homogeneous_transform_mem (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := deriv_mem_joint_filtration h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end Ari_102.Pri_101.PolynomialElimination_2
