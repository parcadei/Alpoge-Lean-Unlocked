import P.TrivialPolynomialReduction_M00775

open MvPolynomial Finsupp Ari_102.Pri_101.PolynomialElimination_2
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients

theorem multivariate_degree_property : polynomial_generators_of_integral_tests := by
  intro hE s m l hs hC p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hC p K r hr
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := exists_nonzero_weight_component hP hP0
  have h_le_479 : γ ≤ ((2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_iff_support_weight_le.1 (adjoint_filtration_le_weight_filtration h1) a ha
    rw [mem_weighted_polynomial_subspace_iff.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  have hN : 1 ≤ 2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) := by
    have : 0 < 8 * (m + 1) ^ 2 := by positivity
    have : 1 ≤ l + s := by omega
    nlinarith
  obtain ⟨h, δ, log_height_linear_family, hh, hδ, hI⟩ := hE p K 2 m _ P₁ γ hN hp h0 hγ h_le_479
  refine ⟨h, δ, log_height_linear_family, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (exists_filtered_derivative_representation hγ (homogeneous_transform_mem (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := deriv_mem_joint_filtration h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end w_arith.MultivariatePolynomialCoefficients
