import P.ExistsBoundedReductionOfLocalBounds_M42699

open Filter Topology Metric MvPolynomial
open scoped InnerProductSpace

namespace SmoothHypersurfaces_1.centralizes_rational_vector

theorem differential_matrix_bound_of_liouville : SearchEncodingBounds → form_perturbation_gradient_bound → analytic_measure_condition_1 → radical_certificate_analytic_extension → Liouville → norm_invariance_under_substitution := by
  intro sl op la fa li n d r c θ d1 m exists_scalar_matrix g F ξ transfer_definable_iff_from_distinguished_model un definable_of_prime_presentations hξ
  have ge : ∀ P : GeneratedDegreeBound n, P.IsHomogeneous d → ∀ s, CompatibleValuedDerivations d (fun t => subst (g t) P) s := fun P h s =>
    (fa n d).1 g (fun _ => P) s (fun i j => (transfer_definable_iff_from_distinguished_model i j).analyticAt s) ⟨fun _ => analyticAt_const, .of_forall fun _ => h⟩
  have sf : ∀ P t, IsForm_1 d P → IsForm_1 d (subst (g t) P) := fun P t h => ⟨(la ℂ n d (g t) 1 P).2.2.1 h.1, (la ℂ n d (g t) 1 P).2.2.2.1 (un t) h.2⟩
  have q : ∀ v : EuclideanSpace ℂ (Fin r × Fin r), (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v
  have q' : ∀ v : EuclideanSpace ℂ (Fin r × Fin r), vector_family_size (fun _ : Fin 1 => v) = ‖v‖ ^ 2 := fun v => by
    rw [vector_family_size, Matrix.det_unique]
    exact q v
  obtain ⟨δ, δ0, ε, -, ho⟩ := op n d F d1 definable_of_prime_presentations
  have s0 : 0 ≤ size ξ := (norm_nonneg _).trans ((sl n d).1 ξ ξ 0 0).1
  obtain ⟨R, local_pair_relation, hR⟩ : ∃ R > (0 : ℝ), R * (size ξ + 1) = δ := ⟨δ / (size ξ + 1), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (li (fun t => ‖θ (subst (g t) F) (subst (g t) ξ)‖ ^ 2) (2 * R ^ 2 / (R ^ 2 - ‖(0 : ℂ) - 0‖ ^ 2) ^ 2 / c)
    (continuous_iff_continuousAt.2 fun s => ?_) (fun t => ⟨sq_nonneg _, (le_div_iff₀' m.pos).2 ?_⟩) (fun s p => ?_) 1 0)
  · have a := ((sl n d).2.2.2 _ s (ge ξ hξ s)).1
    have := (Complex.continuous_re.tendsto _).comp (m.cont ℂ (𝓝 s) _ _ _ _ _ _ (sf F s definable_of_prime_presentations).2 ((sl n d).2.2.2 _ s (ge F definable_of_prime_presentations.1 s)).1 a a)
    simp only [Function.comp_def, q] at this
    exact this
  · have v : ∀ s α, HasDerivAt (fun s : ℂ => (subst (g t) F + s • subst (g t) ξ).coeff α) ((subst (g t) ξ).coeff α) s := fun s α =>
      (hasDerivAt_mul_const ((subst (g t) ξ).coeff α)).const_add ((subst (g t) F).coeff α)
    have := exists_scalar_matrix (fun s => subst (g t) F + s • subst (g t) ξ) (subst (g t) ξ) 0 0 R (fun α s _ => (v s α).differentiableAt.differentiableWithinAt) (fun s u => by
      rw [show subst (g t) F + s • subst (g t) ξ = subst (g t) (F + s • ξ) by rw [subst, subst, subst, map_add, map_smul]]
      refine sf _ t (ho _ ((homogeneousSubmodule _ ℂ d).smul_mem s hξ) ?_).1
      rw [((sl n d).1 ξ ξ s 0).2.2]
      nlinarith [mem_ball_zero_iff.1 u, norm_nonneg s]) (mem_ball_self local_pair_relation) (v 0)
    simpa only [zero_smul, add_zero] using this
  · obtain ⟨η, -, b⟩ := ((sl n d).2.2.2 _ s (ge F definable_of_prime_presentations.1 s)).2.1
    have := (m.support 1 _ (fun _ t => subst (g t) ξ) (η s) s (ge F definable_of_prime_presentations.1 s) (sf F s definable_of_prime_presentations).2 (fun _ => ge ξ hξ s) b.self_of_nhds (p.trans_eq (q' _).symm)).1
    simp only [q'] at this
    exact this

end SmoothHypersurfaces_1.centralizes_rational_vector
