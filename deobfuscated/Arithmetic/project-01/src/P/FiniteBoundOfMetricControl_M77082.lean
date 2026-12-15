import P.ExistsBoundedReductionOfLocalBounds_M42699

open Filter Topology Metric
open scoped InnerProductSpace

namespace SmoothHypersurfaces_1.centralizes_rational_vector

theorem finite_bound_of_metric_control : SearchEncodingBounds → analytic_differentiability_condition → bilinear_growth_of_intertwiner_bounds := by
  intro sl padic_series_coeff n d r c θ m Φ η t₀ t R transfer_definable_iff_from_distinguished_model definable_of_prime_presentations ht wed_100
  obtain ⟨V, hV⟩ : ∃ V : ℂ → GeneratedDegreeBound n, ∀ s ξ, curve_at_point_condition Φ ξ s → V s = ξ := ⟨fun s => Classical.epsilon (curve_at_point_condition Φ · s), fun s ξ h =>
    MvPolynomial.ext _ _ fun α => (Classical.epsilon_spec (p := (curve_at_point_condition Φ · s)) ⟨ξ, h⟩ α).unique (h α)⟩
  have g : ∀ s ∈ ball t₀ R, CompatibleValuedDerivations d Φ s := fun s u => ⟨fun α => (transfer_definable_iff_from_distinguished_model α).analyticAt (isOpen_ball.mem_nhds u),
    mem_of_superset (isOpen_ball.mem_nhds u) fun x v => (definable_of_prime_presentations x v).1⟩
  have k : ∀ s ∈ ball t₀ R, CompatibleValuedDerivations d V s ∧ curve_at_point_condition Φ (V s) s := fun s u => by
    obtain ⟨ξ, a, b⟩ := ((sl n d).2.2.2 Φ s (g s u)).2.1
    have e : ∀ᶠ x in 𝓝 s, ξ x = V x := b.mono fun x h => (hV x _ h).symm
    refine ⟨⟨fun α => (a.1 α).congr (e.mono fun x h => congrArg (fun F : GeneratedDegreeBound n => F.coeff α) h), (a.2.and e).mono fun x h => ?_⟩, ?_⟩
    · rw [← h.2]
      exact h.1
    · rw [← e.self_of_nhds]
      exact b.self_of_nhds
  have q : ∀ v : EuclideanSpace ℂ (Fin r × Fin r), (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v
  have q' : ∀ v : EuclideanSpace ℂ (Fin r × Fin r), vector_family_size (fun _ : Fin 1 => v) = ‖v‖ ^ 2 := fun v => by
    rw [vector_family_size, Matrix.det_unique]
    exact q v
  rw [← hV t η wed_100]
  refine padic_series_coeff (fun s => ‖θ (Φ s) (V s)‖ ^ 2) t₀ R c m.pos (fun s u => ContinuousAt.continuousWithinAt ?_) (fun s u p => ?_) t ht
  · have a := ((sl n d).2.2.2 V s (k s u).1).1
    have := (Complex.continuous_re.tendsto _).comp (m.cont ℂ (𝓝 s) Φ V V _ _ _ (definable_of_prime_presentations s u).2 ((sl n d).2.2.2 Φ s (g s u)).1 a a)
    simp only [Function.comp_def, q] at this
    exact this
  · have := (m.support 1 Φ (fun _ => V) (V s) s (g s u) (definable_of_prime_presentations s u).2 (fun _ => (k s u).1) (k s u).2 (p.trans_eq (q' _).symm)).2
      (Submodule.subset_span ⟨0, rfl⟩)
    simp only [q'] at this
    exact this

end SmoothHypersurfaces_1.centralizes_rational_vector
