import P.HomogeneousEliminationData_M21129

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector

namespace AnalyticDerivationBounds
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem g_of_lefschetz_and_symmetric_operators {p r : ℕ} {x : Fin p → V} {y : Fin p → W} (h : ∀ i j, ⟪x i, x j⟫_ℂ = (r : ℂ)⁻¹ * ⟪y i, y j⟫_ℂ) :
    vector_family_size x = (r : ℝ)⁻¹ ^ p * vector_family_size y := by
  have e : Matrix.gram ℂ x = (r : ℂ)⁻¹ • Matrix.gram ℂ y := Matrix.ext h
  rw [vector_family_size, e, det_smul, Fintype.card_fin, vector_family_size, ← Complex.re_ofReal_mul]
  push_cast
  rfl

theorem exists_bounded_radical_certificate {r : ℕ} {x : V} {y : W} (h : ⟪x, x⟫_ℂ = (r : ℂ)⁻¹ * ⟪y, y⟫_ℂ) : ‖x‖ ^ 2 = ‖y‖ ^ 2 / r := by
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective ?_
  push_cast
  exact h.trans (div_eq_inv_mul _ _).symm

theorem ana_100 {Ψ h_loc_7724 : ℂ → ℝ} {t₀ : ℂ} {κ l : ℝ} (h : local_growth_condition Ψ t₀ κ) (p : 0 < l) (e : ∀ᶠ t in 𝓝 t₀, h_loc_7724 t = l * Ψ t) :
    local_growth_condition h_loc_7724 t₀ κ := by
  obtain ⟨g, C, a, b, c⟩ := h
  refine ⟨fun t => (Real.log l : ℂ) + g t, C, analyticAt_const.add a, ?_, (c.and e).mono fun t u => ?_⟩
  · rw [Complex.add_re, Complex.ofReal_re, Real.exp_add, Real.exp_log p, b, e.self_of_nhds]
  · rw [Complex.add_re, Complex.ofReal_re, add_assoc, add_sub_assoc, Real.exp_add, Real.exp_log p, u.2]
    exact mul_le_mul_of_nonneg_left u.1 p.le

theorem definable_coordinate_bounds {r x y : ℝ} (p : 0 ≤ r) (q : 0 ≤ y) (h : x ^ 2 ≤ r * y ^ 2) : (√r)⁻¹ * x ≤ y :=
  inv_mul_le_of_le_mul₀ (Real.sqrt_nonneg r) q ((abs_le_of_sq_le_sq' (by rwa [mul_pow, Real.sq_sqrt p]) (by positivity)).2)
end AnalyticDerivationBounds
open AnalyticDerivationBounds

theorem analytic_differentiation_of_auxiliary_bounds : differential_continuity_hypothesis → differentiability_condition_33 → nilpotent_family_inner_product_continuity → analytic_vector_family_local_growth → exists_homogeneous_metric_data_3 → weighted_evaluation_condition → derivative_bound_condition_1 → differential_generator_condition → analytic_differentiation_bound → exists_intertwiner_kernel_bounds := by
  intro of mul_vec_mem_ideal_1 hg exists_injective_matrix_extension valuation_bound_polynomial_eval eigenvalue_valuation_eq_of_integral_left_mul exists_uniform_adjoint_residual_bound vb tg n N d J _ θ hθ a b
  have tg := fun k => tg n N d J θ hθ k a b
  obtain ⟨m, Γ, Z, ε, K, h⟩ := hθ
  have pj : ∀ {k : ℕ} {U : Set (E k)} {G}, ProjectiveVarieties_1.SmoothHomogeneousFamily n d a b U G → ∀ t ∈ U, HomogeneousMetricData d (G t) (Z (G t)) (ε (G t)) := fun F t ht =>
    (h _ (valuation_bound_polynomial_eval n N _ d a b J _ _ F t ht)).1
  have key : ∀ {k : ℕ} {U : Set (E k)} {G}, ProjectiveVarieties_1.SmoothHomogeneousFamily n d a b U G → ∀ t ∈ U, ∀ v, ∃ μ, bounded_algebraic_relation d (G t) (has_deriv_at_matrix_subst d G t v) (ε (G t)) μ ∧ continuous_linear_family_condition_1 μ ∧
      ∃ β : Fin (K (G t)).exi_111 → Completion (K (G t)).S, (K (G t)).P.IntegralDifferentialBasis β ∧
        ‖exists_rational_intertwiner_of_weight_vanishing d θ G t v‖ = (√((K (G t)).exi_111 : ℝ))⁻¹ * ‖exi_110 (completion_tuple β ((K (G t)).translated_coordinate_estimate μ))‖ := fun {k U G} F t ht v => by
    obtain ⟨μ, hμ⟩ := (eigenvalue_valuation_eq_of_integral_left_mul.2 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) t ht v).1
    obtain ⟨β, ι, f, e⟩ := (h _ (valuation_bound_polynomial_eval n N _ d a b J _ _ F t ht)).2 _ rfl
    refine ⟨μ, hμ, ((eigenvalue_valuation_eq_of_integral_left_mul.1 n N d J _ _ _ _ (pj F t ht)).2.2 μ hμ).1, β, f, ?_⟩
    rw [exists_rational_intertwiner_of_weight_vanishing, e _ μ hμ, norm_smul, ι.norm_map, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨4 / ((n : ℝ) + 1) ^ 2, by positivity, fun k U G F v w s hs => ?_, fun k U G F y hy p v => ?_, fun k U G G' g F F' g1 g2 y hy v => ?_, ?_⟩
  · obtain ⟨r, O, θ', 𝓗, o, H, e⟩ := tg k U G F s hs
    exact ((continuousAt_const.mul (((hg _ n r O θ' 𝓗 H).2 s o).1 v w)).congr
      (eventually_of_mem (H.isOpen.mem_nhds o) fun t ht => (e t ht v w).symm)).continuousWithinAt
  · obtain ⟨r, O, θ', 𝓗, o, H, e⟩ := tg k U G F y hy
    have e1 : ∀ t ∈ O, compact_chart_density_gluing d θ G t = (r : ℝ)⁻¹ ^ k * vector_family_size fun i => exi_110 (θ' t (Pi.single i 1)) := fun t ht => g_of_lefschetz_and_symmetric_operators fun i j => e t ht _ _
    have ana_103 : AnalyticAt ℂ (fun s : ℂ => y + s • v) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have e2 : deriv (fun s : ℂ => y + s • v) 0 = v := (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y).deriv.trans (one_smul _ _)
    have spe_100 : y + (0 : ℂ) • v = y := by rw [zero_smul, add_zero]
    rw [e1 y o] at p
    have p1 := (mul_pos_iff.1 p).resolve_right fun u => u.1.not_ge (by positivity)
    have := exists_injective_matrix_extension _ n r O θ' 𝓗 H k (fun s : ℂ => y + s • v) (fun i _ => Pi.single i 1) 0 ana_103
    simp only [e2, spe_100] at this
    rw [exists_bounded_radical_certificate (e y o v v)]
    refine ana_100 ((this o (fun _ => analyticAt_const) p1.2).2 ?_) p1.1
      ((ana_103.continuousAt.eventually (H.isOpen.mem_nhds (show y + (0 : ℂ) • v ∈ O by rwa [spe_100]))).mono fun t ht => e1 _ ht)
    rw [pi_eq_sum_univ' v, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨μ, v1, -, β, f, e⟩ := key F y hy v
    obtain ⟨μ', v1', k', β', f', e'⟩ := key F' y hy v
    obtain ⟨Φ, μ₀, evr_100, blm_100, def_100, par_102⟩ := exists_uniform_adjoint_residual_bound n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) G' g y v _ _ μ μ' F' g1 g2 hy (pj F' y hy) v1 v1'
    obtain ⟨c1, c2⟩ := mul_vec_mem_ideal_1 n _ Γ _ (K (G y)) _ (K (G' y)) Φ evr_100 blm_100
    rw [e, e', c2 _ _ β β' f f' μ μ₀ def_100, (of n _ Γ _ (K (G' y)) _ β' f' μ₀ μ' (fun x => (def_100 x).elim fun _ u => u.elim fun W u => ⟨_, W, u.2⟩) k').2.1 par_102]
    exact congrArg (fun r : ℕ => (√(r : ℝ))⁻¹ * _) c1.symm
  · obtain ⟨B, e, constantZero_1, hB⟩ := vb n N d
    refine ⟨n * B, e, 2, fun k U G F y hy v R ρ maximal_valuation_difference family_projection_1 h1 h2 => ?_⟩
    have local_pair_relation : 0 ≤ R := zero_le_one.trans maximal_valuation_difference
    rcases family_projection_1.eq_or_lt with rfl | h_loc_7310
    · rw [zero_pow two_ne_zero, mul_zero]
      positivity
    obtain ⟨μ, v1, shifted_commutator_sandwich_eq_zero, β, f, e⟩ := key F y hy v
    rw [← le_div_iff₀ (by positivity), e, mul_assoc, mul_div_assoc]
    exact definable_coordinate_bounds (Nat.cast_nonneg _) (by positivity) ((of n _ Γ _ (K (G y)) _ β f μ μ shifted_commutator_sandwich_eq_zero shifted_commutator_sandwich_eq_zero).2.2 _ (by positivity) (hB J _ _ _ _ μ R ρ (pj F y hy) v1 maximal_valuation_difference h_loc_7310 h1 h2))

end ProjectiveVarieties_1.centralizes_rational_vector
