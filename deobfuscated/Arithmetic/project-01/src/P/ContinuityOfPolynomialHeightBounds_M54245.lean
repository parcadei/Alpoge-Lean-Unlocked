import P.BoundedLatticePairsOfMem_M20449
import P.ExistsBoundedRadicalCertificate_M24707

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector
open AnalyticDerivationBounds

theorem continuity_of_polynomial_height_bounds : PolynomialHeightCalculus → weighted_element_condition_at_zero → weighted_family_intertwiner_kernel_bounds := by
  intro w tg n N d a J _ θ ha hθ
  have of := w.analytic_subfield_condition
  have hg := w.C1
  have exists_injective_matrix_extension := w.vanishing_of_many_curve_points_2
  have eigenvalue_valuation_eq_of_integral_left_mul := w.box_residue
  have tg := fun k => tg n N d a J θ ha hθ k
  obtain ⟨m, 𝒢, Z, Y, ε, Γ, π, Ω, K, h⟩ := hθ
  have h := fun {k : ℕ} {U : Set (E k)} {G} (F : ProjectiveVarieties_1.SmoothHomogeneousFamily n d a 0 U G) t (ht : t ∈ U) => h (G t) (by
    obtain ⟨Z', ε', p⟩ := w.spanning_family_vanishing_criterion n N _ d a 0 J _ _ F t ht
    obtain ⟨e, γ, -, c⟩ := F.canonical
    obtain ⟨Γ', q, -⟩ := w.AnalyticPolynomials_1 n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pj : ∀ {k : ℕ} {U : Set (E k)} {G}, ProjectiveVarieties_1.SmoothHomogeneousFamily n d a 0 U G → ∀ t ∈ U, HomogeneousMetricData d (G t) (Z (G t)) (ε (G t)) :=
    fun F t ht => (h F t ht).1
  have up := fun {k : ℕ} {U : Set (E k)} {G} (F : ProjectiveVarieties_1.SmoothHomogeneousFamily n d a 0 U G) t (ht : t ∈ U) =>
    (w.polynomial_differentiation_condition_1 n a _ _ _ _ _ (h F t ht).2.1).2.2.2.2.1
  have key : ∀ {k : ℕ} {U : Set (E k)} {G}, ProjectiveVarieties_1.SmoothHomogeneousFamily n d a 0 U G → ∀ t ∈ U, ∀ v, ∃ μ, bounded_algebraic_relation d (G t) (has_deriv_at_matrix_subst d G t v) (ε (G t)) μ ∧
      continuous_linear_family_condition_1 (μ ∘ π (G t)) ∧ ∃ β : Fin (K (G t)).exi_111 → Completion (K (G t)).S, (K (G t)).P.IntegralDifferentialBasis β ∧
        ‖exists_rational_intertwiner_of_weight_vanishing d θ G t v‖ = (√((K (G t)).exi_111 : ℝ))⁻¹ * ‖exi_110 (completion_tuple β ((K (G t)).translated_coordinate_estimate (μ ∘ π (G t))))‖ := fun {k U G} F t ht v => by
    obtain ⟨μ, hμ⟩ := (eigenvalue_valuation_eq_of_integral_left_mul.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) t ht v).1
    obtain ⟨β, ι, f, e⟩ := (h F t ht).2.2 _ rfl
    refine ⟨μ, hμ, (up F t ht μ).1 ((eigenvalue_valuation_eq_of_integral_left_mul.1 n N d J _ _ _ _ (pj F t ht)).2.2 μ hμ).1, β, f, ?_⟩
    rw [exists_rational_intertwiner_of_weight_vanishing, e _ μ hμ, norm_smul, ι.norm_map, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨4 / ((n : ℝ) + 1) ^ 2, by positivity, fun k U G F v w s hs => ?_, fun k U G F y hy p v => ?_,
    fun k U G G' g F F' g1 g2 y hy v => ?_, ?_⟩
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
    obtain ⟨Φ, μ₀, evr_100, blm_100, def_100, par_102⟩ := w.AnalyticDerivative_2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) G' g y v _ _ μ μ'
      F' g1 g2 hy (pj F' y hy) v1 v1'
    have commuting_span_involution_bound := (h F y hy).2.1
    have h_loc_15329 := (h F' y hy).2.1
    obtain ⟨Ψ, hΨ⟩ := w.is_adjoint_weight_basis n a _ _ _ _ _ commuting_span_involution_bound _ _ _ _ _ Φ h_loc_15329 ((w.PolynomialSpecialization_18 n a _ _ _ _ Φ h_loc_15329.analytic_germ_comparison_1 commuting_span_involution_bound.analytic_germ_comparison_1).1 evr_100)
    obtain ⟨l1, exists_square_decomposition_of_quartic, exi_119⟩ := w.polynomial_differential_condition_15 n a _ _ _ _ _ commuting_span_involution_bound _ _ _ _ _ Φ Ψ h_loc_15329 hΨ
    have exi_119 := exi_119 μ μ₀ def_100
    have par_102 : continuous_linear_family_condition (μ₀ ∘ π (G' y) - μ' ∘ π (G' y)) := (up F' y hy (μ₀ - μ')).2.1 par_102
    obtain ⟨c1, c2⟩ := w.matrix_index_list_1 n _ 𝒢 _ (K (G y)) _ (K (G' y)) Ψ (l1 evr_100) (exists_square_decomposition_of_quartic blm_100)
    rw [e, e', c2 _ _ β β' f f' _ _ exi_119, (of n _ 𝒢 _ (K (G' y)) _ β' f' _ _
      (fun x => (exi_119 x).elim fun _ u => u.elim fun W u => ⟨_, W, u.2⟩) k').2.1 par_102]
    exact congrArg (fun r : ℕ => (√(r : ℝ))⁻¹ * _) c1.symm
  · obtain ⟨B, e, constantZero_1, hB⟩ := w.AbsoluteValueDifferentiation n N d
    refine ⟨n * B, e, 2, fun k U G F y hy v R ρ maximal_valuation_difference family_projection_1 h1 h2 => ?_⟩
    have local_pair_relation : 0 ≤ R := zero_le_one.trans maximal_valuation_difference
    rcases family_projection_1.eq_or_lt with rfl | h_loc_7310
    · rw [zero_pow two_ne_zero, mul_zero]
      positivity
    obtain ⟨μ, v1, shifted_commutator_sandwich_eq_zero, β, f, e⟩ := key F y hy v
    rw [← le_div_iff₀ (by positivity), e, mul_assoc, mul_div_assoc]
    refine definable_coordinate_bounds (Nat.cast_nonneg _) (by positivity) ((of n _ 𝒢 _ (K (G y)) _ β f _ _ shifted_commutator_sandwich_eq_zero shifted_commutator_sandwich_eq_zero).2.2 _ (by positivity) fun x u => ?_)
    rw [(h F y hy).2.1.g]
    exact hB J _ _ _ _ μ R ρ (pj F y hy) v1 maximal_valuation_difference h_loc_7310 h1 h2 _ u

end ProjectiveVarieties_1.centralizes_rational_vector
