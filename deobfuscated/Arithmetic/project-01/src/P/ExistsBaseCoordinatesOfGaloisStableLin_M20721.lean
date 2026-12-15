import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.ExistsExponentialCountingParameters_M18145
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P
open CategoryTheory AlgebraicGeometry int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix Module Additive NumberField
open w_arith.AbelianHeights_1 (AbelianVariety_1)

theorem CoprimeTripleSequence.exists_base_coordinates_of_galois_stable_line {K : Ground_1} {A : AbelianVariety_1 K} (g : compatible_group_actions K) (P : CanonicalHeights_1.cartier_image_condition A) : g • up A P = up A P := PairedCoreHypotheses.WittCoordinateLift.ext (by
  show Spec.map (CommRingCat.ofHom (g.1 : Q →+* Q)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Q)) ≫ (toMul P).left =
    Spec.map (CommRingCat.ofHom (algebraMap K Q)) ≫ (toMul P).left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, PairedCoreHypotheses.automorphism_fixes_base_map])

theorem reduction_of_canonical_height_hypotheses (canonical_height_bound : CanonicalHeights_1.uniform_height_difference_bound) (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (canonical_height_estimate_of_hypotheses : CanonicalHeights_1.fixed_point_of_field_action_compatibility) (canonical_height_group_property : CanonicalHeights_1.arithmetic_differential_hypothesis) (homogeneous_system_of_integral_extension : CanonicalHeights_1.etale_solution_specialization_lift) (scalar_tower_polynomial_comparison : CanonicalHeights_1.dedekind_number_field_condition_21) (isolate_weight_component : CanonicalHeights_1.prime_ideal_condition_9) (ind : CanonicalHeights_1.analytic_differentiability_condition_3) (binary_quadratic_form : CanonicalHeights_1.linear_lift_of_pushforward) (gen : CanonicalHeights_1.product_locus_dimension_bound_1)
    (exists_generators_and_derivations : CanonicalHeights_1.exists_compatible_level_operators) (rat : CanonicalHeights_1.theta_valuation_condition) : CanonicalHeights_1.dedekind_field_hypothesis_7 := by
  intro K _ A m c s hA t H t0 ge tendsto_diagonal_of_uniform
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := homogeneous_system_of_integral_extension _ s.e s.W s.κ s.ε s.θ s.dyadic_quadratic_valuation_bound
  have dyadic_quadratic_valuation_bound := exists_generators_and_derivations K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, -, spe_100, -⟩ := isolate_weight_component K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨ist_101, ite_101, -, fou_104, -⟩ := hF (ψ 4) (e1 4).1
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, -⟩ := (scalar_tower_polynomial_comparison K A m c).2.2 s.y s.emb.scalar_tower_polynomial_comparison
  obtain ⟨N, is_compatible_lie_extension, height_one_prime_weight, hN⟩ := canonical_height_estimate_of_hypotheses _ T _ s.k _ _ x _ τ dyadic_quadratic_valuation_bound K (TranslatedThresholdFamily A) (fun γ => DistribMulAction.toAddEquiv (TranslatedThresholdFamily A) (exists_independent_descent le_rfl γ)) (F (ψ 4))
    (up A '' {P | c.iff_exists_bounded_block_data P ≤ t}) (17 * t) H (fou_104 spe_100) (mul_nonneg (by norm_num) t0) tendsto_diagonal_of_uniform (by
      rintro _ ⟨P, hP, rfl⟩
      obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt (ψ 4) (e1 4).1 _ 1 ist_101 (e1 4).2 P
      have hP' : c.iff_exists_bounded_block_data P ≤ t := hP
      rw [Nat.cast_one] at r2
      exact ⟨fun γ => CoprimeTripleSequence.exists_base_coordinates_of_galois_stable_line _ P, r1, r2.trans (by linarith)⟩)
  obtain ⟨S, s1, s2⟩ := CoprimeTripleSequence.exists_prime_support_log_norm_le K N is_compatible_lie_extension
  refine ⟨S, fun w hw γ hγ ⟨p, hp, e, h1, h2⟩ n P hn hP => ?_, ?_⟩
  · obtain ⟨v, v1, v2, v3⟩ := CoprimeTripleSequence.height_data_reindex e
    have nd : ∀ n : ℕ, (n : 𝓞 K) ∉ w.asIdeal → ¬ p ∣ n := fun n a d => a ((h1 _).2 (by simpa using (v3 n).1 d))
    obtain ⟨σ, hσ⟩ : ∃ σ : Q ≃ₐ[K] Q, σ = AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) hγ := ⟨_, rfl⟩
    have key : ∀ P' ∈ AddSubgroup.closure {P' | ∃ (f : period_endomorphism_algebra A) (b : TranslatedThresholdFamily A) (n' : ℕ), IsMonHom f ∧ b ∈ is_algebraic_of_mem_adjoin_1 s.y (AddSubgroup.closure (up A '' {P | c.iff_exists_bounded_block_data P ≤ t})) ∧
        ¬ p ∣ n' ∧ n' • b = 0 ∧ P' = push f b}, exists_independent_descent le_rfl σ • P' = P' := fun P' h => by
      induction h using AddSubgroup.closure_induction with
      | mem _ h =>
        obtain ⟨f, b, n', f1, evr_100, blm_100, def_100, rfl⟩ := h
        have par_102 : exists_independent_descent le_rfl σ • b = b := hN v v1 ((v3 N).2 (nd N (s1 w hw))) σ n' b (fun z a => by rw [v2] at a ⊢; rw [hσ]; exact h2 z a) ((v3 n').2 blm_100) def_100
          (((canonical_height_group_property (TranslatedThresholdFamily A) _ _ s.y (x ∘ F (ψ 4)) σ.toRingEquiv (DistribMulAction.toAddEquiv (TranslatedThresholdFamily A) (exists_independent_descent le_rfl σ)) (fun a => ⟨c1 a, (dyadic_quadratic_valuation_bound.ext L hL).ne _⟩) c2 ite_101
            (curve_point_vanishing_of_fiber_hypotheses (exists_independent_descent le_rfl σ))).1 _).2 evr_100)
        rw [← (binary_quadratic_form K A m c s f f1).2.1, par_102]
      | zero => exact smul_zero _
      | add _ _ _ _ a b => rw [smul_add, a, b]
      | neg _ _ a => rw [smul_neg, a]
    have := key P (gen K A m c s _ ge p n hp.out (nd n hn) P hP)
    rw [hσ] at this
    exact this
  · exact CoprimeTripleSequence.exists_exponential_counting_parameters _ _ _ _ _ finrank_pos s.fd.2 (canonical_height_bound.1 1 5 _ _ (by decide) (lt_ack_right 5 A.dim).le) (le_trans (le_add_left (by decide)) (canonical_height_bound.2.1 5 _))
      ((canonical_height_bound.2.2.1 5 _ _ le_rfl).trans ((canonical_height_bound.2.2.2.2.1 _ (by decide) _ (ack_pos 5 A.dim)).trans (CoprimeTripleSequence.ack_lower_bounds A.dim))) H t _ _
      ((hk _ Unit _ 0).1.trans (tendsto_diagonal_of_uniform 0 Fin.elim0)) t0 height_one_prime_weight s2

end CanonicalHeights_1.P
