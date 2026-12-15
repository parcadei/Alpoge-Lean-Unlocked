import P.DerivationEmbeddingInvariance_M42459
import P.ExistsUniformLocalOscillationBound_M92212
import P.AnalyticActionHypotheses_M12672
import P.AnalyticOnNhdOfDifferentiableOn_M11525
set_option autoImplicit false

open MvPolynomial
namespace CanonicalHeights_1.P.HolomorphicRegularity
variable {g n : ℕ} {I I' : Type} [Fintype I] [Fintype I'] {ϑ : (Fin g → ℂ) → I → ℂ} {h_loc_19482 : (Fin g → ℂ) → I' → ℂ}
theorem ana_103 (h : Differentiable ℂ ϑ) : AnalyticOnNhd ℂ ϑ Set.univ := ComplexArithmetic.K.analytic_on_nhd_of_line_differentiable isOpen_univ h.continuous.continuousOn fun u _ t => exists_branched_fibers_and_pullback h u t
theorem exi_114 {Λ Λ' : AddSubgroup (Fin g → ℂ)} {f : (Fin g → ℂ) → Fin n → ℂ} (exists_kernel_vector_or_bounded_multiplier : DualLieFrames.T.PeriodPairCorrespondence Λ) (le : Λ ≤ Λ') (integer_matrix_certificate_spec : DualLieFrames.T.ProjectiveLatticeEmbedding (RingHom.id ℂ) Λ' f)
    {H H' : Matrix (Fin g) (Fin g) ℂ} (t : DualLieFrames.T.ThetaTransformationLaw Λ H ϑ) (t' : DualLieFrames.T.ThetaTransformationLaw Λ H' h_loc_19482) (n0 : ∀ z, ϑ z ≠ 0) (h_loc_22588 : ∀ z, h_loc_19482 z ≠ 0) {p : I → ℂ} {p' : I' → ℂ}
    (p0 : p ≠ 0) (h_lt_1216 : p' ≠ 0) (h : ∀ m : MvPolynomial (I ⊕ I') ℂ, (∀ z (s s' : ℂ), eval (Sum.elim (s • ϑ z) (s' • h_loc_19482 z)) m = 0) → eval (Sum.elim p p') m = 0) :
    ∃ z, (∃ c : ℂ, p = c • ϑ z) ∧ ∃ c : ℂ, p' = c • h_loc_19482 z := by
  obtain ⟨K, submodule_size_bound, hK⟩ := exists_finite_valuation_cover_2 exists_kernel_vector_or_bounded_multiplier.2
  have q : ∀ w, ∀ l ∈ Λ, ∃ c : ℂ, f (w + l) = c • f w := fun w l m => (integer_matrix_certificate_spec.inj _ _).2 (by rw [add_sub_cancel_left]; exact le m)
  have co : ComplexArithmetic.K.AnalyticFamilyOnDomain (ι := fun _ : Unit => Fin n) Set.univ fun _ => f := by
    refine ⟨isOpen_univ, isPreconnected_univ, fun _ => ana_103 integer_matrix_certificate_spec.diff, fun u _ _ => integer_matrix_certificate_spec.ne u, ⟨K, submodule_size_bound, Set.subset_univ _, fun u _ => ?_⟩, fun u _ v r => ?_⟩
    · obtain ⟨w, m, l, scaled_det_eq_of_mem_span, rfl⟩ := hK u
      exact ⟨w, m, fun _ => q w l scaled_det_eq_of_mem_span⟩
    · obtain ⟨c, r⟩ := r ()
      exact integer_matrix_certificate_spec.scalar_eq_zero_of_tangent_relation u v c r
  obtain ⟨S, hS⟩ := ComplexArithmetic.K.AnalyticFamilyOnDomain.uniform_bound_of_compact_cover (ι := fun _ : Bool => I ⊕ I') (f := fun b z => exi_103 (ϑ z) (h_loc_19482 z) b) co (fun b => ana_103 (differentiable_oscillation_factor t.diff t'.diff b))
    (fun u _ => oscillation_bound_ne_zero (n0 u) (h_loc_22588 u)) ⟨K, submodule_size_bound, Set.subset_univ _, fun u _ => by
      obtain ⟨w, m, l, scaled_det_eq_of_mem_span, rfl⟩ := hK u
      obtain ⟨χ, -, a⟩ := t.eve_101 l scaled_det_eq_of_mem_span
      obtain ⟨χ', -, a'⟩ := t'.eve_101 l scaled_det_eq_of_mem_span
      exact ⟨w, m, pointwise_proportional_iff.2 ⟨⟨_, a w⟩, _, a' w⟩, fun _ => q w l scaled_det_eq_of_mem_span⟩⟩
  obtain ⟨z, -, hz⟩ := (hS (exi_103 p p') (oscillation_bound_ne_zero p0 h_lt_1216)).1 fun c m hm => by
    obtain ⟨m', a, a'⟩ := pull m c
    exact (a p p').symm.trans (h m' fun z s s' => (a' _ _ s s').trans
      ((hS (exi_103 (ϑ z) (h_loc_19482 z)) (oscillation_bound_ne_zero (n0 z) (h_loc_22588 z))).2 ⟨z, trivial, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun b => c b * cond b s s') m hm))
  exact ⟨z, pointwise_proportional_iff.1 hz⟩
end CanonicalHeights_1.P.HolomorphicRegularity

open CanonicalHeights_1.P.HolomorphicRegularity in
theorem CanonicalHeights_1.P.canonical_height_estimate : CanonicalHeights_1.even_theta_number_field_differential_condition := by
  intro g G _ e Λ u B I I' _ _ H H' ϑ y y' t n0 v all auxiliary_polynomial_substitution_1 η eta_pos η' h_arg_14091
  obtain ⟨h_loc_19482, t', h_loc_22588, v'⟩ := auxiliary_polynomial_substitution_1.ex
  obtain ⟨n, Λ', f, le, integer_matrix_certificate_spec⟩ := B.proj_comp_smul_add
  have w : ∀ a (d d' : CanonicalHeights_1.Q), ∃ z, ∃ s s' : ℂ, (fun i => e (Sum.elim (d • y a) (d' • y' a) i)) = Sum.elim (s • ϑ z) (s' • h_loc_19482 z) := fun a d d' => by
    obtain ⟨z, m⟩ := B.exists_theta_mem_mul_with_smul_identity a
    obtain ⟨c, p⟩ := v z a m
    obtain ⟨c', p'⟩ := v' z a m
    exact ⟨z, lift e (n0 z) (h_loc_22588 z) p p' d d'⟩
  constructor
  · intro h
    obtain ⟨z, ⟨c, p⟩, c', p'⟩ := exi_114 B.exists_kernel_vector_or_bounded_multiplier le integer_matrix_certificate_spec t t' n0 h_loc_22588 (nz e eta_pos) (nz e h_arg_14091) fun m hm => by
      obtain ⟨S, s1, s2⟩ := ComplexArithmetic.K.exists_finite_base_field_equations e m
      refine s1 _ fun P hP => eval_sum_eq_zero_map e (h P fun a _ d d' _ _ => s2 _ ?_ P hP)
      obtain ⟨z, s, s', q⟩ := w a d d'
      rw [q]
      exact hm z s s'
    obtain ⟨a, m⟩ := all z _ η (CanonicalHeights_1.P.HolomorphicRegularity.exi_104 (nz e eta_pos) p)
    obtain ⟨d, q⟩ := v z a m
    obtain ⟨d', q'⟩ := v' z a m
    exact ⟨a, exists_bounded_integral_realization e eta_pos p q, exists_bounded_integral_realization e h_arg_14091 p' q'⟩
  · rintro ⟨a, ⟨d, -, rfl⟩, d', -, rfl⟩ P hP
    obtain ⟨z, s, s', q⟩ := w a d d'
    refine (ev e _ P).1 ?_
    rw [q]
    refine congrFun (Continuous.ext_on (CanonicalHeights_1.P.HolomorphicRegularity.exists_linear_map_of_period_uniformization B.exists_kernel_vector_or_bounded_multiplier.2) (continuous_at_gram_of_coordinates e t.diff.continuous t'.diff.continuous s s' P) (continuous_const (y := (0 : ℂ))) ?_) z
    rintro x ⟨r, tendsto_inv_pow_at_top_zero, m⟩
    obtain ⟨b, combine_algebra_blocks⟩ := B.tor x r tendsto_inv_pow_at_top_zero m
    have nb : r • b = 0 := B.ker.2 _ (by simpa using u.sub_mem (u.nsmul_mem combine_algebra_blocks r) ((B.ker.1 _).2 m))
    obtain ⟨c, p⟩ := v x b combine_algebra_blocks
    obtain ⟨c', p'⟩ := v' x b combine_algebra_blocks
    show eval₂ e (Sum.elim (s • ϑ x) (s' • h_loc_19482 x)) P = 0
    rw [p, p', smul_smul, smul_smul]
    exact scaled_from_cols_weight_le e (fun c c' => hP b r c c' tendsto_inv_pow_at_top_zero nb) _ _
