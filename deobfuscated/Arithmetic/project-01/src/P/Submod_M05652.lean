import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.FgAdjoinAndIsTranscendenceBasis_M08050
set_option autoImplicit false

open CategoryTheory CanonicalHeights_1.P.GeneralPosition_1

theorem CanonicalHeights_1.P.gen (scalar_tower_polynomial_comparison : CanonicalHeights_1.dedekind_number_field_condition_21) (hul : CanonicalHeights_1.house_bound_condition) (exists_subst_hom_preserving_constant : CanonicalHeights_1.parabolic_automorphism_condition) (binary_quadratic_form : CanonicalHeights_1.linear_lift_of_pushforward) : CanonicalHeights_1.product_locus_dimension_bound_1 := by
  intro K _ A m c s S ⟨n₀, n0, den⟩ p n pp exists_factorial_unit_bound P hP
  obtain ⟨H, ϑ, t1, -, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, -⟩ := s.emb.exists_rational_intertwiner_of_weight_vanishing
  have b := s.emb.base
  choose ad eqv h_arg_2396 N hN using fun f : {f : period_endomorphism_algebra A // IsMonHom f} => binary_quadratic_form K A m c s f.1 f.2
  let φ : {f : period_endomorphism_algebra A // IsMonHom f} → TranslatedThresholdFamily A →+ TranslatedThresholdFamily A := fun f => .mk' (push f.1) (ad f)
  have hN' : ∀ f z P, (z, P) ∈ s.u → ((N f).mulVecLin z, φ f P) ∈ s.u := hN
  obtain ⟨U, n₁, n1, u1, mem_subfield_of_algebraic_sequence⟩ := hul _ _ s.e s.Λ s.u b _ H s.y (AddSubgroup.closure (up A '' S)) ⟨ϑ, t1, t2, matrix_submodule_bound_combined⟩
  have s1 := fg_adjoin_and_is_transcendence_basis (fun f => (N f).mulVecLin) φ U b.ker.1 hN'
  have s2 := frobenius_semilinear_generation (fun f => (N f).mulVecLin) U u1
  have top := exists_subst_hom_preserving_constant _ _ s.e s.Λ s.u b _ H ϑ s.y _ (n₁ * n₀) t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level (mul_ne_zero n1 n0) (fun z hz => Submodule.span_mono s1 (s2 z hz)) fun a e q hq =>
    ((scalar_tower_polynomial_comparison K A m c).2.2 s.y s.emb.scalar_tower_polynomial_comparison).2.2.2.2 {Q | n₀ • Q ∈ CanonicalHeights_1.module S} den a e q (by
      rintro _ ⟨Q, hQ, rfl⟩
      refine hq _ (mab_100 (fun f => (N f).mulVecLin) φ U b.ker.1 hN' b.exists_theta_mem_mul_with_smul_identity (up A '' S) n₁ (fun z a ha h => (mem_subfield_of_algebraic_sequence z a h).2 (AddSubgroup.subset_closure ha)) n₀ _ ?_)
      rw [← map_nsmul]
      refine AddSubgroup.mem_comap.1 ((AddSubgroup.closure_le ((AddSubgroup.closure {b | ∃ f, ∃ c ∈ up A '' S, b = φ f c}).comap (up A))).2 ?_ hQ)
      rintro _ ⟨R, hR, f, hf, rfl⟩
      exact AddSubgroup.mem_comap.2 (AddSubgroup.subset_closure ⟨⟨f, hf⟩, _, ⟨R, hR, rfl⟩, h_arg_2396 ⟨f, hf⟩ R⟩))
  obtain ⟨z, hz⟩ := b.exists_theta_mem_mul_with_smul_identity P
  have hl : n • z ∈ s.Λ := (b.ker.1 _).1 (by
    have h := nsmul_mem hz n
    rwa [Prod.smul_mk, hP] at h)
  obtain ⟨k, com_109, hk⟩ := exists_nsmul_mem_lattice_span s.Λ b.exists_kernel_vector_or_bounded_multiplier.1 b.exists_kernel_vector_or_bounded_multiplier.2 _ (fun w hw => (s1 hw).2) _ hl (s2 _ (top.ge Submodule.mem_top))
  refine valuation_specialization (fun f => (N f).mulVecLin) φ U b.ker.1 hN' b.ker.2 b.tor _ pp exists_factorial_unit_bound (fun f z a n' h1 h2 h3 h4 => ?_) hz hP com_109 hk
  apply AddSubgroup.subset_closure
  exact ⟨f.1, a, n', f.2, (mem_subfield_of_algebraic_sequence z a h2).1 h1, h3, h4, rfl⟩
