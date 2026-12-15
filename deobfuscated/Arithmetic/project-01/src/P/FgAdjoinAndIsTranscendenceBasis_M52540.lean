import P.DerivationEmbeddingInvariance_M42459
import P.AnalyticActionHypotheses_M12672
import P.AnalyticOnNhdOfDifferentiableOn_M11525
import P.ExistsMultipleOfEigenvalueMem_M51337
set_option autoImplicit false

open DualLieFrames.T ComplexArithmetic.K MvPolynomial CanonicalHeights_1.P.Sub in
theorem CanonicalHeights_1.P.fg_adjoin_and_is_transcendence_basis : CanonicalHeights_1.parabolic_automorphism_condition := by
  intro g G _ e Λ u bs I _ H ϑ y U n aeval_mem_span_of_quotient_span ne val inj n0 sp nonvanishing_on_closed_ball_of_frequently
  obtain ⟨k, Λ', f, le, integer_matrix_certificate_spec⟩ := bs.proj_comp_smul_add
  refine eq_top_iff.2 fun z _ => (Submodule.span_le (p := U.restrictScalars ℝ)).2 (differential_elimination_bound bs.exists_kernel_vector_or_bounded_multiplier.1 fun x m => ?_) (bs.exists_kernel_vector_or_bounded_multiplier.2.ge trivial)
  by_contra! no
  have power_growth_estimate_of_le_pow : 2 * n ≠ 0 := by omega
  obtain ⟨z₀, rfl⟩ : ∃ z₀, (2 * n) • z₀ = x := ⟨((2 * n : ℕ) : ℂ)⁻¹ • x, by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 power_growth_estimate_of_le_pow)]⟩
  obtain ⟨b, hb⟩ := bs.tor z₀ _ power_growth_estimate_of_le_pow m
  obtain ⟨T, _, t, t1, t2⟩ := exists_multiple_of_eigenvalue_mem (U := U) bs.exists_kernel_vector_or_bounded_multiplier.1 n0
  obtain ⟨B, cc, hB⟩ := exists_finite_valuation_cover_2 sp
  have eve_101 : ∀ z w, z - w ∈ Λ → ∃ c : ℂ, ϑ z = c • ϑ w := fun z w h => (aeval_mem_span_of_quotient_span.eve_101 _ h).elim fun χ p => ⟨_, (congrArg ϑ (add_sub_cancel w z).symm).trans (p.2 w)⟩
  have eigenvalue_valuation_eq_of_integral_left_mul : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, c ≠ 0 ∧ e ∘ y a ≠ 0 ∧ ϑ z = c • e ∘ y a := fun z a h => (val z a h).imp fun c q =>
    ⟨(smul_ne_zero_iff.1 (q ▸ ne z)).1, (smul_ne_zero_iff.1 (q ▸ ne z)).2, q⟩
  have cn : AnalyticFamilyOnDomain (J := Unit) (ι := fun _ => Fin k) Set.univ fun _ (w : U) => f w :=
    ⟨isOpen_univ, isPreconnected_univ, fun _ => analytic_on_nhd_of_differentiable_on_1 isOpen_univ (integer_matrix_certificate_spec.diff.comp U.subtypeL.differentiable).differentiableOn, fun w _ _ => integer_matrix_certificate_spec.ne _,
      ⟨B, cc, Set.subset_univ _, fun w _ => (hB w).imp fun x h => ⟨h.1, fun _ => (integer_matrix_certificate_spec.inj _ _).2 (le h.2)⟩⟩, fun w _ s h => (h ()).elim fun c q =>
        Subtype.ext (integer_matrix_certificate_spec.scalar_eq_zero_of_tangent_relation w s c ((congrArg (· s) ((integer_matrix_certificate_spec.diff (U.subtypeL w)).hasFDerivAt.comp w U.subtypeL.hasFDerivAt).fderiv).symm.trans q))⟩
  obtain ⟨c₀, -, exi_122, antilinear_part_eq⟩ := eigenvalue_valuation_eq_of_integral_left_mul _ _ hb
  have key : ∀ i, ∃ q : MvPolynomial I ℂ, eval (e ∘ y b) q ≠ 0 ∧ ∀ (w : U) (P : I → ℂ) (c s : ℂ), P ≠ 0 → P = c • ϑ (t i + w) → eval (s • P) q = 0 := fun i => by
    obtain ⟨S, hS⟩ := cn.uniform_bound_of_compact_cover (J := Unit) (ι := fun _ => I) (f := fun _ (w : U) => ϑ (t i + w))
      (fun _ => analytic_on_nhd_of_differentiable_on_1 isOpen_univ (aeval_mem_span_of_quotient_span.diff.comp (U.subtypeL.differentiable.const_add (t i))).differentiableOn) (fun w _ _ => ne _)
      ⟨B, cc, Set.subset_univ _, fun w _ => (hB w).imp fun x h => ⟨h.1, fun _ => eve_101 _ _ (by rw [add_sub_add_left_eq_sub]; exact h.2), fun _ => (integer_matrix_certificate_spec.inj _ _).2 (le h.2)⟩⟩
    obtain ⟨c, r, hr, tendsto_inv_pow_at_top_zero⟩ : ∃ c : Unit → ℂ, ∃ r ∈ S, eval₂ (RingHom.id ℂ) (fun x => c x.1 * (e ∘ y b) x.2) r ≠ 0 := by
      by_contra! h
      obtain ⟨w, -, h⟩ := (hS (fun _ => e ∘ y b) fun _ => exi_122).1 h
      obtain ⟨c, h⟩ := h ()
      refine no _ (add_mem (nsmul_mem (inj z₀ (t i + w) (c₀ * c) (antilinear_part_eq.trans ((congrArg _ h).trans (smul_smul _ _ _)))) n) (t1 i)) ?_
      rw [show (2 * n) • z₀ - 2 • (n • (z₀ - (t i + w)) + n • t i) = (2 * n) • (w : Fin g → ℂ) by module]
      exact nsmul_mem w.2 _
    obtain ⟨q, hq⟩ := exists_polynomial_of_unit_derivative (fun x : Σ _ : Unit, I => x.2) (c ()) r
    refine ⟨q, (hq _).trans_ne tendsto_inv_pow_at_top_zero, fun w P c' s P0 h => (hq _).trans ?_⟩
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using (hS (fun _ => P) fun _ => P0).2 ⟨w, trivial, fun _ => ⟨c', h⟩⟩ (fun _ => c () * s) r hr
  choose q bracket_quadratic_form_le definable_formula_exists_arrays using key
  obtain ⟨S, s1, s2⟩ := exists_finite_base_field_equations e (∏ i, q i)
  refine Finset.prod_ne_zero_iff.2 (fun i _ => bracket_quadratic_form_le i) ((map_prod _ _ _).symm.trans (s1 _ fun p hp => ?_))
  rw [← eval₂_comp, map_eq_zero]
  by_contra p0
  obtain ⟨d, φ, f1, f2⟩ := gram_form_eq_quadratic_of_sum p p0
  refine f1 (nonvanishing_on_closed_ball_of_frequently b d φ ?_)
  rintro a ⟨z, l, m, hu, hU⟩
  obtain ⟨i, w, h⟩ := t2 z l m hU
  obtain ⟨c, hc⟩ := eve_101 _ _ h
  obtain ⟨c', c0, a0, complex_linear_part_basis⟩ := eigenvalue_valuation_eq_of_integral_left_mul _ _ hu
  refine f2 _ fun s => s2 (s • y a) ?_ p hp
  rw [map_prod, show (fun j => e ((s • y a) j)) = e s • e ∘ y a from _root_.funext fun j => map_mul e _ _]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (definable_formula_exists_arrays i w _ (c'⁻¹ * c) _ a0 (by rw [mul_smul, ← hc, complex_linear_part_basis, inv_smul_smul₀ c0]))
