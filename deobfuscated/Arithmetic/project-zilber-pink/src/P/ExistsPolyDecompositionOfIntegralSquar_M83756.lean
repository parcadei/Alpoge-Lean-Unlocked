import P.ExistsBoundedEliminantOfInvariantFamil_M02252
import P.ExistsMonicDivisionDegreeBound_M93332
set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.H
open Matrix Complex SiegelGeometry is_admissible_matrix Filter Topology
open MvPolynomial (aeval eval X)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E exists_ring_maps_with_nilpotent_images)
open is_admissible_matrix.galois_equivariant_correspondence_growth (witt_lift_set_point_condition InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation

theorem weighted_homogeneous_aeval_smul {μ κ : Type} [Fintype μ] [Fintype κ] (a : μ → ℂ) (x : κ → ℂ) (s : ℂ) {F : MvPolynomial (μ ⊕ κ) ℤ} {k : ℕ}
    (h : F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) :
    aeval (Sum.elim a (s • x)) F = s ^ k * aeval (Sum.elim a x) F := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := h (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at this
  simp only [Sum.elim_inl, Sum.elim_inr, smul_eq_mul, mul_zero, mul_one, Finset.sum_const_zero, zero_add] at this
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem exists_poly_decomposition_of_integral_square {σ : Type} {P : MvPolynomial σ ℤ} {N : ℕ} (h : scalar_extension_condition_1.ClosedProjectiveEmbedding P N (2 ^ N)) :
    rational_coefficient_bound N (MvPolynomial.map (Int.castRingHom ℚ) P) := ⟨2 ^ N * P, by rw [map_mul, map_pow, map_ofNat], fun t ρ h1 h2 => by
  rw [map_mul, map_pow, map_ofNat, norm_mul, norm_pow, Complex.norm_ofNat, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t ρ h1 h2) (by positivity)⟩

theorem finite_matrix_presentation_criterion (core_condition_22 : analytic_continuity_condition_1) {g r M : ℕ} {𝔲 : is_admissible_matrix.Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) {R : ℕ} (hR : ContainsSpecialLinear_1 R) (hD : EncodingSizeBounds D R) {μ : ℕ}
    (𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ)) (c₀ : analytic_index_space r → FiniteRelationWitnesses g M) (h_arg_3353 : FiniteMatrixPresentation R 𝒢) :
    ∃ e : Fin D.n → analytic_index_space r → ℤ, (∀ i, subset_polynomial 𝔲 (e i) ∧ ∀ o, (e i o).natAbs ≤ R) ∧
    ∀ a : Fin μ → ℂ, ∀ T ∈ EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a, (∀ o, is_admissible_matrix.co M T (o, c₀ o) ≠ 0) → ∀ (Δ : WittCoordinateLift (g + r)) (S : WittCoordinateLift r),
      Δ.IsSymm → local_component_lifting Δ = 0 → S.IsSymm → witt_lift_set_point_condition 𝔲 (EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a) T →
      (∀ f : MvPolynomial (Fin μ ⊕ is_admissible_complex_matrix g r M ⊕ Fin D.n) ℤ, scalar_extension_condition_1.ClosedProjectiveEmbedding f (exists_ring_maps_with_nilpotent_images 2 R) (2 ^ exists_ring_maps_with_nilpotent_images 2 R) →
        aeval (Sum.elim a (adjoin_image_eq_top_of_base_change c₀ e T)) f = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim a (adjoin_image_eq_top_of_base_change c₀ e (analytic_at_orbit_coordinates T Δ S s))) f = 0) →
      ∀ (X : Type) (e' : X → analytic_index_space r → ℤ), (∀ χ, subset_polynomial 𝔲 (e' χ)) → ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), adjoin_image_eq_top_of_base_change c₀ e' (analytic_at_orbit_coordinates T Δ S s) j = adjoin_image_eq_top_of_base_change c₀ e' T j := by
  classical
  rcases isEmpty_or_nonempty (Fin D.n) with h0 | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => h0.elim i, fun a T hT => absurd (Subsingleton.elim _ _) (D.model.ne T hT.1)⟩
  let b : Fin D.n → analytic_index_space r → ℕ := fun i o => ∑ c, D.α i (o, c)
  have dg : ∀ i, ∑ k, D.α i k ≤ R := fun i => Finsupp.degree_eq_sum (D.α i) ▸ hD.2.2.1 i
  have h_loc_15100 : ∀ i o, b i o ≤ R := fun i o => le_trans (by
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := b i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)) (dg i)
  refine ⟨fun i o => (b i o : ℤ) - b i₀ o, fun i => ⟨?_, fun o => by have := h_loc_15100 i o; have := h_loc_15100 i₀ o; beta_reduce; omega⟩,
    fun a T hT eva_108 Δ S h1 h2 h3 hN h𝒢 Y e' lie_bracket_eq_zero_of_ne j => ?_⟩
  · obtain ⟨a1, a2⟩ := D.hom i i₀
    refine ⟨?_, fun S hS => ?_⟩
    · rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type] at a1
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact_mod_cast a1
    · have := a2 S hS
      rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
        Fintype.sum_prod_type] at this
      simp only [reduction_quadratic_form_eq_elim, ← Finset.sum_mul] at this
      push_cast [b]
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 this
  have ac := orbit_mem_and_coordinates (M := M) hT.1 h1 h2 h3
  have transfer_definable_iff_from_distinguished_model : ∀ p : is_admissible_complex_matrix g r M, Differentiable ℂ fun s => is_admissible_matrix.co M (analytic_at_orbit_coordinates T Δ S s) p := fun ⟨o, c⟩ => by
    simp only [fun s => (ac s).2 o c]
    exact (differentiable_affine_line_1 hT.1.2 c _ _).mul (by unfold ex; fun_prop)
  have h_loc_10717 : ∀ (T : WittCoordinateLift (g + r)) i, D.θ T i = ∏ k, is_admissible_matrix.co M T k ^ D.α i k := fun T i =>
    Finsupp.prod_fintype _ _ fun _ => pow_zero _
  have mem_valuation_ring_of_compatible : ∀ F ∈ 𝒢, ∀ s, aeval (Sum.elim a (D.θ (analytic_at_orbit_coordinates T Δ S s))) F = 0 := by
    intro F hF
    obtain ⟨p2, k, p1⟩ := h_arg_3353 F hF
    let G : Fin μ ⊕ Fin D.n → MvPolynomial (Fin μ ⊕ is_admissible_complex_matrix g r M ⊕ Fin D.n) ℤ :=
      Sum.elim (fun i => X (.inl i)) fun i => (∏ k, X (.inr (.inl k)) ^ D.α i k) * X (.inr (.inr i))
    have key : ∀ T : WittCoordinateLift (g + r), (∀ o, is_admissible_matrix.co M T (o, c₀ o) ≠ 0) →
        (aeval (Sum.elim a (adjoin_image_eq_top_of_base_change c₀ (fun i o => (b i o : ℤ) - b i₀ o) T)) (MvPolynomial.bind₁ G F) = 0 ↔
          aeval (Sum.elim a (D.θ T)) F = 0) := by
      intro T eva_108
      have n1 : ∀ i, ∏ o, is_admissible_matrix.co M T (o, c₀ o) ^ b i o ≠ 0 := fun i =>
        Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (eva_108 o)
      have a1 : (fun i => aeval (Sum.elim a (adjoin_image_eq_top_of_base_change c₀ (fun i o => (b i o : ℤ) - b i₀ o) T)) (G i)) =
          Sum.elim a ((∏ o, is_admissible_matrix.co M T (o, c₀ o) ^ b i₀ o)⁻¹ • D.θ T) := by
        funext i
        rcases i with i | i
        · exact MvPolynomial.aeval_X _ _
        have power_growth_estimate_of_le_pow : ∏ k : is_admissible_complex_matrix g r M, is_admissible_matrix.co M T (k.1, c₀ k.1) ^ D.α i k = ∏ o, is_admissible_matrix.co M T (o, c₀ o) ^ b i o := by
          rw [Fintype.prod_prod_type]
          exact Finset.prod_congr rfl fun o _ => Finset.prod_pow_eq_pow_sum _ (fun c => D.α i (o, c)) (is_admissible_matrix.co M T (o, c₀ o))
        simp only [G, Pi.smul_apply, smul_eq_mul, map_mul, map_prod, map_pow, MvPolynomial.aeval_X, adjoin_image_eq_top_of_base_change, Sum.elim_inl,
          Sum.elim_inr, div_pow, zpow_sub₀ (eva_108 _), zpow_natCast, Finset.prod_div_distrib, h_loc_10717, power_growth_estimate_of_le_pow]
        rw [div_mul_div_cancel₀ (n1 i), div_eq_inv_mul]
      rw [MvPolynomial.aeval_bind₁, a1, weighted_homogeneous_aeval_smul _ _ _ p1, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero (n1 i₀)))]
    have sz : scalar_extension_condition_1.ClosedProjectiveEmbedding (MvPolynomial.bind₁ G F) (exists_ring_maps_with_nilpotent_images 2 R) (2 ^ exists_ring_maps_with_nilpotent_images 2 R) := fun t ρ r1 r2 => by
      rw [MvPolynomial.aeval_bind₁]
      refine (p2 _ (ρ ^ (R + 1)) (one_le_pow₀ r1) ?_).trans ?_
      · rintro (i | i)
        · simp only [G, Sum.elim_inl, MvPolynomial.aeval_X]
          exact (r2 _).trans (le_self_pow₀ r1 (Nat.succ_ne_zero _))
        · simp only [G, Sum.elim_inr, map_mul, map_prod, map_pow, MvPolynomial.aeval_X, norm_mul, norm_prod, norm_pow]
          have tendsto_inv_pow_at_top_zero := zero_le_one.trans r1
          rw [pow_succ]
          refine mul_le_mul (le_trans ?_ (pow_le_pow_right₀ r1 (dg i))) (r2 _) (norm_nonneg _) (pow_nonneg tendsto_inv_pow_at_top_zero _)
          rw [← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_le_prod₀ (fun k _ => pow_nonneg (norm_nonneg _) _) fun k _ =>
            pow_le_pow_left₀ (norm_nonneg _) (r2 _) _
      · rw [← pow_mul]
        exact mul_le_mul (pow_le_pow_right₀ one_le_two (PolynomialMatrix_4.term_le_fibre_bound 2 R)) (pow_le_pow_right₀ r1
          (((PolynomialMatrix_4.Le.measure_singleton_eq_zero le_rfl).add (PolynomialMatrix_4.Le.exists_exponential_counting_parameters (j := 0))).mul (PolynomialMatrix_4.Le.measure_singleton_eq_zero le_rfl) hR))
          (pow_nonneg (zero_le_one.trans r1) _) (pow_nonneg zero_le_two _)
    have a2 : AnalyticOnNhd ℂ (fun s => aeval (Sum.elim a (D.θ (analytic_at_orbit_coordinates T Δ S s))) F) Set.univ := fun s _ => by
      simp only [← MvPolynomial.aeval_map_algebraMap ℂ _ F]
      refine AnalyticAt.aeval_mvPolynomial ?_ _
      rintro (i | i)
      · exact analyticAt_const
      · simp only [h_loc_10717, Sum.elim_inr]
        exact Finset.analyticAt_fun_prod _ fun k _ => ((transfer_definable_iff_from_distinguished_model k).analyticAt s).fun_pow _
    refine congrFun (a2.eq_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const (z₀ := 0) ?_)
    filter_upwards [h𝒢 _ sz ((key T eva_108).2 (hT.2 F hF)), eventually_all.2 fun o =>
      (transfer_definable_iff_from_distinguished_model (o, c₀ o)).continuous.continuousAt.eventually_ne (by rw [orbit_coordinates_zero]; exact eva_108 o)] with s s1 s2
    exact (key _ s2).1 s1
  have integral_of_derivation_valuation_bounds : DifferentiablePointGerm (exists_uniform_residue_bound (analytic_at_orbit_coordinates T Δ S)) := fun p => Differentiable.differentiableOn (by
    simp only [exists_uniform_residue_bound, analytic_at_orbit_coordinates, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop)
  have := hN (analytic_at_orbit_coordinates T Δ S) ⟨integral_of_derivation_valuation_bounds, fun t _ => (ac t).1⟩ (orbit_coordinates_zero _ _ _) (fun t _ => ⟨(ac t).1, fun f hf => mem_valuation_ring_of_compatible f hf t⟩)
    fun j => (exists_polynomial_relation_pair fun i => .C (T (j i).1 (j i).2) + .X * .C (Δ (j i).1 (j i).2) +
      .X ^ 2 * .C (idempotent_glue_mul g S (j i).1 (j i).2)).imp fun P hP => ⟨hP.1, fun t _ => by
        rw [← hP.2 t]
        simp only [exists_uniform_residue_bound, analytic_at_orbit_coordinates, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]⟩
  rw [(((core_condition_22 g r).2.2 T hT.1).2.2.2.2.2 𝔲 D.symm).2.2.2] at this
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s hs
  obtain ⟨S', a1, a2⟩ := this s hs
  rw [a2, subset_polynomial_family_bound D.symm hT.1 a1 c₀ lie_bracket_eq_zero_of_ne]

theorem polynomial_bound_of_analytic (core_condition_22 : analytic_continuity_condition_1) : integer_exponents_for_polynomial_family := fun _ _ _ _ D _ hR hD _ 𝒢 c₀ h => (finite_matrix_presentation_criterion core_condition_22 D hR hD 𝒢 c₀ h).imp fun _ x =>
  ⟨x.1, fun a T hT n Δ S h1 h2 h3 hN H => x.2 a T hT n Δ S h1 h2 h3 hN fun f s z =>
    (H _ ⟨exists_poly_decomposition_of_integral_square s, (MvPolynomial.aeval_map_algebraMap ℚ _ f).trans z⟩).mono fun _ y =>
      (MvPolynomial.aeval_map_algebraMap ℚ _ f).symm.trans y⟩

end differentiable_function_integral_estimate.H
