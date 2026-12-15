import P.EmbeddingWeightHypotheses_M35156
import P.DedekindBoundOfEliminant_M31658
import P.ExistsBoundedEliminantOfInvariantFamil_M02252

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.ConjugateIntegralOrder
open Matrix Complex SiegelGeometry Filter Topology is_admissible_matrix is_admissible_matrix.galois_equivariant_correspondence_growth is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
open MvPolynomial (aeval eval X C rename bind₁ aeval_X aeval_rename aeval_bind₁)
variable {g r M : ℕ} {𝔲 : is_admissible_matrix.Sub r} {ι κ : Type}

theorem exc_101 [Fintype κ] {k : Equ_100} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  (Finset.sum_nonneg fun i _ => padic_series_coeff_nonneg (y i)).trans (has_bounded_valuation_representation.height_eq_of_complex_coordinates_eq y).ge
theorem spec {F : MvPolynomial (ι ⊕ κ) ℤ} {k : ℕ} (h : F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) (a : ι → ℂ) :
    ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous k ∧ ∀ x, eval x P = aeval (Sum.elim a x) F := by
  refine ⟨aeval (Sum.elim (fun i => C (a i)) X) F, ?_, fun x => ?_⟩
  · rw [F.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
    rw [MvPolynomial.aeval_monomial, ← h (MvPolynomial.mem_support_iff.1 hd), Finsupp.weight_apply, eq_intCast, ← map_intCast (C : ℂ →+* MvPolynomial κ ℂ)]
    refine (MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => ?_).C_mul _
    beta_reduce
    rw [smul_eq_mul, mul_comm]
    cases i
    exacts [(MvPolynomial.isHomogeneous_C _ _).pow _, (MvPolynomial.isHomogeneous_X _ _).pow _]
  · refine (MvPolynomial.comp_aeval_apply _ (eval x).toIntAlgHom F).trans (congrArg (aeval · F) (funext ?_))
    exact Sum.rec (fun _ => MvPolynomial.eval_C _) fun _ => MvPolynomial.eval_X _
theorem theta_elimination_iff {F : MvPolynomial (ι ⊕ κ) ℤ} (h : ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) (a : ι → ℂ)
    {x y : κ → ℂ} (e : HomogeneousEliminationData x y) : aeval (Sum.elim a x) F = 0 ↔ aeval (Sum.elim a y) F = 0 := by
  obtain ⟨s, s0, rfl⟩ := e
  obtain ⟨P, p1, p2⟩ := spec h.choose_spec a
  rw [← p2, ← p2, homogeneous_ideal_vanishes_smul p1, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]

def period_solution_locus (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) (𝒢 : Finset (MvPolynomial (ι ⊕ Fin D.n) ℤ)) (a : ι → ℂ) : Set (WittCoordinateLift (g + r)) :=
  {p ∈ theta_coordinate_value_pow_four_transform g r | ∀ F ∈ 𝒢, aeval (Sum.elim a (D.θ p)) F = 0}
theorem exists_integral_polynomial_relations (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) (c₀ : analytic_index_space r → SiegelGeometry.FiniteRelationWitnesses g M) {T₀ : WittCoordinateLift (g + r)} (h : T₀ ∈ theta_coordinate_value_pow_four_transform g r) : ∃ (e : Fin D.n → analytic_index_space r → ℤ)
    (φ : Fin D.n → MvPolynomial (is_admissible_complex_matrix g r M ⊕ Fin D.n) ℤ), (∀ i, subset_polynomial 𝔲 (e i)) ∧ ∀ T, (∀ o, is_admissible_matrix.co M T (o, c₀ o) ≠ 0) →
      HomogeneousEliminationData (fun i => aeval (adjoin_image_eq_top_of_base_change c₀ e T) (φ i)) (D.θ T) := by
  classical
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 (D.model.ne _ h)
  let b : Fin D.n → analytic_index_space r → ℕ := fun i o => ∑ c, D.α i (o, c)
  refine ⟨fun i o => (b i o : ℤ) - b i₀ o, fun i => (∏ k, X (.inl k) ^ D.α i k) * X (.inr i), fun i => ?_, fun T eva_108 => ?_⟩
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
  have n1 : ∀ i, ∏ o, is_admissible_matrix.co M T (o, c₀ o) ^ b i o ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (eva_108 o)
  refine ⟨_, n1 i₀, funext fun i => ?_⟩
  have h_loc_10717 : D.θ T i = ∏ k, is_admissible_matrix.co M T k ^ D.α i k := Finsupp.prod_fintype _ _ fun _ => pow_zero _
  have power_growth_estimate_of_le_pow : ∏ k : is_admissible_complex_matrix g r M, is_admissible_matrix.co M T (k.1, c₀ k.1) ^ D.α i k = ∏ o, is_admissible_matrix.co M T (o, c₀ o) ^ b i o := by
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun o _ => Finset.prod_pow_eq_pow_sum _ (fun c => D.α i (o, c)) (is_admissible_matrix.co M T (o, c₀ o))
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_prod, map_pow, aeval_X, adjoin_image_eq_top_of_base_change, Sum.elim_inl,
    Sum.elim_inr, div_pow, zpow_sub₀ (eva_108 _), zpow_natCast, Finset.prod_div_distrib, h_loc_10717, power_growth_estimate_of_le_pow]
  rw [div_mul_div_cancel₀ (n1 i), mul_div_cancel₀ _ (n1 i₀)]
theorem invariant_subspace_reduction (core_condition_22 : analytic_continuity_condition_1) {D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲} {𝒢 : Finset (MvPolynomial (ι ⊕ Fin D.n) ℤ)}
    (h : ∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) {c₀ : analytic_index_space r → SiegelGeometry.FiniteRelationWitnesses g M}
    {ψ : WittCoordinateLift (g + r) → Fin D.n → ℂ} (hψ : ∀ T, (∀ o, is_admissible_matrix.co M T (o, c₀ o) ≠ 0) → HomogeneousEliminationData (ψ T) (D.θ T)) {a : ι → ℂ} {T Δ : WittCoordinateLift (g + r)}
    (hT : T ∈ period_solution_locus D 𝒢 a) (ne : ∀ o, is_admissible_matrix.co M T (o, c₀ o) ≠ 0) {S : WittCoordinateLift r} (h1 : Δ.IsSymm) (h2 : local_component_lifting Δ = 0) (h3 : S.IsSymm)
    (nonarchimedean_sum_le_one_mul : witt_lift_set_point_condition 𝔲 (period_solution_locus D 𝒢 a) T) (h4 : ∀ F ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim a (ψ (analytic_at_orbit_coordinates T Δ S s))) F = 0) {Y : Type}
    {e : Y → analytic_index_space r → ℤ} (he : ∀ χ, subset_polynomial 𝔲 (e χ)) (j) : ∀ᶠ s in 𝓝 (0 : ℂ), adjoin_image_eq_top_of_base_change c₀ e (analytic_at_orbit_coordinates T Δ S s) j = adjoin_image_eq_top_of_base_change c₀ e T j := by
  obtain ⟨_, 𝒢', -, k⟩ := exists_bounded_integral_realization core_condition_22 g r M 𝔲 D ⊤ (period_solution_locus D 𝒢 a) c₀ ⟨(fun F p => aeval (Sum.elim a (D.θ p)) F) '' 𝒢,
    Set.forall_mem_image.2 fun F m => (spec (h F m).choose_spec a).elim fun P u => ⟨_, P, u.1, fun _ => trivial,
      funext fun p => (u.2 _).symm⟩, Set.ext fun p => and_congr_right fun _ => ⟨fun u _ ⟨F, m, e⟩ => e ▸ u F m, fun u F m => u _ ⟨F, m, rfl⟩⟩⟩
  have ac := orbit_mem_and_coordinates (M := M) hT.1 h1 h2 h3
  have transfer_definable_iff_from_distinguished_model : ∀ o c, Differentiable ℂ fun s => is_admissible_matrix.co M (analytic_at_orbit_coordinates T Δ S s) (o, c) := fun o c => by
    simp only [fun s => (ac s).2 o c]
    exact (differentiable_affine_line_1 hT.1.2 c _ _).mul (by unfold ex; fun_prop)
  refine (k T hT ne).2 Δ S h1 h2 h3 nonarchimedean_sum_le_one_mul (fun f m => ?_) Y e he j
  filter_upwards [(eventually_all_finset 𝒢).2 h4, eventually_all.2 fun o =>
    (transfer_definable_iff_from_distinguished_model o (c₀ o)).continuous.continuousAt.eventually_ne (by rw [orbit_coordinates_zero]; exact ne o)] with s s1 s2
  exact (k _ ⟨(ac s).1, fun F u => (theta_elimination_iff (h F u) a (hψ _ s2)).1 (s1 F u)⟩ s2).1 f m

theorem constant_rational_evaluation (flow : eventual_vanishing_along_polynomial_ode) [Fintype ι] [Fintype κ] {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
    (δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (hK : ∀ a ∈ (⊥ : Subfield ℂ), δ (bilinear_mem_span_of_mem_span 𝒰 fun _ => a) = 0)
    {a : ℕ → ι → ℂ} (ha : ∀ i, δ (bilinear_mem_span_of_mem_span 𝒰 (a · i)) = 0) {x : ℕ → ℂ → κ → ℂ} (tr : ∀ j, (fun s m => x m s j) ∈ PeriodUniformization δ)
    {𝒟 : κ → MvPolynomial κ ℚ} (sum_109 : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), ∀ j, HasDerivAt (x m · j) (aeval (x m s) (𝒟 j)) s) :
    ∀ᶠ m in (𝒰 : Filter ℕ), ∀ f : MvPolynomial (ι ⊕ κ) ℤ, (∀ m, aeval (Sum.elim (a m) (x m 0)) f = 0) →
      ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (a m) (x m s)) f = 0 := by
  replace sum_109 : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt (fun s => Sum.elim (a m) (x m s)) (fun j => aeval (Sum.elim (a m) (x m s))
      (Sum.elim (fun _ => 0) (fun j => rename .inr (MvPolynomial.map (algebraMap ℚ (⊥ : Subfield ℂ)) (𝒟 j))) j)) s := fun m =>
    (sum_109 m).mono fun s hs => hasDerivAt_pi.2 (Sum.rec (fun i => (hasDerivAt_const s (a m i)).congr_deriv (map_zero _).symm) fun j =>
      (hs j).congr_deriv (by simp only [Sum.elim_inr, aeval_rename, Sum.elim_comp_inr, MvPolynomial.aeval_map_algebraMap]))
  replace tr : ∀ j, (fun s m => Sum.elim (a m) (x m s) j) ∈ PeriodUniformization δ := Sum.rec (fun i => analytic_coordinate_field_relation_1 (ha i)) tr
  refine (flow 𝒰 ⊥ _ (fun m => Sum.elim (a m) (x m 0)) _ (δ.restrictScalars ℤ) {f | ∀ m, aeval (Sum.elim (a m) (x m 0)) f = 0} hK
    (fun j => derivation_of_coordinate_derivatives (tr j) (.of_forall fun m => hasDerivAt_pi.1 (sum_109 m).self_of_nhds j)) fun _ h => h).mono fun m hm f hf => ?_
  simpa only [MvPolynomial.aeval_map_algebraMap] using hm _ (analyticAt_iff_eventually_differentiableAt.2 ((sum_109 m).mono
    fun s h => h.differentiableAt)) rfl (sum_109 m) (MvPolynomial.map (algebraMap ℤ _) f) fun m =>
      (MvPolynomial.aeval_map_algebraMap _ _ _).trans (hf m)
theorem arithmetic_matrix_domain_of_action {Y : Type} [Fintype Y] [Fintype ι] {S : NumberFieldUltrafilterData} {D : ModularDivisibilityData S (analytic_index_space r) (SiegelGeometry.FiniteRelationWitnesses g M) Y} {T : ℕ → WittCoordinateLift (g + r)} {𝒟} (L : ProjectiveBoxChart D T 𝒟)
    (hD : D.AffineRelationSystem) [Nonempty (SiegelGeometry.FiniteRelationWitnesses g M)] (h0 : integral_differential_tensor_lattice) (h_arg_10914 : polynomial_atlas_arithmetic_condition) (pow_dvd_of_mem_sup_span : dedekind_lift_condition_1) (flow : eventual_vanishing_along_polynomial_ode) (tan : coordinate_derivative_realization g M)
    (hK : ∀ a ∈ (⊥ : Subfield ℂ), bilinear_mem_span_of_mem_span S.𝒰 (fun _ => a) ∈ D.k₀) (a : ℕ → ι → ℂ) (ha : ∀ i, bilinear_mem_span_of_mem_span S.𝒰 (a · i) ∈ D.k₀)
    (h : ∀ m (Δ : WittCoordinateLift (g + r)) (Z : WittCoordinateLift r), Δ.IsSymm → local_component_lifting Δ = 0 → Z.IsSymm → (∀ f : MvPolynomial (ι ⊕ (is_admissible_complex_matrix g r M ⊕ Y)) ℤ,
      (∀ m, aeval (Sum.elim (a m) (adjoin_image_eq_top_of_base_change D.c₀ D.e (T m))) f = 0) →
        ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (a m) (adjoin_image_eq_top_of_base_change D.c₀ D.e (analytic_at_orbit_coordinates (T m) Δ Z s))) f = 0) →
      ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), adjoin_image_eq_top_of_base_change D.c₀ D.e (analytic_at_orbit_coordinates (T m) Δ Z s) j = adjoin_image_eq_top_of_base_change D.c₀ D.e (T m) j) : False := by
  obtain ⟨δ, ⟨j, hj⟩, h1, h2⟩ := hD.exists_quartic_duplication_matrix h0 h_arg_10914 pow_dvd_of_mem_sup_span
  obtain ⟨Δ, G⟩ := L.exists_product_coeff_of_bounded_degree tan δ
  obtain ⟨Z, int_109, tr⟩ := L.fraction_field_evaluation G h1 h2
  have ci := fun m => orbit_adjoin_eq_top D.c₀ D.e (L.mem m) (G.1 m) (int_109 m)
  have ev := constant_rational_evaluation flow δ (fun a ha => ModularDivisibilityData.dot_product_ad_eq δ (hK a ha)) (fun i => ModularDivisibilityData.dot_product_ad_eq δ (ha i)) (x := fun m => commuting_span_involution_bound D.c₀ D.e (T m) (Δ m) (Z m)) tr
    (𝒟 := image_kernel_factorizations D.c₀ D.e 𝒟 D.W) fun m => (eventually_all.2 fun o => eventually_ne_of_injective_fderiv (L.mem m).2 _ (nonpos_of_binary_coordinates (Δ m) o) (L.affine_evaluation_ne_zero.2 (L.ne m o))).mono
      fun s hs => has_deriv_at_deformation _ _ (L.mem m) (G.1 m) (int_109 m) (L.tendsto_diagonal_of_uniform m) hs
  have e : ∀ m s (f : MvPolynomial (ι ⊕ (is_admissible_complex_matrix g r M ⊕ Y)) ℤ), aeval (Sum.elim (a m) (commuting_span_involution_bound D.c₀ D.e (T m) (Δ m) (Z m) s))
      (rename (Sum.map id exists_uniform_adjoint_residual_bound) f) = aeval (Sum.elim (a m) (adjoin_image_eq_top_of_base_change D.c₀ D.e (analytic_at_orbit_coordinates (T m) (Δ m) (Z m) s))) f := fun m s f => by
    rw [aeval_rename, Sum.elim_comp_map, ci, Function.comp_id]
  have exists_transformed_matrix_data : (fun s m => adjoin_image_eq_top_of_base_change D.c₀ D.e (analytic_at_orbit_coordinates (T m) (Δ m) (Z m) s) j) ∈ PeriodUniformization δ := by
    simp only [← ci]
    exact tr (exists_uniform_adjoint_residual_bound j)
  have := derivation_of_coordinate_derivatives (d := 0) exists_transformed_matrix_data (ev.mono fun m hm => (hasDerivAt_const _ _).congr_of_eventuallyEq (h m _ _ (G.1 m).1 (G.1 m).2 (int_109 m)
    (fun f hf => (hm _ fun m => (e m 0 f).trans (by rw [orbit_coordinates_zero, hf])).mono fun s u => (e m s f).symm.trans u) j))
  simp only [orbit_coordinates_zero, map_zero] at this
  rcases j with p | χ
  · exact hj ((congrArg δ (prod_scaled_conjugates_eq_minpoly (L.x p.1 p.2))).trans this)
  · exact hj ((congrArg δ (prod_scaled_conjugates_eq_minpoly (L.l χ))).trans this)

theorem polynomial_estimate_of_embedding_weights (𝔞 : EmbeddingWeightHypotheses) (sz : trace_bound_ideal_norm_condition) (u1 : dedekind_valuation_condition_1) (h_arg_10914 : polynomial_atlas_arithmetic_condition) (flow : eventual_vanishing_along_polynomial_ode) (exists_glued_residue_data : galois_equivariant_correspondence_growth.dedekind_ideal_property) (exists_uniform_evaluation_bound : bounded_change_of_theta_derivative_coordinates) (tan : dedekind_arithmetic_condition_68) (correspondence_growth : theta_support_exponent_balance)
    (pow_dvd_of_mem_sup_span : dedekind_lift_condition_1) : arithmetic_coefficient_bound_at_level := by
  classical
  intro g
  have h0 := 𝔞.h0
  have good := 𝔞.b.analytic_number_field_condition
  have combine_algebra_blocks := 𝔞.b.adm_100
  refine is_admissible_matrix.ThresholdIndexedPath.mono (is_admissible_matrix.ThresholdIndexedPath.eve_100 (is_admissible_matrix.ThresholdIndexedPath.eve_100 (sz g) (tan g)) (is_admissible_matrix.ThresholdIndexedPath.eve_100 (is_admissible_matrix.ThresholdIndexedPath.eve_100 (correspondence_growth g) (good g))
    (show ThresholdIndexedPath fun M => 4 ∣ M from ⟨4, by norm_num, fun _ _ h => h⟩))) ?_
  rintro M hM ⟨⟨⟨BoundedProjectionData, sz⟩, tan⟩, ⟨correspondence_growth, c, 𝒯, hg⟩, h4⟩ r 𝔲 D ι _ 𝒢 h𝒢
  suffices H : ∀ θ, ∃ C : ℝ, ∀ a (p : BoundedMatrixComparison D ⊥ (period_solution_locus D 𝒢 a) θ) (α : ι → p.k), (∀ i, (α i : ℂ) = a i) →
      ht p.y ≤ C * (field_height_constant p.k + p.t + Module.finrank ℚ p.k + ht α) by
    choose C hC using H
    refine ⟨∑ θ, |C θ|, fun k k₁ _ _ α V hV T hT y t a2 a3 le_one_sub_inv_mul ⟨s, c, evr_100, blm_100, def_100⟩ iterate_two_pow_le_ack iterate_ack_le_higher_ack => ?_⟩
    subst hV
    have transpose_mul_form_eq_form_mul := exc_101 α
    choose c' hc' using ((combine_algebra_blocks g r M _ 𝒯 hg).off T le_one_sub_inv_mul.1).2
    obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := height_constant_parameter_rank_nonneg k iterate_ack_le_higher_ack
    refine (hC (s, fun o => if is_admissible_matrix.co M T (o, c o) = 0 then c' o else c o, {j | is_admissible_matrix.co M T j = 0}) _
      ⟨T, k, k₁, inferInstance, inferInstance, y, t, hT, bot_le, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, evr_100, fun o => ?_, fun μ hμ => ?_,
        fun _ => Iff.rfl⟩ α fun _ => rfl).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun θ _ => abs_nonneg (C θ)) (Finset.mem_univ _))) (by positivity))
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg blm_100, if_neg ((def_100 μ hμ).trans_ne blm_100), def_100 μ hμ]
  clear hg
  rintro ⟨s, c₀, Z⟩
  by_contra hn
  simp only [not_exists, not_forall] at hn
  choose a p α hα hp using fun m : ℕ => hn ((m : ℝ) + 1)
  clear hn
  have definable_exists_finite_coefficient_data := fun m => exc_101 (α m)
  have eva_104 := fun m => height_constant_parameter_rank_nonneg _ (p m).wt
  have q0 : ∀ m, 0 < field_height_constant (p m).k + (p m).t + Module.finrank ℚ (p m).k + ht (α m) := fun m => by
    linarith [(eva_104 m).1, (eva_104 m).2.1, (eva_104 m).2.2, definable_exists_finite_coefficient_data m]
  have total_degree_aeval_le_sq := fun a C a0 ha => tendsto_div_zero_of_mul_lt_denominator (a := a) (C := C) a0 ha q0 fun m => not_le.1 (hp m)
  let S : NumberFieldUltrafilterData := ⟨hyperfilter ℕ, fun m => (p m).k, fun m => (p m).exists_extension_matrix_data, fun m => ht (p m).y,
    fun m => (mul_pos (by positivity) (q0 m)).trans (not_le.1 (hp m)),
    total_degree_aeval_le_sq _ 1 (fun m => add_nonneg (eva_104 m).1 (eva_104 m).2.2.le) fun m => by linarith [(eva_104 m).2.1, definable_exists_finite_coefficient_data m]⟩
  obtain ⟨k₀, k₁, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := u1 S
  obtain ⟨e₁, he₁⟩ := exists_bounded_eliminant_of_invariant_family r 𝔲 s (p 0).bij
  obtain ⟨e₂, φ, he₂, hφ⟩ := exists_integral_polynomial_relations D c₀ (p 0).homogeneous_system_of_integral_extension.1
  have pp : ∀ χ, subset_polynomial 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun μ => (he₁ μ).1, he₂⟩
  have hT : ∀ m, (p m).T ∈ theta_coordinate_value_pow_four_transform g r := fun m => (p m).homogeneous_system_of_integral_extension.1
  have integrable_fderiv_smul := fun m c => weighted_power_field_descent (fun e => (correspondence_growth r 𝔲 D).1 _ (hT m) _ e (p m).ζ (p m).rat) c pp
  have cn := fun m => coeff_none_eq_eval (M := M) (hT m).1
  obtain ⟨z, hz⟩ : ∃ z : is_admissible_complex_matrix g r M ⊕ (InvolutionPreservingRepresentation r ⊕ Fin D.n) → ∀ m, (p m).k,
      ∀ j m, (z j m : ℂ) = adjoin_image_eq_top_of_base_change c₀ (Sum.elim e₁ e₂) (p m).T j := ⟨fun j m => ⟨_, integrable_fderiv_smul m c₀ j⟩, fun _ _ => rfl⟩
  have smul_mixed_monomial_inl : ∀ o c m, (z (.inl (o, c)) m : ℂ) = is_admissible_matrix.co M (p m).T (o, c) / is_admissible_matrix.co M (p m).T (o, c₀ o) := fun o c m => by
    rw [hz, adjoin_image_eq_top_of_base_change, Sum.elim_inl]
  have graded_coordinate_value : ∀ c m, (z (.inl (none, c)) m : ℂ) = tangent_minor_cross_identity M (c₀ none) (local_component_lifting (p m).T) c := fun c m => by
    rw [smul_mixed_monomial_inl, cn, cn, tangent_minor_cross_identity]
  have exists_injective_matrix_extension : ∀ c, prime_weight_term S (z (.inl (none, c))) ∈ k₀ := fun c => by
    refine u1.ge (tendsto_normalized_padic_coeff_zero.2 (total_degree_aeval_le_sq (fun m => padic_series_coeff (z (.inl (none, c)) m)) |BoundedProjectionData| (fun m => padic_series_coeff_nonneg _) fun m => ?_))
    obtain ⟨y, hy⟩ : ∃ y : SiegelGeometry.FiniteRelationWitnesses g M × SiegelGeometry.FiniteRelationWitnesses g M → (p m).k,
        ∀ c, (y c : ℂ) = number_field_evaluation_estimate M (local_component_lifting (p m).T) c.1 / number_field_evaluation_estimate M (local_component_lifting (p m).T) c.2 :=
      ⟨fun c => ⟨number_field_evaluation_estimate M (local_component_lifting (p m).T) c.1 / number_field_evaluation_estimate M (local_component_lifting (p m).T) c.2, by
        have := integrable_fderiv_smul m (fun _ => c.2) (.inl (none, c.1))
        rwa [adjoin_image_eq_top_of_base_change, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show z (.inl (none, c)) m = y (c, c₀ none) from Subtype.ext (by rw [graded_coordinate_value, hy, tangent_minor_cross_identity])]
    exact (coefficient_le_height y _).trans ((sz _ (hT m).2 _ y (p m).ζ hy).trans (mul_le_mul (le_abs_self _)
      (by linarith [(eva_104 m).2.1, definable_exists_finite_coefficient_data m]) (add_nonneg (eva_104 m).1 (eva_104 m).2.2.le) (abs_nonneg _)))
  have algebraic_relation_of_cofinite_specializations : ∀ a (h : ∀ m, a ∈ (p m).k), prime_weight_term S (fun m => ⟨a, h m⟩) ∈ k₀ := fun a h => u4 _
    (number_field_image_algebraic k₀ (((bilinear_mem_span_of_mem_span S.𝒰).comp (Pi.constRingHom ℕ ℂ)).comp (algebraMap (p 0).k ℂ)) ⟨a, h 0⟩)
  have first_factor_relation_of_product : ∀ m o, tendsto_padic_of_pow_dvd_sub M (local_component_lifting (p m).T) (c₀ o) (nonpos_of_binary_coordinates (p m).T o) ≠ 0 := fun m o =>
    left_ne_zero_of_mul (coefficient_eq_mul_exp (M := M) (hT m).1 o _ ▸ (p m).ne o)
  obtain ⟨n, hn⟩ := exists_uniform_evaluation_bound g M h4 hM
  choose v v1 v2 using fun m => triv (p m).k
  choose A _ hA using fun m o => hn (local_component_lifting (p m).T) (hT m).2 (p m).k (c₀ none) (c₀ o) (nonpos_of_binary_coordinates (p m).T o)
    (fun c => z (.inl (none, c)) m) (fun c => z (.inl (o, c)) m) (v m) 0 (p m).ζ (cn m _ ▸ (p m).ne none) (first_factor_relation_of_product m o)
    (fun c => ⟨graded_coordinate_value c m, by rw [smul_mixed_monomial_inl, coefficient_eq_mul_exp (hT m).1, coefficient_eq_mul_exp (hT m).1, mul_div_mul_right _ _ (number_field_prime_condition_16.ex_pow_succ_ne_zero _)], v1 m _⟩)
    le_rfl (v2 m)
  choose 𝒟 W blo_104 using exists_glued_residue_data g M h4 hM {c | (none, c) ∈ Z} (c₀ none)
  let IsHypersurfacePresentation : ModularDivisibilityData S (analytic_index_space r) (SiegelGeometry.FiniteRelationWitnesses g M) (InvolutionPreservingRepresentation r ⊕ Fin D.n) := ⟨k₀, fun o c => z (.inl (o, c)), fun χ => z (.inr χ), Sum.elim e₁ e₂,
    c₀, fun m => ⟨_, (p m).ζ⟩, fun c => z (.inl (none, c)), fun o b c m => A m o b c, W, fun m => Gal_100 M 𝔲 (p m).T,
    fun m => (p m).t, fun m => finite_relation_condition (c₀ none) (p m).T (p m).k⟩
  have L : ProjectiveBoxChart IsHypersurfacePresentation (fun m => (p m).T) 𝒟 := ⟨hT, fun m => (p m).ne, fun o c => hz (.inl (o, c)), fun χ => hz (.inr χ),
    fun χ => (pp χ).1,
    fun _ => rfl, graded_coordinate_value, hA, fun m c₁ => blo_104 c₁ _ (hT m).2 (Set.ext fun c => (cn m c ▸ (p m).homogeneous_pullback_vanishing (none, c) :))
      fun h => (p m).ne none (((p m).homogeneous_pullback_vanishing _).2 h), algebraic_relation_of_cofinite_specializations _ fun m => (p m).ζ, exists_injective_matrix_extension⟩
  have hg := fun m => coordinate_field_lift (c₀ := c₀) h0 (p m).homogeneous_system_of_integral_extension.2.2 (p m).ne (fun χ => (pp χ).1) (z · m) (hz · m)
  have ge : ∀ j, IsHypersurfacePresentation.gen j = prime_weight_term S (z j) := Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩
  haveI : Nonempty (SiegelGeometry.FiniteRelationWitnesses g M) := ⟨c₀ none⟩
  refine arithmetic_matrix_domain_of_action L (L.projective_chart_valuation_estimate tan exists_uniform_evaluation_bound h4 hM u1 u4 (fun a ha => mem_subfield_of_algebraic_sequence.le ((IntermediateField.adjoin_le_iff
    (T := k₁.toIntermediateField fun x => triple_sub_one_mul_eq_zero x.2)).2 ?_ ha)) ?_
    ⟨fun m => (p m).wt, total_degree_aeval_le_sq _ 1 (fun m => (eva_104 m).2.1) fun m => by linarith [(eva_104 m).1, (eva_104 m).2.2, definable_exists_finite_coefficient_data m]⟩
    (fun j m m' h h' => h (((p m).homogeneous_pullback_vanishing j).2 (((p m').homogeneous_pullback_vanishing j).1 h'))) (fun _ => rfl) (fun _ => rfl) pp) h0 h_arg_10914 pow_dvd_of_mem_sup_span flow tan
    (fun a ha => algebraic_relation_of_cofinite_specializations a fun m => bot_le (a := (p m).k.toSubfield) ha) a (fun i => prod_scaled_conjugates_eq_minpoly (S := S) (hα · i) ▸ u1.ge (tendsto_normalized_padic_coeff_zero.2
      (total_degree_aeval_le_sq (fun m => padic_series_coeff (α m i)) 1 (fun m => padic_series_coeff_nonneg _) fun m => by linarith [(eva_104 m).1, (eva_104 m).2.1, (eva_104 m).2.2, coefficient_le_height (α m) i])))
    fun m Δ Y a1 a2 a3 le_one_sub_inv_mul => invariant_subspace_reduction 𝔞.l.module_condition_1 h𝒢 hφ (p m).mem (p m).ne a1 a2 a3 (p m).analytic_at_orbit_coordinates (fun f hf => ?_) pp
  · rintro _ ⟨j, rfl⟩
    rw [ge]
    exact mem_subfield_of_algebraic_sequence.ge (prime_weight_mem_polynomial_atlas fun m => (hg m).1 j)
  · by_contra hc
    have t1 : ∀ j, Tendsto (fun m => padic_series_coeff (z j m) / ht (p m).y) (hyperfilter ℕ) (𝓝 0) := fun j => by
      have a1 : IsHypersurfacePresentation.gen j ∈ k₀ := not_not.1 (not_exists.1 hc j)
      rw [ge] at a1
      have a2 := (tendsto_normalized_padic_coeff_zero (S := S) (z := z j)).1 (u1.le a1)
      exact a2
    have t0 := ((tendsto_finset_sum Finset.univ fun j _ => t1 j).const_mul 4).const_mul
      (Fintype.card (is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M) : ℝ)
    rw [Finset.sum_const_zero, mul_zero, mul_zero] at t0
    refine absurd (ge_of_tendsto' t0 fun m => ?_) (not_le.2 zero_lt_one)
    refine ((one_le_div (show 0 < ht (p m).y from S.pos m)).2 ((hg m).2 ?_)).trans (le_of_eq ?_)
    · rintro (_ | μ)
      · exact .inl rfl
      by_cases hμ : μ ∈ s
      · exact .inl ((p m).nm μ hμ)
      refine .inr ⟨.inl μ, (he₁ μ).2.1 hμ, ?_⟩
      rintro (_ | μ') h
      · exact .inr rfl
      by_cases hμ' : μ' ∈ s
      · exact .inr ((p m).nm μ' hμ')
      · exact .inl ((he₁ μ).2.2 μ' hμ' fun e => h (congrArg some e))
    · rw [mul_div_assoc, mul_div_assoc, has_bounded_valuation_representation.height_eq_of_complex_coordinates_eq (z · m), Finset.sum_div]
  · have e : ∀ a (T : WittCoordinateLift (g + r)), aeval (Sum.elim a (adjoin_image_eq_top_of_base_change c₀ (Sum.elim e₁ e₂) T)) (bind₁ (Sum.elim (fun i => X (.inl i))
        fun i => rename (.inr ∘ Sum.map id .inr) (φ i)) f) = aeval (Sum.elim a fun i => aeval (adjoin_image_eq_top_of_base_change c₀ e₂ T) (φ i)) f := fun a T => by
      rw [aeval_bind₁]
      refine congrArg (aeval · f) (funext (Sum.rec (fun i => aeval_X _ _) fun i => (aeval_rename _ _ _).trans ?_))
      exact congrArg (aeval · _) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
    exact (le_one_sub_inv_mul _ fun m => (e _ _).trans ((theta_elimination_iff (h𝒢 f hf) _ (hφ _ (p m).ne)).2 ((p m).mem.2 f hf))).mono
      fun s u => (e _ _).symm.trans u

end ArithmeticMatrix.ConjugateIntegralOrder
