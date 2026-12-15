import P.ExistsIntegralAdjointSeparator_M50167
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
open Matrix Complex SiegelGeometry Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type} [Fintype X]

theorem dependent_special_values {e w w' a b c : ℂ} (h : a - b = w) (h' : w' = w) : e * w' + e * (b + c) = e * (a + c) := by
  rw [h', ← h]; ring
abbrev differential_function_condition (g r M : ℕ) (X : Type) := (analytic_index_space r × Bool × Option (Fin 4 × FiniteRelationWitnesses g M)) ⊕ X ⊕ X ⊕ X
section
variable (c₀ : analytic_index_space r → FiniteRelationWitnesses g M) (e : X → analytic_index_space r → ℤ)
def commuting_span_involution_bound (T Δ : WittCoordinateLift (g + r)) (S : WittCoordinateLift r) (s : ℂ) : differential_function_condition g r M X → ℂ :=
  Sum.elim (fun p => augmented_inverse_family (dou_100 M) (tangent_minor_cross_identity M (c₀ none) (local_component_lifting T)) (cond p.2.1 (deriv_div_sub_of_eigenvectors M (local_component_lifting T) (c₀ none) 0 (nonpos_of_binary_coordinates Δ p.1)) 0)
      (fun c => tendsto_padic_of_pow_dvd_sub M (local_component_lifting T) c (nonpos_of_binary_coordinates T p.1 + s • nonpos_of_binary_coordinates Δ p.1) / tendsto_padic_of_pow_dvd_sub M (local_component_lifting T) (c₀ p.1) (nonpos_of_binary_coordinates T p.1 + s • nonpos_of_binary_coordinates Δ p.1)) p.2.2)
    (Sum.elim (fun χ => adjoin_image_eq_top_of_base_change c₀ e (analytic_at_orbit_coordinates T Δ S s) (.inr χ)) (Sum.elim (fun χ => ∑ o, e χ o * galois_double_theta_translate M T Δ (c₀ o) o (eventually_bounded_family_relation_of_mem_adjoin S o) s)
      fun χ => ∑ o, e χ o * (valuation_bound_mapped_linear_sum M (local_component_lifting T) (c₀ none) 0 (nonpos_of_binary_coordinates Δ o) + 2 * Real.pi * I * (2 * eventually_bounded_family_relation_of_mem_adjoin S o))))
def image_kernel_factorizations (𝒟 : FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → is_admissible_sequence g M) (W : FiniteRelationWitnesses g M → is_admissible_sequence g M) : differential_function_condition g r M X → MvPolynomial (differential_function_condition g r M X) ℚ :=
  Sum.elim (fun p => p.2.2.elim 0 fun i => ![0, 0, 0, ∑ b, MvPolynomial.rename (fun j => .inl (p.1, false, j))
      (𝒟 (c₀ p.1) i.2 b) * MvPolynomial.X (.inl (p.1, true, some (2, b)))] i.1)
    (Sum.elim (fun χ => MvPolynomial.X (.inr (.inl χ)) * MvPolynomial.X (.inr (.inr (.inl χ))))
      (Sum.elim (fun χ => ∑ o, e χ o * MvPolynomial.rename (fun j => .inl (o, true, j)) (W (c₀ o)) +
        MvPolynomial.X (.inr (.inr (.inr χ)))) fun _ => 0))
def exists_uniform_adjoint_residual_bound : is_admissible_complex_matrix g r M ⊕ X → differential_function_condition g r M X := Sum.elim (fun p => .inl (p.1, true, some (3, p.2))) fun χ => .inr (.inl χ)
variable {T Δ : WittCoordinateLift (g + r)} {S : WittCoordinateLift r} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (hΔ : Δ.IsSymm ∧ local_component_lifting Δ = 0) (hS : S.IsSymm)
include hT hΔ hS
omit [Fintype X] in
theorem orbit_adjoin_eq_top (s : ℂ) : commuting_span_involution_bound c₀ e T Δ S s ∘ exists_uniform_adjoint_residual_bound = adjoin_image_eq_top_of_base_change c₀ e (analytic_at_orbit_coordinates T Δ S s) := by
  funext j
  rcases j with ⟨o, c⟩ | χ
  · exact (orbit_coordinate_quotient hT hΔ hS s o c _).symm
  · rfl
omit [Fintype X] hΔ hS in
theorem binary_coordinate_shear {s : ℂ} {o : analytic_index_space r} {c : FiniteRelationWitnesses g M} (h : tendsto_padic_of_pow_dvd_sub M (local_component_lifting T) c (nonpos_of_binary_coordinates T o + s • nonpos_of_binary_coordinates Δ o) ≠ 0) (a : ℂ) :
    HasDerivAt (galois_double_theta_translate M T Δ c o a) (valuation_bound_mapped_linear_sum M (local_component_lifting T) c (nonpos_of_binary_coordinates T o + s • nonpos_of_binary_coordinates Δ o) (nonpos_of_binary_coordinates Δ o) + 2 * Real.pi * I * (2 * a)) s :=
  (has_deriv_at_line_restriction hT.2 _ _ h).add ((((((hasDerivAt_id s).const_mul 2).mul_const a).const_add _).const_mul _).congr_deriv
    (by rw [mul_one]))
omit [Fintype X] in
theorem galois_theta_translate_expansion {s : ℂ} (h : ∀ o, tendsto_padic_of_pow_dvd_sub M (local_component_lifting T) (c₀ o) (nonpos_of_binary_coordinates T o + s • nonpos_of_binary_coordinates Δ o) ≠ 0) (χ : X) :
    HasDerivAt (fun s => adjoin_image_eq_top_of_base_change c₀ e (analytic_at_orbit_coordinates T Δ S s) (.inr χ))
      (adjoin_image_eq_top_of_base_change c₀ e (analytic_at_orbit_coordinates T Δ S s) (.inr χ) * ∑ o, e χ o * galois_double_theta_translate M T Δ (c₀ o) o (eventually_bounded_family_relation_of_mem_adjoin S o) s) s :=
  has_deriv_at_prod_powers Finset.univ (fun o s => is_admissible_matrix.co M (analytic_at_orbit_coordinates T Δ S s) (o, c₀ o)) (e χ) _
    (fun o => by rw [(orbit_mem_and_coordinates hT hΔ.1 hΔ.2 hS s).2]; exact mul_ne_zero (h o) (number_field_prime_condition_16.ex_pow_succ_ne_zero _)) fun o => nonvanishing_symmetric_perturbation hT hΔ hS (h o)
omit [Fintype X] in
theorem has_deriv_at_deformation {𝒟 W} (tendsto_diagonal_of_uniform : GradedVanishingFiltration (local_component_lifting T) (c₀ none) 𝒟 W) {s : ℂ} (h : ∀ o, tendsto_padic_of_pow_dvd_sub M (local_component_lifting T) (c₀ o) (nonpos_of_binary_coordinates T o + s • nonpos_of_binary_coordinates Δ o) ≠ 0) (j) :
    HasDerivAt (fun s => commuting_span_involution_bound c₀ e T Δ S s j) (aeval (commuting_span_involution_bound c₀ e T Δ S s) (image_kernel_factorizations c₀ e 𝒟 W j)) s := by
  have z := (map_zero (aeval (R := ℚ) (commuting_span_involution_bound c₀ e T Δ S s))).symm
  rcases j with ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ
  · exact (hasDerivAt_const s _).congr_deriv z
  · fin_cases i
    iterate 3 exact (hasDerivAt_const s _).congr_deriv z
    refine (has_deriv_at_theta_ratio hT.2 _ _ (h o) c).congr_deriv (((tendsto_diagonal_of_uniform _ _ _ (h o)).1 c).trans ((map_sum _ _ _).trans
      (Finset.sum_congr rfl fun b _ => ?_)).symm)
    rw [map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_X]
    rfl
  · refine (galois_theta_translate_expansion c₀ e hT hΔ hS h χ).congr_deriv ((map_mul _ _ _).trans ?_).symm
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rfl
  · refine (HasDerivAt.fun_sum fun o _ => (binary_coordinate_shear hT (h o) _).const_mul _).congr_deriv ((map_add _ _ _).trans ?_).symm
    rw [MvPolynomial.aeval_X, map_sum]
    refine Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun o _ => ?_)
    rw [map_mul, map_intCast, MvPolynomial.aeval_rename]
    exact dependent_special_values (tendsto_diagonal_of_uniform _ _ (nonpos_of_binary_coordinates Δ o) (h o)).2 (congrArg (fun x => aeval x (W (c₀ o))) (funext fun _ => rfl))
  · exact (hasDerivAt_const s _).congr_deriv z
end

variable {S : NumberFieldUltrafilterData} {D : ModularDivisibilityData S (analytic_index_space r) (FiniteRelationWitnesses g M) X} {T : ℕ → WittCoordinateLift (g + r)} {𝒟 : FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → is_admissible_sequence g M}
  {δ : D.residue_derivation_compatible} {Δ : ℕ → WittCoordinateLift (g + r)}
theorem ProjectiveBoxChart.fraction_field_evaluation (L : ProjectiveBoxChart D T 𝒟) (G : FiniteComparisonData T δ Δ) (h1 : ∀ o b, δ (D.characteristic_locus δ o b) = 0) (h2 : ∀ χ, δ (D.gaussian_twist_jet δ χ) = 0) :
    ∃ Z : ℕ → WittCoordinateLift r, (∀ m, (Z m).IsSymm) ∧ ∀ j, (fun s m => commuting_span_involution_bound D.c₀ D.e (T m) (Δ m) (Z m) s j) ∈ PeriodUniformization δ := by
  have k : ∀ o, ∃ a : ℕ → ℂ, (o = none → a = 0) ∧
      δ (bilinear_mem_span_of_mem_span S.𝒰 fun m => galois_double_theta_translate M (T m) (Δ m) (D.c₀ o) o 0 0 - galois_double_theta_translate M (T m) (Δ m) (D.c₀ none) none 0 0) = bilinear_mem_span_of_mem_span S.𝒰 fun m =>
        valuation_bound_mapped_linear_sum M (local_component_lifting (T m)) (D.c₀ o) (nonpos_of_binary_coordinates (T m) o) (nonpos_of_binary_coordinates (Δ m) o) + 2 * Real.pi * I * (2 * a m) -
          valuation_bound_mapped_linear_sum M (local_component_lifting (T m)) (D.c₀ none) (nonpos_of_binary_coordinates (T m) none) (nonpos_of_binary_coordinates (Δ m) none) := fun o => by
    by_cases e : o = none
    · subst e
      refine ⟨0, fun _ => rfl, ?_⟩
      simp only [Pi.zero_apply, mul_zero, add_zero, sub_self]
      exact map_zero δ
    · obtain ⟨κ, hκ⟩ := Quot.exists_rep
        (δ (bilinear_mem_span_of_mem_span S.𝒰 fun m => galois_double_theta_translate M (T m) (Δ m) (D.c₀ o) o 0 0 - galois_double_theta_translate M (T m) (Δ m) (D.c₀ none) none 0 0))
      refine ⟨fun m => (2 * Real.pi * I)⁻¹ * (κ m - valuation_bound_mapped_linear_sum M (local_component_lifting (T m)) (D.c₀ o) (nonpos_of_binary_coordinates (T m) o) (nonpos_of_binary_coordinates (Δ m) o) +
        valuation_bound_mapped_linear_sum M (local_component_lifting (T m)) (D.c₀ none) (nonpos_of_binary_coordinates (T m) none) (nonpos_of_binary_coordinates (Δ m) none)) / 2, fun h => absurd h e,
        hκ.symm.trans (congrArg (bilinear_mem_span_of_mem_span S.𝒰) (funext fun m => ?_))⟩
      rw [mul_div_cancel₀ _ two_ne_zero, mul_inv_cancel_left₀ two_pi_I_ne_zero]
      ring
  choose a a0 ha using k
  choose Z int_109 hq using fun m => exists_symmetric_matrix_with_coordinates (a · m) (congrFun (a0 none rfl) m)
  have z : ∀ m o, tendsto_padic_of_pow_dvd_sub M (local_component_lifting (T m)) (D.c₀ o) (nonpos_of_binary_coordinates (T m) o + (0 : ℂ) • nonpos_of_binary_coordinates (Δ m) o) ≠ 0 :=
    fun m o => by rw [zero_smul, add_zero]; exact L.affine_evaluation_ne_zero.2 (L.ne m o)
  have fixed_subfield : ∀ χ, bilinear_mem_span_of_mem_span S.𝒰 (fun m => ∑ o, D.e χ o * galois_double_theta_translate M (T m) (Δ m) (D.c₀ o) o (eventually_bounded_family_relation_of_mem_adjoin (Z m) o) 0) = D.det_linear_evaluations_eq_det_mul_det δ (D.l χ) := fun χ => by
    rw [L.det_linear_evaluations_eq_det_mul_det G, ← span_evaluation_linear_combination]
    refine congrArg _ (funext fun m => ?_)
    rw [weighted_sum_sub_of_sum_zero _ (L.sum χ)]
    simp only [galois_double_theta_translate, mul_zero, zero_mul]
  have constraint_indicator_product : ∀ χ, δ (D.det_linear_evaluations_eq_det_mul_det δ (D.l χ)) = bilinear_mem_span_of_mem_span S.𝒰 fun m => ∑ o, D.e χ o *
      (valuation_bound_mapped_linear_sum M (local_component_lifting (T m)) (D.c₀ o) (nonpos_of_binary_coordinates (T m) o) (nonpos_of_binary_coordinates (Δ m) o) + 2 * Real.pi * I * (2 * eventually_bounded_family_relation_of_mem_adjoin (Z m) o)) := fun χ => by
    rw [L.det_linear_evaluations_eq_det_mul_det G, map_sum]
    simp only [ModularDivisibilityData.derivation_int_mul_1, ha, hq]
    rw [← span_evaluation_linear_combination]
    exact congrArg _ (funext fun m => weighted_sum_sub_of_sum_zero _ (L.sum χ) _ _)
  refine ⟨Z, int_109, ?_⟩
  rintro (⟨o, b, i⟩ | χ | χ | χ)
  · refine L.derivation_of_perturbed_coefficients G o (fun m => cond b (deriv_div_sub_of_eigenvectors M (local_component_lifting (T m)) (D.c₀ none) 0 (nonpos_of_binary_coordinates (Δ m) o)) 0) (fun c => ?_) i
    cases b
    · exact map_zero δ
    · exact (congrArg δ (L.exists_integral_adjoint_separator G o c)).symm.trans (h1 o c)
  · have e : prime_weight_term S (D.l χ) = bilinear_mem_span_of_mem_span S.𝒰 fun m => adjoin_image_eq_top_of_base_change D.c₀ D.e (analytic_at_orbit_coordinates (T m) (Δ m) (Z m) 0) (.inr χ) :=
      prod_scaled_conjugates_eq_minpoly fun m => by rw [orbit_coordinates_zero]; exact L.l χ m
    have n : prime_weight_term S (D.l χ) ≠ 0 := (prod_scaled_conjugates_eq_minpoly (L.l χ)).trans_ne
      (ultralimit_class_ne_zero fun m => Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (L.ne m o))
    refine ⟨_, (congrArg δ e).symm.trans ?_, .of_forall fun m => galois_theta_translate_expansion _ _ (L.mem m) (G.1 m) (int_109 m) (z m) χ⟩
    refine Eq.trans ?_ (map_mul (bilinear_mem_span_of_mem_span S.𝒰) _ _).symm
    rw [← e, fixed_subfield, ModularDivisibilityData.det_linear_evaluations_eq_det_mul_det, mul_inv_cancel_left₀ n]
  · refine ⟨_, (congrArg δ (fixed_subfield χ)).trans (constraint_indicator_product χ), .of_forall fun m =>
      (HasDerivAt.fun_sum fun o _ => (binary_coordinate_shear (L.mem m) (z m o) _).const_mul _).congr_deriv ?_⟩
    simp only [zero_smul, add_zero]
  · suffices e : bilinear_mem_span_of_mem_span S.𝒰 (fun m => ∑ o, D.e χ o * (valuation_bound_mapped_linear_sum M (local_component_lifting (T m)) (D.c₀ none) 0 (nonpos_of_binary_coordinates (Δ m) o) +
        2 * Real.pi * I * (2 * eventually_bounded_family_relation_of_mem_adjoin (Z m) o))) = D.gaussian_twist_jet δ χ from
      ⟨0, ((congrArg δ e).trans (h2 χ)).trans (map_zero _).symm, .of_forall fun m => hasDerivAt_const _ _⟩
    rw [ModularDivisibilityData.gaussian_twist_jet, constraint_indicator_product]
    simp only [fun o => L.coefficient_ratio_formula G o (L.ne · o)]
    rw [← span_evaluation_linear_combination, ← map_sub]
    refine congrArg _ (funext fun m => ?_)
    rw [Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun o _ => by ring

theorem ProjectiveBoxChart.exists_integral_curve_on_compact (L : ProjectiveBoxChart D T 𝒟) (G : FiniteComparisonData T δ Δ) (flow : eventual_vanishing_along_polynomial_ode) (K : Subfield ℂ) (hK : ∀ a ∈ K, bilinear_mem_span_of_mem_span S.𝒰 (fun _ => a) ∈ D.k₀)
    (h1 : ∀ o b, δ (D.characteristic_locus δ o b) = 0) (h2 : ∀ χ, δ (D.gaussian_twist_jet δ χ) = 0) : ∃ Z : ℕ → WittCoordinateLift r, (∀ m, (Z m).IsSymm) ∧
      (∀ j, (fun s m => adjoin_image_eq_top_of_base_change D.c₀ D.e (analytic_at_orbit_coordinates (T m) (Δ m) (Z m) s) j) ∈ PeriodUniformization δ) ∧ ∀ᶠ m in (S.𝒰 : Filter ℕ),
        ∀ f : MvPolynomial (is_admissible_complex_matrix g r M ⊕ X) K, (∀ m, aeval (adjoin_image_eq_top_of_base_change D.c₀ D.e (T m)) f = 0) →
          ∀ᶠ s in 𝓝 (0 : ℂ), aeval (adjoin_image_eq_top_of_base_change D.c₀ D.e (analytic_at_orbit_coordinates (T m) (Δ m) (Z m) s)) f = 0 := by
  obtain ⟨Z, int_109, tr⟩ := L.fraction_field_evaluation G h1 h2
  have ci := fun m => orbit_adjoin_eq_top D.c₀ D.e (L.mem m) (G.1 m) (int_109 m)
  have sum_109 : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt (commuting_span_involution_bound D.c₀ D.e (T m) (Δ m) (Z m)) (fun j =>
      aeval (commuting_span_involution_bound D.c₀ D.e (T m) (Δ m) (Z m) s) (MvPolynomial.map (algebraMap ℚ K) (image_kernel_factorizations D.c₀ D.e 𝒟 D.W j))) s := fun m =>
    (eventually_all.2 fun o => eventually_ne_of_injective_fderiv (L.mem m).2 _ (nonpos_of_binary_coordinates (Δ m) o) (L.affine_evaluation_ne_zero.2 (L.ne m o))).mono fun s hs =>
      hasDerivAt_pi.2 fun j => (has_deriv_at_deformation _ _ (L.mem m) (G.1 m) (int_109 m) (L.tendsto_diagonal_of_uniform m) hs j).congr_deriv
        (MvPolynomial.aeval_map_algebraMap K _ _).symm
  refine ⟨Z, int_109, fun j => ?_, (flow S.𝒰 K _ (fun m => commuting_span_involution_bound D.c₀ D.e (T m) (Δ m) (Z m) 0) _ (δ.restrictScalars ℤ)
    {f | ∀ m, aeval (commuting_span_involution_bound D.c₀ D.e (T m) (Δ m) (Z m) 0) f = 0} (fun a ha => ModularDivisibilityData.dot_product_ad_eq δ (hK a ha))
    (fun j => derivation_of_coordinate_derivatives (tr j) (.of_forall fun m => hasDerivAt_pi.1 (sum_109 m).self_of_nhds j)) fun _ h => h).mono
      fun m hm f hf => ?_⟩
  · simp only [← ci]
    exact tr (exists_uniform_adjoint_residual_bound j)
  · refine (hm _ (analyticAt_iff_eventually_differentiableAt.2 ((sum_109 m).mono fun s h => h.differentiableAt)) rfl (sum_109 m)
      (MvPolynomial.rename exists_uniform_adjoint_residual_bound f) fun m => ?_).mono fun s h => ?_
    · rw [MvPolynomial.aeval_rename, ci, orbit_coordinates_zero, hf]
    · rwa [MvPolynomial.aeval_rename, ci] at h

end is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
