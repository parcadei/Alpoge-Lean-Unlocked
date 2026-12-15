import P.FieldRangeLeOfRatiosGenerate_M57869

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ArithmeticMatrix.matrix_index_condition
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S ArithmeticMatrix.exponential_coordinate_list
open SiegelGeometry (power_series_order_ideal upper_half_plane_relation WittCoordinateLift PlaceSpecialization exi_130 complex_of_rooted_direction_system coefficientNorm_1 derivation_to_triples stacked_period_matrix)
open SiegelGeometry.holds_for_admissible_forms (scalar_tower_polynomial_comparison sym)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound block_coordinate_linearity_and_recovery exists_action_period_matrix_bound upper_half_plane_action_laws exists_nonzero_twisted_power_sum local_component_lifting elliptic_quotient_parameter is_semisimple_ad_of_commuting theta_coordinate_value_pow_four_transform is_projective_tensor_power IteratedIdealBounds spe_100)
variable {n : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {χ χ' : complex_coordinate_condition n ℚ} {φ φ' : complex_coordinate_condition n ℂ → ℂ}
abbrev hom_100 (D : ApproximateRootTranslations n) (μ₀ : complex_coordinate_condition n ℂ) (a : {a // real_matrix_condition D μ₀ a}) : ℝ := ∑ i, ∑ j, |a.1 i j|
structure PairedRepresentationBounds (D : ApproximateRootTranslations n) (μ₀ : complex_coordinate_condition n ℂ) (χ : complex_coordinate_condition n ℚ) (φ : complex_coordinate_condition n ℂ → ℂ) : Prop where
  ho : ∃ f : DifferentialGeneratingSystem D μ₀ → ℂ, ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ
  exists_simultaneous_valuation_decomposition : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, (fun a => φ (exists_nonzero_twisted_power_sum a.1⁻¹ *ᵥ μ)) ∈ Int_100 (hom_100 D μ₀)
  reindex_sigma_of_admissible : ∀ s ∈ G D ℂ 2, ∀ μ ∈ prime_quotient_substitution_relations D μ₀, φ ((1 + ad D.L ℂ (-s)) *ᵥ μ) = is_admissible_matrix.eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ s) * φ μ
theorem zero_character_eq_one (s : complex_coordinate_condition n ℂ) : is_admissible_matrix.eval_product_coeff_relation (derivation_valuation_bound_mono ℂ 0 ⬝ᵥ s) = 1 := by simp [is_admissible_matrix.eval_product_coeff_relation, derivation_valuation_bound_mono, dotProduct]
theorem PairedRepresentationBounds.c (c : ℂ) : PairedRepresentationBounds D μ₀ 0 fun _ => c :=
  ⟨⟨fun _ => c, fun _ _ _ => ⟨analyticAt_const, rfl⟩⟩, fun _ _ => (Int_100 _).algebraMap_mem c, fun _ _ _ _ => by rw [zero_character_eq_one, one_mul]⟩
theorem PairedRepresentationBounds.mul (h : PairedRepresentationBounds D μ₀ χ φ) (h' : PairedRepresentationBounds D μ₀ χ' φ') : PairedRepresentationBounds D μ₀ (χ + χ') fun μ => φ μ * φ' μ :=
  ⟨h.ho.elim fun f p => h'.ho.elim fun f' q => ⟨f * f', fun μ F m => ⟨(p μ F m).1.mul (q μ F m).1,
    congrArg₂ (· * ·) (p μ F m).2 (q μ F m).2⟩⟩,
    fun μ m => mul_mem (h.exists_simultaneous_valuation_decomposition μ m) (h'.exists_simultaneous_valuation_decomposition μ m), fun s a μ m => by
      rw [h.reindex_sigma_of_admissible s a μ m, h'.reindex_sigma_of_admissible s a μ m, show derivation_valuation_bound_mono ℂ (χ + χ') = derivation_valuation_bound_mono ℂ χ + derivation_valuation_bound_mono ℂ χ' from funext fun _ => Rat.cast_add _ _, add_dotProduct,
        is_admissible_matrix.eval_product_coeff_relation, is_admissible_matrix.eval_product_coeff_relation, is_admissible_matrix.eval_product_coeff_relation, mul_add, Complex.exp_add, mul_mul_mul_comm]⟩
theorem PairedRepresentationBounds.pol_100 {ι : Type} (t : Finset ι) {φ : ι → complex_coordinate_condition n ℂ → ℂ} (h : ∀ i ∈ t, PairedRepresentationBounds D μ₀ χ (φ i)) : PairedRepresentationBounds D μ₀ χ fun μ => ∑ i ∈ t, φ i μ :=
  Finset.sum_fn t φ ▸ Finset.sum_induction φ (PairedRepresentationBounds D μ₀ χ) (fun _ _ h h' => ⟨h.ho.elim fun f p => h'.ho.elim fun f' q =>
    ⟨f + f', fun μ F m => ⟨(p μ F m).1.add (q μ F m).1, congrArg₂ (· + ·) (p μ F m).2 (q μ F m).2⟩⟩, fun μ m => add_mem (h.exists_simultaneous_valuation_decomposition μ m) (h'.exists_simultaneous_valuation_decomposition μ m),
      fun s a μ m => by rw [Pi.add_apply, h.reindex_sigma_of_admissible s a μ m, h'.reindex_sigma_of_admissible s a μ m, Pi.add_apply, mul_add]⟩)
    ⟨(PairedRepresentationBounds.c 0).ho, (PairedRepresentationBounds.c 0).exists_simultaneous_valuation_decomposition, fun _ _ _ _ => (mul_zero _).symm⟩ h
theorem PairedRepresentationBounds.compare_compatible_matrix_images {ι : Type} {χ : ι → complex_coordinate_condition n ℚ} {φ : ι → complex_coordinate_condition n ℂ → ℂ} (h : ∀ i, PairedRepresentationBounds D μ₀ (χ i) (φ i)) (β : ι → ℕ) (t : Finset ι) :
    PairedRepresentationBounds D μ₀ (∑ i ∈ t, β i • χ i) fun μ => ∏ i ∈ t, φ i μ ^ β i := by
  induction t using Finset.cons_induction with
  | empty => exact .c 1
  | cons i t _ ih =>
    simp only [Finset.sum_cons, Finset.prod_cons]
    refine .mul ?_ ih
    induction β i with
    | zero => simpa using PairedRepresentationBounds.c 1
    | succ k integrable_fderiv_smul => simpa only [pow_succ, succ_nsmul] using integrable_fderiv_smul.mul (h i)
variable (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D)
include weighted_projectors_mul_inverse h₀
theorem inverse_action_mem (a : {a // real_matrix_condition D μ₀ a}) {μ} (m : μ ∈ prime_quotient_substitution_relations D μ₀) : exists_nonzero_twisted_power_sum a.1⁻¹ *ᵥ μ ∈ prime_quotient_substitution_relations D μ₀ :=
  ((weighted_projectors_mul_inverse n D μ₀ h₀).1 _ _ a.2 a.2).2.2.2.2.le ⟨μ, m, rfl⟩
theorem PairedRepresentationBounds.is_integral_quotient_of_prime_tests (h : PairedRepresentationBounds D μ₀ χ φ) : ∃ f, HolomorphicWeightForm D μ₀ 0 χ f ∧ ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → f F = φ μ := by
  obtain ⟨f, p⟩ := h.ho
  refine ⟨f, ⟨fun F ⟨μ, m⟩ => (p μ F m).1.analyticWithinAt, fun μ F m u d => ?_, fun s a μ F m => ?_, fun μ F m => ?_⟩, fun μ F m => (p μ F m).2⟩
  · rw [pow_zero, mul_one, (p μ F m).2]
    refine (p μ (of F * u :) ⟨m.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) d.isUnit).trans m.2.2⟩).2
    change _ * (of F * u) = -(of F * u)
    rw [← Matrix.mul_assoc, m.2.1, Matrix.neg_mul]
  · rw [(p μ F m).2, ← h.reindex_sigma_of_admissible s a μ m.1]
    exact (p _ _ (exists_fraction_of_adjoin_eq (par_101 a) m (((weighted_projectors_mul_inverse n D μ₀ h₀).2.1 μ m.1).1 _ ((G D ℂ 2).neg_mem a)))).2
  · obtain ⟨C, N, b⟩ := h.exists_simultaneous_valuation_decomposition μ m.1
    refine ⟨C, N, fun a ha => (congrArg _ (p _ _ (exists_fraction_of_adjoin_eq (parabolic_automorphism_and_mul_inv ha) m (inverse_action_mem weighted_projectors_mul_inverse h₀ ⟨a, ha⟩ m.1))).2).trans_le ((b ⟨a, ha⟩).trans_eq ?_)⟩
    rw [abs_of_nonneg (by positivity)]
theorem inverse_action_vanishing_bound {μ} (m : μ ∈ prime_quotient_substitution_relations D μ₀) : is_analytic_over (Int_100 (hom_100 D μ₀)) fun a => exists_nonzero_twisted_power_sum a.1⁻¹ *ᵥ μ := by
  obtain ⟨C, N, b⟩ := ((weighted_projectors_mul_inverse n D μ₀ h₀).2.1 μ m).2.2
  have k : InvolutionPreservingRepresentation (Int_100 (hom_100 D μ₀)) fun a => exists_nonzero_twisted_power_sum a.1 := fun i j => ⟨1, 1, fun a => (norm_real _).trans_le (by
    rw [one_mul, pow_one, Real.norm_eq_abs]; linarith [residue_bound_le_log_mean_abs (fun i j => abs_nonneg (a.1 i j)) i j, le_abs_self (hom_100 D μ₀ a)])⟩
  have p := ((exists_denominator_dual_derivation_basis 1).add (integral_field_realization_norm_of_coords fun i => k.is_analytic_over_of_involution_preserving.smooth_bilinear_compact_bound (.const μ) toLin'.toLinearMap (LinearMap.proj i))).exists_uniform_valuation_bound_of_is_algebraic C N
  exact (InvolutionPreservingRepresentation.is_analytic_over_of_involution_preserving (F := fun a : {a // real_matrix_condition D μ₀ a} => exists_nonzero_twisted_power_sum a.1⁻¹) fun i j => p.le fun a => (norm_real _).trans_le
    ((le_add_of_nonneg_left (abs_nonneg _)).trans (b a.1 a.2 i j))).smooth_bilinear_compact_bound (.const μ) toLin'.toLinearMap
omit weighted_projectors_mul_inverse h₀ in
theorem integral_of_derivation_valuation_bounds {κ : Type} [Fintype κ] {p : complex_coordinate_condition n ℂ → κ → ℂ} (h : ∀ k, (fun z => p z.1 k) ∈
    exists_intermediate_field_with_indep_generators {z : complex_coordinate_condition n ℂ × DifferentialGeneratingSystem D μ₀ | IntegralDifferentialBasis D μ₀ z.1 z.2} fun z (p : _ × _) => z.2 p.1 p.2) {ψ : (κ → ℂ) → ℂ}
    (a : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, AnalyticAt ℂ ψ (p μ) ∧ ψ (p μ) = φ μ) : ∃ f : DifferentialGeneratingSystem D μ₀ → ℂ, ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ := by
  obtain ⟨ω, q⟩ := exists_analytic_coordinate_factorization h
  exact ⟨fun F => ψ (ω fun p => F p.1 p.2), fun μ F m => ⟨(a μ m.1).1.comp_of_eq' ((q (μ, F) m).1.comp_of_eq'
    ((ContinuousLinearMap.pi fun p : _ × _ => (ContinuousLinearMap.proj p.2).comp (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ => complex_coordinate_condition (mollify_support_and_fderiv D μ₀) ℂ) p.1)).analyticAt F) rfl) (q (μ, F) m).2, (congrArg ψ (q (μ, F) m).2).trans (a μ m.1).2⟩⟩
variable {g r : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲) (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses)
def exists_common_coordinate_indexing (v : complex_coordinate_condition r ℚ) (i : Fin n) : ℚ := -(v ⬝ᵥ exists_subst_hom_preserving_constant (e.ρ (Pi.single i 1)) *ᵥ v) / 2
omit weighted_projectors_mul_inverse h₀ in
theorem chart_derivative_formula {R : Type} [Field R] [CharZero R] (v : complex_coordinate_condition r ℚ) (s : complex_coordinate_condition n R) :
    derivation_valuation_bound_mono R (exists_common_coordinate_indexing e v) ⬝ᵥ s = -(derivation_valuation_bound_mono R v ⬝ᵥ exists_subst_hom_preserving_constant (transformed_chart_value e R s) *ᵥ derivation_valuation_bound_mono R v) / 2 := by
  rw [show exists_subst_hom_preserving_constant (transformed_chart_value e R s) = ∑ i, s i • minpoly_eq_of_monic_irreducible R (exists_subst_hom_preserving_constant (e.ρ (Pi.single i 1))) by
    ext; simp [exists_subst_hom_preserving_constant, transformed_chart_value, minpoly_eq_of_monic_irreducible, Fintype.linearCombination_apply, Matrix.sum_apply], sum_mulVec, dotProduct_sum, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, dotProduct_smul, rational_cast_mul_vec]
  simp only [derivation_valuation_bound_mono, exists_common_coordinate_indexing, dotProduct, smul_eq_mul]
  push_cast; ring
include a x
theorem root_action_weight_condition (M : ℕ) (k) : PairedRepresentationBounds D μ₀ (exists_common_coordinate_indexing e (is_admissible_matrix.exi_110 k.1)) fun μ => is_admissible_matrix.co M (e.σ μ).1 k := by
  obtain ⟨-, -, 𝓗, h1, -, -, h2, -⟩ := a.homogeneous_relation_matrix g r
  have local_congruence_of_intertwining := (h1 _).1 (h2 M k)
  have c := fun μ m => scaled_from_cols_weight_le (field_range_le_of_ratios_generate e (μ := μ) m).1.1
  refine ⟨integral_of_derivation_valuation_bounds (p := fun μ => scalar_tower_polynomial_comparison (e.σ μ).1) (fun p => (exists_rational_eval_polynomial e a.G.f.coefficient_norm_1 a.l.scalar_field_condition a.l.analytic_matrix_condition_20 weighted_projectors_mul_inverse h₀ x.ch x.aut).1 _ _) fun μ m =>
    ⟨local_congruence_of_intertwining.1 _ ((c μ m).symm ▸ (field_range_le_of_ratios_generate e m).1 :), by rw [c μ m]⟩, fun μ m => ?_, fun s h μ m => ?_⟩
  · have := scaled_span_pow_mul_mem a.l.scalar_field_condition a.l.continuous_group_condition a.l.analytic_matrix_condition_20 (fun b => (field_range_le_of_ratios_generate e (inverse_action_mem weighted_projectors_mul_inverse h₀ b m)).1) (by
      simp only [fun b => (field_range_le_of_ratios_generate e (inverse_action_mem weighted_projectors_mul_inverse h₀ b m)).2.2.2]
      exact homogeneous_relation_matrix ((inverse_action_vanishing_bound weighted_projectors_mul_inverse h₀ m).polynomial_expression_bound_map_of_monomials ((2 * I) • transformed_chart_value e ℂ)))
      (fun b => imaginary_coordinates_transform e a.G.f.coefficient_norm_1 a.l.scalar_field_condition a.l.analytic_matrix_condition_20 ((weighted_projectors_mul_inverse n D μ₀ h₀).1 _ _ b.2 b.2).2 m) local_congruence_of_intertwining
    simpa only [fun b => c _ (inverse_action_mem weighted_projectors_mul_inverse h₀ b m)] using this
  · have h' := (G D ℂ 2).neg_mem h
    obtain ⟨-, p1, p2, projection_eq_of_bracket_eq_zero⟩ := shift e a.G.f.coefficient_norm_1 a.l.scalar_field_condition a.l.analytic_matrix_condition_20 weighted_projectors_mul_inverse h₀ m h'
    rw [(((a.b.hB1 g r).1 _ (field_range_le_of_ratios_generate e (((weighted_projectors_mul_inverse n D μ₀ h₀).2.1 μ m).1 _ h')).1).2.2.2 M k).1, (((a.b.hB1 g r).1 _ (field_range_le_of_ratios_generate e m).1).2.2.2 M k).1,
      p1, p2, projection_eq_of_bracket_eq_zero, chart_derivative_formula, map_neg, show ∀ X : upper_half_plane_relation (g + r) ℂ, exists_subst_hom_preserving_constant (-X) = -exists_subst_hom_preserving_constant X from fun _ => rfl, add_mulVec, neg_mulVec, dotProduct_add,
      dotProduct_neg, add_div, SiegelGeometry.ex, mul_add, Complex.exp_add, ← mul_assoc, mul_comm]
    rfl
theorem paired_bounds_of_pullback {θ} (h : θ ∈ B.D.affine_pullback_mem) : PairedRepresentationBounds D μ₀ 0 fun μ => θ (e.σ μ).2 := by
  obtain ⟨ψ, p, q⟩ := ((x.analytic_derivative_condition_holds_2 B.D).2.1 θ h.1).2.1
  obtain ⟨C, N, b⟩ := h.2
  refine ⟨integral_of_derivation_valuation_bounds (fun k => (exists_rational_eval_polynomial e a.G.f.coefficient_norm_1 a.l.scalar_field_condition a.l.analytic_matrix_condition_20 weighted_projectors_mul_inverse h₀ x.ch x.aut).2 (LinearMap.proj k)) fun μ m =>
    ⟨p _ ⟨_, (field_range_le_of_ratios_generate e m).2.1, rfl⟩, (q _ (field_range_le_of_ratios_generate e m).2.1).symm⟩, fun μ m => ?_, fun s h μ m => ?_⟩
  · refine (((exists_denominator_dual_derivation_basis 1).add (integral_field_realization_norm_of_coords fun i => (inverse_action_vanishing_bound weighted_projectors_mul_inverse h₀ m).polynomial_expression_bound_map_of_monomials (I • (minpoly_eq_of_monic_irreducible ℂ e.α).mulVecLin) (LinearMap.proj i))).exists_uniform_valuation_bound_of_is_algebraic C N).le fun t =>
      (b _ (field_range_le_of_ratios_generate e (inverse_action_mem weighted_projectors_mul_inverse h₀ t m)).2.1).trans_eq ?_
    congr 3
    exact Eq.trans (by simp [Pi.norm_def, block_mem_lie_algebra_iff]) (congrArg _ (field_range_le_of_ratios_generate e (inverse_action_mem weighted_projectors_mul_inverse h₀ t m)).2.2.1)
  · rw [(shift e a.G.f.coefficient_norm_1 a.l.scalar_field_condition a.l.analytic_matrix_condition_20 weighted_projectors_mul_inverse h₀ m ((G D ℂ 2).neg_mem h)).1, zero_character_eq_one, one_mul]
theorem exists_lifted_coefficient_form (M : ℕ) (k) : ∃ χ f, HolomorphicWeightForm D μ₀ 0 χ f ∧ ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → f F = is_admissible_matrix.co M (e.σ μ).1 k :=
  ⟨_, (root_action_weight_condition weighted_projectors_mul_inverse h₀ e a x M k).is_integral_quotient_of_prime_tests weighted_projectors_mul_inverse h₀⟩
theorem exists_lifted_theta_form {θ} (h : θ ∈ B.D.affine_pullback_mem) : ∃ f, HolomorphicWeightForm D μ₀ 0 0 f ∧ ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → f F = θ (e.σ μ).2 :=
  (paired_bounds_of_pullback weighted_projectors_mul_inverse h₀ e a x h).is_integral_quotient_of_prime_tests weighted_projectors_mul_inverse h₀
omit h₀ in
theorem analytic_estimate_of_local_identity : infinite_place_condition := fun g => ⟨1, one_pos, fun M _ _ r 𝔲 𝒟 _ B κ _ θ 𝒯 b n D μ₀ e Γ h₀ _ W ⟨T, s, hlo_145⟩ => ⟨T, fun F m => by
  classical
  obtain ⟨k, P, hP, -, rfl⟩ := s m
  obtain ⟨χ, G, t⟩ : ∃ χ : Fin 𝒟.n × κ → complex_coordinate_condition n ℚ, (∀ i, PairedRepresentationBounds D μ₀ (χ i) fun μ => PeriodDomainRepresentation.exists_generators_with_coordinate_ratios 𝒟.θ θ (e.σ μ) i) ∧
      ∀ y ∈ D.u, ∀ i j, χ i ⬝ᵥ y = χ j ⬝ᵥ y := by
    refine ⟨_, fun i => (PairedRepresentationBounds.compare_compatible_matrix_images (root_action_weight_condition weighted_projectors_mul_inverse h₀ e a x M) (𝒟.α i.1) _).mul (paired_bounds_of_pullback weighted_projectors_mul_inverse h₀ e a x (b.integral_of_derivation_valuation_bounds i.2)), fun y m i j => ?_⟩
    obtain ⟨S, hS, q⟩ := ((a.l.scalar_field_condition g r).2.2.1 𝔲 _).1 ((e.auxiliary_polynomial_substitution_1.2 _).2 ⟨y, m, rfl⟩)
    have := fun v => chart_derivative_formula e v y
    simp only [rational_vector_map_id, transformed_chart_value_eq_representation, q, lower_block_projection] at this
    simp only [add_zero, sum_dotProduct, smul_dotProduct, this]
    simp only [nsmul_eq_mul, ← mul_div_assoc, mul_neg, ← Finset.sum_div, Finset.sum_neg_distrib]
    exact congrArg (-· / 2) ((𝒟.hom _ _).2 S hS)
  let ι := fun β : Fin 𝒟.n × κ →₀ ℕ => 0 + ∑ i ∈ β.support, β i • χ i
  choose f p q using fun c => (PairedRepresentationBounds.pol_100 (χ := c) (P.support.filter (ι · = c))
    (φ := fun β μ => P.coeff β * ∏ i ∈ β.support, PeriodDomainRepresentation.exists_generators_with_coordinate_ratios 𝒟.θ θ (e.σ μ) i ^ β i) fun β m => by
      rw [← (Finset.mem_filter.1 m).2]; exact (PairedRepresentationBounds.c _).mul (PairedRepresentationBounds.compare_compatible_matrix_images G β β.support)).is_integral_quotient_of_prime_tests weighted_projectors_mul_inverse h₀
  refine ⟨0, P.support.image ι, f, fun c m => ⟨p c, fun c' m' y u => ?_⟩, fun μ F h => ?_⟩
  · obtain ⟨τ, z⟩ : ∃ τ, ∀ i, χ i ⬝ᵥ y = τ := (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => t y u i j⟩
    suffices ∀ c ∈ P.support.image ι, c ⬝ᵥ y = k • τ from (this c m).trans (this c' m').symm
    refine Finset.forall_mem_image.2 fun β m => ?_
    simp only [ι, zero_add, sum_dotProduct, smul_dotProduct, z, ← Finset.sum_smul, ← hP.degree_eq_sum_deg_support m]
  · simp only [fun c => q c μ F h]
    rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem ι m, MvPolynomial.eval_eq], hlo_145⟩⟩
end ArithmeticMatrix.matrix_index_condition
