import P.ExistsBoundedConjugateFields_M35171

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.level_subgroup
open Matrix finite_scale_index.L finite_scale_index.E.comm_ring_condition Module Filter NumberField
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 complex_linear_map_of_rational conjugate_orbit_condition analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (PadicComplexValuation WeightedIrreducibilityBounds)
open polynomial_differentiation_condition_1 (com_124)
open A (recursive_bound_iff_norm_le norm_mul_vec_le_of_norm_le_one integral_automorphism_iff trace_span_of_paired_scalars mem_normalizer_iff_1 mem_fixed_kernel_iff norm_sub_le_of_ultrametric norm_add_le_of_ultrametric)
open B (mem_stabilizer_iff_1 exists_extension_matrix_data)
variable {n l : ℕ} [Fact l.Prime] {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {k : Equ_100} {y : complex_coordinate_condition D.n ℝ} {R : PrimeAnalyticFamily C k y} {σ : BoundedAnalyticChart k}

theorem uniform_polynomial_relations {g : transform_compatible n ℚ_[l]} (h : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖) (j : ℕ) : ‖g ^ l ^ j - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (j + 1) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have p := ih.trans (pow_le_of_le_one tendsto_inv_pow_at_top_zero.le intertwine_and_conjugate_hom.le j.succ_ne_zero)
    obtain ⟨c, d, e⟩ := exists_binomial_remainder (p.trans intertwine_and_conjugate_hom.le) l
    rw [add_sub_cancel] at e
    rw [pow_succ l, pow_mul, e, add_assoc, add_sub_cancel_left, pow_succ', ← Nat.cast_smul_eq_nsmul ℚ_[l]]
    exact norm_add_le_of_ultrametric ((norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left ih tendsto_inv_pow_at_top_zero.le))
      ((norm_mul_le _ _).trans (mul_le_mul (d.trans p) ih (norm_nonneg _) tendsto_inv_pow_at_top_zero.le))
theorem pow_mem_of_dvd_pow {P N j : ℕ} (h : σ ∈ B.K R P) (o : 0 < N) (d : N ∣ P ^ j) : σ ^ N ∈ B.K R N := fun l _ => by
  obtain ⟨i, m, a, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd o.ne' l (Fact.out : l.Prime).ne_one
  rw [map_one, Nat.cast_mul, norm_mul, valuation_eq_one_of_not_dvd_2 a, mul_one, Nat.cast_pow, norm_pow, recursive_bound_iff_norm_le (by positivity)]
  rcases i with _ | i
  · exact norm_sub_le_of_ultrametric (norm_and_inv_norm_le_one (B.mem_level_three_of_related R l _)).1 pow_le_pow_of_exponent_bound
  · have := (uniform_polynomial_relations (((recursive_bound_iff_norm_le (norm_nonneg _)).1 (map_one (R.ϱ l) ▸ h l)).trans (padic_norm_le_of_dvd_3 ((Fact.out : l.Prime).dvd_of_dvd_pow
      (((dvd_pow_self l i.succ_ne_zero).mul_right _).trans d)))) (i + 1)).trans (pow_le_pow_of_le_one tendsto_inv_pow_at_top_zero.le intertwine_and_conjugate_hom.le (Nat.le_succ _))
    rw [map_pow, pow_mul]
    exact (norm_pow_sub_one_le_2 (this.trans (pow_le_one₀ tendsto_inv_pow_at_top_zero.le intertwine_and_conjugate_hom.le)) m).trans this
theorem padic_limit_eq_of_congruent {u} {g : transform_compatible D.n ℚ_[l]} (m : C.GaloisLevelCompatibility σ.1 y y u) (h : TwoPointTestFunction u g) : g = R.ϱ l σ :=
  tendsto_nhds_unique h (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => by
    rw [norm_sub_rev, show (u (l ^ j)).map Int.cast = complex_linear_map_of_rational (pairing_condition_of_abs_det_le (u (l ^ j))) from (local_parameter_base_change _).symm]
    exact ((recursive_bound_iff_norm_le (norm_nonneg _)).1 ((R.lim σ u m l).2 _ (pow_pos (Fact.out : l.Prime).pos j))).trans (padic_norm_le_of_pow_dvd dvd_rfl)) definable_coordinate_bounds))
theorem exists_approx_of_decomposition_invariant {V : polynomial_base n ℚ_[l]} {A : transform_compatible n ℚ_[l]} (s : ∀ x ∈ V, A *ᵥ x ∈ V) (h : ∀ x ∈ V, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) :
    ∃ b, 1 ≤ b ∧ ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ A *ᵥ (x - A *ᵥ z) = 0 := by
  have le : V.map A.mulVecLin ≤ V := Submodule.map_le_iff_le_comap.2 s
  obtain ⟨E, hE⟩ : ∃ E : V.map A.mulVecLin ≃ₗ[ℚ_[l]] V.map A.mulVecLin, ∀ x, (E x).1 = A *ᵥ x.1 := ⟨.ofInjectiveEndo
    (A.mulVecLin.restrict fun x m => ⟨x, le m, rfl⟩) ((injective_iff_map_eq_zero _).2 (by
      rintro ⟨_, x, m, rfl⟩ e; exact Subtype.ext (h x m (congrArg Subtype.val e)))), fun _ => rfl⟩
  let Z := (E.symm.toLinearMap ∘ₗ E.symm.toLinearMap ∘ₗ A.mulVecLin.restrict (p := V) fun x m => ⟨x, m, rfl⟩).toContinuousLinearMap
  refine ⟨max 1 ‖Z‖, le_max_left _ _, fun x m => ⟨Z ⟨x, m⟩, le (Subtype.mem _), (Z.le_opNorm ⟨x, m⟩).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)), ?_⟩⟩
  rw [mulVec_sub, ← hE, ← hE, sub_eq_zero]
  exact (congrArg Subtype.val ((congrArg E (E.apply_symm_apply _)).trans (E.apply_symm_apply ⟨_, x, m, rfl⟩))).symm
variable (R) in
def chart_arithmetic_condition (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (e : transform_compatible D.n ℂ) (K : Equ_100) (𝔰 : polynomial_base D.n ℂ) (N : ℕ) (s : BoundedAnalyticChart k) (ω : transform_compatible D.n ℂ) : Prop :=
  ∀ p (v : Pad_200 p) (σ : BoundedAnalyticChart k) E x w 𝔱 δ₀ M, v.σ = σ → s⁻¹ * σ ∈ B.K R N → frobenius_family_compatibility C y U t v E x w 𝔱 δ₀ → Ari_100 p M → N ∣ M →
    complex_transform_condition D.L e (com_124 (pairing_condition_of_abs_det_le (w M).1))⁻¹ ∧ ∃ τ ∈ BoundedAnalyticChart K, ∃ g ∈ LieEndomorphismCompatibility D.L e, tensor_stabilizer_condition_1 D.L e 𝔰 (exists_unique_adic_variable_lift e 𝔱) τ ω ((com_124 (pairing_condition_of_abs_det_le (w M).1))⁻¹ * g * 1)
theorem tendsto_of_flat_valuation_transfer (exists_ring_maps_with_nilpotent_images : finite_place_valuation_condition) (ap : polynomial_coefficient_condition_5) (h_arg_4431 : number_field_valuation_condition_11) (mul_le_small_rpow : number_field_prime_condition) (transcendence_basis_specialization_step : frobenius_intertwining_matrix_criterion) (adjoin_image_eq_top_of_base_change : product_locus_dimension_bound_1) (st : algebraic_ratio_approximation) (ta : root_coroot_compatibility_3) (sl : tagged_matrix_inverse_separation_condition) {U t B₀ e 𝔰 ω} {K K' : Equ_100}
    (rk : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U, coordinate_lift_mul_vec x ∈ exists_simple_lie_retract l C k y) (G : BoundedCentralizerWitness D y U t B₀) (bifiltration_and_deriv_compatibility_of_over : conjugate_orbit_condition D (map_aeval_eq_zero_of_ker_le D U)) (F : padic_presentation_condition D U e) (coeff_add_2 : PairedAnticommutationRelations D.L e 𝔰)
    (m : ω ∈ iterated_twisted_derivation D.L e 𝔰) (fd : FiniteDimensional ℚ K') (transfer_of_algebraic_independent_images : K ≤ K') (eK : ∀ i j, e i j ∈ K') (extend_matrix_subspace : ∀ ν ∈ sq_le_sum_norm_pow_sq D.L e 𝔰, ∀ i, ν i ∈ K') {r : ℕ}
    (lie_representation_of_not_dvd : 0 < r) : ∃ l, l.Prime ∧ ¬ l ∣ r ∧ ∀ G₀ : Subgroup (BoundedAnalyticChart k), G₀.index ≠ 0 → ∃ j, ∃ s ∈ G₀, chart_arithmetic_condition R U t e K 𝔰 (l ^ j) s ω := by
  obtain ⟨cont_diff_at_smul_fderiv_apply, -, -, sc, weierstrass_invariants_and_torsion_mem, -⟩ := (st D U y G.eventually_common_zero_condition.1.1).2.2 e F
  obtain ⟨l, _, ν, τ, a₀, h_arg_5356, mul_mem_both, norm_le_of_mul_right_le, bounded_polynomial_projection, m₀, z₀, g₀, i₀, t₀⟩ := (exists_ring_maps_with_nilpotent_images D.n).choose_spec D.L e 𝔰 (killing_det_ne_zero D.mem) cont_diff_at_smul_fderiv_apply coeff_add_2 ω m K' r fd lie_representation_of_not_dvd eK extend_matrix_subspace
  obtain ⟨a, nonarchimedean_sum_le_one_mul, m₁, z₁⟩ : ∃ a : complex_coordinate_condition D.n ℚ_[l], ‖a‖ ≤ 1 ∧ ν.κ ∘ a ∈ h_arg_5356 ∧ ∀ b, e *ᵥ b = b → ad D.L ℂ (ν.κ ∘ a) *ᵥ b = 0 → b ∈ h_arg_5356 := by
    obtain ⟨j, hj⟩ := (aeval_map_subring (l := l) ‖a₀‖ one_pos).exists
    refine ⟨(l : ℚ_[l]) ^ j • a₀, by rw [norm_smul, norm_pow]; exact hj.le, embedding_comp_smul (κ := ν.κ) _ a₀ ▸ h_arg_5356.smul_mem _ m₀, fun b p q => z₀ b p ?_⟩
    rw [embedding_comp_smul, ad_smul_of_comm_ring, smul_mulVec] at q
    exact (smul_eq_zero.1 q).resolve_left ((map_ne_zero _).2 (pow_ne_zero _ analytic_at_of_local_condition))
  choose e' he using fun i j => norm_le_of_mul_right_le _ (eK i j)
  obtain rfl : e = (of e').map ν.κ := Matrix.ext fun i j => (he i j).symm
  generalize of e' = π at *
  obtain ⟨V, mem_range_iff_mul_vec_eq⟩ : ∃ V : polynomial_base D.n ℚ_[l], ∀ b, b ∈ V ↔ π.map ν.κ *ᵥ (ν.κ ∘ b) = ν.κ ∘ b := ⟨LinearMap.eqLocus π.mulVecLin .id, fun b => by
    rw [← map_padic_mul_vec]; exact ν.κ.injective.comp_left.eq_iff.symm⟩
  have coordinate_condition_comp : ∀ b, π *ᵥ b ∈ V := fun b => by rw [mem_range_iff_mul_vec_eq, map_padic_mul_vec, mulVec_mulVec, cont_diff_at_smul_fderiv_apply.1]
  have sV : Lie.Sub D.L V := fun a p b q => by
    rw [mem_range_iff_mul_vec_eq, Lie.exists_integral_commutator_expansion, map_ad_mul_vec_2, mulVec_mulVec, ← cont_diff_at_smul_fderiv_apply.2.2.1 _ ((mem_range_iff_mul_vec_eq a).1 p), ← mulVec_mulVec, (mem_range_iff_mul_vec_eq b).1 q]
  have A₀ := complex_transform_of_lie_endomorphism i₀
  obtain ⟨s₀, p₀, e₀⟩ := t₀.1.ge m₁
  have weighted_basis_element : a ∈ V := by rw [mem_range_iff_mul_vec_eq, ← e₀]; exact transform_preserves_fixed_vector A₀ ((coeff_add_2.1 _).1 p₀).1
  have h_mem_1524 : ∀ b ∈ V ⊓ exists_bounded_integer_kernel_generators D.L a, ν.κ ∘ b ∈ h_arg_5356 := fun b q => z₁ _ ((mem_range_iff_mul_vec_eq b).1 q.1) ((map_ad_mul_vec_2 _ _).symm.trans (com_109.2 q.2))
  obtain ⟨β, evr_100, hβ⟩ := exists_approx_of_decomposition_invariant (sV a weighted_basis_element) fun x p q => by
    have i := complex_transform_inv A₀
    have j : g₀⁻¹ *ᵥ (ν.κ ∘ a) = s₀ := by rw [← e₀, mulVecLin_apply, mulVec_mulVec, (small_range_measure_transfer A₀.1).2, one_mulVec]
    have u : ∀ x ∈ V, (ad D.L ℂ s₀ * π.map ν.κ) *ᵥ g₀⁻¹ *ᵥ (ν.κ ∘ x) = g₀⁻¹ *ᵥ (ν.κ ∘ (ad D.L ℚ_[l] a *ᵥ x)) := fun x p => by
      rw [← mulVec_mulVec, transform_preserves_fixed_vector i ((mem_range_iff_mul_vec_eq x).1 p), map_ad_mul_vec_2, map_ad_mul_vec_of_fixed i ((mem_range_iff_mul_vec_eq a).1 weighted_basis_element) ((mem_range_iff_mul_vec_eq x).1 p), j]
    have := mul_vec_eq_zero_of_square (coeff_add_2.2 s₀ p₀) (x := g₀⁻¹ *ᵥ (ν.κ ∘ x)) (by rw [u x p, u (ad D.L ℚ_[l] a *ᵥ x) (sV a weighted_basis_element x p), com_109.2 q, mulVec_zero])
    exact com_109.1 (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 i.1).ne_zero ((u x p).symm.trans this))
  obtain ⟨x₀, homogeneous_relation_matrix, ex⟩ : a ∈ (Submodule.span ℚ_[l] {a | ∃ g, RationalMatrixFamilyBounds D.L (R.ϱ l g) a}).map π.mulVecLin := by
    letI := ν.κ.toAlgebra
    refine E7.mem_of_base_change_mem_span (B := ℂ) (adic_lift_le_of_generators (U := U) (fun b q => ?_) (weierstrass_invariants_and_torsion_mem.ge ⟨_, (mem_range_iff_mul_vec_eq a).1 weighted_basis_element⟩))
    rw [← triple_iterate_le_of_ack_bound (κ := ν.κ)]
    refine (Submodule.mem_comap (f := (π.map ν.κ).mulVecLin)).1 (comp_mem_of_mem_span _ ?_ (rk l b q))
    rintro _ ⟨o, p, u, g, c, ⟨ρ, f, mk⟩, lm, h_loc_2805, rfl⟩
    obtain ⟨z, hz⟩ := sc o p
    rw [Submodule.mem_comap, mulVecLin_apply, map_padic_mul_vec, B.complex_linear_map_eq_complexification, mulVec_mulVec, hz, smul_mulVec, ← map_padic_mul_vec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨c, Submodule.subset_span ⟨⟨ρ, mem_stabilizer_iff_1.2 f⟩,
      padic_limit_eq_of_congruent (R := R) (σ := ⟨ρ, mem_stabilizer_iff_1.2 f⟩) mk lm ▸ h_loc_2805⟩, rfl⟩, rfl⟩)
  refine ⟨l, Fact.out, mul_mem_both, fun G₀ reindex_sigma_of_admissible => ?_⟩
  have := tendsto_inv_pow_at_top_zero (l := l)
  obtain ⟨s, ms, δ, d0, hs⟩ := ap _ D.L l ⟨_, D.mem⟩ _ (R.ϱ l) G₀ (B.mem_level_three_of_related R l) reindex_sigma_of_admissible x₀ homogeneous_relation_matrix (‖(l : ℚ_[l])‖ ^ 3 / (β ^ 4 * (‖π‖ + 1))) (by positivity)
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := ((aeval_map_subring (l := l) 1 d0).and (eventually_ge_atTop 2)).exists
  refine ⟨j, s, ms, fun p v σ E x w 𝔱 δ₀ M sum_mul_map_sub_sum cn h lv matrix_directional_derivative => ?_⟩
  obtain ⟨W, -, twm_100, -, invariant_period_coefficient, h_le_6298⟩ := exists_column_choice_for_det_product transcendence_basis_specialization_step st adjoin_image_eq_top_of_base_change R G bifiltration_and_deriv_compatibility_of_over F sum_mul_map_sub_sum h (fun q : l = p => (Fact.out : l.Prime).ne_one ((Nat.coprime_self l).1
    (Nat.Coprime.coprime_dvd_left ((dvd_pow_self l (by omega)).trans matrix_directional_derivative) (q ▸ lv.2.2)))) ν.κ
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, ca', -⟩ := sl D U y _ 𝔱 _ z f d G.eventually_common_zero_condition.1.1 F T le
  obtain ⟨a', c, h_loc_2805, c0, h_arg_3015⟩ := hs _ (B.mem_level_three_of_related R l σ) fun i i' => ((B.period_growth_iff_inv_mul_mem.2 cn l i i').trans (padic_norm_le_of_pow_dvd dvd_rfl)).trans (by linarith)
  obtain ⟨g, g1, g2⟩ := h_arg_4431 _ D.L l ⟨_, D.mem⟩ V β a weighted_basis_element _ (coordinate_condition_comp a') sV evr_100 nonarchimedean_sum_le_one_mul (fun b q b' q' => com_109.1 (by
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := t₀.1.ge (h_mem_1524 b q)
    obtain ⟨u', triple_sub_one_mul_eq_zero, u4⟩ := t₀.1.ge (h_mem_1524 b' q')
    refine (map_ad_mul_vec_2 (κ := ν.κ) _ _).trans ?_
    rw [← mem_subfield_of_algebraic_sequence, ← u4]
    exact (map_ad_mul_vec_of_fixed A₀ ((coeff_add_2.1 _).1 u1).1 ((coeff_add_2.1 _).1 triple_sub_one_mul_eq_zero).1).symm.trans (by rw [((coeff_add_2.1 _).1 triple_sub_one_mul_eq_zero).2 _ u1, mulVec_zero]))) hβ (by
    rw [← ex, mulVecLin_apply, ← mulVec_sub]
    rw [lt_div_iff₀ (by positivity)] at h_arg_3015
    nlinarith [mul_le_mul_of_nonneg_left (A.padic_norm_mul_vec_le π (a' - x₀)) (by positivity : 0 ≤ β ^ 4), mul_nonneg (norm_nonneg (a' - x₀))
      (by positivity : 0 ≤ β ^ 4)])
  have exists_uniform_exponent_for_matrix_coefficients := fun g (g1 : padic_matrix_condition D.L V g) => paired_bounds_of_ad_mem (κ := ν.κ) g1 fun b q => show Commute (ν.κ.mapMatrix _) _ from
    map_matrix_ad ν.κ b ▸ cont_diff_at_smul_fderiv_apply.2.2.1 _ ((mem_range_iff_mul_vec_eq b).1 q)
  obtain ⟨x1, deformed_anticommutator⟩ := h_le_6298 M lv
  have coefficient_hom := small_range_measure_transfer twm_100.1.1.1
  rw [← B.complex_linear_map_eq_complexification ν.κ]
  refine ⟨complex_transform_inv x1.padic_series_coeff, τ, mem_stabilizer_iff_1.2 fun b q => let ⟨c, u⟩ := norm_le_of_mul_right_le b (transfer_of_algebraic_independent_images q); u ▸ bounded_polynomial_projection c, _, mul_mem (mul_mem (x1.split_frame_polynomial_bound mul_le_small_rpow twm_100 (norm_sub_rev W _ ▸
    deformed_anticommutator ((pow_dvd_pow _ deriv_eq_sub_base_value).trans matrix_directional_derivative))) ((exists_uniform_exponent_for_matrix_coefficients g g1).split_frame_polynomial_bound mul_le_small_rpow (exists_uniform_exponent_for_matrix_coefficients 1 A.padic_matrix_one) (A.padic_norm_sub_one_le g1))) i₀, ?_⟩
  convert paired_bounds_of_padic_decomposition bounded_polynomial_projection coeff_add_2 ca' A₀ t₀ (twm_100.exi_104.mul (exists_uniform_exponent_for_matrix_coefficients g g1)) (adic_lift_le_of_generators fun b q => ?_) using 1
  · rw [← map_weighted_eval_sum_iff x1.1.1.1, mul_one, inv_one, mul_one, ← mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      (small_range_measure_transfer x1.1.1.1).2, one_mul]
  obtain ⟨a'', rfl⟩ : ∃ b, a' = W *ᵥ b := ⟨W⁻¹ *ᵥ a', by rw [mulVec_mulVec, coefficient_hom.1, one_mulVec]⟩
  have u1 : a'' ∈ translated_coordinate_estimate l 𝔱 := (kernel_generators_eq T).le (mem_fixed_kernel_iff.2 (by
    have := ad_eq_zero_of_fixed h_loc_2805 (invariant_period_coefficient _ ((T.ker _).1.2 (ad_mul_vec_self_1 _)))
    rw [ad_smul_of_comm_ring, smul_mulVec, smul_eq_zero_iff_right c0, ← SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion twm_100.1.1.2] at this
    rw [ad_mul_vec_eq_neg_swap, eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 twm_100.1.1.1).ne_zero this, neg_zero]))
  have mem_subfield_of_algebraic_sequence : ∀ b, ν.κ ∘ (π *ᵥ W *ᵥ b) = W.map ν.κ *ᵥ π.map ν.κ *ᵥ (ν.κ ∘ b) := fun b => by
    rw [map_padic_mul_vec, map_padic_mul_vec, mulVec_mulVec, mulVec_mulVec, twm_100.padic_series_coeff.2.1]
  have triple_sub_one_mul_eq_zero := fun b (q : b ∈ translated_coordinate_estimate l 𝔱) => (ca'.1 _).1 ⟨_, comp_mem_extended_subspace (κ := ν.κ) q, rfl⟩
  obtain ⟨c', i, j'⟩ := g2.ge ⟨coordinate_condition_comp (W *ᵥ coordinate_lift_mul_vec b), com_109.1 ((map_ad_mul_vec_2 (κ := ν.κ) _ _).trans (by
    rw [mem_subfield_of_algebraic_sequence, mem_subfield_of_algebraic_sequence]
    exact (map_ad_mul_vec_of_fixed twm_100.padic_series_coeff (triple_sub_one_mul_eq_zero _ u1).1 (triple_sub_one_mul_eq_zero _ (coordinate_lift_mem_extension q)).1).symm.trans ((congrArg _ ((triple_sub_one_mul_eq_zero _ (coordinate_lift_mem_extension q)).2 _ ⟨_, comp_mem_extended_subspace u1, rfl⟩)).trans
      (mulVec_zero _))))⟩
  refine ⟨_, h_mem_1524 c' i, ?_⟩
  rw [mulVecLin_apply, ← map_padic_mul_vec, ← mulVec_mulVec, show g *ᵥ c' = _ from j', map_padic_mul_vec, mem_subfield_of_algebraic_sequence, mulVec_mulVec, map_weighted_eval_sum_iff twm_100.1.1.1, (small_range_measure_transfer twm_100.padic_series_coeff.1).2,
    one_mulVec, triple_iterate_le_of_ack_bound]

theorem even_theta_relation_estimate (exists_ring_maps_with_nilpotent_images : analytic_matrix_condition_17 → finite_place_valuation_condition) (ap : polynomial_coefficient_condition_5) (h_arg_4431 : number_field_valuation_condition_11) (mul_le_small_rpow : number_field_prime_condition) (differentiable_at_jacobian_det : theta_uniformization_of_tensor_stabilizers) (wf : AdmissibleHeightParameters) (transcendence_basis_specialization_step : frobenius_intertwining_matrix_criterion) (adjoin_image_eq_top_of_base_change : product_locus_dimension_bound_1) (st : algebraic_ratio_approximation) (ta : root_coroot_compatibility_3) (sl : tagged_matrix_inverse_separation_condition)
    (S : DerivationEmbeddingInvariance) : subgroup_polynomial_list_bounds_of_valuations S := by
  refine fun ch rk ty D => ⟨0, fun k y R U t B₀ integrable_fderiv_smul G e K G₀ F fd reindex_sigma_of_admissible => ?_⟩
  by_cases h : ∃ p, ∃ v : Pad_200 p, ∃ E x w 𝔱 δ₀, frobenius_family_compatibility (S.C D) y U t v E x w 𝔱 δ₀
  swap
  · exact ⟨1, 1, one_mem _, one_pos, fun p v _ E x w 𝔱 δ₀ _ _ _ q => (h ⟨p, v, E, x, w, 𝔱, δ₀, q⟩).elim⟩
  obtain ⟨_, _, _, _, _, 𝔱, _, h⟩ := h
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, coeff_add_2, -, -, upper_half_plane_twist, sF⟩ := sl D U y e 𝔱 _ z f d G.eventually_common_zero_condition.1.1 F T le
  have cont_diff_at_smul_fderiv_apply := ((st D U y G.eventually_common_zero_condition.1.1).2.2 e F).1
  obtain ⟨⟨Ω, -, def_101, local_orbit_comparison⟩, -⟩ := (wf D.n).choose_spec D.L e _ (killing_det_ne_zero D.mem) cont_diff_at_smul_fderiv_apply coeff_add_2
  haveI := (exists_bounded_conjugate_fields T).1
  have key : ∀ r > 0, ∃ P > 0, P.Coprime r ∧ ∀ G₀ : Subgroup (BoundedAnalyticChart k), G₀.index ≠ 0 → ∃ N j, N ∣ P ^ j ∧ ∃ s ∈ G₀,
      ∀ ω ∈ Ω, chart_arithmetic_condition R U t e K (exists_unique_adic_variable_lift e 𝔱) N s ω := by
    clear local_orbit_comparison
    induction Ω using Finset.cons_induction with
    | empty => exact fun r _ => ⟨1, one_pos, by simp, fun G₀ _ => ⟨1, 0, dvd_rfl, 1, one_mem _, by simp⟩⟩
    | cons ω Ω _ ih =>
      intro r tendsto_inv_pow_at_top_zero
      obtain ⟨l, lp, mul_mem_both, a⟩ := tendsto_of_flat_valuation_transfer (R := R) (exists_ring_maps_with_nilpotent_images ch) ap h_arg_4431 mul_le_small_rpow transcendence_basis_specialization_step adjoin_image_eq_top_of_base_change st ta sl (rk D y k U integrable_fderiv_smul G.eventually_common_zero_condition.1) G (ty D U y G.eventually_common_zero_condition.1).1 F coeff_add_2 (def_101 (Finset.mem_cons_self _ _))
        inferInstance (le_sup_right : K ≤ _ ⊔ K) (fun i j => le_sup_left (b := K) (upper_half_plane_twist i j)) (fun ν m i => le_sup_left (b := K) (sF ν m i)) tendsto_inv_pow_at_top_zero
      obtain ⟨P, P0, cp, b⟩ := ih (fun _ m => def_101 (Finset.mem_cons_of_mem m)) (r * l) (Nat.mul_pos tendsto_inv_pow_at_top_zero lp.pos)
      have entry_condition := Nat.mul_pos lp.pos P0
      refine ⟨l * P, entry_condition, (lp.coprime_iff_not_dvd.2 mul_mem_both).mul_left cp.coprime_mul_right_right, fun G₀ reindex_sigma_of_admissible => ?_⟩
      obtain ⟨j, g, scaled_observable_preserves_invariant_tensors, hg⟩ := a _ (Subgroup.index_inf_ne_zero reindex_sigma_of_admissible (B.congruence_index_ne_zero_and_le R entry_condition).1)
      obtain ⟨N, i, integral_exponent_matrix, s, ms, hs⟩ := b _ (Subgroup.index_inf_ne_zero reindex_sigma_of_admissible (B.congruence_index_ne_zero_and_le R (pow_pos lp.pos j)).1)
      obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((cp.coprime_mul_left_right.pow i j).coprime_dvd_left integral_exponent_matrix)
      have p1 := zpow_mem (pow_mem_of_dvd_pow scaled_observable_preserves_invariant_tensors.2 (Nat.pos_of_dvd_of_pos integral_exponent_matrix (pow_pos P0 i)) (integral_exponent_matrix.trans (pow_dvd_pow_of_dvd (dvd_mul_left P l) i))) u
      have p2 := zpow_mem (pow_mem_of_dvd_pow scaled_observable_preserves_invariant_tensors.2 (pow_pos lp.pos j) (pow_dvd_pow_of_dvd (dvd_mul_right l P) j)) v
      have projection_eq_of_bracket_eq_zero : g = (g ^ N) ^ u * (g ^ l ^ j) ^ v := by
        rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, mul_comm _ u, mul_comm _ v, e, zpow_one]
      refine ⟨l ^ j * N, j + i, pow_add (l * P) j i ▸ mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_right l P) j) (integral_exponent_matrix.trans
        (pow_dvd_pow_of_dvd (dvd_mul_left P l) i)), s * (g ^ N) ^ u, G₀.mul_mem ms.1 (zpow_mem (G₀.pow_mem scaled_observable_preserves_invariant_tensors.1 N) u), fun ω' m p v σ E x w 𝔱 δ₀ M q c h lv matrix_directional_derivative => ?_⟩
      generalize (g ^ N) ^ u = a₁ at *
      rcases Finset.mem_cons.1 m with rfl | m
      · refine hg p v σ E x w 𝔱 δ₀ M q ?_ h lv ((dvd_mul_right _ _).trans matrix_directional_derivative)
        rw [projection_eq_of_bracket_eq_zero]
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem p2) ((inferInstance : (B.K R _).Normal).conj_mem' _ ms.2 a₁)) (B.filtration_mono (dvd_mul_right _ _) c)
      · exact hs ω' m p v σ E x w 𝔱 δ₀ M q (by simpa [mul_assoc] using mul_mem p1 (B.filtration_mono (dvd_mul_left _ _) c)) h lv ((dvd_mul_left _ _).trans matrix_directional_derivative)
  obtain ⟨P, P0, -, a⟩ := key 1 one_pos
  obtain ⟨N, j, integral_exponent_matrix, s, ms, hs⟩ := a G₀ reindex_sigma_of_admissible
  exact ⟨N, s, ms, Nat.pos_of_dvd_of_pos integral_exponent_matrix (pow_pos P0 j), fun p v σ E x w h_arg_1795 δ₀ q n c h => fin differentiable_at_jacobian_det cont_diff_at_smul_fderiv_apply coeff_add_2 local_orbit_comparison fun ω m =>
    ⟨padic_series_coeff_one, hs ω m p v σ E x w h_arg_1795 δ₀ _ q (B.period_growth_iff_inv_mul_mem.1 c) h (arithmetic_family_of_base v.hp.1 h.1 n) (dvd_mul_left _ _)⟩⟩

end finite_scale_index.integral_polynomial_hypothesis.level_subgroup
