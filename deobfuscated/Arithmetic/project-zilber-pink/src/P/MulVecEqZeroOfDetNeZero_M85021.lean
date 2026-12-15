import P.PolynomialAtlasHypotheses_M88753
import P.ExistsUniformValuationBoundOfIsAlgebra_M78536
import P.TotalDegreeMulLeOfAddLe_M24563
set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.G
open Matrix Complex SiegelGeometry
open SiegelGeometry.number_field_prime_condition_16 (period_point_functional L rel_101 intertwining_condition integral_block_form block_matrix_data assemble_complex_blocks matrix_index_list_1 lie_word_functional_list prime_dvd_of_deriv_eq_zero_of_residue_eq_zero siegel_lattice_integrality com_124 prime_ideal_matrix_lift adjoint_orbit_functions conjugate_period_lattice_iff_local matrix_congruent_iff_map_eq approximate_translations_of_small_range galois_level_compatibility_iff WeightedIrreducibilityBounds has_normalized_inverse_data index_matrix analytic_index_matrix symplectic_form_chart)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : WittCoordinateLift (g + r)} {u : ℕ → upper_half_plane_relation (g + r) ℤ}

def mul_vec_eq_zero_of_det_ne_zero {R : Type} (A : upper_half_plane_relation (g + r) R) : lie_word_functional_list (power_series_order_ideal g) (Fin r) R := A.submatrix (spe_100 g r) (spe_100 g r)
theorem reindex_roundtrip {R : Type} (A : lie_word_functional_list (power_series_order_ideal g) (Fin r) R) : mul_vec_eq_zero_of_det_ne_zero (reindex (spe_100 g r) (spe_100 g r) A) = A := by ext; simp [mul_vec_eq_zero_of_det_ne_zero]
theorem block_projection_mul {R : Type} [CommRing R] (A B : upper_half_plane_relation (g + r) R) : mul_vec_eq_zero_of_det_ne_zero (A * B) = mul_vec_eq_zero_of_det_ne_zero A * mul_vec_eq_zero_of_det_ne_zero B :=
  (submatrix_mul_equiv _ _ _ _ _).symm
theorem projection_eq_of_decomposition {R : Type} (A : upper_half_plane_relation (g + r) R) : algebraic_descent_of_valuation_tests A = (mul_vec_eq_zero_of_det_ne_zero A).toBlocks₁₁ := by ext (i | i) (j | j) <;> rfl
theorem specialize_rename_inl_inl (i : Fin g) : spe_100 g r (.inl (.inl i)) = .inl (Fin.castAdd r i) := rfl
theorem rename_middle_index (i : Fin g) : spe_100 g r (.inl (.inr i)) = .inr (Fin.castAdd r i) := rfl
theorem rename_inr_inl (i : Fin r) : spe_100 g r (.inr (.inl i)) = .inl (Fin.natAdd g i) := rfl
theorem reindex_inr_inr (i : Fin r) : spe_100 g r (.inr (.inr i)) = .inr (Fin.natAdd g i) := rfl
theorem symplectic_matrix_block_restriction : mul_vec_eq_zero_of_det_ne_zero (J (Fin (g + r)) ℤ) = matrix_index_list_1 (Fin r) (J (Fin g) ℤ) := by
  ext ((i | i) | i | i) ((j | j) | j | j) <;> simp [mul_vec_eq_zero_of_det_ne_zero, J, matrix_index_list_1, specialize_rename_inl_inl, rename_middle_index, rename_inr_inl, reindex_inr_inr, one_apply, Fin.ext_iff] <;> omega
theorem congruent_map_iff {N : ℕ} {A B : upper_half_plane_relation (g + r) ℤ} : number_field_prime_condition_16.ConjugatePeriodLattice N (mul_vec_eq_zero_of_det_ne_zero A) (mul_vec_eq_zero_of_det_ne_zero B) ↔ congruent_at_prime N A B :=
  ⟨fun h i j => by simpa [mul_vec_eq_zero_of_det_ne_zero] using h ((spe_100 g r).symm i) ((spe_100 g r).symm j), fun h _ _ => h _ _⟩
theorem fixed_columns_iff_basis_fixed {A : upper_half_plane_relation (g + r) ℤ} :
    number_field_prime_condition_16.bounded_block_product_decomposition (mul_vec_eq_zero_of_det_ne_zero A) ↔ ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1 := by
  refine forall_congr' fun j => ⟨fun h => funext fun a => ?_, fun h => funext fun a => (congrFun h (spe_100 g r a)).trans ?_⟩
  · obtain ⟨a, rfl⟩ := (spe_100 g r).surjective a
    exact (congrFun h a).trans (by simp [← reindex_inr_inr, Pi.single_apply])
  · simp [← reindex_inr_inr, Pi.single_apply]
theorem complex_transform_eq_cast (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℝ) : complex_series_value τ y = period_point_functional τ (siegel_lattice_integrality y) := by
  unfold complex_series_value period_point_functional number_field_prime_condition_16.term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, number_field_prime_condition_16.int_family_apply, sub_eq_add_neg, neg_div, siegel_lattice_integrality]
theorem siegel_lattice_pairing (τ : WittCoordinateLift g) (x y : power_series_order_ideal g → ℝ) : weight_lt_of_boundary_bound τ x y = L (J (Fin g) ℤ) (siegel_lattice_integrality x) (period_point_functional τ) (siegel_lattice_integrality y) := by
  rw [weight_lt_of_boundary_bound, number_field_prime_condition_16.translation_operator_apply, complex_transform_eq_cast, number_field_prime_condition_16.exists_integral_adjoint_separator, ← number_field_prime_condition_16.transform_eq_complexification, number_field_prime_condition_16.matrix_action_on_siegel_lattice, number_field_prime_condition_16.map_symplectic_matrix_real]
  congr 2
  · simp [dotProduct, siegel_lattice_integrality]
  · ext; simp [siegel_lattice_integrality, add_comm]
abbrev approximate_orbit_set (T : WittCoordinateLift (g + r)) := rel_101 (J (Fin g) ℤ) (period_point_functional (local_component_lifting T)) (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T)) (is_semisimple_ad_of_commuting T)
abbrev coordinate_lift_compatibility (σ : ℂ ≃+* ℂ) (T T' : WittCoordinateLift (g + r)) (U : ℕ → lie_word_functional_list (power_series_order_ideal g) (Fin r) ℤ) : Prop :=
  intertwining_condition (J (Fin g) ℤ) σ (period_point_functional (local_component_lifting T)) (period_point_functional (local_component_lifting T')) (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T)) (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T')) (is_semisimple_ad_of_commuting T) (is_semisimple_ad_of_commuting T') U
theorem orbit_set_reindex (evr_100 : vector_submodule_of_matrix) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (y : power_series_order_ideal (g + r) → ℚ) : exists_bounded_rational_witness T y = approximate_orbit_set T fun a => (y (spe_100 g r a) : ℂ) := by
  obtain ⟨x, t, m, rfl⟩ : ∃ (x : power_series_order_ideal g → ℚ) (t m : Fin r → ℚ), y = Sum.elim x (Sum.elim t (-m)) ∘ (spe_100 g r).symm :=
    ⟨fun i => y (spe_100 g r (.inl i)), fun i => y (spe_100 g r (.inr (.inl i))), fun i => -y (spe_100 g r (.inr (.inr i))), by
      ext a; obtain ⟨a | a | a, rfl⟩ := (spe_100 g r).surjective a <;> simp⟩
  have e : (fun a => (((Sum.elim x (Sum.elim t (-m)) ∘ (spe_100 g r).symm) (spe_100 g r a) : ℚ) : ℂ)) =
      number_field_prime_condition_16.ratio_lt_one_of_pow_lt (siegel_lattice_integrality fun i => x i) (fun i => t i) (-fun i => (m i : ℂ)) := by ext (a | a | a) <;> simp [siegel_lattice_integrality]
  rw [((evr_100 g r).1 T hT).1, e, approximate_orbit_set, number_field_prime_condition_16.translated_locus_formula, siegel_lattice_pairing, show siegel_lattice_integrality (elliptic_quotient_parameter T *ᵥ fun j => (m j : ℝ)) = exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) *ᵥ fun i => (m i : ℂ) by
    ext; simp [siegel_lattice_integrality, exists_nonzero_twisted_power_sum, mulVec, dotProduct]]
theorem restricted_coordinate_identity (evr_100 : vector_submodule_of_matrix) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (y : power_series_order_ideal (g + r) → ℤ) (N : ℕ) :
    (exists_bounded_rational_witness T fun i => (y i : ℚ) / N) = approximate_orbit_set T ((N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (y ∘ spe_100 g r)) := by
  rw [orbit_set_reindex evr_100 hT]; congr 1; ext a; simp [number_field_prime_condition_16.int_family_apply, div_eq_inv_mul]
theorem matrix_mul_vec_reindex (A : upper_half_plane_relation (g + r) ℤ) (y : power_series_order_ideal (g + r) → ℤ) : (A *ᵥ y) ∘ spe_100 g r = mul_vec_eq_zero_of_det_ne_zero A *ᵥ (y ∘ spe_100 g r) := by
  rw [mul_vec_eq_zero_of_det_ne_zero, submatrix_mulVec_equiv]; congr 2; ext; simp
theorem rational_grid_scaling_identity (evr_100 : vector_submodule_of_matrix) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (hT' : T' ∈ theta_coordinate_value_pow_four_transform g r) {κ : ℂ} {N N' : ℕ} (a : 0 < N') (b : 2 * N ^ 2 ∣ N')
    {A : upper_half_plane_relation (g + r) ℤ} : (∀ y : power_series_order_ideal (g + r) → ℤ, σ (exists_bounded_rational_witness T fun i => (y i : ℚ) / N) = κ * exists_bounded_rational_witness T' fun i => ((A *ᵥ y) i : ℚ) / N) ↔
      ∀ y, (N : ℂ) • y ∈ adjoint_orbit_functions _ → σ (approximate_orbit_set T y) = κ * approximate_orbit_set T' (com_124 (mul_vec_eq_zero_of_det_ne_zero A) *ᵥ y) := by
  have h0 : (N : ℂ) ≠ 0 := by rw [Nat.cast_ne_zero]; rintro rfl; simp at b; omega
  simp only [restricted_coordinate_identity evr_100 hT, restricted_coordinate_identity evr_100 hT', matrix_mul_vec_reindex, ← number_field_prime_condition_16.complexify_matrix_mul_vec_eq, ← mulVec_smul]
  refine ⟨fun h y ⟨m, hm⟩ => ?_, fun h y => h _ (by rw [smul_inv_smul₀ h0]; exact number_field_prime_condition_16.integer_frequency_mem _)⟩
  have := h (m ∘ (spe_100 g r).symm)
  rwa [show (m ∘ (spe_100 g r).symm) ∘ spe_100 g r = m by ext; simp, hm, inv_smul_smul₀ h0] at this
theorem scaled_symplectic_block_identity {N : ℕ} {A : upper_half_plane_relation (g + r) ℤ} {k : ℤ} : congruent_at_prime N (Aᵀ * J (Fin (g + r)) ℤ * A) (k • J (Fin (g + r)) ℤ) ↔
    number_field_prime_condition_16.ConjugatePeriodLattice N ((mul_vec_eq_zero_of_det_ne_zero A)ᵀ * matrix_index_list_1 (Fin r) (J (Fin g) ℤ) * mul_vec_eq_zero_of_det_ne_zero A) (k • matrix_index_list_1 (Fin r) (J (Fin g) ℤ)) := by
  rw [← congruent_map_iff, block_projection_mul, block_projection_mul, ← symplectic_matrix_block_restriction]; rfl
theorem uniformized_map_torsion (evr_100 : vector_submodule_of_matrix) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (hT' : T' ∈ theta_coordinate_value_pow_four_transform g r) (cyclotomic_exponents_compatible : ∀ N N', 0 < N' → N ∣ N' → congruent_at_prime N (u N) (u N'))
    (row : ∀ N j, u N (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
      congruent_at_prime N ((u N)ᵀ * J (Fin (g + r)) ℤ * u N) (k • J (Fin (g + r)) ℤ))
    (val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : power_series_order_ideal (g + r) → ℤ,
      σ (exists_bounded_rational_witness T fun i => (y i : ℚ) / N) = κ * exists_bounded_rational_witness T' fun i => ((u N' *ᵥ y) i : ℚ) / N) : coordinate_lift_compatibility σ T T' fun N => mul_vec_eq_zero_of_det_ne_zero (u N) :=
  ⟨⟨fun N N' a b => congruent_map_iff.2 (cyclotomic_exponents_compatible N N' a b), fun N h => (mul N h).imp fun _ a => ⟨a.1, scaled_symplectic_block_identity.1 a.2⟩,
    val.imp fun _ h => ⟨h.1, fun N N' a b => (rational_grid_scaling_identity evr_100 hT hT' a b).1 (h.2 N N' a b)⟩⟩, fun N => fixed_columns_iff_basis_fixed.2 (row N)⟩
theorem homogeneous_relation_matrix (evr_100 : vector_submodule_of_matrix) (m : ConjugateLiftConditions σ T T' u) : coordinate_lift_compatibility σ T T' fun N => mul_vec_eq_zero_of_det_ne_zero (u N) := uniformized_map_torsion evr_100 m.src m.tgt m.cyclotomic_exponents_compatible m.row m.mul m.val
theorem conjugate_lift_conditions_of_matrix_data (l1 : coefficientNorm_1) (evr_100 : vector_submodule_of_matrix) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (hT' : T' ∈ theta_coordinate_value_pow_four_transform g r) (m : coordinate_lift_compatibility σ T T' fun N => mul_vec_eq_zero_of_det_ne_zero (u N)) :
    ConjugateLiftConditions σ T T' u := by
  obtain ⟨κ, V⟩ := m.am.val
  refine ⟨hT, hT', galois_level_compatibility_iff.2 ⟨hT.2, hT'.2, ?_⟩, fun N N' a b => congruent_map_iff.1 (m.am.cyclotomic_exponents_compatible N N' a b), fun N => fixed_columns_iff_basis_fixed.1 (m.row N),
    fun N h => (m.am.mul N h).imp fun _ a => ⟨a.1, scaled_symplectic_block_identity.2 a.2⟩, κ, V.1,
    fun N N' a b => (rational_grid_scaling_identity evr_100 hT hT' a b).2 (V.2 N N' a b)⟩
  simp only [projection_eq_of_decomposition]; exact (m.period_embedding_of_projective_criterion (approximate_translations_of_small_range l1 hT'.2) V).2.1
theorem reindex_block_matrix (l1 : coefficientNorm_1) (evr_100 : vector_submodule_of_matrix) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (hT' : T' ∈ theta_coordinate_value_pow_four_transform g r) {U : ℕ → lie_word_functional_list (power_series_order_ideal g) (Fin r) ℤ}
    (m : coordinate_lift_compatibility σ T T' U) : ConjugateLiftConditions σ T T' fun N => reindex (spe_100 g r) (spe_100 g r) (U N) :=
  conjugate_lift_conditions_of_matrix_data l1 evr_100 hT hT' (by simpa only [reindex_roundtrip] using m)
theorem matrix_group_data_comparison (M : ℕ) (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℝ) : exi_113 M τ y = number_field_prime_condition_16.theta_residue_value (J (Fin g) ℤ) (period_point_functional τ) M (siegel_lattice_integrality y) := by
  ext c
  rw [exi_113, siegel_lattice_pairing, number_field_prime_condition_16.theta_residue_value, show (siegel_lattice_integrality fun i => ((c i : ℕ) : ℝ) / M) = number_field_prime_condition_16.norm_kronecker_eq_mul M c by
    ext; simp [siegel_lattice_integrality, number_field_prime_condition_16.norm_kronecker_eq_mul, number_field_prime_condition_16.int_family_apply, div_eq_inv_mul]]
theorem projective_interpolant (h : analytic_continuation_hypothesis_1) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : number_field_prime_condition_16.ThetaSeparation (J (Fin g) ℤ) (period_point_functional τ) := by
  refine ⟨fun y hy => ?_, fun N hN y y' hy hy' p => ?_, fun N hN x h0 hx => ?_⟩
  · rw [hy.eq, ← matrix_group_data_comparison]; exact (h g 2 two_pos dvd_rfl τ hτ).1 _
  · rw [hy.eq, hy'.eq, ← matrix_group_data_comparison, ← matrix_group_data_comparison] at p
    obtain ⟨l, e⟩ := (h g _ (by omega) (Dvd.intro _ rfl) τ hτ).2.1 _ _ p
    refine ⟨_, number_field_prime_condition_16.integer_frequency_mem l, ?_⟩
    rw [hy'.eq, e]; ext i; apply Complex.ext <;> simp [siegel_lattice_integrality, number_field_prime_condition_16.int_family_apply, hy i]
  · obtain ⟨y, p⟩ := (h g _ (by omega) (Dvd.intro _ rfl) τ hτ).2.2.2 x h0 fun k P a b => hx k P a fun y hy => by
      rw [hy.eq, ← matrix_group_data_comparison]; exact b _
    exact ⟨_, number_field_prime_condition_16.siegel_lattice_integrality_bound y, matrix_group_data_comparison _ τ y ▸ p⟩
theorem represents_uniformized_map_base_change {a b : Type} (X : Matrix a b ℝ) : number_field_prime_condition_16.represents_uniformized_map (exists_nonzero_twisted_power_sum X) := fun _ _ => ofReal_im _

theorem exists_computable_theta_level (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) : padic_complex_absolute_value_hypothesis := by
  intro g γ
  obtain ⟨τ₀, h0⟩ := (l1 g).2.2.2
  have hs := SymplecticGroup.mem_iff'.1 γ.2
  obtain ⟨e, h1, h2⟩ := number_field_prime_condition_16.exists_characteristic_shift (approximate_translations_of_small_range l1 h0) hs
  refine ⟨e, fun h => h1 (number_field_prime_condition_16.eliminant_invariant_of_congruent l1 (N := 1) (Or.inl h)), fun τ hτ => ?_⟩
  obtain ⟨c, hc, h⟩ := number_field_prime_condition_16.exists_theta_multiplier (approximate_translations_of_small_range l1 hτ) (approximate_translations_of_small_range l1 (number_field_prime_condition_16.valuation_estimate_action exists_square_decomposition_of_quartic γ hτ).1) hs (number_field_prime_condition_16.valuation_estimate_action exists_square_decomposition_of_quartic γ hτ).2 h2
  refine ⟨c, hc, fun y => ?_⟩
  rw [complex_transform_eq_cast, number_field_prime_condition_16.to_real_int_matrix, ← number_field_prime_condition_16.matrix_action_on_siegel_lattice, number_field_prime_condition_16.transform_eq_complexification, h, siegel_lattice_pairing, show (siegel_lattice_integrality fun i => (e i : ℝ) / 2) = (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero e by
    ext; simp [siegel_lattice_integrality, number_field_prime_condition_16.int_family_apply, div_eq_inv_mul]]
theorem matrix_condition_of_span_reduction (l1 : coefficientNorm_1) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (hF : analytic_continuation_hypothesis_1) (evr_100 : vector_submodule_of_matrix) : matrix_submodule_condition_5 := by
  intro g r σ T τ' u₀ hT m L₀ hL
  have h := (galois_level_compatibility_iff.1 m).2.2
  obtain ⟨κ, V⟩ := h.val
  obtain ⟨v', s', B, C, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩ := number_field_prime_condition_16.ThetaTranslationData.lift ⟨⟨_, _, approximate_translations_of_small_range l1 m.src⟩, ⟨_, _, approximate_translations_of_small_range l1 m.tgt⟩, h, V,
    projective_interpolant hF m.src, projective_interpolant hF m.tgt⟩ (represents_uniformized_map_base_change (elliptic_quotient_parameter T)) (is_semisimple_ad_of_commuting T) hL
  obtain ⟨k, M⟩ := number_field_prime_condition_16.compatible_matrix_sequence h (approximate_translations_of_small_range l1 m.tgt) V.1 iterate_two_pow_le_ack (fun N hN => matrix_congruent_iff_map_eq.2 (by rw [iterate_ack_le_higher_ack N hN])) a7
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 τ' m.tgt (v'.map re) s' a2
  have e : exists_nonzero_twisted_power_sum (v'.map re) = v' := by ext i j; apply Complex.ext <;> simp [exists_nonzero_twisted_power_sum, a1 i j]
  refine ⟨_, _, reindex_block_matrix l1 evr_100 hT c1 (by rw [coordinate_lift_compatibility, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, e]; exact M), c2, fun N => by rw [projection_eq_of_decomposition, reindex_roundtrip]; rfl,
    fun j => funext fun a => ?_⟩
  obtain ⟨a | a | a, rfl⟩ := (spe_100 g r).surjective a <;> simp [← reindex_inr_inr, integral_block_form, block_matrix_data, a3, le_one_sub_inv_mul, Pi.single_apply, one_apply]
theorem graded_generators_of_bounded (l1 : coefficientNorm_1) (evr_100 : vector_submodule_of_matrix) (h : matrix_submodule_condition_5) : conjugate_lift_and_filtered_expansion := by
  intro g r M hM G σ hσ T hT
  obtain ⟨τ', u₀, m, k, e, hk⟩ := G σ _ hT.2
  have h2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨T', u, m', -, p, q⟩ := h g r σ T τ' u₀ hT m _ h2
  have X := homogeneous_relation_matrix evr_100 m'
  obtain ⟨k', hk', n, -⟩ := X.exists_extension_matrix_data symplectic_form_chart h2
  have z : σ (ex (1 / (2 * M ^ 2 : ℕ))) = ex ((1 : ℤ) / (2 * M ^ 2 : ℕ)) := by push_cast; exact hσ
  have e1 := matrix_congruent_iff_map_eq.1 (number_field_prime_condition_16.coefficient_bound_relation (g := g) (number_field_prime_condition_16.zmod_eq_of_exponential_eq h2 (a := k) (Eq.trans (by push_cast; exact hk.symm) z)))
  have e2 := number_field_prime_condition_16.zmod_eq_of_exponential_eq h2 (hk'.symm.trans z)
  have spe_100 : index_matrix (mul_vec_eq_zero_of_det_ne_zero (u (2 * M ^ 2))) = 0 := by
    ext i j; simpa [← reindex_inr_inr, Pi.single_apply, index_matrix, mul_vec_eq_zero_of_det_ne_zero] using congrFun (q j) (spe_100 g r (.inl i))
  have finite_prime_condition_of_max_valuation_diff : analytic_index_matrix (mul_vec_eq_zero_of_det_ne_zero (u (2 * M ^ 2))) = 0 := by
    ext i j; simpa [← reindex_inr_inr, Pi.single_apply, analytic_index_matrix, mul_vec_eq_zero_of_det_ne_zero] using congrFun (q j) (is_admissible_matrix.spe_100 g r (.inr (.inl i)))
  have integral_polynomial_hypothesis_of_aux_conditions : integral_block_form (J (Fin g) ℤ) (number_field_prime_condition_16.coefficient_bound_of_algebraic_independence g 1) (0 : is_projective_tensor_power g r ℤ) 1 0 = 1 := by simp [integral_block_form, block_matrix_data, number_field_prime_condition_16.singleton_weight_matrix_equals_diagonal]
  have c : number_field_prime_condition_16.ConjugatePeriodLattice (2 * M ^ 2) (mul_vec_eq_zero_of_det_ne_zero (u (2 * M ^ 2))) 1 := conjugate_period_lattice_iff_local.2 ((conjugate_period_lattice_iff_local.1 n).trans (by
    rw [← integral_polynomial_hypothesis_of_aux_conditions, spe_100, finite_prime_condition_of_max_valuation_diff, ← projection_eq_of_decomposition, p, e, ← number_field_prime_condition_16.coefficient_bound_of_algebraic_independence]
    simp only [integral_block_form, number_field_prime_condition_16.lie_representation_comparison, number_field_prime_condition_16.map_matrix_mul_2, number_field_prime_condition_16.map_neg_transpose_mul, eq_intCast, e1, e2]))
  obtain ⟨κ, hκ, V⟩ := X.am.val
  have f : ∀ y : power_series_order_ideal (g + r) → ℚ, (∀ a, ∃ n : ℤ, (n : ℚ) = M * y a) → σ (exists_bounded_rational_witness T y) = κ * exists_bounded_rational_witness T' y := fun y hy => by
    choose n hn using hy
    have hz : (M : ℂ) • (fun a => (y (is_admissible_matrix.spe_100 g r a) : ℂ)) ∈ adjoint_orbit_functions _ :=
      ⟨n ∘ is_admissible_matrix.spe_100 g r, funext fun a => show ((n _ : ℤ) : ℂ) = M * (y _ : ℂ) by exact_mod_cast hn _⟩
    rw [orbit_set_reindex evr_100 hT, orbit_set_reindex evr_100 m'.tgt, V M _ h2 dvd_rfl _ hz, number_field_prime_condition_16.witness_locus_matrix_action (approximate_translations_of_small_range l1 m'.pure.tgt) (X.row _)
      (integral_polynomial_hypothesis_of_aux_conditions ▸ number_field_prime_condition_16.block_matrix_height_condition _ _ _ _ _) c dvd_rfl hz, map_one, one_mulVec]
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨T', u, m', hT, m'.tgt, κ⁻¹, inv_ne_zero hκ, funext fun c => ?_⟩
  rw [Pi.smul_apply, co, co, f, smul_eq_mul, inv_mul_cancel_left₀ hκ]
  rintro (a | a) <;> refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · exact ⟨(c.2 (.inl i) : ℕ), by simp [mul_div_cancel₀ _ hM']⟩
  · exact ⟨0, by simp⟩
  · exact ⟨(c.2 (.inr i) : ℕ), by simp [mul_div_cancel₀ _ hM']⟩
  · obtain ⟨_ | p, c⟩ := c
    · exact ⟨0, by simp⟩
    · exact ⟨if j = p.1.1 ∨ j = p.1.2 then -M else 0, by simp⟩

end is_admissible_matrix.G
