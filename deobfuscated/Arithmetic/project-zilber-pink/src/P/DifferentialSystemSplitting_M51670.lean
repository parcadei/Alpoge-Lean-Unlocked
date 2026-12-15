import P.TrdegOfIndependentCoordinatePolynomial_M85434
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix Complex SiegelGeometry Filter Topology
open SiegelGeometry.holds_for_admissible_forms (integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100 Inv_100 germ_derivation_polynomial is_term_add etale_solution_span_pow real_span_of_lattice DomainScaleBound conjugate_germ_representation aeval_preserves_congruence IsFractionFieldImage GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def coordinate_subspace_2 (B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) : Sub r := Submodule.span ℚ {S | ∃ b ∈ B, ∃ b' ∈ B, S = bilinear_operation_bound b b'}
def tensor_power_pairing (R : Type) [Field R] : is_admissible_matrix.is_projective_tensor_power g r R →ₗ[R] is_admissible_matrix.is_projective_tensor_power g r R →ₗ[R] IteratedIdealBounds r R := LinearMap.mk₂ R bilinear_operation_bound
  (fun _ _ _ => by simp only [bilinear_operation_bound, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun _ _ _ => by simp [bilinear_operation_bound, smul_sub]) (fun _ _ _ => by simp only [bilinear_operation_bound, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  fun _ _ _ => by simp [bilinear_operation_bound, smul_sub]
theorem bilinear_operation_smul_left (c : ℚ) (p q : is_admissible_matrix.is_projective_tensor_power g r ℚ) : bilinear_operation_bound (c • p) q = c • bilinear_operation_bound p q := by simp [bilinear_operation_bound, smul_sub]
theorem bilinear_bound_smul_right (c : ℚ) (p q : is_admissible_matrix.is_projective_tensor_power g r ℚ) : bilinear_operation_bound p (c • q) = c • bilinear_operation_bound p q := by simp [bilinear_operation_bound, smul_sub]
theorem bilinear_bound_zero (p : is_admissible_matrix.is_projective_tensor_power g r ℚ) : bilinear_operation_bound p 0 = 0 := by simp [bilinear_operation_bound]
theorem rational_matrix_size_bound.eq {m n : Type} {P a b : ℕ} {A B : Matrix m n ℚ} (h : rational_matrix_size_bound (P ^ a) A) (hP : 2 ≤ P) (k : a ≤ b) (e : B = A) :
    rational_matrix_size_bound (P ^ b) B := e ▸ h.up (Nat.pow_le_pow_right (by omega) k)
theorem map_mem_of_bounded_matrix_test {m n W : Type} [AddCommGroup W] [Module ℚ W] {U : Submodule ℚ (Matrix m n ℚ)} {N : ℕ} (h : finite_index_span_condition U N)
    (f : Matrix m n ℚ →ₗ[ℚ] W) (K : Submodule ℚ W) (k : ∀ A ∈ U, rational_matrix_size_bound N A → f A ∈ K) : ∀ A ∈ U, f A ∈ K := fun _ hA =>
  (Submodule.span_le (p := K.comap f)).2 (by rintro A ⟨a, b⟩; exact k A a b) (h hA)
theorem DifferentialGeneratingSystem.differential_system_matrix_bound (F : DifferentialGeneratingSystem) {𝔨 : Lie g} {B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)} (exi_200 : IndicatorDecomposition 𝔨 B (coordinate_subspace_2 B)) {V : is_admissible_matrix.is_projective_tensor_power g r ℚ}
    {N P : ℕ} (is_compatible_lie_extension : 0 < N) (hP : 2 ≤ P) (hn : Fintype.card (power_series_order_ideal g) ≤ P) (hN : 2 * N * N ≤ P) (hV : rational_matrix_size_bound (P ^ 1) V)
    (s1 : finite_index_span_condition 𝔨.toSubmodule N) (s2 : finite_index_span_condition B N) {𝔫 : Lie (g + r)}
    (c : SiegelGeometry.RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 ((N : ℚ)⁻¹ • V) 0) (is_admissible_matrix.mk false 𝔨 B (coordinate_subspace_2 B)) 𝔫) : finite_index_span_condition 𝔫.toSubmodule (P ^ 10) := by
  obtain ⟨-, d, exists_preimage_of_mem_degree_zero, -⟩ := F.symmetric_shear_conjugation ((N : ℚ)⁻¹ • V) (c := 0) isSymm_zero
  generalize rel_index_bound_and_finite_cover 1 ((N : ℚ)⁻¹ • V) 0 = α at c d exists_preimage_of_mem_degree_zero
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℚ (upper_half_plane_relation g ℚ × is_admissible_matrix.is_projective_tensor_power g r ℚ × IteratedIdealBounds r ℚ), ∀ a v S, (a, v, S) ∈ K ↔
      α * bounded_aeval_of_common_denominator 0 a v S * α⁻¹ ∈ Submodule.span ℚ {A | A ∈ 𝔫.toSubmodule ∧ rational_matrix_size_bound (P ^ 10) A} :=
    ⟨Submodule.comap (LinearMap.mulRight ℚ α⁻¹ ∘ₗ LinearMap.mulLeft ℚ α ∘ₗ F.assemble_block_linear_map g r) _, fun _ _ _ => Submodule.mem_comap⟩
  have exists_symplectic_action_with_shift : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'
  have h2 : 2 * N ≤ P := (Nat.le_mul_of_pos_right _ is_compatible_lie_extension).trans hN
  have h1 : N ≤ P ^ 1 := by rw [pow_one]; omega
  have eval_sum_smul_basis : ∀ (t : ℚ) a (v : is_admissible_matrix.is_projective_tensor_power g r ℚ) S, t • bounded_aeval_of_common_denominator 0 a v S = bounded_aeval_of_common_denominator 0 (t • a) (t • v) (t • S) := fun t a v S =>
    ((F.assemble_block_linear_map g r).map_smul t (a, v, S)).symm
  have gen : ∀ a ∈ 𝔨, ∀ v ∈ B, ∀ S ∈ coordinate_subspace_2 B, ∀ t : ℚ, t ≠ 0 → rational_matrix_size_bound (P ^ 9) (t • a) →
      rational_matrix_size_bound (P ^ 9) (t • (v - a * ((N : ℚ)⁻¹ • V : is_admissible_matrix.is_projective_tensor_power g r ℚ) : is_admissible_matrix.is_projective_tensor_power g r ℚ)) → rational_matrix_size_bound (P ^ 9) (t • (S + bilinear_operation_bound ((N : ℚ)⁻¹ • V) v -
        (2 : ℚ)⁻¹ • bilinear_operation_bound ((N : ℚ)⁻¹ • V) (a * ((N : ℚ)⁻¹ • V : is_admissible_matrix.is_projective_tensor_power g r ℚ)))) → (a, v, S) ∈ K :=
    fun a ha v wed_100 S hS t t0 ist_101 ite_101 ite_102 => (hK _ _ _).2 ((Submodule.smul_mem_iff _ t0).1 (Submodule.subset_span
      ⟨𝔫.smul_mem t ((c _).1 ((F.mk_iff exi_200 _).2 ⟨a, ha, v, wed_100, S, hS, rfl⟩)),
        (rational_matrix_size_bound.bounded_aeval_of_common_denominator hP hn ist_101 ite_101 ite_102).eq hP (by omega) (by rw [exists_preimage_of_mem_degree_zero a v S (exi_200.1 a ha), eval_sum_smul_basis])⟩))
  have shifted_commutator_sandwich_eq_zero : ∀ a ∈ 𝔨, (a, 0, 0) ∈ K := map_mem_of_bounded_matrix_test s1 (LinearMap.inl ℚ _ _) K fun a ha i =>
    have i := i.up h1
    gen a ha 0 (zero_mem _) 0 (zero_mem _) (2 * N * N : ℕ) (by positivity) ((i.smul hN).eq hP (by omega) rfl)
      (((i.mul hn hV).smul h2).exi_106.eq hP (by omega) (by
        rw [Matrix.mul_smul]; match_scalars; field_simp))
      (((hV.eq hP (by omega) rfl).bilinear_operation_bound hP hn (i.mul hn hV)).exi_106.eq hP (by omega) (by
        rw [Matrix.mul_smul, bilinear_bound_zero, bilinear_operation_smul_left, bilinear_bound_smul_right]; match_scalars; field_simp))
  have mul_106 : ∀ v ∈ B, (0, v, 0) ∈ K := map_mem_of_bounded_matrix_test s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) K fun v wed_100 i =>
    have i := i.up h1
    gen 0 (zero_mem _) v wed_100 0 (zero_mem _) N exists_symplectic_action_with_shift (by rw [smul_zero]; exact matrix_condition_zero)
      ((i.smul (c := N) (by omega)).eq hP (by omega) (by rw [Matrix.zero_mul, sub_zero]))
      ((hV.bilinear_operation_bound hP hn i).eq hP (by omega) (by rw [Matrix.zero_mul, bilinear_bound_zero, bilinear_operation_smul_left]; match_scalars; field_simp))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ S ∈ coordinate_subspace_2 B, (0, 0, S) ∈ K := fun S hS =>
    (Submodule.span_le (p := K.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _))).2 (by
      rintro _ ⟨b, hb, b', hb', rfl⟩
      exact map_mem_of_bounded_matrix_test s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ (tensor_power_pairing ℚ).flip b') K (fun b hb i =>
        map_mem_of_bounded_matrix_test s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ tensor_power_pairing ℚ b) K (fun b' hb' i' =>
          gen 0 (zero_mem _) 0 (zero_mem _) (bilinear_operation_bound b b') (Submodule.subset_span ⟨b, hb, b', hb', rfl⟩) 1 one_ne_zero
            (by rw [smul_zero]; exact matrix_condition_zero) (by rw [Matrix.zero_mul, sub_zero, smul_zero]; exact matrix_condition_zero)
            (((i.up h1).bilinear_operation_bound hP hn (i'.up h1)).eq hP (by omega) (by rw [Matrix.zero_mul, bilinear_bound_zero]; simp))) b' hb') b hb) hS
  intro A hA
  obtain ⟨a, ha, v, wed_100, S, hS, e⟩ := (F.mk_iff exi_200 _).1 ((local_matrix_data_inv d c A).1 hA)
  have k := add_mem (add_mem (shifted_commutator_sandwich_eq_zero a ha) (mul_106 v wed_100)) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection S hS)
  simp only [Prod.mk_add_mk, add_zero, zero_add] at k
  rw [hK, ← e, nonsing_inv_nonsing_inv _ d, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ d, one_mul, mul_assoc,
    mul_nonsing_inv _ d, mul_one] at k
  exact k

theorem DifferentialGeneratingSystem.differential_system_splitting (F : DifferentialGeneratingSystem) (exists_affine_fourth_power_repr : exponential_coordinate_list) (analytic_compatibility : analytic_continuation_condition_5) {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) {𝔲 : Sub r} (u : OrthogonalMatrixSplitting 𝔲) {𝔨 : Lie g}
    {B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)} (exi_200 : IndicatorDecomposition 𝔨 B (coordinate_subspace_2 B)) {ε : upper_half_plane_relation g ℝ} (e2 : εᵀ * J (Fin g) ℝ = J (Fin g) ℝ * ε)
    (shifted_commutator_sandwich_eq_zero : ∀ Y ∈ derivation_residue_set 𝔨, ε * Y = Y) (mul_106 : ∀ b ∈ extend_matrix_subspace ℝ B, ε * b = b) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ b ∈ B, bounded_aeval_of_common_denominator 0 0 b 0 ∈ witt_lie_lift (valuation_subspace_2 r) T)
    (jacobian_matrix_identity : ε * complex_of_rooted_direction_system (local_component_lifting T) ∈ derivation_residue_set 𝔨) (wed_100 : ε * elliptic_quotient_parameter T ∈ extend_matrix_subspace ℝ B) (tez_100 : SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔨 (local_component_lifting T) ⊆ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)) (local_component_lifting T))
    (twm_100 : ∃ τ' ∈ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔨 (local_component_lifting T), τ' ≠ local_component_lifting T) : lie_subspace_period_condition 𝔲 (is_admissible_matrix.mk false 𝔨 B (coordinate_subspace_2 B)) T := by
  have cm : ∀ Y, PlaceSpecialization Y → PlaceSpecialization (ε * Y) → Y * ε = ε * Y := fun Y a b => by
    unfold PlaceSpecialization at a b
    rw [transpose_mul] at b
    linear_combination (norm := noncomm_ring) J_squared (Fin g) ℝ * (Y * ε - ε * Y) - J (Fin g) ℝ * a * ε
      + J (Fin g) ℝ * b - J (Fin g) ℝ * Yᵀ * e2
  have relation_idempotent_presentation := cm _ ((F.l1 g).1 (local_component_lifting T) h.2).2.1 (specialization_of_mem_residue exists_affine_fourth_power_repr exi_200.1 jacobian_matrix_identity)
  have scaled_product_le_scaled_sq : ∀ Y ∈ derivation_residue_set 𝔨, Y * ε = Y := fun Y hY =>
    (cm Y (specialization_of_mem_residue exists_affine_fourth_power_repr exi_200.1 hY) ((shifted_commutator_sandwich_eq_zero Y hY).symm ▸ specialization_of_mem_residue exists_affine_fourth_power_repr exi_200.1 hY)).trans (shifted_commutator_sandwich_eq_zero Y hY)
  have m := extend_matrix_subspace_mul (K := ℝ) (U := 𝔨.toSubmodule) exi_200.2.2.1
  have exists_spanning_field_generators : is_admissible_matrix.lie_subspace_compatible (is_admissible_matrix.mk false 𝔨 B (coordinate_subspace_2 B)) T := ((analytic_compatibility g r T h).2.1 _ _ _ exi_200).2.2 ⟨⟨h.2, exi_200.1, fun A hA => by
    convert commutator_mem_residue_space (fun _ a _ b => ad_mem_of_mem_derivation_residue a b) _ jacobian_matrix_identity _ (to_real_mem_lie hA) using 1
    linear_combination (norm := noncomm_ring) relation_idempotent_presentation * toR A - complex_of_rooted_direction_system (local_component_lifting T) * shifted_commutator_sandwich_eq_zero _ (to_real_mem_lie hA)
      + scaled_product_le_scaled_sq _ (to_real_mem_lie hA) * complex_of_rooted_direction_system (local_component_lifting T)⟩, fun b hb => ⟨by
    have := m _ jacobian_matrix_identity _ (map_mem_matrix_span hb)
    rwa [← relation_idempotent_presentation, Matrix.mul_assoc, mul_106 _ (map_mem_matrix_span hb)] at this, by
    have e := mul_106 _ (map_mem_matrix_span hb)
    have : bilinear_operation_bound (ε * elliptic_quotient_parameter T) (arithmetic_analytic_parametrization_base_change ℝ b) ∈ extend_matrix_subspace ℝ (coordinate_subspace_2 B) := map_scalar_extension_mem ((tensor_power_pairing ℝ).flip (arithmetic_analytic_parametrization_base_change ℝ b)) _ (fun b' hb' => by
      have := map_mem_matrix_span (K := ℝ) (U := coordinate_subspace_2 B) (Submodule.subset_span ⟨b', hb', b, hb, rfl⟩)
      rwa [bilinear_operation_bound, matrix_base_change_sub, matrix_condition_base_change_mul, matrix_condition_base_change_mul, matrix_condition_base_change_mul, matrix_condition_base_change_mul, base_change_symplectic_form] at this) _ wed_100
    rwa [bilinear_operation_bound, transpose_mul, Matrix.mul_assoc _ εᵀ, e2, Matrix.mul_assoc (elliptic_quotient_parameter T)ᵀ, Matrix.mul_assoc _ ε, e,
      ← Matrix.mul_assoc (elliptic_quotient_parameter T)ᵀ, ← Matrix.mul_assoc _ ε, Matrix.mul_assoc _ _ ε, ← e2, ← Matrix.mul_assoc _ εᵀ,
      ← transpose_mul, e] at this⟩, fun a ha => by
    have := m _ (to_real_mem_lie ha) _ wed_100
    rwa [← Matrix.mul_assoc, scaled_product_le_scaled_sq _ (to_real_mem_lie ha)] at this⟩
  refine ⟨exists_spanning_field_generators, fun x hx => ⟨hx.1, linear_map_mem_of_span le_sup_left (dual_derivation_basis_comap F exists_affine_fourth_power_repr g r T _ _ _ exi_200 exists_spanning_field_generators le_rfl ad_mul_vec_eq_inclusion_mul_ad_mul_projection tez_100 hx).2⟩, fun k => ?_⟩
  obtain ⟨τ', t1, t2⟩ := twm_100
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2, -⟩ := (F.ad_cube_apply_eq_ad_apply g r).2.1 τ' t1.1 (elliptic_quotient_parameter T) _ ((F.ad_cube_apply_eq_ad_apply g r).1 T h).2.1
  have := (((analytic_compatibility g r T h).2.2.1 _ exists_spanning_field_generators.2.1 (mem_normalizer_iff_commutator.2 fun A hA => by
    obtain ⟨a, ha, v, wed_100, S, hS, rfl⟩ := (F.mk_iff exi_200 _).1 hA
    refine (F.mk_iff exi_200 _).2 ⟨0, zero_mem _, -v, neg_mem wed_100, -((2 : ℚ) • S), neg_mem (Submodule.smul_mem _ _ hS), ?_⟩
    rw [quotient_curve_label, F.block_matrix_commutator _ _ _ _ _ _ zero_family_of_tendsto_at_top (exi_200.1 a ha)]
    simp [bilinear_operation_bound])).2.2.2 exists_spanning_field_generators).2.1.ge ⟨mixed_anticommutator_eq_scaled_delta, by rwa [((F.m1 g r).2.2.2 false _ _ _ exi_200).2.1, y2],
      by rw [h_le_4472, sub_self]; exact zero_mem _, by rw [distinguished_value_2, sub_self]; exact zero_mem _⟩
  have z : algebraic_descent_of_valuation_tests (transfer_invariant_valuation_predicate (field_range_le_of_ratios_generate τ' (elliptic_quotient_parameter T) (is_semisimple_ad_of_commuting T)) - transfer_invariant_valuation_predicate T) = 0 := map_scalar_extension_mem (U := (bounded_doubled_coordinates g 𝔲).toSubmodule) (principal_block_linear_map ℂ) ⊥ (fun A hA => by
    obtain ⟨S, -, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 A).1 hA
    change arithmetic_analytic_parametrization_base_change ℂ (algebraic_descent_of_valuation_tests (bounded_aeval_of_common_denominator 0 0 (0 : is_admissible_matrix.is_projective_tensor_power g r ℚ) S)) = 0
    rw [F.recover_common_denominator_parameter, matrix_base_change_zero]) _ (k this).2
  rw [valuation_descent_sub, F.projection_matrix_compatibility mixed_anticommutator_eq_scaled_delta, F.projection_matrix_compatibility h, y2, sub_eq_zero] at z
  exact t2 ((F.l1 g).2.1 t1.1 h.2 (Matrix.map_injective ofReal_injective z))

theorem valuation_bound_of_analytic_compatibility (F : DifferentialGeneratingSystem) (exists_affine_fourth_power_repr : exponential_coordinate_list) (analytic_compatibility : analytic_continuation_condition_5) : finite_family_number_field_valuation_condition := fun g r => by
  obtain ⟨c, hc⟩ := exists_power_bound_of_coeff ((Fintype.card (power_series_order_ideal g) + 2) ^ 10) (2 * 10)
  refine ⟨c, fun X 𝔲 u T h ⟨γ, N, hγ, hN, e, 𝔨, B, v₀, is_compatible_lie_extension, e1, e2, _, bv, sk, s1, s2, shifted_commutator_sandwich_eq_zero, mul_106, jacobian_matrix_identity, wed_100, tez_100, twm_100⟩ => ?_⟩
  have m := (F.arithmetic_action_invariant_transform h hγ).1
  have ii := F.inverse_arithmetic_action_apply h hγ
  generalize arithmeticAction_1 γ.1 T = T₁ at mul_106 jacobian_matrix_identity wed_100 tez_100 twm_100 m ii
  have exi_200 : IndicatorDecomposition 𝔨 B (coordinate_subspace_2 B) := ⟨sk, fun S hS => valuation_subspace_splitting S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (shifted_commutator_sandwich_eq_zero a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, exists_preimage_of_mem_degree_zero, adjoint_relation_of_local_coordinates⟩ := F.symmetric_shear_conjugation ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := adjoint_relation_of_local_coordinates T₁ m
  obtain ⟨𝔫, c1⟩ := exists_local_matrix_data d (is_admissible_matrix.mk false 𝔨 B (coordinate_subspace_2 B))
  obtain ⟨h_arg_8307, c2⟩ := exists_rational_local_matrix_data γ⁻¹ 𝔫
  have exists_symplectic_action_with_shift : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'
  have un : ∀ {κ : Type} (b : Matrix (power_series_order_ideal g) κ ℚ), exists_derivation_over_algebraic_extension e * b = N • b → ((N : ℝ)⁻¹ • arithmetic_analytic_parametrization_base_change ℝ (exists_derivation_over_algebraic_extension e)) * arithmetic_analytic_parametrization_base_change ℝ b - arithmetic_analytic_parametrization_base_change ℝ b = 0 :=
    fun b k => by
      rw [Matrix.smul_mul, ← matrix_condition_base_change_mul, k, ← Nat.cast_smul_eq_nsmul ℚ, matrix_base_change_smul, Rat.cast_natCast, smul_smul,
        inv_mul_cancel₀ exists_symplectic_action_with_shift, one_smul, sub_self]
  have mem_subfield_of_algebraic_sequence : ∀ b ∈ extend_matrix_subspace ℝ B, ((N : ℝ)⁻¹ • arithmetic_analytic_parametrization_base_change ℝ (exists_derivation_over_algebraic_extension e)) * b = b := fun b hb =>
    sub_eq_zero.1 (map_scalar_extension_mem (left_mul_linear_map _ - LinearMap.id) ⊥ (fun b hb => un b (mul_106 b hb).1) b hb)
  have i0 := F.differential_system_splitting exists_affine_fourth_power_repr analytic_compatibility t1 u exi_200 (ε := (N : ℝ)⁻¹ • arithmetic_analytic_parametrization_base_change ℝ (exists_derivation_over_algebraic_extension e)) (by
      have := congrArg (fun M => arithmetic_analytic_parametrization_base_change ℝ (exists_derivation_over_algebraic_extension M)) e2
      simp only [weighted_degree_sequence_condition.G.germ_value_mul, matrix_condition_base_change_mul, show exists_derivation_over_algebraic_extension (J (Fin g) ℤ) = J (Fin g) ℚ by
        ext (i | i) (j | j) <;> simp [exists_derivation_over_algebraic_extension, J, one_apply], base_change_symplectic_form] at this
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this)
    (fun Y hY => sub_eq_zero.1 (linear_map_mem_of_real_span (left_mul_linear_map _ - LinearMap.id) ⊥ (fun b hb => un b (shifted_commutator_sandwich_eq_zero b hb).1) Y hY)) mem_subfield_of_algebraic_sequence
    (fun b hb => by
      rw [(F.linear_independence_eq g r _ p).2.2.1 _ _ t1, t2, exists_preimage_of_mem_degree_zero _ _ _ zero_family_of_tendsto_at_top]
      have := add_mem (mul_106 b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : is_admissible_matrix.bounded_doubled_coordinates g _ ≤ witt_lie_lift (valuation_subspace_2 r) T₁)
        (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
          ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
      rw [F.block_add_smul] at this
      generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
      simpa [show bilinear_operation_bound b₀ 0 = 0 by simp [bilinear_operation_bound]] using this)
    (by rw [matrix_submodule_bound_combined, smul_mul_assoc]; exact Submodule.smul_mem _ _ jacobian_matrix_identity) (by
      have k := Submodule.smul_mem _ (N : ℝ)⁻¹ wed_100
      have k' := sub_eq_zero.1 (un (exists_derivation_over_algebraic_extension e) (by
        rw [← weighted_degree_sequence_condition.G.germ_value_mul, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e))
      rw [← mem_subfield_of_algebraic_sequence _ k, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, show toR (exists_derivation_over_algebraic_extension e) = arithmetic_analytic_parametrization_base_change ℝ (exists_derivation_over_algebraic_extension e) from rfl, k',
        smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_sub] at k
      rw [integral_base_of_positive_level]
      convert k using 3
      ext; simp [exists_positive_trace_ratio]) (matrix_submodule_bound_combined ▸ tez_100) (matrix_submodule_bound_combined ▸ twm_100)
  have ist_101 := F.submodule_condition_transform (F.exists_coordinate_slice_degree_lt_three (admissible_inv hγ)) c2 (F.submodule_condition_transform p c1 i0)
  rw [t2, ← F.arithmetic_action_block_formula, ii] at ist_101
  have sp := F.differential_system_matrix_bound exi_200 (P := (Fintype.card (power_series_order_ideal g) + 2) * (N + 2) ^ 2) is_compatible_lie_extension (by nlinarith [Nat.zero_le (Fintype.card (power_series_order_ideal g) * (N + 2) ^ 2)])
    ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (by nlinarith [Nat.zero_le (Fintype.card (power_series_order_ideal g) * (N + 2) ^ 2)])
    (rational_matrix_size_bound.up (a := N ^ 2) ⟨v₀, derivative_bounds_iff_list.1 (by exact_mod_cast bv), rfl⟩
      (by nlinarith [Nat.zero_le (Fintype.card (power_series_order_ideal g) * (N + 2) ^ 2)])) s1 s2 c1
  refine ⟨h_arg_8307, ist_101.1, ist_101.2.1, ist_101.2.2, (F.trdeg_of_independent_coordinate_polynomials (admissible_inv hγ) c2).1 _ (vanishing_bound_le_of_approx ⟨1, laurent_series_compatible_one, sp.trans (Submodule.span_mono
    fun A ⟨a, Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ => ⟨a, Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype.trans (one_action_apply_2 A).symm⟩)⟩ (Nat.le_floor ?_))⟩
  rw [mul_pow, ← pow_mul]
  refine (Nat.cast_le.2 (hc N)).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) c

end is_admissible_matrix.galois_equivariant_correspondence_growth.G
