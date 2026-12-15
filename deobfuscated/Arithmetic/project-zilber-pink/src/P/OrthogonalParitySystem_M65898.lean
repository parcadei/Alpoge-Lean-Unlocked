import P.TrdegOfIndependentCoordinatePolynomial_M09467
import P.DifferentialSystemSplitting_M51670
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry NumberField
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation bounded_period_condition witt_coordinate_bound_3 finite_family_number_field_valuation_condition number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2 ht DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization valuation_pair_condition_2 FiniteVariableFamily witt_lift_valuation_level_condition Gal_100 InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
open is_admissible_matrix.galois_equivariant_correspondence_growth.G (arithmetic_analytic_parametrization_base_change map_mem_matrix_span map_scalar_extension_mem matrix_condition_base_change_mul matrix_base_change_smul matrix_base_change_sub base_change_symplectic_form lie_of_predicate ad_mem_of_mem_derivation_residue coordinate_subspace_2 rational_matrix_size_bound lie_subspace_period_condition DifferentialGeneratingSystem left_mul_linear_map mem_theta_addition_law_iff matrix_condition_pow_zero)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

structure OrthogonalParitySystem (N : ℕ) (ε : upper_half_plane_relation g ℚ) (𝔨 : Lie g) (B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) (T : WittCoordinateLift (g + r)) : Prop where
  adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε
  exi_200 : IndicatorDecomposition 𝔨 B (coordinate_subspace_2 B)
  s1 : finite_index_span_condition 𝔨.toSubmodule N
  s2 : finite_index_span_condition B N
  shifted_commutator_sandwich_eq_zero : ∀ a ∈ 𝔨, ε * a = a
  mul_106 : ∀ b ∈ B, ε * b = b
  jacobian_matrix_identity : arithmetic_analytic_parametrization_base_change ℝ ε * complex_of_rooted_direction_system (local_component_lifting T) ∈ derivation_residue_set 𝔨
  wed_100 : arithmetic_analytic_parametrization_base_change ℝ ε * elliptic_quotient_parameter T ∈ extend_matrix_subspace ℝ B
  differential_system_splitting : lie_subspace_period_condition ⊥ (mk false 𝔨 B (coordinate_subspace_2 B)) T

theorem fixes_extended_matrix_subspace {m n : Type} [Fintype m] {U : Submodule ℚ (Matrix m n ℚ)} {ε : Matrix m m ℚ} (h : ∀ b ∈ U, ε * b = b) :
    ∀ Y ∈ extend_matrix_subspace ℝ U, arithmetic_analytic_parametrization_base_change ℝ ε * Y = Y := fun _ y => LinearMap.eqOn_span (f := left_mul_linear_map (arithmetic_analytic_parametrization_base_change ℝ ε)) (g := LinearMap.id) (by
  rintro _ ⟨b, hb, rfl⟩; exact (matrix_condition_base_change_mul ε b).symm.trans (congrArg (arithmetic_analytic_parametrization_base_change ℝ) (h b hb))) y
theorem exists_orthogonal_parity_idempotent (E : Ext) (F : DifferentialGeneratingSystem) {N : ℕ} {T : WittCoordinateLift (g + r)} (m : T ∈ theta_coordinate_value_pow_four_transform g r) (h : galois_equivariant_correspondence_growth.CutOutInWeight_1 N T) :
    ∃ β ε 𝔨 B, map_matrix_projector_formulas β ∧ polynomial_ideal_point_set_condition (2 * N * N) β ∧ WeightedIrreducibilityBounds (N ^ 2) ε ∧ ε * ε = ε ∧ ε ≠ 0 ∧ OrthogonalParitySystem N ε 𝔨 B (upper_half_plane_action β T) := by
  obtain ⟨e, 𝔨, B, v₀, is_compatible_lie_extension, e1, e2, be, -, sk, s1, s2, shifted_commutator_sandwich_eq_zero, mul_106, jacobian_matrix_identity, wed_100, tez_100, twm_100⟩ := h
  have exi_200 : IndicatorDecomposition 𝔨 B (coordinate_subspace_2 B) := ⟨sk, fun S hS => galois_equivariant_correspondence_growth.G.valuation_subspace_splitting S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (shifted_commutator_sandwich_eq_zero a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, exists_preimage_of_mem_degree_zero, adjoint_relation_of_local_coordinates⟩ := F.symmetric_shear_conjugation ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := adjoint_relation_of_local_coordinates T m
  have exists_symplectic_action_with_shift : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'
  have un : ∀ {κ : Type} (b : Matrix (power_series_order_ideal g) κ ℚ), exists_derivation_over_algebraic_extension e * b = N • b → ((N : ℚ)⁻¹ • exists_derivation_over_algebraic_extension e) * b = b := fun b k => by
    rw [Matrix.smul_mul, k, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ exists_symplectic_action_with_shift]
  have eval_product_coeff_relation : ((N : ℚ)⁻¹ • exists_derivation_over_algebraic_extension e) * ((N : ℚ)⁻¹ • exists_derivation_over_algebraic_extension e) = (N : ℚ)⁻¹ • exists_derivation_over_algebraic_extension e := by
    rw [Matrix.mul_smul, un (exists_derivation_over_algebraic_extension e) (by rw [← scaled_corrections_mem_valuation_subring.germ_value_mul, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e)]
  have ad : ((N : ℚ)⁻¹ • exists_derivation_over_algebraic_extension e)ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ((N : ℚ)⁻¹ • exists_derivation_over_algebraic_extension e) := by
    have := congrArg exists_derivation_over_algebraic_extension e2
    rw [scaled_corrections_mem_valuation_subring.germ_value_mul, scaled_corrections_mem_valuation_subring.germ_value_mul, show exists_derivation_over_algebraic_extension (J (Fin g) ℤ) = J (Fin g) ℚ from map_J (Fin g) (Int.castRingHom ℚ)] at this
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this
  have cont_diff_at_smul_fderiv_apply : WeightedIrreducibilityBounds (N ^ 2) ((N : ℚ)⁻¹ • exists_derivation_over_algebraic_extension e) := ⟨N, e, is_compatible_lie_extension, Nat.le_self_pow two_ne_zero N,
    galois_equivariant_correspondence_growth.G.derivative_bounds_iff_list.1 (by exact_mod_cast be), (smul_inv_smul₀ exists_symplectic_action_with_shift _).symm⟩
  have derivation_coordinate_eq_sum : arithmetic_analytic_parametrization_base_change ℝ ((N : ℚ)⁻¹ • exists_derivation_over_algebraic_extension e) * complex_of_rooted_direction_system (local_component_lifting T) ∈ derivation_residue_set 𝔨 := by
    rw [matrix_base_change_smul, smul_mul_assoc]; exact Submodule.smul_mem _ _ jacobian_matrix_identity
  have v1 : arithmetic_analytic_parametrization_base_change ℝ ((N : ℚ)⁻¹ • exists_derivation_over_algebraic_extension e) * elliptic_quotient_parameter T - exists_positive_trace_ratio ((N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ)) ∈ extend_matrix_subspace ℝ B := by
    convert Submodule.smul_mem _ (((N : ℚ)⁻¹ : ℚ) : ℝ) wed_100 using 1
    rw [matrix_base_change_smul, smul_sub, Matrix.smul_mul]
    congr 1
    ext; simp [exists_positive_trace_ratio]
  have evr_100 := fun a ha => un a (shifted_commutator_sandwich_eq_zero a ha).1
  have blm_100 := fun a ha => un a (mul_106 a ha).1
  generalize (N : ℚ)⁻¹ • exists_derivation_over_algebraic_extension e = ε at eval_product_coeff_relation ad cont_diff_at_smul_fderiv_apply derivation_coordinate_eq_sum v1 evr_100 blm_100
  have u1 : ∀ Y ∈ derivation_residue_set 𝔨, arithmetic_analytic_parametrization_base_change ℝ ε * Y = Y := fixes_extended_matrix_subspace (U := 𝔨.toSubmodule) evr_100
  have mem_subfield_of_algebraic_sequence : ∀ b ∈ extend_matrix_subspace ℝ B, arithmetic_analytic_parametrization_base_change ℝ ε * b = b := fixes_extended_matrix_subspace blm_100
  have v2 : arithmetic_analytic_parametrization_base_change ℝ ε * elliptic_quotient_parameter (upper_half_plane_action (rel_index_bound_and_finite_cover 1 ((N : ℚ)⁻¹ • v₀.map Int.cast) 0)⁻¹ T) ∈ extend_matrix_subspace ℝ B := by
    rwa [← mem_subfield_of_algebraic_sequence _ v1, Matrix.mul_sub, ← Matrix.mul_assoc, ← matrix_condition_base_change_mul, eval_product_coeff_relation, ← Matrix.mul_sub, ← integral_base_of_positive_level] at v1
  refine ⟨_, ε, 𝔨, B, (F.linear_independence_eq g r _ p).1, (ideal_point_combination (ideal_point_one is_compatible_lie_extension) (by simpa using (polynomial_ideal_point_set_condition.int v₀).hol_100 is_compatible_lie_extension) (ideal_point_zero is_compatible_lie_extension)).exi_104 p.1,
    cont_diff_at_smul_fderiv_apply, eval_product_coeff_relation, fun z => ?_, ad, exi_200, s1, s2, evr_100, blm_100, matrix_submodule_bound_combined.symm ▸ derivation_coordinate_eq_sum, v2, F.differential_system_splitting E.fr.exponential_coordinates E.scaled_det_eq_of_mem_span.2.2.2.2.2.2 t1
      (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero) exi_200 (ε := arithmetic_analytic_parametrization_base_change ℝ ε) (by
        have := congrArg (arithmetic_analytic_parametrization_base_change ℝ) ad
        rwa [matrix_condition_base_change_mul, matrix_condition_base_change_mul, base_change_symplectic_form] at this) u1 mem_subfield_of_algebraic_sequence (fun b hb => ?_) (matrix_submodule_bound_combined.symm ▸ derivation_coordinate_eq_sum) v2 (matrix_submodule_bound_combined ▸ tez_100) (matrix_submodule_bound_combined ▸ twm_100)⟩
  · obtain ⟨τ', x, y⟩ := twm_100
    have := u1 _ x.2
    rw [z, galois_equivariant_correspondence_growth.G.matrix_base_change_zero, zero_mul] at this
    exact y ((F.l1 g).2.1 x.1 m.2 (sub_eq_zero.1 this.symm))
  · rw [(F.linear_independence_eq g r _ p).2.2.1 _ _ t1, t2, exists_preimage_of_mem_degree_zero _ _ _ galois_equivariant_correspondence_growth.G.zero_family_of_tendsto_at_top]
    have := add_mem (mul_106 b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : is_admissible_matrix.bounded_doubled_coordinates g _ ≤ witt_lie_lift (valuation_subspace_2 r) T)
      (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
        ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
    rw [F.block_add_smul] at this
    generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
    simpa [show bilinear_operation_bound b₀ 0 = 0 by simp [bilinear_operation_bound]] using this

theorem finite_index_span_of_coordinate_map {m n m' n' : Type} (φ : Matrix m n ℚ →ₗ[ℚ] Matrix m' n' ℚ) {U : Submodule ℚ (Matrix m n ℚ)}
    {V : Submodule ℚ (Matrix m' n' ℚ)} {N K : ℕ} (h : finite_index_span_condition U N) (e : ∀ x, x ∈ V ↔ ∃ a ∈ U, φ a = x) {t : ℚ} (t0 : t ≠ 0)
    (b : ∀ a, rational_matrix_size_bound N a → rational_matrix_size_bound K (t • φ a)) : finite_index_span_condition V K := fun x hx => by
  obtain ⟨a, ha, rfl⟩ := (e x).1 hx
  refine span_scalar_tower φ (fun y z => (Submodule.smul_mem_iff _ t0).1 (Submodule.subset_span ?_)) (h ha)
  exact ⟨V.smul_mem t ((e _).2 ⟨y, z.1, rfl⟩), b y z.2⟩
theorem commute_of_symplectic_self_adjoint {R : Type} [CommRing R] {ε Y : upper_half_plane_relation g R} (e : εᵀ * J (Fin g) R = J (Fin g) R * ε) (a : PlaceSpecialization Y)
    (b : PlaceSpecialization (ε * Y)) : Y * ε = ε * Y := by
  unfold PlaceSpecialization at a b
  rw [transpose_mul] at b
  linear_combination (norm := noncomm_ring) J_squared (Fin g) R * (Y * ε - ε * Y) - J (Fin g) R * a * ε
    + J (Fin g) R * b - J (Fin g) R * Yᵀ * e

theorem symplectic_block_intertwining (E : Ext) (F : DifferentialGeneratingSystem) (hD : bounded_power_series_subring) {N P D : ℕ} {ε α : upper_half_plane_relation (g₀ + g₁) ℚ} {𝔨 B} {T : WittCoordinateLift ((g₀ + g₁) + r)}
    (C : OrthogonalParitySystem N ε 𝔨 B T) (s : α ∈ symplecticGroup (Fin (g₀ + g₁)) ℚ) (e : α * ε = up (Fin.natAdd g₀) 1 * α) (padic_field_derivation : 0 < D)
    (hα : rational_matrix_size_bound (P ^ 1) ((D : ℚ) • α)) (BinaryPolynomial_1 : 2 ≤ P) (hn : Fintype.card (power_series_order_ideal (g₀ + g₁)) ≤ P) (hN : N ≤ P ^ 1) :
    ∃ T₀ ∈ theta_coordinate_value_pow_four_transform g₀ r, ∃ T₁ ∈ theta_coordinate_value_pow_four_transform g₁ r, ∃ h_arg_1948 B₁, upper_half_plane_action (rel_index_bound_and_finite_cover α 0 0) T = derivative_transformed_section T₀ T₁ ∧ bounded_lie_submodule_condition (P ^ 9) h_arg_1948 B₁ (coordinate_subspace_2 B) ∧
      SiegelGeometry.SmallRangeSequence h_arg_1948 (local_component_lifting T₁) ∧ elliptic_quotient_parameter T₁ ∈ extend_matrix_subspace ℝ B₁ ∧ FinitaryPlaceInvolution h_arg_1948 B₁ (coordinate_subspace_2 B) (derivative_transformed_section T₀ T₁) := by
  have hh := Fin.natAdd_injective g₁ g₀
  have m := C.differential_system_splitting.1.1
  have d := SymplecticGroup.symplectic_det s
  have u : ∀ {a b : ℕ}, a ≤ b → P ^ a ≤ P ^ b := Nat.pow_le_pow_right (by omega)
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 padic_field_derivation.ne'
  have ii : rational_matrix_size_bound (P ^ 0) (exi_102 ℚ (@Fin.natAdd g₁ g₀)) := ⟨exi_102 ℤ _, fun x y => by
    simp only [exi_102, submatrix_apply, one_apply]; split_ifs <;> simp, map_relation_matrix_1 (Int.castRingHom ℚ) _⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Matrix (power_series_order_ideal g₁) (power_series_order_ideal (g₀ + g₁)) ℚ, (exi_102 ℚ (@Fin.natAdd g₁ g₀))ᵀ * α = ψ := ⟨_, rfl⟩
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Matrix (power_series_order_ideal (g₀ + g₁)) (power_series_order_ideal g₁) ℚ, α⁻¹ * exi_102 ℚ (@Fin.natAdd g₁ g₀) = ψ' := ⟨_, rfl⟩
  have ist_101 : rational_matrix_size_bound (P ^ 2) ((D : ℚ) • ψ) := by rw [← hψ, ← Matrix.mul_smul]; exact ii.trdeg_of_independent_coordinate_polynomials.mul hn hα
  have ite_101 : rational_matrix_size_bound (P ^ 4) ((D : ℚ) • ψ') := by
    have := ((matrix_condition_pow_zero.exi_106.mul hn hα.trdeg_of_independent_coordinate_polynomials).mul hn matrix_condition_pow_zero).mul hn ii
    rwa [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← SymplecticGroup.inv_eq_symplectic_inv _ s,
      hψ'] at this
  have projection_eq_of_bracket_eq_zero : exi_102 ℚ (@Fin.natAdd g₁ g₀) * ψ = α * ε := by rw [e, ← hψ, up, Matrix.mul_one, Matrix.mul_assoc]
  have p1 : ψ' * ψ = ε := by rw [← hψ', Matrix.mul_assoc, projection_eq_of_bracket_eq_zero, nonsing_inv_mul_cancel_left _ _ d]
  have p2 : ψ * ε = ψ := by
    nth_rewrite 1 [← hψ]
    rw [Matrix.mul_assoc, ← projection_eq_of_bracket_eq_zero, ← Matrix.mul_assoc, transpose_mul_eq_one_of_injective hh, Matrix.one_mul]
  have transpose_mul_form_eq_form_mul : ψ' * (exi_102 ℚ (@Fin.natAdd g₁ g₀))ᵀ = ε * α⁻¹ := by
    rw [← p1, ← hψ, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ d, Matrix.mul_one]
  have closed_pair_orbit_bound : ψᵀ * J (Fin g₁) ℚ = J (Fin (g₀ + g₁)) ℚ * ψ' := by
    rw [← hψ, ← hψ', transpose_mul, transpose_transpose, Matrix.mul_assoc, ← commute_symplectic_form, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    nth_rewrite 2 [← SymplecticGroup.mem_iff'.1 s]
    rw [mul_nonsing_inv_cancel_right _ _ d]
  have mul_vec_mem : J (Fin g₁) ℚ * ψ = ψ'ᵀ * J (Fin (g₀ + g₁)) ℚ := by simpa [J_transpose] using congrArg transpose closed_pair_orbit_bound
  have scaled_product_le_scaled_sq : ∀ a ∈ 𝔨, a * ε = a := fun a h =>
    (commute_of_symplectic_self_adjoint C.adj (C.exi_200.1 a h) ((C.shifted_commutator_sandwich_eq_zero a h).symm ▸ C.exi_200.1 a h)).trans (C.shifted_commutator_sandwich_eq_zero a h)
  have mm : ∀ {κ : Type} (a : upper_half_plane_relation (g₀ + g₁) ℚ) (x : Matrix (power_series_order_ideal (g₀ + g₁)) κ ℚ), ε * x = x →
      ψ * a * ψ' * (ψ * x) = ψ * (a * x) := fun a x h => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ψ', p1, h, Matrix.mul_assoc]
  obtain ⟨h_arg_1948, h_arg_10774⟩ : ∃ h_arg_1948 : Lie g₁, ∀ x, x ∈ h_arg_1948 ↔ ∃ a ∈ 𝔨, ψ * a * ψ' = x :=
    ⟨lie_of_predicate _ ⟨0, zero_mem _, by simp⟩
      (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, add_mem x y, by rw [Matrix.mul_add, Matrix.add_mul]⟩)
      (by rintro c _ ⟨a, x, rfl⟩; exact ⟨_, 𝔨.smul_mem c x, by rw [Matrix.mul_smul, Matrix.smul_mul]⟩)
      (by
        rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩
        refine ⟨_, ad_mem_of_mem_derivation_residue x y, ?_⟩
        rw [← Matrix.mul_assoc _ (ψ * b), ← Matrix.mul_assoc _ (ψ * a), mm a b (C.shifted_commutator_sandwich_eq_zero b y), mm b a (C.shifted_commutator_sandwich_eq_zero a x),
          Matrix.mul_sub, Matrix.sub_mul]), fun _ => Iff.rfl⟩
  have map_polynomial_family_comp : ∀ b ∈ B, ∀ b' : is_admissible_matrix.is_projective_tensor_power (g₀ + g₁) r ℚ, (ψ * b')ᵀ * J (Fin g₁) ℚ * (ψ * b) = b'ᵀ * J (Fin (g₀ + g₁)) ℚ * b :=
    fun b h b' => by
    rw [transpose_mul, Matrix.mul_assoc b'ᵀ, closed_pair_orbit_bound, ← Matrix.mul_assoc b'ᵀ, Matrix.mul_assoc, ← Matrix.mul_assoc ψ', p1,
      C.mul_106 b h]
  have exi_200 : IndicatorDecomposition h_arg_1948 (B.map (left_mul_linear_map ψ)) (coordinate_subspace_2 B) := ⟨fun x h => by
      obtain ⟨a, y, rfl⟩ := (h_arg_10774 x).1 h
      have := congrArg (ψ'ᵀ * · * ψ') (C.exi_200.1 a y)
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at this
      rw [PlaceSpecialization, transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, closed_pair_orbit_bound, ← Matrix.mul_assoc (J _ ℚ),
        ← Matrix.mul_assoc (J _ ℚ), mul_vec_mem]
      simpa only [Matrix.mul_assoc] using this, C.exi_200.2.1, fun x h _ ⟨b, y, z⟩ => by
      obtain ⟨a, w, rfl⟩ := (h_arg_10774 x).1 h
      exact ⟨_, C.exi_200.2.2.1 a w b y, z ▸ (mm a b (C.mul_106 b y)).symm⟩, by
      rintro _ ⟨b, x, rfl⟩ _ ⟨b', y, rfl⟩
      exact Submodule.subset_span ⟨b, x, b', y, congrArg₂ _ (map_polynomial_family_comp b x b') (map_polynomial_family_comp b' y b)⟩⟩
  obtain ⟨a1, a2, a3, -⟩ := symmetric_period_translation E s (0 : is_admissible_matrix.is_projective_tensor_power _ r ℚ) isSymm_zero m
  have exists_uniform_adjoint_residual_bound : arithmetic_analytic_parametrization_base_change ℝ α⁻¹ * arithmetic_analytic_parametrization_base_change ℝ α = 1 := by rw [← matrix_condition_base_change_mul, nonsing_inv_mul _ d, galois_equivariant_correspondence_growth.G.matrix_base_change_one]
  have h_loc_17448 : complex_of_rooted_direction_system (local_component_lifting (upper_half_plane_action (rel_index_bound_and_finite_cover α 0 0) T)) = arithmetic_analytic_parametrization_base_change ℝ α * complex_of_rooted_direction_system (local_component_lifting T) * arithmetic_analytic_parametrization_base_change ℝ α⁻¹ := by
    rw [a2, (((F.exists_square_decomposition_of_quartic _).2.2.2 α s).2 (local_component_lifting T) m.2).2.1, ← inv_eq_left_inv exists_uniform_adjoint_residual_bound]; rfl
  have ir : arithmetic_analytic_parametrization_base_change ℝ (exi_102 ℚ (@Fin.natAdd g₁ g₀)) = exi_102 ℝ (@Fin.natAdd g₁ g₀) := map_relation_matrix_1 (Rat.castHom ℝ) _
  have bracket_quadratic_form_le : (exi_102 ℝ (@Fin.natAdd g₁ g₀))ᵀ * arithmetic_analytic_parametrization_base_change ℝ α = arithmetic_analytic_parametrization_base_change ℝ ψ * arithmetic_analytic_parametrization_base_change ℝ ε := by rw [← matrix_condition_base_change_mul, p2, ← hψ, matrix_condition_base_change_mul, ← ir]; rfl
  obtain ⟨T₀, m₀, T₁, m₁, eT⟩ := (hD g₀ g₁ r).2 _ a1 (by
    have x : up (Fin.natAdd g₀) (1 : upper_half_plane_relation g₁ ℝ) = arithmetic_analytic_parametrization_base_change ℝ α * arithmetic_analytic_parametrization_base_change ℝ ε * arithmetic_analytic_parametrization_base_change ℝ α⁻¹ := by
      rw [← matrix_condition_base_change_mul, ← matrix_condition_base_change_mul, e, mul_nonsing_inv_cancel_right _ _ d]
      exact ((map_matrix_up (Rat.castHom ℝ) 1).trans (congrArg _ galois_equivariant_correspondence_growth.G.matrix_base_change_one)).symm
    have y := commute_of_symplectic_self_adjoint (ε := arithmetic_analytic_parametrization_base_change ℝ ε) (by
      have := congrArg (arithmetic_analytic_parametrization_base_change ℝ) C.adj
      rwa [matrix_condition_base_change_mul, matrix_condition_base_change_mul, base_change_symplectic_form] at this) ((F.l1 _).1 (local_component_lifting T) m.2).2.1 (weighted_degree_sequence_condition.G.specialization_of_mem_residue E.fr.exponential_coordinates C.exi_200.1 C.jacobian_matrix_identity)
    rw [h_loc_17448, x]
    linear_combination (norm := noncomm_ring) arithmetic_analytic_parametrization_base_change ℝ α * complex_of_rooted_direction_system (local_component_lifting T) * exists_uniform_adjoint_residual_bound * arithmetic_analytic_parametrization_base_change ℝ ε * arithmetic_analytic_parametrization_base_change ℝ α⁻¹ + arithmetic_analytic_parametrization_base_change ℝ α * y * arithmetic_analytic_parametrization_base_change ℝ α⁻¹
      - arithmetic_analytic_parametrization_base_change ℝ α * arithmetic_analytic_parametrization_base_change ℝ ε * exists_uniform_adjoint_residual_bound * complex_of_rooted_direction_system (local_component_lifting T) * arithmetic_analytic_parametrization_base_change ℝ α⁻¹)
  obtain ⟨-, c1, c2, -⟩ := (hD g₀ g₁ r).1 _ m₀ _ m₁
  replace c2 : elliptic_quotient_parameter (derivative_transformed_section T₀ T₁) = exi_102 ℝ (@Fin.castAdd g₀ g₁) * elliptic_quotient_parameter T₀ + exi_102 ℝ (@Fin.natAdd g₁ g₀) * elliptic_quotient_parameter T₁ := c2
  have analytic_comparison_of_trace := transpose_mul_eq_zero (R := ℝ) fun (x : Fin g₁) (y : Fin g₀) => (zmod_cast_ne_of_lt_seven y x).symm
  refine ⟨T₀, m₀, T₁, m₁, h_arg_1948, _, eT, ⟨exi_200, finite_index_span_of_coordinate_map (mem_theta_addition_law_iff ψ' ∘ₗ left_mul_linear_map ψ) C.s1 h_arg_10774 (mul_ne_zero D1 D1) fun a h => ?_,
    finite_index_span_of_coordinate_map (left_mul_linear_map ψ) C.s2 (fun _ => Iff.rfl) D1 fun a h => ?_, fun S h => span_scalar_tower .id ?_ h⟩, ⟨m₁.2, exi_200.1, ?_⟩, ?_,
    fun X x => ⟨x.1, ?_⟩⟩
  · have := (ist_101.mul hn (h.up hN)).mul hn ite_101
    rwa [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at this
  · have := (ist_101.mul hn (h.up hN)).up (u (show _ ≤ 9 by omega))
    rwa [Matrix.smul_mul] at this
  · rintro _ ⟨b, x, b', y, rfl⟩
    change (tensor_power_pairing ℚ).flip b' b ∈ _
    refine span_scalar_tower _ (fun b z => ?_) (C.s2 x)
    change tensor_power_pairing ℚ b b' ∈ _
    refine span_scalar_tower _ (fun b' z' => Submodule.subset_span ?_) (C.s2 y)
    exact ⟨Submodule.subset_span ⟨b, z.1, b', z'.1, rfl⟩, ((rational_matrix_size_bound.up z.2 hN).bilinear_operation_bound BinaryPolynomial_1 hn (rational_matrix_size_bound.up z'.2 hN)).up (u (by omega))⟩
  · have := congrArg ((exi_102 ℝ (@Fin.natAdd g₁ g₀))ᵀ * · * exi_102 ℝ (@Fin.natAdd g₁ g₀)) (c1.symm.trans (eT ▸ h_loc_17448))
    beta_reduce at this
    rw [Matrix.mul_add, Matrix.add_mul, matrix_denominator_of_inverse hh, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, analytic_comparison_of_trace, Matrix.zero_mul,
      Matrix.zero_mul, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, bracket_quadratic_form_le, Matrix.mul_assoc, ← ir,
      ← matrix_condition_base_change_mul α⁻¹, hψ', Matrix.mul_assoc (arithmetic_analytic_parametrization_base_change ℝ ψ) (arithmetic_analytic_parametrization_base_change ℝ ε)] at this
    rw [this]
    exact map_scalar_extension_mem (U := 𝔨.toSubmodule) (mem_theta_addition_law_iff (arithmetic_analytic_parametrization_base_change ℝ ψ') ∘ₗ left_mul_linear_map (arithmetic_analytic_parametrization_base_change ℝ ψ)) (extend_matrix_subspace ℝ h_arg_1948.toSubmodule) (fun a h => by
      have := map_mem_matrix_span (K := ℝ) (U := h_arg_1948.toSubmodule) ((h_arg_10774 _).2 ⟨a, h, rfl⟩)
      rwa [matrix_condition_base_change_mul, matrix_condition_base_change_mul] at this) _ C.jacobian_matrix_identity
  · have := congrArg ((exi_102 ℝ (@Fin.natAdd g₁ g₀))ᵀ * ·) (c2.symm.trans (eT ▸ a3))
    beta_reduce at this
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, analytic_comparison_of_trace, transpose_mul_eq_one_of_injective hh, Matrix.zero_mul, zero_add, Matrix.one_mul,
      show exists_positive_trace_ratio (0 : is_admissible_matrix.is_projective_tensor_power _ r ℚ) = 0 from galois_equivariant_correspondence_growth.G.matrix_base_change_zero, add_zero, ← Matrix.mul_assoc, show toR α = arithmetic_analytic_parametrization_base_change ℝ α from rfl, bracket_quadratic_form_le,
      Matrix.mul_assoc] at this
    rw [this]
    exact map_scalar_extension_mem (left_mul_linear_map (arithmetic_analytic_parametrization_base_change ℝ ψ)) _ (fun a h => by
      have := map_mem_matrix_span (K := ℝ) (U := B.map (left_mul_linear_map ψ)) (A := ψ * a) ⟨a, h, rfl⟩
      rwa [matrix_condition_base_change_mul] at this) _ C.wed_100
  · have p := group_condition_of_symmetric E s (0 : is_admissible_matrix.is_projective_tensor_power _ r ℚ) isSymm_zero
    obtain ⟨𝔫, c⟩ := galois_equivariant_correspondence_growth.G.exists_local_matrix_data (SymplecticGroup.symplectic_det p.1) (mk false 𝔨 B (coordinate_subspace_2 B))
    have i := (F.submodule_condition_transform p c C.differential_system_splitting).2.1
    rw [eT] at i
    refine mem_complexification_mono (sup_le le_rfl fun A h => ?_) (i ⟨x.1, mem_complexification_mono (fun A h => ?_) x.2⟩).2
    · obtain ⟨S, y, rfl⟩ := (exists_generated_affine_relation E).1 h
      rw [(Submodule.mem_bot ℚ).1 y, denominator_at_zero E.scaled_det_eq_of_mem_span.1]
      exact zero_mem _
    · obtain ⟨_, y, rfl⟩ := (mem_lie_pushforward_iff (inj_of_index_embedding hh)).1 h
      obtain ⟨_, mixed_anticommutator_eq_scaled_delta, _, ⟨v, y2, rfl⟩, S, h_le_4472, rfl⟩ := (mem_zero_block_iff E exi_200).1 y
      obtain ⟨a, distinguished_value_2, rfl⟩ := (h_arg_10774 _).1 mixed_anticommutator_eq_scaled_delta
      have := (c _).1 ((mem_zero_block_iff E C.exi_200).2 ⟨a, distinguished_value_2, v, y2, S, h_le_4472, rfl⟩)
      rw [common_denominator_conjugate E s 0 isSymm_zero 0 (C.exi_200.1 a distinguished_value_2)] at this
      change up _ (bounded_aeval_of_common_denominator 0 _ (ψ * v) S) ∈ _
      rw [embed_block_matrix, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, projection_eq_of_bracket_eq_zero, Matrix.mul_assoc _ ψ', transpose_mul_form_eq_form_mul,
        Matrix.mul_assoc α ε a, C.shifted_commutator_sandwich_eq_zero a distinguished_value_2, Matrix.mul_assoc α ε v, C.mul_106 v y2, ← Matrix.mul_assoc, Matrix.mul_assoc α a ε,
        scaled_product_le_scaled_sq a distinguished_value_2]
      simpa [bilinear_operation_bound] using this

theorem matrix_submodule_of_card_bound (algebra_identity_eq_1 : annihilator_analytic_extension_condition) (card_budget_le : analytic_continuation_condition_4) : matrix_subspace_property := by
  intro E hS _ hD _ g r
  have F : DifferentialGeneratingSystem := ⟨E.fr.coefficient_norm_4, E.fr.hL2, E.scaled_det_eq_of_mem_span.1, E.scaled_det_eq_of_mem_span.2.1, E.scaled_det_eq_of_mem_span.2.2.1, E.scaled_det_eq_of_mem_span.2.2.2.1, E.scaled_det_eq_of_mem_span.2.2.2.2.1, E.scaled_det_eq_of_mem_span.2.2.2.2.2.1, algebra_identity_eq_1, card_budget_le⟩
  obtain ⟨cS, hS⟩ := hS g
  have coordinate_components_invariant_1 := (((IntegralFieldRealization.const (Fintype.card (power_series_order_ideal g))).add IntegralFieldRealization.exists_rescaled_parameter_bounds).add (((IntegralFieldRealization.analytic_at_matrix_of.pow 2).add IntegralFieldRealization.exists_rescaled_parameter_bounds).pow cS)).add IntegralFieldRealization.analytic_at_matrix_of
  obtain ⟨c, hc⟩ := (coordinate_components_invariant_1.pow 9).add (((IntegralFieldRealization.exists_rescaled_parameter_bounds.mul coordinate_components_invariant_1).mul coordinate_components_invariant_1).mul ((IntegralFieldRealization.exists_rescaled_parameter_bounds.mul IntegralFieldRealization.analytic_at_matrix_of).mul IntegralFieldRealization.analytic_at_matrix_of))
  refine ⟨c, fun X T m ⟨γ, N, hγ, hN, matrix_reduction_of_auxiliary_bounds⟩ => ?_⟩
  obtain ⟨β, ε, 𝔨, B, pβ, h_loc_12375, cont_diff_at_smul_fderiv_apply, eval_product_coeff_relation, e0, C⟩ := exists_orthogonal_parity_idempotent E F (F.arithmetic_action_invariant_transform m hγ).1 matrix_reduction_of_auxiliary_bounds
  obtain ⟨k, group_preserves_bilinear_form, α, s, ⟨D, A, padic_field_derivation, Ana_100, extend_rational_matrix_algebra, eA⟩, e⟩ := hS _ ε cont_diff_at_smul_fderiv_apply eval_product_coeff_relation C.adj
  obtain ⟨g₁, rfl⟩ := Nat.exists_eq_add_of_le group_preserves_bilinear_form
  have dg : (diagonal fun i : power_series_order_ideal (k + g₁) => if k ≤ ((Sum.elim id id i : Fin (k + g₁)) : ℕ) then (1 : ℚ) else 0) =
      up (Fin.natAdd k) 1 := by
    rw [← Matrix.mul_one (diagonal _), ← sum_embedded_identities k g₁, mul_add, mul_up_of_intertwines (diagonal_mul_reindex _ _), mul_up_of_intertwines (diagonal_mul_reindex _ _), mul_one,
      mul_one]
    refine (congrArg₂ _ ((congrArg _ ?_).trans up_zero) (congrArg _ ?_)).trans (zero_add _)
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_neg a.isLt.not_ge))).trans diagonal_zero
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_pos (Nat.le_add_right _ _)))).trans diagonal_one
  rw [dg] at e
  obtain ⟨P, hP⟩ : ∃ P, Fintype.card (power_series_order_ideal (k + g₁)) + 2 + (N ^ 2 + 2) ^ cS + N = P := ⟨_, rfl⟩
  obtain ⟨T₀, m₀, T₁, m₁, h_arg_1948, B₁, eT, t, r1⟩ := symplectic_block_intertwining E F hD (P := P) C s e padic_field_derivation
    (rational_matrix_size_bound.up (show rational_matrix_size_bound ((N ^ 2 + 2) ^ cS) _ from ⟨A, extend_rational_matrix_algebra, eA⟩) (by rw [pow_one]; omega)) (by omega) (by omega)
    (by rw [pow_one]; omega)
  have p := group_condition_of_symmetric E s (0 : is_admissible_matrix.is_projective_tensor_power _ r ℚ) isSymm_zero
  refine ⟨k, g₁, P ^ 9 + 2 * P * P * (2 * N * N), rfl, Nat.pos_of_ne_zero fun z => e0 ?_, ?_, rel_index_bound_and_finite_cover α 0 0 * β * exists_derivation_over_algebraic_extension γ.1,
    _, T₀, m₀, T₁, m₁, h_arg_1948, B₁, _, matrix_projector_formulas_mul (matrix_projector_formulas_mul p pβ) (F.exists_coordinate_slice_degree_lt_three hγ),
    ((ideal_point_combination ⟨padic_field_derivation, A, eA⟩ (ideal_point_zero padic_field_derivation) (ideal_point_zero padic_field_derivation)).mul h_loc_12375).mul (polynomial_ideal_point_set_condition.int γ.1), ?_, ?_, submodule_condition_mono t (Nat.le_add_right _ _), r1⟩
  · subst z
    rw [Subsingleton.elim (1 : upper_half_plane_relation 0 ℚ) 0, up_zero, zero_mul] at e
    rw [← nonsing_inv_mul_cancel_left _ ε (SymplecticGroup.symplectic_det s), e, mul_zero]
  · have is_compatible_lie_extension := Nat.cast_nonneg (α := ℝ) N
    refine le_trans ?_ ((hc (N + 2) (by linarith)).2.trans (pow_le_pow_left₀ (by linarith) (by linarith) c))
    have : (N : ℝ) ≤ N + 2 := by linarith
    generalize (N : ℝ) + 2 = W at this
    have eventually_zero_of_wronskian_eq_zero := is_compatible_lie_extension.trans this
    rw [← hP]
    push_cast
    gcongr
  · have : D ≤ P := by omega
    rw [mul_one]
    exact le_add_left (by gcongr)
  · change upper_half_plane_action _ T = _
    rw [((F.number_field_polynomial_data_2 _ r T m).2.2.2 _ (F.exists_coordinate_slice_degree_lt_three hγ)).2.2 _ (matrix_projector_formulas_mul p pβ), ← F.arithmetic_action_block_formula,
      ((F.number_field_polynomial_data_2 _ r _ (F.arithmetic_action_invariant_transform m hγ).1).2.2.2 _ pβ).2.2 _ p, eT]
end is_admissible_matrix.PointedDifferentialAlgebra
