import P.IsIntegralOfPrimeLocalTests_M95580
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix Complex SiegelGeometry Filter Topology
open SiegelGeometry.holds_for_admissible_forms (integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100 Inv_100 germ_derivation_polynomial is_term_add etale_solution_span_pow real_span_of_lattice DomainScaleBound conjugate_germ_representation aeval_preserves_congruence IsFractionFieldImage GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem conjugation_action_sub_one {R : Type} [CommRing R] {G : ℕ} (γ δ : GermExpressionBound G) : period_relation_action R γ (integral_matrix_over_ring R δ - 1) = integral_matrix_over_ring R (γ * δ * γ⁻¹) - 1 := by
  rw [period_relation_action, mul_sub, sub_mul, mul_one, integral_matrix_mul_inv, integral_matrix_mul, integral_matrix_mul]
theorem mat_110 {R : Type} [CommRing R] {G : ℕ} {δ : GermExpressionBound G} (h : (integral_matrix_over_ring R δ - 1) * (integral_matrix_over_ring R δ - 1) = 0) (y : upper_half_plane_relation G R) :
    2 • ((integral_matrix_over_ring R δ - 1) * y - y * (integral_matrix_over_ring R δ - 1)) = period_relation_action R δ y - period_relation_action R δ⁻¹ y ∧ 2 • (period_relation_action R δ y - y) =
      2 • ((integral_matrix_over_ring R δ - 1) * y - y * (integral_matrix_over_ring R δ - 1)) + ((integral_matrix_over_ring R δ - 1) * ((integral_matrix_over_ring R δ - 1) * y - y * (integral_matrix_over_ring R δ - 1)) -
        ((integral_matrix_over_ring R δ - 1) * y - y * (integral_matrix_over_ring R δ - 1)) * (integral_matrix_over_ring R δ - 1)) := by
  have e : integral_matrix_over_ring R δ⁻¹ = 1 - (integral_matrix_over_ring R δ - 1) := by
    linear_combination (norm := noncomm_ring) integral_matrix_over_ring R δ⁻¹ * h - integral_matrix_inv_mul (R := R) δ * (integral_matrix_over_ring R δ - 1 - 1)
  rw [period_relation_action, period_relation_action, inv_inv, e]
  exact ⟨by noncomm_ring, by linear_combination (norm := noncomm_ring) -(h * y) - y * h⟩
theorem directional_product_mem {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {U : Submodule K V} {x : V}
    (h : 2 • x ∈ U) : x ∈ U :=
  (U.smul_mem_iff (show ((2 : ℕ) : K) ≠ 0 by norm_num)).1 (by rwa [Nat.cast_smul_eq_nsmul])
theorem map_germ_expression_sub_one {K : Type} [Field K] [CharZero K] {G : ℕ} (δ : GermExpressionBound G) : arithmetic_analytic_parametrization_base_change K (integral_matrix_over_ring ℚ δ - 1) = integral_matrix_over_ring K δ - 1 := by
  rw [matrix_base_change_sub, matrix_base_change_one, integral_matrix_base_change]

theorem specialization_of_invariant_family {G : Type} [Group G] {π : Bool → G →* GermExpressionBound g} {𝒯} (D : Inv_100 π 𝒯) (R : G)
    (h1 : ∀ γ, (integral_matrix_over_ring ℚ (π true (γ * R * γ⁻¹)) - 1) * (integral_matrix_over_ring ℚ (π true (γ * R * γ⁻¹)) - 1) = 0)
    (h2 : ∀ γ, PlaceSpecialization (integral_matrix_over_ring ℚ (π true (γ * R * γ⁻¹)) - 1)) : ∃ 𝒰 : Lie g, 𝒰.toSubmodule =
      Submodule.span ℚ (Set.range fun γ => integral_matrix_over_ring ℚ (π true (γ * R * γ⁻¹)) - 1) ∧ ∀ τ ∈ 𝒯, SiegelGeometry.lie_subspace_compatible 𝒰 (τ true) := by
  set U := Submodule.span ℚ (Set.range fun γ => integral_matrix_over_ring ℚ (π true (γ * R * γ⁻¹)) - 1)
  have st : ∀ γ, ∀ y ∈ U, period_relation_action ℚ (π true γ) y ∈ U := fun γ =>
    Submodule.span_le (p := U.comap (⟨⟨period_relation_action ℚ (π true γ), period_relation_action_add_1 _⟩, period_action_smul _⟩ : upper_half_plane_relation g ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ)) |>.2 (by
      rintro _ ⟨δ, rfl⟩
      refine Submodule.subset_span ⟨γ * δ, ((conjugation_action_sub_one _ _).trans ?_).symm⟩
      simp only [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc])
  let 𝒰 : Lie g := lie_of_predicate (· ∈ U) (zero_mem _) (fun _ _ => add_mem) (fun c _ => U.smul_mem c) fun a b ha hb =>
    (Submodule.span_le (p := U.comap (LinearMap.mulRight ℚ b - LinearMap.mulLeft ℚ b))).2 (by
      rintro _ ⟨δ, rfl⟩
      have := sub_mem (st (δ * R * δ⁻¹) b hb) (st (δ * R * δ⁻¹)⁻¹ b hb)
      rw [map_inv, ← (mat_110 (h1 δ) b).1] at this
      exact directional_product_mem (U := U) this) ha
  refine ⟨𝒰, rfl, fun τ hτ => ⟨D.mem τ hτ _, fun A hA => ?_, fun A hA => ?_⟩⟩
  · induction hA using Submodule.span_induction with
    | mem x hx => obtain ⟨γ, rfl⟩ := hx; exact h2 γ
    | zero => exact zero_family_of_tendsto_at_top
    | add x y _ _ a b => exact coordinate_neighborhood_add a b
    | smul c x _ a => exact coordinate_neighborhood_smul_mem c a
  · obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := D.split true
    have shifted_commutator_sandwich_eq_zero := determinant_product_equations_of_fintype (derivation_residue_set 𝒰) (fun γ => conjugate_mem_residue_set (st γ)) τ hτ _ (to_real_mem_lie hA)
    have mul_106 : Z * arithmetic_analytic_parametrization_base_change ℝ A - arithmetic_analytic_parametrization_base_change ℝ A * Z = 0 := map_span_mem_of_generators_1 (LinearMap.mulLeft ℝ Z - LinearMap.mulRight ℝ Z) ⊥ (by
      rintro _ ⟨γ, rfl⟩
      have e := map_zeta_ratio_inv_action (γ * R * γ⁻¹)
      have e' := integral_matrix_inv_mul (R := ℝ) (π true (γ * R * γ⁻¹))
      change Z * arithmetic_analytic_parametrization_base_change ℝ _ - arithmetic_analytic_parametrization_base_change ℝ _ * Z = 0
      rw [map_germ_expression_sub_one]
      unfold period_relation_action at e
      generalize integral_matrix_over_ring ℝ (π true (γ * R * γ⁻¹))⁻¹ = b at *
      generalize integral_matrix_over_ring ℝ (π true (γ * R * γ⁻¹)) = a at *
      linear_combination (norm := noncomm_ring) a * Z * e' - e * a) A hA
    convert shifted_commutator_sandwich_eq_zero using 1
    change _ * arithmetic_analytic_parametrization_base_change ℝ A - arithmetic_analytic_parametrization_base_change ℝ A * _ = _ * arithmetic_analytic_parametrization_base_change ℝ A - arithmetic_analytic_parametrization_base_change ℝ A * _
    linear_combination (norm := noncomm_ring) mul_106

theorem lie_span_square_zero (l1 : coefficientNorm_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (polynomial_continuity_2 : polynomial_continuity_condition_17) {a s : WittCoordinateLift g} {𝒰 𝔥 : Lie g} {S : Set (upper_half_plane_relation g ℚ)}
    (hS : 𝒰.toSubmodule = Submodule.span ℚ S) (sq : ∀ x ∈ S, x * x = 0) (nonarchimedean_sum_le_one_mul : SiegelGeometry.lie_subspace_compatible 𝒰 a) (exists_bezout_on_zero_locus : SiegelGeometry.lie_subspace_compatible 𝒰 s)
    (uniform_bound_self_adjoint_integral_matrix : ∀ x ∈ S, x ∈ (SiegelGeometry.subobject_of_weighted_submodule a).normalizer) (is_semisimple_ad_of_commuting : ∀ x ∈ S, x ∈ (SiegelGeometry.subobject_of_weighted_submodule s).normalizer) (valuation_threshold_1 : complex_of_rooted_direction_system s ∈ derivation_residue_set (SiegelGeometry.subobject_of_weighted_submodule a))
    (ha : SiegelGeometry.SmallRangeSequence 𝔥 a) (hn : 𝔥 ≤ (SiegelGeometry.subobject_of_weighted_submodule a).normalizer) : ∃ (ε : upper_half_plane_relation g ℚ) (𝔨 : Lie g), LieSupportProjector 𝒰 ε ∧ 𝒰 ≤ 𝔥 ∧ 𝒰 ≤ 𝔨 ∧
      (∀ A ∈ 𝔥, A * ε = ε * A) ∧ (∀ φ : upper_half_plane_relation g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) ∧
      𝔨.toSubmodule = 𝔥.toSubmodule.map (left_mul_linear_map ε) ∧ upper_half_plane_condition_1 𝔨 ∧ arithmetic_analytic_parametrization_base_change ℝ ε * complex_of_rooted_direction_system s ∈ derivation_residue_set 𝔨 ∧ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔨 s ⊆ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses (SiegelGeometry.subobject_of_weighted_submodule s) s := by
  obtain ⟨ε, E⟩ := exi_112 l1 nonarchimedean_sum_le_one_mul
  have power_series_ideal_1 : ∀ x ∈ S, x ∈ 𝒰 := fun x hx => hS.ge (Submodule.subset_span hx)
  have lift_of_bounded_product : ∀ 𝔩 : Lie g, (∀ x ∈ S, x ∈ 𝔩) → 𝒰 ≤ 𝔩 := fun 𝔩 h x hx =>
    (Submodule.span_le (p := 𝔩.toSubmodule)).2 h (hS.le hx)
  obtain ⟨am, lm⟩ := (exists_affine_fourth_power_repr g).2.2.2.2 a nonarchimedean_sum_le_one_mul.1
  have as := ((exists_affine_fourth_power_repr g).2.2.2.2 s exists_bezout_on_zero_locus.1).1
  have u1 : 𝒰 ≤ SiegelGeometry.subobject_of_weighted_submodule a := lift_of_bounded_product _ fun x hx => mem_of_square_zero_normalizer l1 exists_affine_fourth_power_repr count_le_succ_height_mul_pi am (nonarchimedean_sum_le_one_mul.2.1 x (power_series_ideal_1 x hx)) (sq x hx) (uniform_bound_self_adjoint_integral_matrix x hx)
  have mem_subfield_of_algebraic_sequence := commutator_mem_residue_space (U := SiegelGeometry.subobject_of_weighted_submodule a) fun A hA => mem_normalizer_iff_commutator.1 (lm _ (((exists_affine_fourth_power_repr g).2.2.1 𝒰 _).2 nonarchimedean_sum_le_one_mul.2.2) hA)
  have triple_sub_one_mul_eq_zero := commutator_mem_residue_space (U := 𝔥) fun A hA => mem_normalizer_iff_commutator.1 (hn hA)
  have u4 := lm 𝔥 ha.2.2
  have hs : SiegelGeometry.SmallRangeSequence 𝔥 s := ⟨exists_bezout_on_zero_locus.1, ha.2.1, derivation_residue_set_mono_1 u4 valuation_threshold_1⟩
  have spe_100 : ∀ A ∈ 𝔥, A * ε = ε * A := fun A hA => E.comm A fun y hy => by
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := weighted_monomial_mem l1 count_le_succ_height_mul_pi (small_range_sequence_spec am) (triple_sub_one_mul_eq_zero (arithmetic_analytic_parametrization_base_change ℝ A) (to_real_mem_lie hA))
    convert mem_subfield_of_algebraic_sequence _ map_zeta_ratio_inv_action y hy using 1
    linear_combination (norm := noncomm_ring) (determinant_product_equations_of_fintype y (derivation_residue_set_mono_1 u1 hy)).1
  have block_matrix_complexity_bound : ∀ X ∈ derivation_residue_set 𝔥, arithmetic_analytic_parametrization_base_change ℝ ε * X - X * arithmetic_analytic_parametrization_base_change ℝ ε = 0 := bracket_span_le (U := ⊥) fun A hA => by
    change arithmetic_analytic_parametrization_base_change ℝ ε * arithmetic_analytic_parametrization_base_change ℝ A - arithmetic_analytic_parametrization_base_change ℝ A * arithmetic_analytic_parametrization_base_change ℝ ε = 0
    rw [← matrix_condition_base_change_mul, ← matrix_condition_base_change_mul, spe_100 A hA, sub_self]
  let 𝔨 : Lie g := lie_of_predicate (· ∈ 𝔥.toSubmodule.map (left_mul_linear_map ε)) (zero_mem _) (fun _ _ => add_mem)
    (fun c _ => Submodule.smul_mem _ c) (by
      rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      refine ⟨_, ad_mem_of_mem_derivation_residue hA hB, ?_⟩
      change ε * _ = ε * A * (ε * B) - ε * B * (ε * A)
      linear_combination (norm := noncomm_ring) ε * spe_100 B hB * A - ε * spe_100 A hA * B - E.idem * (A * B - B * A))
  have toK : ∀ X ∈ derivation_residue_set 𝔥, arithmetic_analytic_parametrization_base_change ℝ ε * X ∈ derivation_residue_set 𝔨 := linear_map_mem_of_real_span (LinearMap.mulLeft ℝ _) _ fun A hA => by
    change arithmetic_analytic_parametrization_base_change ℝ ε * arithmetic_analytic_parametrization_base_change ℝ A ∈ _
    rw [← matrix_condition_base_change_mul]; exact to_real_mem_lie (𝔩 := 𝔨) ⟨A, hA, rfl⟩
  have sk : upper_half_plane_condition_1 𝔨 := by
    rintro _ ⟨A, hA, rfl⟩
    have := ha.2.1 A hA
    change (ε * A)ᵀ * _ + _ * (ε * A) = 0
    unfold PlaceSpecialization at this
    rw [transpose_mul]
    linear_combination (norm := noncomm_ring) Aᵀ * E.adj + this * ε - J (Fin g) ℚ * spe_100 A hA
  have relation_idempotent_presentation := block_matrix_complexity_bound _ hs.2.2
  have sq' := ((l1 g).1 s exists_bezout_on_zero_locus.1).1
  have local_test_mul_left : SiegelGeometry.lie_subspace_compatible 𝔨 s := ⟨exists_bezout_on_zero_locus.1, sk, by
    rintro _ ⟨A, hA, rfl⟩
    convert toK _ ((small_range_sequence_spec hs).2.2 A hA) using 1
    change _ * arithmetic_analytic_parametrization_base_change ℝ (ε * A) - arithmetic_analytic_parametrization_base_change ℝ (ε * A) * _ = _ * (_ * arithmetic_analytic_parametrization_base_change ℝ A - arithmetic_analytic_parametrization_base_change ℝ A * _)
    rw [matrix_condition_base_change_mul]
    linear_combination (norm := noncomm_ring) -(relation_idempotent_presentation * arithmetic_analytic_parametrization_base_change ℝ A)⟩
  refine ⟨ε, 𝔨, E, u1.trans u4, fun x hx => ⟨x, u4 (u1 hx), matrix_base_change_injective (K := ℝ) ((matrix_condition_base_change_mul ε x).trans (E.unit _ (to_real_mem_lie hx)))⟩,
    spe_100, fun φ h => E.comm φ (bracket_span_le fun A hA => ?_), rfl, sk, toK _ hs.2.2,
    ((polynomial_continuity_2 g 𝔨 s local_test_mul_left).2.2.2.1 _ (small_range_sequence_spec as)).1.2 fun Y ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ => ?_⟩
  · change arithmetic_analytic_parametrization_base_change ℝ φ * arithmetic_analytic_parametrization_base_change ℝ A - arithmetic_analytic_parametrization_base_change ℝ A * arithmetic_analytic_parametrization_base_change ℝ φ ∈ _
    rw [← matrix_condition_base_change_mul, ← matrix_condition_base_change_mul, h A (u4 (u1 hA)), sub_self]; exact zero_mem _
  · change complex_of_rooted_direction_system s * Y + Y * complex_of_rooted_direction_system s = 0 at y2
    refine mem_residue_of_commutator_mem sq' as.2.2 y2 (commutator_mem_residue_space (fun A hA => mem_normalizer_iff_commutator.1 (lift_of_bounded_product _ is_semisimple_ad_of_commuting hA)) Y (directional_product_mem ?_) _ as.2.2)
    obtain ⟨X, x1, rfl⟩ : Y ∈ (derivation_residue_set 𝔥).map (LinearMap.mulLeft ℝ (arithmetic_analytic_parametrization_base_change ℝ ε)) := linear_map_mem_of_real_span LinearMap.id _ (by
      rintro _ ⟨A, hA, rfl⟩; exact ⟨_, to_real_mem_lie hA, (matrix_condition_base_change_mul ε A).symm⟩) Y mixed_anticommutator_eq_scaled_delta
    rw [LinearMap.mulLeft_apply] at y2 ⊢
    have deformed_anticommutator := add_mem x1 ((count_le_succ_height_mul_pi g 𝔥 s (small_range_sequence_spec hs)).1 X x1)
    have cubic_parameter_bound : complex_of_rooted_direction_system s * (X + complex_of_rooted_direction_system s * X * complex_of_rooted_direction_system s) + (X + complex_of_rooted_direction_system s * X * complex_of_rooted_direction_system s) * complex_of_rooted_direction_system s = 0 := by
      linear_combination (norm := noncomm_ring) sq' * X * complex_of_rooted_direction_system s + complex_of_rooted_direction_system s * X * sq'
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := weighted_monomial_mem l1 count_le_succ_height_mul_pi exists_bezout_on_zero_locus (mem_subfield_of_algebraic_sequence _ (mem_residue_of_commutator_mem sq' valuation_threshold_1 cubic_parameter_bound (triple_sub_one_mul_eq_zero _ deformed_anticommutator _ valuation_threshold_1)))
    have four_tuple_coordinates := E.kill _ z fun x hx => map_span_mem_of_generators_1 (LinearMap.mulRight ℝ z) ⊥ (fun x hx => eq_of_coefficient_map_eq l1 exists_affine_fourth_power_repr count_le_succ_height_mul_pi exists_bezout_on_zero_locus (unit_equation_ratio_height_le cubic_parameter_bound)
      (fun y hy => (determinant_product_equations_of_fintype y hy).1) (to_real_mem_lie (power_series_ideal_1 x hx)) (by rw [← matrix_condition_base_change_mul, sq x hx, matrix_base_change_zero])) x (hS.le hx)
    convert map_zeta_ratio_inv_action using 1
    linear_combination (norm := noncomm_ring) E.unit _ map_zeta_ratio_inv_action + four_tuple_coordinates - relation_idempotent_presentation * X * complex_of_rooted_direction_system s - y2 * complex_of_rooted_direction_system s + arithmetic_analytic_parametrization_base_change ℝ ε * X * sq'

end is_admissible_matrix.galois_equivariant_correspondence_growth.G
