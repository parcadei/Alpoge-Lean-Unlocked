import P.ExistsUniformTraceBound_M07346

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.finite_place_chordal_distance_properties.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem up {x y : ℝ} {a : ℕ} (hx : 2 ≤ x) (h0 : 0 ≤ y) (h : y ≤ x ^ a) (c : ℕ) :
    (y + 2) ^ c ≤ x ^ ((a + 2) * c) := by
  rw [pow_mul, pow_add]
  have := one_le_pow₀ (n := a) (one_le_two.trans hx)
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hx 2) (zero_le_one.trans this)
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem count_1 {ι α : Type} [Fintype ι] [Nonempty α] (P : ℕ) (Φ : (ι → ℤ) → α → Prop)
    (h : ∀ d p q, Φ d p → Φ d q → p = q) : ∃ S : Finset α, S.card ≤ (2 * P + 1) ^ Fintype.card ι ∧
      ∀ d p, (∀ i, |(d i : ℝ)| ≤ P) → Φ d p → p ∈ S := by
  classical
  refine ⟨(Fintype.piFinset fun _ => Finset.Icc (-P : ℤ) P).image fun d => Classical.epsilon (Φ d),
    Finset.card_image_le.trans (le_of_eq ?_), fun d p h1 h2 => Finset.mem_image.2 ⟨d,
      Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast h1 i)),
      h d _ _ (Classical.epsilon_spec ⟨p, h2⟩) h2⟩⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
  congr 1
  omega

theorem exists_common_valuation_denominator (h1 : coefficientNorm_1) (h3 : period_coordinate_list) (h4 : exponential_coordinate_list) (d1 : integral_extension_condition_3) (determinant_product_equations_of_fintype : MatrixSubmoduleGeometry.polynomial_identity_property_1) (determinant_bounds_of_local_subgroups : valuation_normalization_condition) {c : ℝ} (hc : 0 < c) :
    ∃ a : ℕ, ∀ (𝔫 : Lie g) τ (X : ℕ) (x : ℝ), X + 2 ≤ x → Med_100 c τ → lie_subspace_compatible 𝔫 τ → subalgebra_compatibility (optional_place_transition 𝔫) X →
    ∃ (𝔷 : Lie g) (D : ℕ), lie_subspace_compatible 𝔷 τ ∧ (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) ∧
      (∀ Y, PlaceSpecialization Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ derivation_residue_set 𝔷) ∧ subalgebra_compatibility (optional_place_transition 𝔷) D ∧ D ≤ x ^ a := by
  obtain ⟨κ, H⟩ := determinant_bounds_of_local_subgroups g c hc
  obtain ⟨b, Z⟩ := determinant_product_equations_of_fintype (power_series_order_ideal g)
  obtain ⟨-, ⟨𝔰, s1, s2⟩, -, mul_vec_eq_zero_of_det_ne_zero, -⟩ := h4 g
  refine ⟨(((κ + 2) * b + 2) * b + 2) * κ, fun 𝔫 τ X x hx r n d => ?_⟩
  obtain ⟨𝔷, map_zeta_ratio_inv_action, unit_equation_ratio_height_le⟩ := mul_vec_eq_zero_of_det_ne_zero (optional_place_transition 𝔫)
  have n' : lie_subspace_compatible (𝔰 ⊓ 𝔷) τ := ⟨r.1, fun A hA => (s1 A).1 hA.1, fun A hA => (derivation_residue_inf h4 _ _).ge
    ⟨((h3 g).2.2 𝔰).2.2.1 _ ((s2 _).2 ((h1 g).1 τ r.1).2.1) _ (mem_real_span_of_rational_duals hA.1), (unit_equation_ratio_height_le _).2 fun B hB => by
      have k := (unit_equation_ratio_height_le _).1 (mem_real_span_of_rational_duals hA.2)
      linear_combination (norm := noncomm_ring) complex_of_rooted_direction_system τ * k B hB - k B hB * complex_of_rooted_direction_system τ -
        ad_mul_vec_eq_zero_of_mem k (n.2.2 B hB)⟩⟩
  obtain ⟨-, a1, a2⟩ := Z ((X + 2) ^ κ) (by positivity)
  obtain ⟨D, evr_100, blm_100⟩ := (H _ τ n').2 _ (by positivity) ((Z (((X + 2) ^ κ + 2) ^ b)
    (by positivity)).2.2 𝔰.toSubmodule 𝔷.toSubmodule (by
      convert a1 _ (d1 g).1 using 1
      refine Set.ext fun A => (s1 A).trans ?_
      change _ ↔ Aᵀ * exists_derivation_over_algebraic_extension _ + exists_derivation_over_algebraic_extension _ * A = 0
      rw [← zero_sub, matrix_extension_sub, map_symplectic_form_rat_1, show exists_derivation_over_algebraic_extension (0 : upper_half_plane_relation g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
        zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, PlaceSpecialization]) (by
      convert (a2 𝔫.toSubmodule ⊥ ((H 𝔫 τ n).1 X r d) fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
      exact Set.ext fun A => (map_zeta_ratio_inv_action A).trans (forall₂_congr fun B _ => sub_eq_zero.symm))).2.1
  have deformed_anticommutator : 2 ≤ x := le_trans (le_add_of_nonneg_left X.cast_nonneg) hx
  exact ⟨_, D, n', fun A hA B hB => ((map_zeta_ratio_inv_action B).1 hB.2 A hA).symm, fun Y mixed_anticommutator_eq_scaled_delta y2 => (derivation_residue_inf h4 _ _).ge
    ⟨(s2 Y).2 mixed_anticommutator_eq_scaled_delta, (unit_equation_ratio_height_le Y).2 y2⟩, evr_100, blm_100.trans (up deformed_anticommutator (by positivity) (up deformed_anticommutator (by positivity)
      (up deformed_anticommutator (by positivity) (pow_le_pow_left₀ (by positivity) hx κ) b) b) κ)⟩

theorem tensor_projection_error_le (h3 : period_coordinate_list) (h5 : lie_trace_nondegeneracy) {𝔩 h_arg_6425 : Lie g} {τ τ' N v} (h : lie_subspace_compatible 𝔩 τ) (h' : lie_subspace_compatible h_arg_6425 τ')
    (p : HomogeneousMetricData 𝔩 N v) (p' : HomogeneousMetricData h_arg_6425 N v) : 𝔩 ≤ h_arg_6425 := fun A hA => (((h3 g).2.2 h_arg_6425).2.1 A).1
  (((derivation_residue_set h_arg_6425).smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne')).1
    (((h5 g 𝔩 τ h).2.2.2.2.2 N v p).2.1 _ (mem_real_span_of_rational_duals hA) ▸ ((h5 g h_arg_6425 τ' h').2.2.2.2.2 N v p').1 _))

theorem conjugate_mem_residue_set {γ : GermExpressionBound g} {𝔩 h_arg_6425 : Lie g} (h : RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_6425) {Y} (hY : Y ∈ derivation_residue_set 𝔩) :
    real_matrix_of_int γ.1 * Y * real_matrix_of_int γ⁻¹.1 ∈ derivation_residue_set h_arg_6425 :=
  mul_vec_mem_of_generators (P := (derivation_residue_set h_arg_6425).comap (LinearMap.mulRight ℝ (real_matrix_of_int γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (real_matrix_of_int γ.1)))
    (fun A hA => by
      have := mem_real_span_of_rational_duals ((h A).1 hA)
      rwa [← inverse_matrix_mul_self, to_real_mul, to_real_mul, to_real_of_int, to_real_of_int] at this) hY

theorem complex_pair_conjugate (h2 : nondegenerate_matrix_conditions) {γ : GermExpressionBound g} {𝔩 h_arg_6425 : Lie g} (h : RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_6425) {t τ} (hτ : τ ∈ exi_130 g)
    (p : ComplexVectorPairData 𝔩 t τ) : ComplexVectorPairData h_arg_6425 (γ.1 * t * γ⁻¹.1) (arithmeticAction_1 γ.1 τ) := by
  have ist_101 : exists_derivation_over_algebraic_extension γ⁻¹.1 * exists_derivation_over_algebraic_extension γ.1 = 1 := by rw [← germ_value_mul, inverse_product_iterate_bound, extension_map_one]
  have ite_101 := mul_eq_one_comm.1 ist_101
  have ite_102 := real_matrix_inv_mul γ
  simp only [RationalAndLocalMatrixData, ← inverse_matrix_mul_self] at h
  rw [ComplexVectorPairData, germ_value_mul, germ_value_mul, symplectic_action_mem_and_intertwine h2 γ hτ]
  refine ⟨(h _).1 p.1, fun A' hA e => ?_⟩
  obtain ⟨A, rfl⟩ : ∃ A, A' = exists_derivation_over_algebraic_extension γ.1 * A * exists_derivation_over_algebraic_extension γ⁻¹.1 := ⟨exists_derivation_over_algebraic_extension γ⁻¹.1 * A' * exists_derivation_over_algebraic_extension γ.1, by
    rw [mul_assoc, mul_assoc, ite_101, mul_one, ← mul_assoc, ite_101, one_mul]⟩
  have := p.2 A ((h A).2 hA) (by
    simpa only [← mul_assoc, ist_101, one_mul, show ∀ x, x * exists_derivation_over_algebraic_extension γ⁻¹.1 * exists_derivation_over_algebraic_extension γ.1 = x from fun x => by
      rw [mul_assoc, ist_101, mul_one]] using congrArg (fun x => exists_derivation_over_algebraic_extension γ⁻¹.1 * x * exists_derivation_over_algebraic_extension γ.1) e)
  rw [to_real_mul, to_real_mul, to_real_of_int, to_real_of_int]
  linear_combination (norm := noncomm_ring) real_matrix_of_int γ.1 * (this + complex_of_rooted_direction_system τ * ite_102 * toR A - toR A * ite_102 * complex_of_rooted_direction_system τ) *
    real_matrix_of_int γ⁻¹.1

theorem exists_common_exceptional_integer (h1 : coefficientNorm_1) (h5 : lie_trace_nondegeneracy) (hlo_156 : lie_normalizer_reduction_2) {𝔫 𝔷 : Lie g} {τ D v} (h : ultrafilter_bounded 𝔫 τ) (hz : lie_subspace_compatible 𝔷 τ)
    (hc : ∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A)
    (hm : ∀ Y, PlaceSpecialization Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ derivation_residue_set 𝔷) (p : HomogeneousMetricData 𝔷 D v) :
    (D : ℝ) • complex_of_rooted_direction_system τ - cont_diff_at_complex_linear_apply (real_matrix_of_int v) (complex_of_rooted_direction_system τ) ∈ derivation_residue_set 𝔫 := by
  obtain ⟨A, a1, a2⟩ := (h5 g 𝔫 τ h.1).2.2.2.2.1
  obtain ⟨-, q0, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, -⟩ : (∀ Y, cont_diff_at_complex_linear_apply (real_matrix_of_int v) Y ∈ derivation_residue_set 𝔷) ∧ (∀ Y ∈ derivation_residue_set 𝔷, cont_diff_at_complex_linear_apply (real_matrix_of_int v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (cont_diff_at_complex_linear_apply (real_matrix_of_int v) Y * Z).trace = (Y * cont_diff_at_complex_linear_apply (real_matrix_of_int v) Z).trace) ∧ _ := q D v p
  have m := hm (complex_of_rooted_direction_system τ - A) (by
    have s1 : _ = _ := ((h1 g).1 τ h.1.1).2.1
    have s2 : _ = _ := specialization_of_upper_half_plane h.1.2.1 a1
    rw [PlaceSpecialization, transpose_sub]
    linear_combination (norm := noncomm_ring) s1 - s2) fun B hB => (a2 _ (mem_real_span_of_rational_duals hB)).1
  have k : ∀ Z ∈ derivation_residue_set 𝔷, (A * Z).trace = 0 := fun Z int_109 => trace_mul_eq_zero_of_mem (fun B hB => by
    rw [trace_mul_comm]
    refine trace_mul_eq_zero_of_mem (fun C hC => ?_) a1
    rw [← to_real_mul, trace_to_real_1, Rat.cast_eq_zero]
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ B))).2 ?_
      (((hlo_156 g 𝔫 τ).2 h).2.1 C hC)
    rintro _ ⟨a, ha, b, -, rfl⟩
    change (B * (a * b - b * a)).trace = 0
    rw [← trace_commutator_mul, hc a ha B hB, sub_self, zero_mul, trace_zero]) int_109
  have := q0 _ (sub_mem (bracket_quadratic_form_le (complex_of_rooted_direction_system τ)) (Submodule.smul_mem _ (D : ℝ) m)) fun Z int_109 => by
    rw [sub_mul, trace_sub, eva_104, definable_formula_exists_arrays Z int_109, mul_smul_comm, smul_mul_assoc, sub_mul, smul_sub, trace_sub,
      trace_smul _ (A * Z), k Z int_109, smul_zero, sub_zero, sub_self]
  rw [sub_eq_zero.1 this, ← smul_sub, sub_sub_cancel]
  exact Submodule.smul_mem _ _ a1

theorem matrix_submodule_bound_combined (h1 : coefficientNorm_1) (h2 : nondegenerate_matrix_conditions) (h3 : period_coordinate_list) (h4 : exponential_coordinate_list) (h5 : lie_trace_nondegeneracy) (h_loc_102 : polynomial_continuity_condition_17) (hlo_156 : lie_normalizer_reduction_2) (h12 : continuous_polynomial_condition_36)
    (determinant_product_equations_of_pos : binary_relation_polynomials) (det_102 : obs_100) (separating_coordinates_smul : unlikely_intersection_height_bound) (d1 : integral_extension_condition_3) (determinant_product_equations_of_fintype : MatrixSubmoduleGeometry.polynomial_identity_property_1) (determinant_bounds_of_local_subgroups : valuation_normalization_condition) (ta : analytic_subfield_condition_6) (tb : analytic_subfield_condition_1) : AdjointGeneratingTriple :=
    fun g c hc => by
  obtain ⟨a, Ha⟩ := exists_common_valuation_denominator (g := g) h1 h3 h4 d1 determinant_product_equations_of_fintype determinant_bounds_of_local_subgroups hc
  obtain ⟨C1, H1⟩ := ta g c hc
  obtain ⟨card_common_zeros_le_of_not_dvd, H2⟩ := separating_coordinates_smul g c hc
  obtain ⟨c', hc', w⟩ := determinant_product_equations_of_pos g c hc
  obtain ⟨vanishing_of_many_curve_points_2, binary_cubic_covariant⟩ := det_102 (power_series_order_ideal g) c' hc'
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (max C1 card_common_zeros_le_of_not_dvd) (max vanishing_of_many_curve_points_2 1)) (one_lt_two (α := ℝ))
  simp only [max_lt_iff] at hk
  let ι := Option ((power_series_order_ideal g × power_series_order_ideal g) × power_series_order_ideal g × power_series_order_ideal g ⊕ (power_series_order_ideal g × power_series_order_ideal g) × power_series_order_ideal g × power_series_order_ideal g ⊕ power_series_order_ideal g × power_series_order_ideal g)
  refine ⟨(k + (a + 1) * 2 + 2) * Fintype.card ι, fun τ X Y r => ?_⟩
  obtain ⟨S, S1, paired_coordinate_locus_1⟩ := count_1 ((X + Y + 2) ^ (k + (a + 1) * 2)) (fun (d : ι → ℤ) (p : WittCoordinateLift g) =>
    ∃ 𝔩, lie_subspace_compatible 𝔩 p ∧ HomogeneousMetricData 𝔩 X (of fun i j => d (some (.inr (.inl (i, j))))) ∧
      ComplexVectorPairData 𝔩 (of fun i j => d (some (.inr (.inr (i, j))))) p ∧ (d none : ℝ) ≠ 0 ∧
      (d none : ℝ) • complex_of_rooted_direction_system p - cont_diff_at_complex_linear_apply (real_matrix_of_int (of fun i j => d (some (.inl (i, j))))) (complex_of_rooted_direction_system τ) ∈ derivation_residue_set 𝔩) (by
    rintro d p q ⟨𝔩, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ ⟨h_arg_6425, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, -, normal_level_polynomial_bound⟩
    obtain rfl := le_antisymm (tensor_projection_error_le h3 h5 p1 bracket_quadratic_form_le p2 definable_formula_exists_arrays) (tensor_projection_error_le h3 h5 bracket_quadratic_form_le p1 definable_formula_exists_arrays p2)
    refine tb g 𝔩 _ q p bracket_quadratic_form_le ⟨p1.1, ((derivation_residue_set 𝔩).smul_mem_iff transpose_mul_form_eq_form_mul).1 ?_⟩ eva_104 projection_eq_of_bracket_eq_zero
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem closed_pair_orbit_bound normal_level_polynomial_bound)
  refine ⟨S, S1.trans ?_, fun 𝔫 t τ' γ h d hw p hY r' => ?_⟩
  · rw [pow_mul _ (_ + 2), pow_add _ _ 2]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.one_le_pow (k + (a + 1) * 2) (X + Y + 2) (by omega)
    have := Nat.mul_le_mul_left ((X + Y + 2) ^ (k + (a + 1) * 2))
      (Nat.pow_le_pow_left (Nat.le_add_left 2 (X + Y)) 2)
    omega
  have first_variable_not_mem_ideal : (0 : ℝ) ≤ X := X.cast_nonneg
  have pol_105 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  obtain ⟨𝔷, D, map_zeta_ratio_inv_action, unit_equation_ratio_height_le, four_tuple_coordinates, h_loc_6351, h_le_5733⟩ := Ha 𝔫 τ X (X + Y + 2) (by linarith) r h.1 d
  obtain ⟨v, complex_coordinate_components⟩ := ((h5 g 𝔷 τ map_zeta_ratio_inv_action).2.2.2.1 D).1 h_loc_6351
  obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨𝔩, exists_alg_equiv_of_fixed_values⟩ := a1 𝔫
  obtain ⟨-, a3, le_one_sub_inv_mul⟩ := a2 _ _ exists_alg_equiv_of_fixed_values
  have n' := (le_one_sub_inv_mul τ' hw.1).1 ((h_loc_102 g 𝔫 τ h.1).2.1 τ' hw).1
  rw [← (h2 g).1] at n'
  obtain ⟨v', evr_100, blm_100⟩ := H2 𝔩 _ X r' n' (a3 γ rfl X d)
  have p' := complex_pair_conjugate h2 exists_alg_equiv_of_fixed_values hw.1 p
  refine paired_coordinate_locus_1 (fun o => o.elim D (Sum.elim (fun i => (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v) i.1 i.2)
    (Sum.elim (fun i => v' i.1 i.2) fun i => (γ.1 * t * γ⁻¹.1) i.1 i.2))) _ ?_
    ⟨𝔩, n', ⟨d.1, blm_100⟩, p', by simpa using h_loc_6351.1.ne', ?_⟩
  · have x1 : (1 : ℝ) ≤ X + Y + 2 := by linarith
    have e1 := le_self_pow₀ x1 a.succ_ne_zero
    have e2 := h_le_5733.trans (pow_le_pow_right₀ x1 a.le_succ)
    have spe_100 := le_self_pow₀ (x1.trans e1) two_ne_zero
    have fin : ∀ {s C y : ℝ}, s ≤ C * y → C < 2 ^ k → 0 ≤ y → y ≤ ((X + Y + 2) ^ (a + 1)) ^ 2 →
        s ≤ ((X + Y + 2) ^ (k + (a + 1) * 2) : ℕ) := fun h0 h1 h2 h3 => h0.trans (by
      push_cast
      rw [pow_add _ k, pow_mul]
      exact mul_le_mul (h1.le.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) h3 h2
        (by positivity))
    rintro (_ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · exact fin (by simp) hk.2.2 D.cast_nonneg (e2.trans spe_100)
    · refine fin ?_ hk.1.1 (sq_nonneg _) (pow_le_pow_left₀ D.cast_nonneg e2 2)
      have := H1 𝔫 𝔷 τ τ' γ D v r h.1 map_zeta_ratio_inv_action unit_equation_ratio_height_le hw r' complex_coordinate_components j.1 j.2 i.1 i.2
      rwa [← transpose_transpose γ⁻¹.1, ← kronecker_apply_1, ← mul_mem_of_gap_induction, matrix_action_single_1] at this
    · exact fin (evr_100 i j) hk.1.2 (sq_nonneg _) (pow_le_pow_left₀ first_variable_not_mem_ideal (le_trans (by linarith) e1) 2)
    · have u := (isUnit_iff_isUnit_det _).1 ((h1 g).1 _ r'.1).2.2.1.isUnit
      have s : _ = _ := specialization_of_upper_half_plane n'.2.1 (mem_real_span_of_rational_duals p'.1)
      have s' := p'.2 _ p'.1 rfl
      rw [to_real_of_int] at s s'
      have e : (real_matrix_of_int (γ.1 * t * γ⁻¹.1))ᵀ * finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ') =
          -(finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ') * real_matrix_of_int (γ.1 * t * γ⁻¹.1)) := by
        rw [finite_type_of_open_fiber_point]
        linear_combination (norm := noncomm_ring) -(s * complex_of_rooted_direction_system (arithmeticAction_1 γ.1 τ')) - J (Fin g) ℝ * s'
      refine fin (binary_cubic_covariant _ _ (Y + 1) {γ.1 * t * γ⁻¹.1} (w _ r').1 (by linarith) (fun B hB => ?_) _ rfl ?_ i j)
        hk.2.1 (by linarith) (le_trans (by linarith) (e1.trans spe_100))
      · rw [hB, e, trace_mul_comm, neg_mul, mul_neg, mul_assoc (finite_type_of_open_fiber_point _), nonsing_inv_mul_cancel_left _ _ u,
          ← real_matrix_of_int_mul_3, trace_neg, ← to_real_of_int, trace_to_real_1, trace_extension, ← mul_assoc, trace_mul_comm]
        simp only [← mul_assoc, inverse_product_iterate_bound, one_mul, show ∀ x, x * γ⁻¹.1 * γ.1 = x from fun x => by
          rw [mul_assoc, inverse_product_iterate_bound, mul_one]]
        exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl)
      · rw [mul_assoc _ _ (finite_type_of_open_fiber_point _), e, mul_neg, nonsing_inv_mul_cancel_left _ _ u]
        exact neg_mem (Submodule.subset_span ⟨_, rfl, rfl⟩)
  · change ((D : ℤ) : ℝ) • _ - cont_diff_at_complex_linear_apply (real_matrix_of_int (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v)) _ ∈ _
    rw [real_matrix_of_int_mul_3, mul_mem_of_gap_induction, show real_matrix_of_int (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ) = kroneckerMap (· * ·) (real_matrix_of_int γ.1)
      (real_matrix_of_int γ⁻¹.1)ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _, kronecker_apply_1, transpose_transpose,
      symplectic_action_mem_and_intertwine h2 γ hw.1, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub, Int.cast_natCast]
    refine conjugate_mem_residue_set exists_alg_equiv_of_fixed_values ?_
    simpa only [smul_sub, sub_add_sub_cancel] using add_mem (Submodule.smul_mem _ (D : ℝ) hw.2)
      (exists_common_exceptional_integer h1 h5 hlo_156 h map_zeta_ratio_inv_action unit_equation_ratio_height_le four_tuple_coordinates complex_coordinate_components)

theorem exists_uniform_reduced_period_bound_1 (h4 : exponential_coordinate_list) (h_loc_102 : polynomial_continuity_condition_17) (h_loc_5274 : small_range_lie_subspace_laws) (determinant_product_equations_of_fintype : MatrixSubmoduleGeometry.polynomial_identity_property_1) (determinant_bounds_of_local_subgroups : valuation_normalization_condition) {c : ℝ} (hc : 0 < c) :
    ∃ κ : ℕ, ∀ (𝔫 : Lie g) τ τ₁ X N₁, Med_100 c τ₁ → lie_subspace_compatible 𝔫 τ → 𝔫 ≤ subobject_of_weighted_submodule τ → τ₁ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ → subalgebra_compatibility (optional_place_transition 𝔫) X →
      BoundedCoefficientFamily τ₁ N₁ → ∃ N, BoundedCoefficientFamily τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, H⟩ := determinant_bounds_of_local_subgroups g c hc
  obtain ⟨b, Z⟩ := determinant_product_equations_of_fintype (power_series_order_ideal g)
  refine ⟨(((κ + 2) * b + κ + 2) * b + κ + 2) * κ, fun 𝔫 τ τ₁ X N₁ r n hm hw d ⟨𝔨, ⟨a1, a2⟩, d'⟩ => ?_⟩
  have n1 := ((h_loc_102 g 𝔫 τ n).2.1 τ₁ hw).1
  have key : ∀ x ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule,
      ∀ y ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule, ∃ a ∈ 𝔫, ∃ b ∈ 𝔨 ⊓ 𝔫.normalizer,
        ∃ b' ∈ 𝔨 ⊓ 𝔫.normalizer, x * y - y * x = a + (b * b' - b' * b) := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨_, sub_mem (add_mem (𝔫.lie_mem ha ha') ((𝔫.mem_normalizer_iff b).1 hb.2 a' ha'))
      ((𝔫.mem_normalizer_iff b').1 hb'.2 a ha), b, hb, b', hb', ?_⟩
    simp only [Ring.lie_def]
    noncomm_ring
  let 𝔥 : Lie g := { 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
      exact Submodule.mem_sup.2 ⟨a, ha, _, (𝔨 ⊓ 𝔫.normalizer).lie_mem hb hb', e.symm⟩ }
  have ad : SmallRangeSequence 𝔥 τ := ⟨n.1, fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have s1 : _ = _ := n.2.1 a ha
    have s2 : _ = _ := a1.2.1 b hb.1
    rw [PlaceSpecialization, transpose_add]
    linear_combination (norm := noncomm_ring) s1 + s2, sub_sub_cancel (complex_of_rooted_direction_system τ₁) (complex_of_rooted_direction_system τ) ▸ sub_mem
      (derivation_residue_set_mono_1 (h_arg_6425 := 𝔥) (fun _ h => Submodule.mem_sup_right h) ((derivation_residue_inf h4 _ _).ge
        ⟨a1.2.2, ((h4 g).2.2.1 𝔫 _).2 n1.2.2⟩))
      (derivation_residue_set_mono_1 (h_arg_6425 := 𝔥) (fun _ h => Submodule.mem_sup_left h) hw.2)⟩
  have first_variable_not_mem_ideal : (0 : ℝ) ≤ X := X.cast_nonneg
  have is_compatible_lie_extension : (0 : ℝ) ≤ N₁ := N₁.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X + N₁ + 2 := ⟨_, rfl⟩
  have deformed_anticommutator : 2 ≤ x := by linarith
  have x1 := one_le_two.trans deformed_anticommutator
  have tripotent_period_estimate := fun a => pow_nonneg (zero_le_one.trans x1) a
  have local_congruence_of_intertwining : ∀ {U : Set (upper_half_plane_relation g ℚ)} {y : ℝ} {e a a' : ℕ}, MatrixSubmoduleGeometry.projective_point_field_condition U ((y + 2) ^ e) → 0 ≤ y →
      (y + 2) ^ e ≤ x ^ a → a ≤ a' → MatrixSubmoduleGeometry.projective_point_field_condition U (x ^ a') := fun h h0 h1 h2 =>
    (Z _ (by positivity)).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  have s1 := fun a => local_congruence_of_intertwining (a' := a + κ) ((H 𝔫 τ₁ n1).1 X r d) first_variable_not_mem_ideal
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ a)
  have s2 := local_congruence_of_intertwining ((H 𝔨 τ₁ ((h_loc_5274 g τ₁).2.1 𝔨 a1).1).1 N₁ r d') is_compatible_lie_extension
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ ((κ + 2) * b))
  have mul_vec_eq_zero_of_det_ne_zero := local_congruence_of_intertwining ((Z _ (tripotent_period_estimate _)).2.2 𝔫.toSubmodule 𝔫.toSubmodule (s1 0) (s1 0)).2.2 (tripotent_period_estimate _)
    (up deformed_anticommutator (tripotent_period_estimate _) (by rw [zero_add]) b) (Nat.le_add_right _ κ)
  have determinant_product_equations_of_pos := local_congruence_of_intertwining ((Z _ (tripotent_period_estimate _)).2.2 𝔨.toSubmodule 𝔫.normalizer.toSubmodule s2 (by
    convert mul_vec_eq_zero_of_det_ne_zero using 1
    exact Set.ext fun A => 𝔫.mem_normalizer_iff A)).2.1 (tripotent_period_estimate _) (up deformed_anticommutator (tripotent_period_estimate _) le_rfl b)
      (Nat.le_add_right _ κ)
  obtain ⟨N, evr_100, blm_100⟩ := (H 𝔥 τ ((h_loc_5274 g τ).2.1 𝔥 ad).1).2 _ (tripotent_period_estimate _)
    ((Z _ (tripotent_period_estimate _)).2.2 𝔫.toSubmodule (𝔨 ⊓ 𝔫.normalizer).toSubmodule (s1 _) determinant_product_equations_of_pos).1
  refine ⟨N, ⟨𝔥, ⟨ad, fun x hx y hy => ?_⟩, evr_100⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
    exact e ▸ add_mem (hm ha) (((h4 g).2.2.2.2 τ₁ hw.1).2 _ (sub_add_cancel (complex_of_rooted_direction_system τ₁) (complex_of_rooted_direction_system τ) ▸ add_mem
      (derivation_residue_set_mono_1 hm hw.2) ((h4 g).2.2.2.2 τ n.1).1.2.2) (a2 b hb.1 b' hb'.1))
  · exact_mod_cast hx ▸ blm_100.trans (up deformed_anticommutator (tripotent_period_estimate _) le_rfl κ)

theorem polynomial_criterion_of_valuation_reduction (pow_100 : valuation_reduction_principle) (h2 : nondegenerate_matrix_conditions) (h4 : exponential_coordinate_list) (h_loc_102 : polynomial_continuity_condition_17) (h_loc_5274 : small_range_lie_subspace_laws) (h12 : continuous_polynomial_condition_36) (determinant_product_equations_of_fintype : MatrixSubmoduleGeometry.polynomial_identity_property_1) (level_subgroup_of_matrix_and_polynomial : level_subgroup)
    (determinant_bounds_of_local_subgroups : valuation_normalization_condition) : prime_local_pairing_lower_bounds := fun g => by
  obtain ⟨c, hc, R⟩ := pow_100 g
  obtain ⟨κ, H⟩ := exists_uniform_reduced_period_bound_1 (g := g) h4 h_loc_102 h_loc_5274 determinant_product_equations_of_fintype determinant_bounds_of_local_subgroups hc
  refine ⟨κ, fun 𝔫 τ τ₁ X N₁ n hm hw d x => ?_⟩
  obtain ⟨γ, r⟩ := R τ₁ hw.1
  have s := ((h2 g).2.1 γ).1
  obtain ⟨a1, a0, a2⟩ := h12 g _ s
  obtain ⟨𝔩, exists_alg_equiv_of_fixed_values⟩ := a1 𝔫
  obtain ⟨-, a3, le_one_sub_inv_mul⟩ := a2 _ _ exists_alg_equiv_of_fixed_values
  obtain ⟨iterate_two_pow_le_ack, -, -, iterate_ack_le_higher_ack, -⟩ := le_one_sub_inv_mul τ n.1
  have u : IsUnit (exists_derivation_over_algebraic_extension γ.1).det := SymplecticGroup.symplectic_det s
  obtain ⟨N, evr_100, blm_100⟩ := H 𝔩 _ _ X N₁ r (iterate_two_pow_le_ack n) (fun A hA => by
    have e : exists_derivation_over_algebraic_extension γ.1 * ((exists_derivation_over_algebraic_extension γ.1)⁻¹ * (A * exists_derivation_over_algebraic_extension γ.1)) * (exists_derivation_over_algebraic_extension γ.1)⁻¹ = A := by
      rw [mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    exact e ▸ ((a0 τ n.1).1 _).1 (hm ((exists_alg_equiv_of_fixed_values _).2 (e.symm ▸ hA)))) (iterate_ack_le_higher_ack.subset ⟨τ₁, hw, ((h2 g).1 _ _).symm⟩)
    (a3 γ rfl X d) ((level_subgroup_of_matrix_and_polynomial g γ τ₁).1 N₁ x)
  have := (level_subgroup_of_matrix_and_polynomial g γ⁻¹ _).1 N evr_100
  rw [(h2 g).1, ← (((h2 g).2.2.2 _ s).2 τ n.1).2.2 _ ((h2 g).2.1 γ⁻¹).1, ← germ_value_mul, inverse_product_iterate_bound, extension_map_one,
    ((h2 g).2.2.1 τ).1] at this
  exact ⟨N, this, blm_100⟩

end SiegelGeometry.finite_place_chordal_distance_properties.T
