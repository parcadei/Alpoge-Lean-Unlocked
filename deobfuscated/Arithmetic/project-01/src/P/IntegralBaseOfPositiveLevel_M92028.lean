import P.MatrixSubmoduleBoundCombined_M95602

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.finite_place_chordal_distance_properties.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem sta_101 (h1 : coefficientNorm_1) (h5 : lie_trace_nondegeneracy) (h_loc_102 : polynomial_continuity_condition_17) {𝔩 𝔫 : Lie g} {τ} (h : 𝔩 ≤ 𝔫) (n : lie_subspace_compatible 𝔩 τ) (n' : lie_subspace_compatible 𝔫 τ)
    (hw : analytic_sequence_of_auxiliary_hypotheses 𝔩 τ = analytic_sequence_of_auxiliary_hypotheses 𝔫 τ) {A} (hA : A ∈ 𝔫) : ∃ B ∈ 𝔩, complex_of_rooted_direction_system τ * toR (A - B) = toR (A - B) * complex_of_rooted_direction_system τ := by
  obtain ⟨-, q0, ⟨N, hN, d⟩, -⟩ := h5 g 𝔩 τ n
  obtain ⟨m, A', hm, e⟩ := eval_weighted_homogeneous_scale A
  obtain ⟨B, evr_100, blm_100⟩ := d A'
  have s := mul_ne_zero (show (N : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hN.ne') hm
  have def_100 : ((N : ℚ) * m)⁻¹ • exists_derivation_over_algebraic_extension B ∈ 𝔩 := 𝔩.toSubmodule.smul_mem _ evr_100
  have derivation_coordinate_eq_sum := ((h1 g).1 τ n.1).1
  refine ⟨_, def_100, (sub_eq_zero.1 (q0 _ (sub_mem_comm_iff.1 (((h_loc_102 g 𝔫 τ n').2.2.2.1 𝔩 n).1.1 hw.ge
    ⟨ad_stable_of_generators n' (mem_real_span_of_rational_duals (sub_mem hA (h def_100))), ?_⟩)) fun Z int_109 => ?_)).symm⟩
  · generalize toR _ = C
    change complex_of_rooted_direction_system τ * (complex_of_rooted_direction_system τ * C - C * complex_of_rooted_direction_system τ) + (complex_of_rooted_direction_system τ * C - C * complex_of_rooted_direction_system τ) * complex_of_rooted_direction_system τ = 0
    linear_combination (norm := noncomm_ring) derivation_coordinate_eq_sum * C - C * derivation_coordinate_eq_sum
  · rw [trace_commutator_mul]
    refine trace_mul_eq_zero_of_mem (fun Y hY => ?_) (ad_stable_of_generators n int_109)
    rw [← to_real_mul, trace_to_real_1, Rat.cast_eq_zero, ← smul_eq_zero_iff_right s, ← trace_smul,
      ← smul_mul_assoc, smul_sub, smul_inv_smul₀ s, mul_smul, ← e, blm_100 Y hY]

theorem commute_of_mem_subobject (h4 : exponential_coordinate_list) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) {C A} (hC : complex_of_rooted_direction_system τ * toR C = toR C * complex_of_rooted_direction_system τ)
    (hA : A ∈ subobject_of_weighted_submodule τ) : A * C = C * A := by
  obtain ⟨𝔷, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (h4 g).2.2.2.1 {C}
  exact (map_zeta_ratio_inv_action A).1 (((h4 g).2.2.2.2 τ h).2 𝔷 ((determinant_product_equations_of_fintype _).2 fun B hB => hB ▸ hC) hA) C rfl

theorem continuous_polynomial_of_lie_reduction (h1 : coefficientNorm_1) (h_loc_6392 : period_coordinate_list) (h4 : exponential_coordinate_list) (h5 : lie_trace_nondegeneracy) (h_loc_102 : polynomial_continuity_condition_17) (hlo_156 : lie_normalizer_reduction_2) (h_loc_5274 : small_range_lie_subspace_laws) : coordinate_algebra_intermediate_integrality :=
    fun g τ hτ => by
  obtain ⟨m1, dot_product_singleton_words⟩ := (h4 g).2.2.2.2 τ hτ
  have n := ((h_loc_5274 g τ).2.1 _ m1).1
  have derivation_coordinate_eq_sum := ((h1 g).1 τ hτ).1
  refine ⟨(h5 g _ τ n).2.2.1.imp fun N d => ⟨_, ⟨m1, fun A a B b => (subobject_of_weighted_submodule τ).lie_mem a b⟩, d⟩,
    fun 𝔥 ⟨a1, a2⟩ => ?_, ((hlo_156 g _ τ).1 n).imp fun 𝔩 h => ⟨h.2.1, h.1, h.2.2.1⟩,
    fun 𝔩 h A => sta_101 h1 h5 h_loc_102 h.2.1 h.1.1 n h.2.2, fun 𝔫 p hm n' => ?_⟩
  · rw [sd, dyadic_quadratic_valuation_bound, dyadic_quadratic_valuation_bound, show derivation_residue_set 𝔥 ⊓ dist_le_of_approximates_linear τ = derivation_residue_set (subobject_of_weighted_submodule τ) ⊓ dist_le_of_approximates_linear τ from le_antisymm (fun Y hY => ⟨?_, hY.2⟩)
      (inf_le_inf_right _ (derivation_residue_set_mono_1 (dot_product_singleton_words 𝔥 a1.2.2)))]
    have k : complex_of_rooted_direction_system τ * Y - Y * complex_of_rooted_direction_system τ ∈ derivation_residue_set (subobject_of_weighted_submodule τ) := mul_vec_mem_of_generators (P := (derivation_residue_set (subobject_of_weighted_submodule τ)).comap (LinearMap.mulRight ℝ Y -
      LinearMap.mulLeft ℝ Y)) (fun A hA => mul_vec_mem_of_generators (P := (derivation_residue_set (subobject_of_weighted_submodule τ)).comap (LinearMap.mulLeft ℝ (toR A) -
        LinearMap.mulRight ℝ (toR A))) (fun B hB => by
          have := mem_real_span_of_rational_duals (a2 A hA B hB)
          rwa [to_real_sub, to_real_mul, to_real_mul] at this) hY.1) a1.2.2
    have ha : complex_of_rooted_direction_system τ * Y + Y * complex_of_rooted_direction_system τ = 0 := hY.2
    have := ad_stable_of_generators n k
    rw [show complex_of_rooted_direction_system τ * (complex_of_rooted_direction_system τ * Y - Y * complex_of_rooted_direction_system τ) - (complex_of_rooted_direction_system τ * Y - Y * complex_of_rooted_direction_system τ) * complex_of_rooted_direction_system τ = -(4 • Y) by
      linear_combination (norm := noncomm_ring) 3 • (derivation_coordinate_eq_sum * Y) + Y * derivation_coordinate_eq_sum - 2 • (complex_of_rooted_direction_system τ * ha), neg_mem_iff,
      ← Nat.cast_smul_eq_nsmul ℝ] at this
    exact ((derivation_residue_set _).smul_mem_iff (by simp)).1 this
  · obtain ⟨𝔩, l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr⟩ := (hlo_156 g 𝔫 τ).1 n'
    refine le_antisymm l1 (fun A hA => (Submodule.span_le (p := 𝔩.toSubmodule)).2 ?_ (p hA)) ▸ exists_square_decomposition_of_quartic
    rintro _ ⟨A, hA, A', hA', rfl⟩
    obtain ⟨B, evr_100, blm_100⟩ := sta_101 h1 h5 h_loc_102 l1 exists_square_decomposition_of_quartic.1 n' exi_119 hA'
    rw [show A * A' - A' * A = A * B - B * A by
      linear_combination (norm := noncomm_ring) commute_of_mem_subobject h4 hτ blm_100 (hm hA)]
    exact (𝔩.mem_normalizer_iff A).1 (exists_affine_fourth_power_repr hA) B evr_100

theorem matrix_bound_of_auxiliary_estimates (h4 : exponential_coordinate_list) (h_loc_5274 : small_range_lie_subspace_laws) (d1 : integral_extension_condition_3) (determinant_product_equations_of_fintype : MatrixSubmoduleGeometry.polynomial_identity_property_1) (determinant_bounds_of_local_subgroups : valuation_normalization_condition) (continuous_polynomial_of_lie_reduction : coordinate_algebra_intermediate_integrality) : divisor_count_cube_bound_1 := fun g c hc => by
  obtain ⟨κ, H⟩ := determinant_bounds_of_local_subgroups g c hc
  obtain ⟨b, Z⟩ := determinant_product_equations_of_fintype (power_series_order_ideal g)
  obtain ⟨-, ⟨𝔰, s1, -⟩, -, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := h4 g
  refine ⟨(((b + 1 + 2) * b + b + 2) * b + κ + 2) * κ, fun 𝔩 τ N X r h d hX cont_diff_at_smul_fderiv_apply => ?_⟩
  obtain ⟨𝔢, e1, -⟩ := mul_vec_eq_zero_of_det_ne_zero (optional_place_transition (subobject_of_weighted_submodule τ))
  obtain ⟨𝔷, map_zeta_ratio_inv_action, -⟩ := mul_vec_eq_zero_of_det_ne_zero (optional_place_transition 𝔢)
  obtain ⟨m1, -⟩ := determinant_product_equations_of_pos τ r.1
  have e2 : ∀ A, A ∈ 𝔢 ↔ complex_of_rooted_direction_system τ * toR A = toR A * complex_of_rooted_direction_system τ := fun A => (e1 A).trans
    ⟨fun h => (ad_mul_vec_eq_zero_of_mem (fun B hB => by rw [← to_real_mul, h B hB, to_real_mul]) m1.2.2).symm,
      fun h B hB => (commute_of_mem_subobject h4 r.1 h hB).symm⟩
  have key : ∀ x ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule,
      ∀ y ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule, x * y - y * x ∈ 𝔩 := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    rw [show (a + b) * (a' + b') - (a' + b') * (a + b) = a * a' - a' * a by
      linear_combination (norm := noncomm_ring) (e1 b).1 hb.2.1 a' (h.2.1 ha') -
        (e1 b').1 hb'.2.1 a (h.2.1 ha) + (map_zeta_ratio_inv_action b).1 hb.2.2 b' hb'.2.1]
    exact 𝔩.lie_mem ha ha'
  let 𝔥 : Lie g := { 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule with
    lie_mem' := fun {x y} hx hy => Submodule.mem_sup_left (key x hx y hy) }
  have ad : SmallRangeSequence 𝔥 τ := ⟨r.1, fun x hx => (s1 x).1 (sup_le (a := 𝔩.toSubmodule)
    (b := (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule) (c := 𝔰.toSubmodule) (fun A hA => (s1 A).2 (h.1.1.2.1 A hA)) (fun A hA => hA.1) hx), derivation_residue_set_mono_1 (h_arg_6425 := 𝔥) (fun A hA => by
      obtain ⟨B, evr_100, blm_100⟩ := (continuous_polynomial_of_lie_reduction g τ r.1).2.2.2.1 𝔩 h A hA
      have := sub_mem hA (h.2.1 evr_100)
      exact Submodule.mem_sup.2 ⟨B, evr_100, A - B, ⟨(s1 _).2 (m1.2.1 _ this), (e2 _).2 blm_100, (map_zeta_ratio_inv_action _).2
        fun C hC => ((e1 C).1 hC _ this).symm⟩, add_sub_cancel _ _⟩) m1.2.2⟩
  have first_variable_not_mem_ideal := N.cast_nonneg.trans hX
  have deformed_anticommutator : 2 ≤ X + 2 := by linarith
  have x1 := one_le_two.trans deformed_anticommutator
  have tripotent_period_estimate := fun a => pow_nonneg (zero_le_one.trans x1) a
  have local_congruence_of_intertwining : ∀ {U : Set (upper_half_plane_relation g ℚ)} {y : ℝ} {a a' : ℕ}, MatrixSubmoduleGeometry.projective_point_field_condition U y → 0 ≤ y →
      y ≤ (X + 2) ^ a → a ≤ a' → MatrixSubmoduleGeometry.projective_point_field_condition U ((X + 2) ^ a') := fun h h0 h1 h2 =>
    (Z _ h0).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  replace cont_diff_at_smul_fderiv_apply : MatrixSubmoduleGeometry.projective_point_field_condition (optional_place_transition 𝔢) X := by
    convert cont_diff_at_smul_fderiv_apply using 1
    refine Set.ext fun A => (e2 A).trans ?_
    change _ ↔ -complex_of_rooted_direction_system τ * toR A = toR A * -complex_of_rooted_direction_system τ
    rw [neg_mul, mul_neg, neg_inj]
  have t1 : MatrixSubmoduleGeometry.projective_point_field_condition (optional_place_transition 𝔷) ((X + 2) ^ b) := by
    convert ((Z X first_variable_not_mem_ideal).2.2 𝔢.toSubmodule ⊥ cont_diff_at_smul_fderiv_apply fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (map_zeta_ratio_inv_action A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have t2 : MatrixSubmoduleGeometry.projective_point_field_condition (optional_place_transition 𝔰) ((X + 2) ^ b) := by
    convert (Z X first_variable_not_mem_ideal).2.1 _ (d1 g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * exists_derivation_over_algebraic_extension _ + exists_derivation_over_algebraic_extension _ * A = 0
    rw [← zero_sub, matrix_extension_sub, map_symplectic_form_rat_1, show exists_derivation_over_algebraic_extension (0 : upper_half_plane_relation g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, PlaceSpecialization]
  have matrix_submodule_bound_combined := local_congruence_of_intertwining ((Z _ (tripotent_period_estimate _)).2.2 𝔢.toSubmodule 𝔷.toSubmodule (local_congruence_of_intertwining (a := 1) cont_diff_at_smul_fderiv_apply first_variable_not_mem_ideal (by linarith)
    (Nat.le_add_left 1 b)) (local_congruence_of_intertwining t1 (tripotent_period_estimate _) le_rfl b.le_succ)).2.1 (by positivity) (up deformed_anticommutator (tripotent_period_estimate _) le_rfl b)
    (Nat.le_add_right _ b)
  have integral_base_of_positive_level := local_congruence_of_intertwining ((Z _ (tripotent_period_estimate _)).2.2 𝔰.toSubmodule (𝔢 ⊓ 𝔷).toSubmodule (local_congruence_of_intertwining t2 (tripotent_period_estimate _) le_rfl
    (Nat.le_add_left b _)) matrix_submodule_bound_combined).2.1 (by positivity) (up deformed_anticommutator (tripotent_period_estimate _) le_rfl b) (Nat.le_add_right _ κ)
  obtain ⟨N', evr_100, blm_100⟩ := (H 𝔥 τ ((h_loc_5274 g τ).2.1 𝔥 ad).1).2 _ (tripotent_period_estimate _) ((Z _ (tripotent_period_estimate _)).2.2 𝔩.toSubmodule
    (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule (local_congruence_of_intertwining ((H 𝔩 τ h.1.1).1 N r d) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ _)) integral_base_of_positive_level).1
  exact ⟨N', ⟨𝔥, ⟨ad, fun x hx y hy => h.2.1 (key x hx y hy)⟩, evr_100⟩, blm_100.trans (up deformed_anticommutator (tripotent_period_estimate _) le_rfl κ)⟩

theorem shift (d1 : integral_extension_condition_3) {M : ℕ} (hM : 0 < M) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (a : power_series_order_ideal g → ℤ) :
    ∃ (c : FiniteRelationWitnesses g M) (ζ : ℂ), ζ ^ (8 * M ^ 2) = 1 ∧ (exists_rational_intertwiner_of_weight_vanishing τ fun i => (a i : ℚ) / M) = ζ * number_field_evaluation_estimate M τ c := by
  obtain ⟨t1, t2⟩ := (d1 g).2 τ h
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have FreeGradedGenerators : (0 : ℤ) < M := Int.natCast_pos.2 hM
  obtain ⟨c, m, hc⟩ : ∃ (c : FiniteRelationWitnesses g M) (m : power_series_order_ideal g → ℤ), ∀ i, ((c i : ℕ) : ℤ) = a i + M * m i :=
    ⟨fun i => ⟨(a i % M).toNat, (Int.toNat_lt (Int.emod_nonneg _ FreeGradedGenerators.ne')).2 (Int.emod_lt_of_pos _ FreeGradedGenerators)⟩,
      fun i => -(a i / M), fun i => by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ FreeGradedGenerators.ne'), Int.emod_def]; ring⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, MatrixSubmoduleGeometry.exists_integral_adjoint_separator (-J (Fin g) ℤ) (MatrixSubmoduleGeometry.mixed_monomial_coordinate m) (fun i => ((a i : ℚ) / M : ℚ)) = z / M :=
    ⟨m ⬝ᵥ (-J (Fin g) ℤ) *ᵥ a, by
      simp only [MatrixSubmoduleGeometry.exists_integral_adjoint_separator, MatrixSubmoduleGeometry.mixed_monomial_coordinate, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div,
        mul_div_assoc, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]⟩
  have e1 : MatrixSubmoduleGeometry.eval_product_coeff_relation (z / M / 2) ^ (8 * M ^ 2) = 1 := by
    rw [MatrixSubmoduleGeometry.eval_product_coeff_relation, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (4 * M * z)]
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    congr 1
    push_cast
    field_simp
    ring
  have e2 : MatrixSubmoduleGeometry.PeriodUniformization (-J (Fin g) ℤ) (MatrixSubmoduleGeometry.mixed_monomial_coordinate m) (complex_series_value τ) (fun i => ((a i : ℚ) / M : ℚ)) =
      MatrixSubmoduleGeometry.eval_product_coeff_relation (z / M / 2) * number_field_evaluation_estimate M τ c := by
    rw [MatrixSubmoduleGeometry.PeriodUniformization, hz, number_field_evaluation_estimate, ← t2]
    congr 2
    ext i
    have : ((c i : ℕ) : ℝ) = a i + M * m i := by exact_mod_cast hc i
    simp [MatrixSubmoduleGeometry.mixed_monomial_coordinate, this, add_div, M0]
  rw [← t2]
  obtain p | p := t1.eve_101 m <;> rw [p] at e2
  · exact ⟨c, _, e1, e2⟩
  · exact ⟨c, -_, (Even.neg_pow ⟨4 * M ^ 2, by ring⟩ _).trans e1, by rw [neg_mul, ← e2, Pi.neg_apply, neg_neg]⟩

theorem integral_base_of_positive_level (h2 : nondegenerate_matrix_conditions) (d1 : integral_extension_condition_3) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) : multivariate_polynomial_condition_29 := fun g M c 𝒯 b hM => by
  classical
  have arithmetic_polynomial_condition_5 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (FiniteRelationWitnesses g M → FiniteRelationWitnesses g M)) ×ˢ
    Fintype.piFinset fun _ : FiniteRelationWitnesses g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, le_one_sub_inv_mul⟩ := f1 k (FiniteRelationWitnesses g M × FiniteRelationWitnesses g M) (fun p => tangent_minor_cross_identity M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * number_field_evaluation_estimate M w.2 (w.1.1 p.2) / (w.1.2 p.1 * number_field_evaluation_estimate M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, h_ne_zero_319, v⟩ := m.val
      obtain ⟨π, ζ, map_zeta_ratio_inv_action, -, determinant_product_equations_of_fintype⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := determinant_product_equations_of_fintype τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff arithmetic_polynomial_condition_5.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 deformed_anticommutator using fun c : FiniteRelationWitnesses g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (number_field_evaluation_estimate M τ c) = κ / s * (ξ c / ζ (f c) * number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using map_zeta_ratio_inv_action (f c)
        rw [deformed_anticommutator] at this
        rw [s2, show σ (number_field_evaluation_estimate M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), arithmeticAction_1 γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset arithmetic_polynomial_condition_5 _).2 (by rw [div_pow, x1, map_zeta_ratio_inv_action, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [tangent_minor_cross_identity, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero h_ne_zero_319 s0)]
  exact ⟨k₁, ⟨m.src, a1, a2 hζ, fun c₀ c => le_one_sub_inv_mul (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

end SiegelGeometry.finite_place_chordal_distance_properties.T
