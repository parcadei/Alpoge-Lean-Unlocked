import P.ValuationBoundOfCanonicalData_M92083

set_option autoImplicit false
namespace differential_continuity_condition.Top
open Matrix differential_continuity_condition.OrthogonalCoordinateConditions Set
open SiegelGeometry hiding Closed_1 matrix_domain_condition exists_convex_interpolation_data dim local_derivation_defect domain_pair_condition witt_lift_matrix_differential_condition matrix_differential_condition_5 filtered_piece_le_homogeneous_image dyadic_derivation_condition IsForm_1 DifferentiablePointGerm
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → WittCoordinateLift g → WittCoordinateLift g} {j : G → WittCoordinateLift g → ℂ} {w : ℕ}

open differential_continuity_condition.intermediate_field_matrix_condition_8

theorem germ_value_mul (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A * B) = exists_derivation_over_algebraic_extension A * exists_derivation_over_algebraic_extension B := by
  simpa [exists_derivation_over_algebraic_extension] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

theorem arithmetic_action_one_eq_id (hL2 : nondegenerate_matrix_conditions) (τ : WittCoordinateLift g) : arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ := by
  rw [(hL2 g).1, show exists_derivation_over_algebraic_extension ((1 : GermExpressionBound g) : upper_half_plane_relation g ℤ) = 1 by simp [exists_derivation_over_algebraic_extension]]
  exact ((hL2 g).2.2.1 τ).1

theorem matrix_action_mem_of_maps_le (hL2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 γ.1 τ ∈ exi_130 g := by
  obtain ⟨hq, commuting_matrix_polynomial_relation, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (commuting_matrix_polynomial_relation γ).1).2 τ hτ).1

theorem arithmetic_action_mul_1 (hL2 : nondegenerate_matrix_conditions) (δ γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (δ * γ).1 τ = arithmeticAction_1 δ.1 (arithmeticAction_1 γ.1 τ) := by
  obtain ⟨hq, commuting_matrix_polynomial_relation, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, germ_value_mul]
  exact ((hα _ (commuting_matrix_polynomial_relation γ).1).2 τ hτ).2.2 _ (commuting_matrix_polynomial_relation δ).1

theorem arithmetic_action_neg (hL2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (-γ.1) τ = arithmeticAction_1 γ.1 τ := by
  obtain ⟨hq, commuting_matrix_polynomial_relation, h1, hα⟩ := hL2 g
  have hm : (-1 : upper_half_plane_relation g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : exists_derivation_over_algebraic_extension (-γ.1) = -1 * exists_derivation_over_algebraic_extension γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (commuting_matrix_polynomial_relation γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

theorem den_neg_1 (γ : upper_half_plane_relation g ℤ) (τ : WittCoordinateLift g) : den (-γ) τ = -den γ τ := by
  ext i j; simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Matrix.add_apply]; ring

theorem inverse_action_action (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : arithmeticAction_1 (γ⁻¹).1 (arithmeticAction_1 γ.1 τ) = τ := by
  rw [← arithmetic_action_mul_1 exists_square_decomposition_of_quartic _ _ h, inv_mul_cancel, arithmetic_action_one_eq_id exists_square_decomposition_of_quartic]

structure ThetaLevelHypotheses : Prop where
  l1 : coefficientNorm_1
  exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions
  exists_affine_fourth_power_repr : exponential_coordinate_list
  polynomial_matrix_data_5 : small_range_lie_subspace_laws
  lie_compatible_arithmetic_action : continuous_polynomial_condition_36
  a2 : binary_lie_comparison_property
  coordinate_bound_of_growth : mv_polynomial_elimination_property
  alg : multivariate_polynomial_system_condition
  t0 : extension_polynomial_atlas_condition
  n1 : F.exists_symplectic_action_with_shift
  power_growth_estimate_of_le_pow : F.complex_binary_matrix
  q : F.zilber_pink_height_bound_8
  zp : ∀ g, ThresholdIndexedPath fun M => ∃ 𝒯, Sig_100 g M 𝒯 ∧ F.NoetherianHeightHypotheses (exi_130 g) (level_function_space M) ∧
    F.zilber_pink_height_bound_2 (exi_130 g) (level_function_space M) (SiegelGeometry.dyadic_derivation_condition (trace_span_of_paired_scalars g M)) ∧ SiegelGeometry.witt_lift_matrix_differential_condition (level_function_space M) (trace_span_of_paired_scalars g M)

theorem exists_normal_closure_valuations (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (del : quantitative_matrix_descent_criterion) (d : ApproximateRootTranslations 𝔥 a j w) :
    ThresholdIndexedPath fun M => ∀ 𝒯, Sig_100 g M 𝒯 → ∃ G₀, RationalBoxApproximation 𝔥 a j w G₀ M 𝒯 := by
  obtain ⟨τ₀, h₀⟩ := d.ne
  obtain ⟨M₀, m0, hd⟩ := del g 𝔥 τ₀ (valuation_bound_of_canonical_data l1 d h₀)
  obtain ⟨G₀, N, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := d.arith
  refine ⟨M₀ * N, Nat.mul_pos m0 polynomial_bound_by_sixth_power, fun M _ hM 𝒯 l => ⟨G₀, d, l, n1, power_growth_estimate_of_le_pow, eight_mul_sq_le_add_three_cube, fun δ hδ τ h h' => ?_⟩⟩
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := l
  obtain ⟨t, t1, t2⟩ : ∃ t : GermExpressionBound g, congruent_at_prime (2 * M) t.1 1 ∧ ∀ σ ∈ exi_130 g, arithmeticAction_1 t.1 σ = arithmeticAction_1 δ.1 σ ∧
      (den t.1 σ).det ^ 2 = (den δ.1 σ).det ^ 2 := by
    rcases hB.symplectic_phase_eq δ hδ with u | u
    · exact ⟨δ, u, fun _ _ => ⟨rfl, rfl⟩⟩
    refine ⟨⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩, fun p q => ?_, fun σ v => ⟨arithmetic_action_neg exists_square_decomposition_of_quartic δ v, ?_⟩⟩
    · have e : (-δ.1 - 1) p q = -((δ.1 - -1) p q) := by
        simp only [Matrix.sub_apply, Matrix.neg_apply]
        ring
      exact e.symm ▸ dvd_neg.2 (u p q)
    · show (den (-δ.1) σ).det ^ 2 = _
      rw [den_neg_1, det_neg, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have exists_monic_division_degree_bound : ∀ n : ℕ, n ∣ M₀ * N → congruent_at_prime n t.1 1 := fun n u p q =>
    (Int.natCast_dvd_natCast.2 ((u.trans hM).mul_left 2)).trans (t1 p q)
  obtain ⟨γ, u, v⟩ := mixed_sum_le_cube t (exists_monic_division_degree_bound N (dvd_mul_left _ _)) (hd t (exists_monic_division_degree_bound M₀ (dvd_mul_right _ _)) τ h ((t2 τ h.1).1.symm ▸ h'))
  exact ⟨γ, u, fun σ x => ⟨(v σ x).1.trans (t2 σ x.1).1, by
    rw [(v σ x).2, ← pow_mul, mul_comm w, pow_mul, (t2 σ x.1).2, ← pow_mul]⟩⟩

theorem finite_subgroup_translates (d : ApproximateRootTranslations 𝔥 a j w) {Λ : Subgroup G} (group_action_of_lie_data : Λ.FiniteIndex) {W : Set (WittCoordinateLift g)} (h : W ⊆ exists_uniform_specialization_bounds 𝔥)
    (hW : ∀ s ∈ Λ, ∀ τ ∈ W, a s τ ∈ W) (Γ : Subgroup G) : {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite := by
  refine (finite_range fun q : G ⧸ Λ => a q.out '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  refine ⟨(γ : G ⧸ Λ), ?_⟩
  simp only [hs]
  exact Subset.antisymm (fun _ ⟨τ, u, e⟩ => ⟨_, hW s s.2 τ u, (matrix_map_action_mul_1 d γ s (h u)).symm.trans e⟩) fun _ ⟨τ, u, e⟩ =>
    ⟨_, hW _ (Λ.inv_mem s.2) τ u, (matrix_map_action_mul_1 d _ _ (h u)).symm.trans (by rw [mul_inv_cancel_right, e])⟩

theorem top_saturation_saturation (d : ApproximateRootTranslations 𝔥 a j w) (Γ : Subgroup G) {W : Set (WittCoordinateLift g)} (h : W ⊆ exists_uniform_specialization_bounds 𝔥) :
    exists_nsmul_mem_lattice_span a ⊤ (exists_nsmul_mem_lattice_span a Γ W) = exists_nsmul_mem_lattice_span a ⊤ W :=
  Subset.antisymm (fun _ ⟨γ, _, _, ⟨δ, _, τ, u, e⟩, e'⟩ => ⟨γ * δ, trivial, τ, u, by rw [matrix_map_action_mul_1 d _ _ (h u), ← e, e']⟩)
    fun _ ⟨γ, _, τ, u, e⟩ => ⟨γ, trivial, τ, ⟨1, Γ.one_mem, τ, u, (d.mul τ (h u)).1.symm⟩, e⟩

theorem bounded_arithmetic_theta_mono_congr_1 {𝔨 h_loc_10035 : Lie g} (h : 𝔨 ≤ h_loc_10035) : exists_uniform_specialization_bounds 𝔨 ⊆ exists_uniform_specialization_bounds h_loc_10035 := fun _ ⟨u, Y, v, x⟩ =>
  ⟨u, Y, Submodule.span_mono (image_mono h) v, x⟩

theorem polynomial_reduction_of_local_bounds (o : ThetaLevelHypotheses) : polynomial_filtration_condition_2 := by
  intro del matrix_norm_bound_of_independence isi_100 cl dom res g 𝔥 G _ a j w d τ hτ Y hY
  have exists_square_decomposition_of_quartic := o.exists_square_decomposition_of_quartic
  obtain ⟨M, m0, hM⟩ := (o.zp g).eve_100 (exists_normal_closure_valuations o.l1 exists_square_decomposition_of_quartic del d)
  obtain ⟨⟨𝒯, l, hN, hS, hO⟩, hs⟩ := hM M m0 dvd_rfl
  obtain ⟨G₀, st⟩ := hs 𝒯 l
  obtain ⟨-, exists_spanning_field_generators, -, -, mv, inv, -⟩ := o.a2 g M 𝒯 l
  obtain ⟨galois_valuation_estimate, lie_derivation_defects, -⟩ := (o.polynomial_matrix_data_5 g τ).2.1 𝔥 (valuation_bound_of_canonical_data o.l1 d hτ)
  obtain ⟨Λ, group_action_of_lie_data, hΛ, -⟩ := matrix_norm_bound_of_independence g 𝔥 G a j w G₀ M 𝒯 st
  replace cl := cl g 𝔥 G a j w G₀ M 𝒯 st
  have alg := (o.alg g M 𝒯 l).1
  have subgroup_image_eq_orbit : ∀ E : Set (WittCoordinateLift g), E ⊆ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) E := fun E x u => ⟨1, one_mem _, x, u, (arithmetic_action_one_eq_id exists_square_decomposition_of_quartic x).symm⟩
  have om : ∀ E ⊆ exists_uniform_specialization_bounds 𝔥, mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) E ⊆ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (exists_uniform_specialization_bounds 𝔥) := fun E h _ ⟨s, u, x, v, e⟩ => ⟨s, u, x, h v, e⟩
  have h_loc_1047 : mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (exists_uniform_specialization_bounds 𝔥) ⊆ exi_130 g := fun _ ⟨s, _, x, v, e⟩ => e ▸ matrix_action_mem_of_maps_le exists_square_decomposition_of_quartic s v.1
  obtain ⟨r1, r2, add_le_mul_add_div, mul_pow_add_sq_le, polynomial_comparison⟩ := res _ (exi_130 g) (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (exists_uniform_specialization_bounds 𝔥)) (exists_uniform_specialization_bounds 𝔥) (level_function_space M) _ hN hS
    ⟨𝔥, d.ne, rfl⟩ (subgroup_image_eq_orbit _) fun Z Z' z z' u v x hx => by
      obtain ⟨s, s1, y, mixed_anticommutator_eq_scaled_delta, rfl⟩ := u hx
      exact (inv Z' z').subset ⟨s, s1, y, v ⟨(inv Z z).subset ⟨s⁻¹, inv_mem s1, _, hx, (inverse_action_action exists_square_decomposition_of_quartic s mixed_anticommutator_eq_scaled_delta.1).symm⟩, mixed_anticommutator_eq_scaled_delta⟩, rfl⟩
  have ci : ∀ W, Closed_1 (exists_uniform_specialization_bounds 𝔥) (level_function_space M) W ↔ ∃ Z, SiegelGeometry.Closed_1 (level_function_space M) Z ∧ W = Z ∩ exists_uniform_specialization_bounds 𝔥 := fun W =>
    ⟨fun ⟨T, t, e⟩ => ⟨_, ⟨T, t, rfl⟩, e.trans (Set.ext fun x => ⟨fun u => ⟨⟨u.1.1, u.2⟩, u.1⟩, fun u => ⟨u.2, u.1.2⟩⟩)⟩,
      fun ⟨Z, ⟨T, t, e⟩, e'⟩ => ⟨T, t, e'.trans (Set.ext fun x => ⟨fun u => ⟨u.2, (e.subset u.1).2⟩,
        fun u => ⟨e.superset ⟨u.1.1, u.2⟩, u.1⟩⟩)⟩⟩
  have prime_degree_bounds_map_cast_int_matrix : ∀ γ δ, SubmoduleLimitModel 𝔥 a j w γ δ → ∀ Z ⊆ exi_130 g, a γ '' (Z ∩ exists_uniform_specialization_bounds 𝔥) = arithmeticAction_1 δ.1 '' Z ∩ exists_uniform_specialization_bounds 𝔥 := fun γ δ r Z z =>
    Subset.antisymm (fun _ ⟨x, u, e⟩ => ⟨⟨x, u.1, (r x u.2).1.symm.trans e⟩, e ▸ action_mem_domain d γ u.2⟩) fun y ⟨⟨x, u, e⟩, v⟩ => by
      have m := action_mem_domain d γ⁻¹ v
      have e' : a γ⁻¹ y = x := by
        rw [← inverse_action_action exists_square_decomposition_of_quartic δ m.1, ← (r _ m).1, action_inv_cancel_of_approximate_translations d γ v, ← e, inverse_action_action exists_square_decomposition_of_quartic δ (z u)]
      exact ⟨_, ⟨e'.symm ▸ u, m⟩, action_inv_cancel_of_approximate_translations d γ v⟩
  have key : ∀ E ⊆ exists_uniform_specialization_bounds 𝔥, exists_nsmul_mem_lattice_span a G₀ (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) E ∩ exists_uniform_specialization_bounds 𝔥) = exists_nsmul_mem_lattice_span a G₀ E := fun E h =>
    Subset.antisymm (fun _ ⟨γ, u, _, ⟨⟨s, s1, x, v, e⟩, m⟩, e'⟩ => by
      obtain ⟨γ', mixed_anticommutator_eq_scaled_delta, y2⟩ := st.sep s s1 x (h v) (e ▸ m)
      exact ⟨γ * γ', mul_mem u mixed_anticommutator_eq_scaled_delta, x, v, by rw [matrix_map_action_mul_1 d _ _ (h v), (y2 x (h v)).1, ← e, e']⟩)
      fun _ ⟨γ, u, x, v, e⟩ => ⟨γ, u, x, ⟨subgroup_image_eq_orbit E v, h v⟩, e⟩
  have ac := fun (Γ : Subgroup G) x hx => And.intro (d.mul x hx).1 fun γ (_ : γ ∈ Γ) =>
    And.intro (action_mem_domain d γ hx) fun δ (_ : δ ∈ Γ) => matrix_map_action_mul_1 d δ γ hx
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := o.q _ G a G₀ (exists_uniform_specialization_bounds 𝔥) (level_function_space M) (filtered_piece_le_homogeneous_image 𝔥 a j w G₀) _ (dyadic_derivation_condition 𝔥 a G₀) r1 (ac _)
    (fun W h => by
      obtain ⟨Z, z, rfl⟩ := (ci W).1 h
      refine ⟨finite_subgroup_translates d group_action_of_lie_data inter_subset_right (fun s u x v => ⟨?_, action_mem_domain d s v.2⟩) _, fun γ u => ?_⟩
      · obtain ⟨δ, mixed_anticommutator_eq_scaled_delta, y2⟩ := hΛ s u
        exact (inv Z z).subset ⟨δ, mixed_anticommutator_eq_scaled_delta, x, v.1, y2 x v.2⟩
      · obtain ⟨δ, r⟩ := st.rep γ u
        exact (ci _).2 ⟨_, mv δ Z z, prime_degree_bounds_map_cast_int_matrix γ δ r Z (closed_iff_separated_by_functions.1 z).1⟩)
    (cl G₀ le_rfl) (by
      rintro _ ⟨T, t1, t2, rfl⟩ γ u
      obtain ⟨δ, r⟩ := st.rep γ u
      refine ⟨_, (o.t0 g M 𝒯 l).2.1 T t1 δ, ?_, prime_degree_bounds_map_cast_int_matrix γ δ r T (t2.trans h_loc_1047)⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨s, s1, y, mixed_anticommutator_eq_scaled_delta, rfl⟩ := t2 hx
      exact ⟨_, exists_spanning_field_generators.conj_mem s s1 δ, _, action_mem_domain d γ mixed_anticommutator_eq_scaled_delta, by
        rw [(r y mixed_anticommutator_eq_scaled_delta).1, ← arithmetic_action_mul_1 exists_square_decomposition_of_quartic _ _ mixed_anticommutator_eq_scaled_delta.1, ← arithmetic_action_mul_1 exists_square_decomposition_of_quartic _ _ mixed_anticommutator_eq_scaled_delta.1, inv_mul_cancel_right]⟩)
    (fun S' => ⟨fun ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, e⟩ => ⟨_, ⟨mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (exists_uniform_specialization_bounds 𝔨), ⟨𝔨, mul_106, rfl⟩, om _ (bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero), rfl⟩,
      e.trans (key _ (bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero)).symm⟩, by
      rintro ⟨_, ⟨T, t1, t2, rfl⟩, rfl⟩
      obtain ⟨𝔨, x, shifted_commutator_sandwich_eq_zero, rfl⟩ := ((o.t0 g M 𝒯 l).1 T).1 t1
      obtain ⟨s, s1, s2⟩ := ((o.coordinate_bound_of_growth g 𝔥 τ galois_valuation_estimate).2 (trace_span_of_paired_scalars g M)).2 𝔨 x ((o.polynomial_matrix_data_5 g x).2.1 𝔨 shifted_commutator_sandwich_eq_zero).1 (lie_derivation_defects ▸ (subgroup_image_eq_orbit _).trans t2)
      obtain ⟨c1, -, c2⟩ := o.lie_compatible_arithmetic_action g _ ((exists_square_decomposition_of_quartic g).2.1 s⁻¹).1
      obtain ⟨h_loc_10035, c⟩ := c1 𝔨
      obtain ⟨-, -, evr_100, blm_100, -⟩ := (c2 𝔨 h_loc_10035 c).2.2 x shifted_commutator_sandwich_eq_zero.1
      obtain ⟨-, def_100, -, par_102, -⟩ := (o.polynomial_matrix_data_5 g _).2.1 h_loc_10035 (evr_100 shifted_commutator_sandwich_eq_zero)
      rw [← def_100, ← funext ((exists_square_decomposition_of_quartic g).1 (s⁻¹).1)] at blm_100
      rw [← lie_derivation_defects] at s2
      have auxiliary_height_bound : exists_uniform_specialization_bounds h_loc_10035 ⊆ exists_uniform_specialization_bounds 𝔥 := fun y u => by
        obtain ⟨z, map_zeta_ratio_inv_action, rfl⟩ := blm_100.superset u
        obtain ⟨z', determinant_product_equations_of_fintype, rfl⟩ := s2 map_zeta_ratio_inv_action
        rwa [inverse_action_action exists_square_decomposition_of_quartic s determinant_product_equations_of_fintype.1]
      have polynomial_matrix_data_1 : exists_uniform_specialization_bounds (h_loc_10035 ⊓ 𝔥) = exists_uniform_specialization_bounds h_loc_10035 := (bounded_arithmetic_theta_mono_congr_1 inf_le_left).antisymm fun y u => by
        obtain ⟨m1, dot_product_singleton_words⟩ := (o.exists_affine_fourth_power_repr g).2.2.2.2 y u.1
        exact bounded_arithmetic_theta_mono_congr_1 (le_inf (dot_product_singleton_words _ ((par_102 y).1 u).2.2) (dot_product_singleton_words _ (valuation_bound_of_canonical_data o.l1 d (auxiliary_height_bound u)).2.2))
          ((((o.polynomial_matrix_data_5 g y).2.1 _ m1).2.2.2.1 y).2 m1)
      have ideal_polynomial_data : mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔨 x) = mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (exists_uniform_specialization_bounds h_loc_10035) := Subset.antisymm
        (fun _ ⟨t, t1, y, mixed_anticommutator_eq_scaled_delta, e⟩ => ⟨t * s, mul_mem t1 s1, _, blm_100.subset ⟨y, mixed_anticommutator_eq_scaled_delta, rfl⟩, by
          rw [← arithmetic_action_mul_1 exists_square_decomposition_of_quartic _ _ mixed_anticommutator_eq_scaled_delta.1, mul_inv_cancel_right, e]⟩) fun _ ⟨t, t1, y, mixed_anticommutator_eq_scaled_delta, e⟩ => by
          obtain ⟨z, map_zeta_ratio_inv_action, rfl⟩ := blm_100.superset mixed_anticommutator_eq_scaled_delta
          exact ⟨t * s⁻¹, mul_mem t1 (inv_mem s1), z, map_zeta_ratio_inv_action, e.trans (arithmetic_action_mul_1 exists_square_decomposition_of_quartic _ _ map_zeta_ratio_inv_action.1).symm⟩
      exact ⟨h_loc_10035 ⊓ 𝔥, inf_le_right, polynomial_matrix_data_1.symm ▸ ⟨_, (par_102 _).2 (evr_100 shifted_commutator_sandwich_eq_zero)⟩, by rw [polynomial_matrix_data_1, ideal_polynomial_data]; exact key _ auxiliary_height_bound⟩⟩) mul_pow_add_sq_le
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound⟩ := o.q _ G a ⊤ (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w G₀) (filtered_piece_le_homogeneous_image 𝔥 a j w ⊤) _ (dyadic_derivation_condition 𝔥 a ⊤) p1 (ac _)
    (fun W h => by
      obtain ⟨h1, h2⟩ := closed_iff_separated_by_functions.1 h
      refine ⟨finite_subgroup_translates d st.fin h1 ((invariant_iff_forall_mem d h1).1 ((cl G₀ le_rfl W).1 h).2) _, fun γ _ => closed_iff_separated_by_functions.2
        ⟨fun _ ⟨x, u, e⟩ => e ▸ action_mem_domain d γ (h1 u), fun x u n => ?_⟩⟩
      obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := h2 _ (action_mem_domain d γ⁻¹ u) fun v => n ⟨_, v, action_inv_cancel_of_approximate_translations d γ u⟩
      obtain ⟨f', v1, v2⟩ := (isi_100 g 𝔥 G a j w d G₀ f f1).1 st.exists_spanning_field_generators γ⁻¹
      refine ⟨f', v1, mt (v2 x u).1 f2, ?_⟩
      rintro _ ⟨y, mixed_anticommutator_eq_scaled_delta, rfl⟩
      rw [v2 _ (action_mem_domain d γ (h1 mixed_anticommutator_eq_scaled_delta)), inv_action_action_eq_self d γ (h1 mixed_anticommutator_eq_scaled_delta)]
      exact map_ring_bifiltration_exp_mul_exp y mixed_anticommutator_eq_scaled_delta)
    (fun W => (cl ⊤ le_top W).trans (and_congr_left fun e => ⟨fun h => (cl G₀ le_rfl W).2 ⟨h,
      (invariant_iff_forall_mem d (closed_iff_separated_by_functions.1 h).1).2 fun γ _ => (invariant_iff_forall_mem d (closed_iff_separated_by_functions.1 h).1).1 e γ trivial⟩,
        fun h => ((cl G₀ le_rfl W).1 h).1⟩))
    (by
      rintro _ ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, rfl⟩ γ -
      obtain ⟨h_loc_10035, evr_100, blm_100⟩ := dom g 𝔥 G a j w d γ 𝔨 shifted_commutator_sandwich_eq_zero
      refine ⟨h_loc_10035, evr_100, blm_100 ▸ mul_106.image _, ?_⟩
      rw [← blm_100]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
        exact ⟨_, st.exists_spanning_field_generators.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by
          rw [← matrix_map_action_mul_1 d _ _ (bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero u), ← matrix_map_action_mul_1 d _ _ (bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero u), inv_mul_cancel_right]⟩
      · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, st.exists_spanning_field_generators.conj_mem' s s1 γ, x, u, rfl⟩, by
          rw [← matrix_map_action_mul_1 d _ _ (bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero u), ← matrix_map_action_mul_1 d _ _ (bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero u), ← mul_assoc, mul_inv_cancel_left]⟩)
    (fun S' => ⟨fun ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, e⟩ => ⟨_, ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, rfl⟩, e.trans (top_saturation_saturation d G₀ (bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero)).symm⟩, by
      rintro ⟨_, ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, rfl⟩, rfl⟩
      exact ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, top_saturation_saturation d G₀ (bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero)⟩⟩) transpose_mul_form_eq_form_mul
  have hu : ∀ W, exists_bounded_galois_extension (fun p q => ∃ γ, q = a γ p) W = exists_nsmul_mem_lattice_span a ⊤ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, e⟩ => ⟨γ, trivial, x, u, e⟩, fun ⟨γ, _, x, u, e⟩ => ⟨x, u, γ, e⟩⟩
  have op := normal_level_polynomial_bound (closed_pair_orbit_bound (polynomial_comparison hO))
  refine ⟨⟨fun x hx => ?_, fun W h => (hu W).trans ((cl ⊤ le_top W).1 h).2, definable_exists_finite_coefficient_data.1, ?_, definable_exists_finite_coefficient_data.2⟩, op, o.power_growth_estimate_of_le_pow _ _ _ _ bracket_quadratic_form_le definable_exists_finite_coefficient_data op⟩
  · obtain ⟨evr_100, blm_100, -⟩ := (o.polynomial_matrix_data_5 g x).2.2.2 hx.1
    have b := (alg ⊥ x evr_100).1
    have s := singleton_subset_iff.2 hx
    rw [blm_100] at b
    rw [hu, ← top_saturation_saturation d G₀ s, ← key _ s]
    exact definable_formula_exists_arrays _ (p2 _ (r2 _ b (om _ s)))
  · obtain ⟨evr_100, blm_100⟩ := alg 𝔥 τ galois_valuation_estimate
    rw [← lie_derivation_defects] at evr_100 blm_100
    have b := ((o.n1 _ _ _ hN).2.2.2.2 _ evr_100).1
    obtain rfl := (((o.l1 g).1 τ hτ.1).2.2.2.2 Y).1 hY
    rw [show F.dim (exi_130 g) (level_function_space M) _ = _ from blm_100] at b
    rw [show exists_convex_interpolation_data _ _ _ = _ from (eva_104.trans projection_eq_of_bracket_eq_zero).trans add_le_mul_add_div]
    exact b

end differential_continuity_condition.Top
