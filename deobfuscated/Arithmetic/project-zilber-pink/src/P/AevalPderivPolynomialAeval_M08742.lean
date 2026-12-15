import P.IntermediateFieldOfPolynomialHypothese_M42461
import P.ExistsIntermediateFieldWithIndepGenera_M62003
import P.EquivariantCoordinateAlgebra_M96394
set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.G
open Matrix Complex SiegelGeometry
open SiegelGeometry.number_field_prime_condition_16 (period_point_functional L rel_101 intertwining_condition integral_block_form block_matrix_data assemble_complex_blocks matrix_index_list_1 lie_word_functional_list prime_dvd_of_deriv_eq_zero_of_residue_eq_zero siegel_lattice_integrality com_124 prime_ideal_matrix_lift adjoint_orbit_functions conjugate_period_lattice_iff_local matrix_congruent_iff_map_eq approximate_translations_of_small_range galois_level_compatibility_iff WeightedIrreducibilityBounds has_normalized_inverse_data index_matrix analytic_index_matrix symplectic_form_chart)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : WittCoordinateLift (g + r)} {u : ℕ → upper_half_plane_relation (g + r) ℤ}

def has_prescribed_valuation_exponents {G : ℕ} (P : ℕ → upper_half_plane_relation G ℂ) (U U' : Set (upper_half_plane_relation G ℚ)) : Prop := ∀ A ∈ U, ∃ A' : ℕ → upper_half_plane_relation G ℚ, (∀ K, A' K ∈ U') ∧
  (has_normalized_inverse_data fun K => intermediate_field_of_polynomial_hypotheses (A' K)) ∧ WeightedIrreducibilityBounds fun K => P K * intermediate_field_of_polynomial_hypotheses A - intermediate_field_of_polynomial_hypotheses (A' K) * P K
theorem transform_single_one {G : ℕ} : intermediate_field_of_polynomial_hypotheses (1 : upper_half_plane_relation G ℚ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem finite_prefix_permutation_of_congruence {G : ℕ} {u w : ℕ → upper_half_plane_relation G ℤ} (cyclotomic_exponents_compatible : ∀ N N', 0 < N' → N ∣ N' → congruent_at_prime N (u N) (u N'))
    (hw : ∀ N, 0 < N → congruent_at_prime N (w N * u N) 1) {U U' : Set (upper_half_plane_relation G ℚ)} (h : has_prescribed_valuation_exponents (fun K => com_124 (u K)) U U') : FinitePrefixPermutation u U U' := by
  intro N hN A hA
  obtain ⟨A', a, b, c⟩ := h _ hA
  have distinguished_exponent_value := number_field_prime_condition_16.weighted_irreducibility_sub_one (X := fun K => u K * w K) fun K hK => by
    rw [map_mul]; exact mul_eq_one_comm.1 (by simpa using conjugate_period_lattice_iff_local.1 (hw K hK))
  obtain ⟨K₁, p1, h1⟩ := (c.mul (number_field_prime_condition_16.normalized_inverse_complexify w)).add (b.mul_mem_ideal_smul_subalgebra distinguished_exponent_value) 1 one_pos
  obtain ⟨K₂, p2, h2⟩ := c N hN
  have p : 0 < K₁ * K₂ * N := by positivity
  obtain ⟨Z, e⟩ := h1 _ p ((Dvd.intro _ rfl).mul_right _)
  obtain ⟨Z', e'⟩ := h2 _ p ((Dvd.intro_left _ rfl).mul_right _)
  have k := conjugate_period_lattice_iff_local.1 (cyclotomic_exponents_compatible N _ p (Dvd.intro_left _ rfl))
  generalize K₁ * K₂ * N = K at *
  have q : intermediate_field_of_polynomial_hypotheses (exists_derivation_over_algebraic_extension A) = com_124 A := cast_matrix_lift_eq A
  simp only [q, map_mul, Nat.cast_one, one_smul] at e e'
  have f : com_124 (u K * A * w K - Z) = intermediate_field_of_polynomial_hypotheses (A' K) := by
    rw [map_sub, map_mul, map_mul, show com_124 Z = _ from e.symm]; noncomm_ring
  refine ⟨u K * A * w K - Z, (rat_matrix_map_injective ((cast_matrix_lift_eq _).trans f) : exists_derivation_over_algebraic_extension _ = _) ▸ a K, conjugate_period_lattice_iff_local.2 ?_⟩
  rw [← f, ← map_mul, ← map_mul] at e'
  rw [map_mul, map_mul, k, ← map_mul, ← map_mul]; exact conjugate_period_lattice_iff_local.1 (number_field_prime_condition_16.matrix_congruence_of_lift_eq e')
theorem prescribed_exponents_of_prefix_permutation {G : ℕ} {u : ℕ → upper_half_plane_relation G ℤ} {U U' : Submodule ℚ (upper_half_plane_relation G ℚ)} (h : FinitePrefixPermutation u U U') : has_prescribed_valuation_exponents (fun K => com_124 (u K)) U U' := by
  intro A hA
  obtain ⟨D, A₀, hD, e⟩ := number_field_prime_condition_16.exists_common_denominator_of_transcendental A
  have : ∀ K, ∃ B, exists_derivation_over_algebraic_extension B ∈ U' ∧ (0 < K → congruent_at_prime K (u K * A₀) (B * u K)) := fun K => by
    rcases K.eq_zero_or_pos with rfl | hK
    · exact (h 1 one_pos A₀ (e ▸ U.smul_mem _ hA)).imp fun _ a => ⟨a.1, by simp⟩
    · exact (h K hK A₀ (e ▸ U.smul_mem _ hA)).imp fun _ a => ⟨a.1, fun _ => a.2⟩
  choose B evr_100 blm_100 using this
  have q : ∀ X : upper_half_plane_relation G ℤ, intermediate_field_of_polynomial_hypotheses ((D : ℚ)⁻¹ • exists_derivation_over_algebraic_extension X) = (D : ℂ)⁻¹ • com_124 X := fun X => by
    rw [complexify_matrix_rat_smul, Rat.cast_inv, Rat.cast_natCast]; exact congrArg _ (cast_matrix_lift_eq X)
  refine ⟨fun K => (D : ℚ)⁻¹ • exists_derivation_over_algebraic_extension (B K), fun K => U'.smul_mem _ (evr_100 K), by simp only [q]; exact (number_field_prime_condition_16.normalized_inverse_complexify B).hol_100 hD,
    ((number_field_prime_condition_16.prime_power_coordinate_bound blm_100).hol_100 hD).congr fun K _ => ?_⟩
  rw [← inv_smul_smul₀ (show (D : ℚ) ≠ 0 by exact_mod_cast hD.ne') A, ← e, q, q, number_field_prime_condition_16.matrix_lift_mul, number_field_prime_condition_16.matrix_lift_mul, smul_sub,
    mul_smul_comm, smul_mul_assoc]; rfl
theorem period_relation_of_valuation_exponents {G : ℕ} {P Q : ℕ → upper_half_plane_relation G ℂ} {α α' β β' : upper_half_plane_relation G ℚ} (ha : α' * α = 1) (hb : β' * β = 1)
    (e : WeightedIrreducibilityBounds fun K => Q K * intermediate_field_of_polynomial_hypotheses α - intermediate_field_of_polynomial_hypotheses β * P K) {U U' V V' : Set (upper_half_plane_relation G ℚ)} (h : has_prescribed_valuation_exponents Q V V') (h1 : ∀ A ∈ U, α * A * α' ∈ V)
    (h2 : ∀ A ∈ V', β' * A * β ∈ U') : has_prescribed_valuation_exponents P U U' := fun A hA => by
  obtain ⟨A', a, b, c⟩ := h _ (h1 A hA)
  have ha' : intermediate_field_of_polynomial_hypotheses α' * intermediate_field_of_polynomial_hypotheses α = 1 := by rw [← matrix_lift_mul_2, ha, transform_single_one]
  have hb' : ∀ z, intermediate_field_of_polynomial_hypotheses β' * (intermediate_field_of_polynomial_hypotheses β * z) = z := fun z => by rw [← mul_assoc, ← matrix_lift_mul_2, hb, transform_single_one, one_mul]
  refine ⟨_, fun K => h2 _ (a K), by simp only [matrix_lift_mul_2]; exact ((constant_matrix_has_normalized_inverse β').mul b).mul (constant_matrix_has_normalized_inverse β),
    ((constant_matrix_has_normalized_inverse β').mul_mem_ideal_smul_subalgebra (((c.mul (constant_matrix_has_normalized_inverse α)).fg_adjoin_and_is_transcendence_basis (e.mul (constant_matrix_has_normalized_inverse A))).add (b.mul_mem_ideal_smul_subalgebra e))).congr fun K _ => ?_⟩
  simp only [matrix_lift_mul_2, mul_add, mul_sub, sub_mul, mul_assoc, ha', hb', mul_one]; abel
theorem bounded_intertwining_error {G : ℕ} {u u' : ℕ → upper_half_plane_relation G ℤ} {α β : upper_half_plane_relation G ℚ} (h : ScaledFiltrationCompatibility u u' α β) :
    WeightedIrreducibilityBounds fun K => com_124 (u' K) * intermediate_field_of_polynomial_hypotheses α - intermediate_field_of_polynomial_hypotheses β * com_124 (u K) := by
  obtain ⟨D, A, B, hD, a, b, c⟩ := h
  refine ((number_field_prime_condition_16.prime_power_coordinate_bound c).hol_100 hD).congr fun K _ => ?_
  rw [number_field_prime_condition_16.matrix_lift_mul, number_field_prime_condition_16.matrix_lift_mul, show prime_ideal_matrix_lift A = (D : ℂ) • intermediate_field_of_polynomial_hypotheses α from (cast_matrix_lift_eq A).symm.trans ((congrArg intermediate_field_of_polynomial_hypotheses a).trans (complexify_matrix_rat_smul _ _)),
    show prime_ideal_matrix_lift B = (D : ℂ) • intermediate_field_of_polynomial_hypotheses β from (cast_matrix_lift_eq B).symm.trans ((congrArg intermediate_field_of_polynomial_hypotheses b).trans (complexify_matrix_rat_smul _ _)), mul_smul_comm,
    smul_mul_assoc, ← smul_sub, inv_smul_smul₀ (by exact_mod_cast hD.ne')]; rfl
def aev_100 (𝔥 : Lie g) : Submodule ℚ (upper_half_plane_relation g ℚ) := Submodule.span ℚ {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = A * B - B * A}
theorem linear_map_bracket_condition {𝔥 : Lie g} {a : upper_half_plane_relation g ℚ} (h : a ∈ aev_100 𝔥) : a ∈ 𝔥 :=
  (Submodule.span_le (p := 𝔥.toSubmodule)).2 (by rintro _ ⟨A, a, B, b, rfl⟩; exact 𝔥.lie_mem a b) h
theorem weighted_subobject_commutes (exists_affine_fourth_power_repr : exponential_coordinate_list) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) {𝒯 : Set (upper_half_plane_relation g ℚ)} (h : ∀ X ∈ 𝒯, complex_of_rooted_direction_system τ * toR X = toR X * complex_of_rooted_direction_system τ) :
    ∀ a ∈ SiegelGeometry.subobject_of_weighted_submodule τ, ∀ X ∈ 𝒯, a * X = X * a := fun a ha =>
  let ⟨𝔷, p, q⟩ := (exists_affine_fourth_power_repr g).2.2.2.1 𝒯
  (p a).1 (((exists_affine_fourth_power_repr g).2.2.2.2 τ hτ).2 𝔷 ((q _).2 h) ha)
theorem siegel_reduction_of_lie_normalizer (exists_affine_fourth_power_repr : exponential_coordinate_list) (lie_normalizer_reduction_1 : lie_normalizer_reduction_2) (continuous_polynomial_of_lie_reduction : finite_place_chordal_distance_properties.coordinate_algebra_intermediate_integrality) (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) {τ τ' : WittCoordinateLift g} {u : ℕ → upper_half_plane_relation g ℤ} (m : GaloisLevelCompatibility σ τ τ' u) :
    has_prescribed_valuation_exponents (fun K => com_124 (u K)) (aev_100 (SiegelGeometry.subobject_of_weighted_submodule τ)) (aev_100 (SiegelGeometry.subobject_of_weighted_submodule τ')) := fun A hA => by
  obtain ⟨-, -, ⟨𝔩, H⟩, h, -⟩ := continuous_polynomial_of_lie_reduction g τ m.src
  obtain ⟨h_arg_6425, t', c, -, -, le, -⟩ := (exists_alg_equiv_of_fixed_values g σ τ τ' u m).2 𝔩 H.1
  obtain ⟨A', a, b⟩ := prescribed_exponents_of_prefix_permutation (U := 𝔩.toSubmodule) (U' := h_arg_6425.toSubmodule) c A ((Submodule.span_le (p := 𝔩.toSubmodule)).2 (by
    rintro _ ⟨X, x, Y, y, rfl⟩
    obtain ⟨X', x1, deformed_anticommutator⟩ := h 𝔩 H X x
    obtain ⟨Y', mixed_anticommutator_eq_scaled_delta, y2⟩ := h 𝔩 H Y y
    have e1 := weighted_subobject_commutes exists_affine_fourth_power_repr m.src (𝒯 := {X - X'}) (by simpa using deformed_anticommutator) Y y _ rfl
    have e2 := weighted_subobject_commutes exists_affine_fourth_power_repr m.src (𝒯 := {Y - Y'}) (by simpa using y2) X' (H.2.1 x1) _ rfl
    rw [show X * Y - Y * X = X' * Y' - Y' * X' by linear_combination (norm := noncomm_ring) e2 - e1]
    exact 𝔩.lie_mem x1 mixed_anticommutator_eq_scaled_delta) hA)
  refine ⟨A', fun K => Submodule.span_mono ?_ (((lie_normalizer_reduction_1 g h_arg_6425 τ').2 t').2.1 _ (a K)), b⟩
  rintro _ ⟨X, x, Y, y, e⟩
  exact ⟨X, le H.2.1 x, Y, le H.2.1 y, e⟩
variable {𝔥 : Lie g} {B : Submodule ℚ (is_projective_tensor_power g r ℚ)} {L₀ 𝔲 : Sub r}
theorem exists_common_denominator_expression (m1 : block_coordinate_linearity_and_recovery) (t : IndicatorDecomposition 𝔥 B L₀) {c a v S} : bounded_aeval_of_common_denominator c a v S ∈ mk true 𝔥 B L₀ ↔ a ∈ 𝔥 ∧ v ∈ B ∧ S ∈ L₀ := by
  rw [((m1 g r).2.2.2 true 𝔥 B L₀ t).1]
  refine ⟨fun ⟨c', _, a', x, v', y, S', z, e⟩ => ?_, fun ⟨x, y, z⟩ => ⟨c, by simp, a, x, v, y, S, z, rfl⟩⟩
  obtain ⟨-, rfl, rfl, rfl⟩ := ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.1.1 e
  exact ⟨x, y, z⟩
theorem exists_block_factorization (m1 : block_coordinate_linearity_and_recovery) (t : IndicatorDecomposition 𝔥 B L₀) {A} :
    A ∈ exists_quartic_duplication_matrix (mk true 𝔥 B L₀) ↔ ∃ c, ∃ a ∈ aev_100 𝔥, ∃ v ∈ B, ∃ S ∈ L₀, A = bounded_aeval_of_common_denominator c a v S := by
  have p : ∀ c a (v : is_projective_tensor_power g r ℚ) S, algebraic_descent_of_valuation_tests (bounded_aeval_of_common_denominator c a v S) = a := fun c a v S => ((m1 g r).1 ℚ c c 0 a a v v S S).2.2.1
  have q : ∀ c c' a a' (v v' : is_projective_tensor_power g r ℚ) S S', a ∈ 𝔥 → a' ∈ 𝔥 →
      algebraic_descent_of_valuation_tests (bounded_aeval_of_common_denominator c a v S * bounded_aeval_of_common_denominator c' a' v' S' - bounded_aeval_of_common_denominator c' a' v' S' * bounded_aeval_of_common_denominator c a v S) = a * a' - a' * a := fun c c' a a' v v' S S' x y => by
    rw [((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2 (t.1 a x) (t.1 a' y), p]
  have h := ((m1 g r).2.2.2 true 𝔥 B L₀ t).1
  have e : {C | ∃ A ∈ mk true 𝔥 B L₀, ∃ A' ∈ mk true 𝔥 B L₀, C = algebraic_descent_of_valuation_tests (A * A' - A' * A)} =
      {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = A * B - B * A} := by
    refine Set.ext fun C => ⟨fun ⟨X, x, Y, y, e⟩ => ?_, fun ⟨a, x, b, y, e⟩ => ⟨bounded_aeval_of_common_denominator 0 a 0 0,
      (exists_common_denominator_expression m1 t).2 ⟨x, zero_mem _, zero_mem _⟩, bounded_aeval_of_common_denominator 0 b 0 0, (exists_common_denominator_expression m1 t).2 ⟨y, zero_mem _, zero_mem _⟩,
      e.trans (q _ _ _ _ _ _ _ _ x y).symm⟩⟩
    obtain ⟨c, -, a, x', v, -, S, -, rfl⟩ := (h X).1 x
    obtain ⟨c', -, a', y', v', -, S', -, rfl⟩ := (h Y).1 y
    exact ⟨a, x', a', y', e.trans (q _ _ _ _ _ _ _ _ x' y')⟩
  rw [exists_quartic_duplication_matrix, e]
  refine ⟨fun ⟨x, y⟩ => ?_, ?_⟩
  · obtain ⟨c, -, a, -, v, wed_100, S, hS, rfl⟩ := (h A).1 x
    exact ⟨c, a, p c a v S ▸ y, v, wed_100, S, hS, rfl⟩
  · rintro ⟨c, a, x, v, y, S, z, rfl⟩
    exact ⟨(exists_common_denominator_expression m1 t).2 ⟨linear_map_bracket_condition x, y, z⟩, (p c a v S).symm ▸ x⟩
def HomogeneousMonomialCircuit (𝔲 : Sub r) (T : WittCoordinateLift (g + r)) (B : Submodule ℚ (is_projective_tensor_power g r ℚ)) (L₀ : Sub r) : Prop :=
  IndicatorDecomposition (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)) B L₀ ∧ 𝔲 ≤ L₀ ∧ elliptic_quotient_parameter T ∈ extend_matrix_subspace ℝ B ∧ is_semisimple_ad_of_commuting T ∈ extend_matrix_subspace ℂ L₀
theorem exists_subobject_with_dyadic_bound (exists_affine_fourth_power_repr : exponential_coordinate_list) (m1 : block_coordinate_linearity_and_recovery) (core_condition_22 : analytic_continuity_condition_1) (analytic_compatibility : analytic_continuation_condition_5) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (s : HomogeneousMonomialCircuit 𝔲 T B L₀) :
    witt_lie_lift 𝔲 T ≤ mk true (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)) B L₀ ∧ 2 * dyadic_quadratic_valuation_bound (mk true (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)) B L₀) T =
      2 * sd (local_component_lifting T) + Module.finrank ℚ B + 2 * Module.finrank ℚ L₀ := by
  have a := ((analytic_compatibility g r T hT).2.1 _ B L₀ s.1).1.2 ⟨((exists_affine_fourth_power_repr g).2.2.2.2 _ hT.2).1, s.2.2⟩
  obtain ⟨-, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ B L₀ s.1
  refine ⟨sup_le (((core_condition_22 g r).2.2 T hT).2.1 _ a.2.2) fun A hA => ?_, ?_⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (exists_common_denominator_expression m1 s.1).2 ⟨zero_mem _, zero_mem _, s.2.1 hS⟩
  · have := (((analytic_compatibility g r T hT).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _
      ((exists_common_denominator_expression m1 s.1).2 ⟨zero_mem _, zero_mem _, zero_mem _⟩))).2.2.2 (((core_condition_22 g r).2.2 T hT).2.2.1 _ a).1).2.2
    rwa [e0, e1, e2] at this
theorem affine_chart_of_stalk_condition (exists_affine_fourth_power_repr : exponential_coordinate_list) (m1 : block_coordinate_linearity_and_recovery) (core_condition_22 : analytic_continuity_condition_1) (analytic_compatibility : analytic_continuation_condition_5) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (hu : ∀ S ∈ 𝔲, S.IsSymm)
    (w : quotient_curve_label g r ∈ subobject_of_weighted_submodule T) : ∃ B L₀, HomogeneousMonomialCircuit 𝔲 T B L₀ ∧ witt_lie_lift 𝔲 T = mk true (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)) B L₀ := by
  have a := (((core_condition_22 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  have w' : quotient_curve_label g r ∈ witt_lie_lift 𝔲 T := (le_sup_left : subobject_of_weighted_submodule T ≤ witt_lie_lift 𝔲 T) w
  obtain ⟨t, -, e, -⟩ := (analytic_compatibility g r T hT).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _ w')
  obtain ⟨evr_100, blm_100⟩ := ((analytic_compatibility g r T hT).2.1 _ _ _ t).1.1 (e w' ▸ a)
  have le := ((exists_affine_fourth_power_repr g).2.2.2.2 _ evr_100.1).2 _ evr_100.2.2
  have s : HomogeneousMonomialCircuit 𝔲 T (analytic_composition_bound (witt_lie_lift 𝔲 T)) (ana_101 (witt_lie_lift 𝔲 T)) := ⟨⟨fun A h => t.1 A (le h), t.2.1, fun x h => t.2.2.1 x (le h), t.2.2.2⟩,
    fun S h => Submodule.subset_span ((le_sup_right : bounded_doubled_coordinates g 𝔲 ≤ witt_lie_lift 𝔲 T) (((m1 g r).2.2.1 𝔲 _).2 ⟨S, h, rfl⟩)), blm_100⟩
  refine ⟨_, _, s, le_antisymm (exists_subobject_with_dyadic_bound exists_affine_fourth_power_repr m1 core_condition_22 analytic_compatibility hT s).1 fun A h => (e w').ge ?_⟩
  obtain ⟨c, -, x, hx, v, wed_100, S, hS, rfl⟩ := (((m1 g r).2.2.2 true _ _ _ s.1).1 A).1 h
  exact (exists_common_denominator_expression m1 t).2 ⟨le hx, wed_100, hS⟩
theorem projector_formulas_of_symmetric (dot_product_singleton_words : matrix_translation_half_bound) (b : is_projective_tensor_power g r ℚ) {c : IteratedIdealBounds r ℚ} (hc : c.IsSymm) : map_matrix_projector_formulas (rel_index_bound_and_finite_cover 1 b c) :=
  (((dot_product_singleton_words g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
theorem projector_formulas_inv {α : upper_half_plane_relation (g + r) ℚ} (h : map_matrix_projector_formulas α) : α⁻¹ * α = 1 ∧ α * α⁻¹ = 1 :=
  ⟨nonsing_inv_mul _ (SymplecticGroup.symplectic_det h.1), mul_nonsing_inv _ (SymplecticGroup.symplectic_det h.1)⟩
theorem bilinear_translation_identity (dot_product_singleton_words : matrix_translation_half_bound) (b : is_projective_tensor_power g r ℚ) (c : IteratedIdealBounds r ℚ) (t : ℚ) {a : upper_half_plane_relation g ℚ} (ha : PlaceSpecialization a) (v S) : rel_index_bound_and_finite_cover 1 b c * bounded_aeval_of_common_denominator t a v S =
    bounded_aeval_of_common_denominator t a (v - a * b + t • b) (S + bilinear_operation_bound b v - (2 : ℚ)⁻¹ • bilinear_operation_bound b (a * b) + (2 * t) • c) * rel_index_bound_and_finite_cover 1 b c := by
  simpa only [inv_one, one_mul, mul_one, Matrix.one_mul] using (((dot_product_singleton_words g r).1 ℚ).2.2 1 (one_mem _) b c).2.2 t a v S ha
theorem relation_height_data (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exists_affine_fourth_power_repr : exponential_coordinate_list) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5)
    (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (hu : ∀ S ∈ 𝔲, S.IsSymm) (s : HomogeneousMonomialCircuit 𝔲 T B L₀)
    (h : dyadic_quadratic_valuation_bound (mk true (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)) B L₀) T ≤ dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 T) T) : witt_lie_lift 𝔲 T = mk true (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)) B L₀ := by
  obtain ⟨b, c, hc, w⟩ := (analytic_compatibility g r T hT).1
  obtain ⟨a1, a2, -⟩ := symmetric_period_translation exists_square_decomposition_of_quartic ad_cube_apply_eq_ad_apply hT (one_mem _) b hc
  rw [((exists_square_decomposition_of_quartic g).2.2.1 _).1] at a2
  obtain ⟨B₁, L₁, s₁, e⟩ := affine_chart_of_stalk_condition exists_affine_fourth_power_repr m1 core_condition_22 analytic_compatibility a1 hu w
  obtain ⟨-, -, c1, c2⟩ := linear_independence_eq g r _ (projector_formulas_of_symmetric dot_product_singleton_words b hc)
  obtain ⟨d1, d2⟩ := exists_subobject_with_dyadic_bound exists_affine_fourth_power_repr m1 core_condition_22 analytic_compatibility hT s
  have d3 := (exists_subobject_with_dyadic_bound exists_affine_fourth_power_repr m1 core_condition_22 analytic_compatibility a1 s₁).2
  rw [← e, ((c2 _ _ (c1 𝔲 T hT)).2.2 T hT).2.2.2, a2] at d3
  have f : ∀ v ∈ B₁, ∀ S ∈ L₁, v ∈ B ∧ S - bilinear_operation_bound b v ∈ L₀ := fun v wed_100 S hS => ((exists_common_denominator_expression m1 s.1 (c := 0) (a := 0)).1
    (d1 ((c1 𝔲 T hT _).2 (by
      rw [bilinear_translation_identity dot_product_singleton_words b c 0 (by simp [PlaceSpecialization]), mul_assoc, (projector_formulas_inv (projector_formulas_of_symmetric dot_product_singleton_words b hc)).2, mul_one, e]
      exact (exists_common_denominator_expression m1 s₁.1).2 ⟨zero_mem _, by simpa using wed_100, by simpa [bilinear_operation_bound] using hS⟩)))).2
  have f1 : B₁ ≤ B := fun v wed_100 => (f v wed_100 0 (zero_mem _)).1
  have f2 : L₁ ≤ L₀ := fun S hS => by simpa [bilinear_operation_bound] using (f 0 (zero_mem _) S hS).2
  have r1 := Submodule.finrank_mono f1
  have r2 := Submodule.finrank_mono f2
  rw [Submodule.eq_of_le_of_finrank_le f1 (by omega), Submodule.eq_of_le_of_finrank_le f2 (by omega), a2] at e
  have := ((lie_compatible_arithmetic_action _ _ (projector_formulas_of_symmetric dot_product_singleton_words b hc).1).2.2 _ _ (c1 𝔲 T hT)).1
  rw [e] at this
  exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le d1 this.le)

end is_admissible_matrix.G
