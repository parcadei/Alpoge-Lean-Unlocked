import P.SymmetricShearConjugation_M82994
import P.WeightedIrreducibilityBounds_M28334
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix Complex SiegelGeometry Filter Topology
open SiegelGeometry.holds_for_admissible_forms (integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100 Inv_100 germ_derivation_polynomial is_term_add etale_solution_span_pow real_span_of_lattice DomainScaleBound conjugate_germ_representation aeval_preserves_congruence IsFractionFieldImage GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem lift_differential_mem_of_stable {𝔥 : Lie (g + r)} (hp : ∀ A ∈ 𝔥, rational_block_condition A) {w : upper_half_plane_relation (g + r) ℚ} (hw : w ∈ 𝔥) (tez_100 : ArithmeticAnalyticParametrization (-1) w)
    (twm_100 : algebraic_descent_of_valuation_tests w = 0) {y : upper_half_plane_relation (g + r) ℂ} (mixed_anticommutator_eq_scaled_delta : ArithmeticAnalyticParametrization 0 y) (y2 : algebraic_descent_of_valuation_tests y ∈ extend_matrix_subspace ℂ (𝔥.toSubmodule.map (principal_block_linear_map ℚ)))
    (k : y * arithmetic_analytic_parametrization_base_change ℂ w - arithmetic_analytic_parametrization_base_change ℂ w * y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥) : y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥 := by
  obtain ⟨A', a1, a2⟩ : _ ∈ (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥).map (principal_block_linear_map ℂ) :=
    map_scalar_extension_mem LinearMap.id _ (by rintro _ ⟨B, hB, rfl⟩; exact ⟨_, base_change_mem_complex_lie hB, rfl⟩) _ y2
  obtain ⟨e, he⟩ := exists_arithmetic_analytic_parametrization hp a1
  have a3 := add_mem a1 (Submodule.smul_mem _ e (base_change_mem_complex_lie hw))
  have := lie_commutator_criterion hw tez_100 twm_100 (y := y - (A' + e • arithmetic_analytic_parametrization_base_change ℂ w)) (by simpa using mixed_anticommutator_eq_scaled_delta.fg_adjoin_and_is_transcendence_basis (he.add ((tez_100.arithmetic_analytic_parametrization_base_change (K := ℂ)).smul e)))
    (by rw [valuation_descent_sub, descent_add, descent_smul, show algebraic_descent_of_valuation_tests A' = algebraic_descent_of_valuation_tests y from a2, show algebraic_descent_of_valuation_tests (arithmetic_analytic_parametrization_base_change ℂ w) = arithmetic_analytic_parametrization_base_change ℂ (algebraic_descent_of_valuation_tests w) from rfl, twm_100,
      matrix_base_change_zero, smul_zero, add_zero, sub_self]) (by
      convert sub_mem k (commutator_mem_scalar_extension (fun _ a _ b => ad_mem_of_mem_derivation_residue a b) _ a3 _ (base_change_mem_complex_lie hw)) using 1
      generalize A' + e • arithmetic_analytic_parametrization_base_change ℂ w = B
      noncomm_ring)
  simpa using add_mem this a3
def DifferentialGeneratingSystem.assemble_block_linear_map (F : DifferentialGeneratingSystem) (g r : ℕ) : upper_half_plane_relation g ℚ × is_admissible_matrix.is_projective_tensor_power g r ℚ × IteratedIdealBounds r ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ :=
  ⟨⟨fun p => bounded_aeval_of_common_denominator 0 p.1 p.2.1 p.2.2, fun p q => by simpa using (F.block_add_smul 1 p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2).symm⟩,
    fun t p => by
      have z0 : bounded_aeval_of_common_denominator 0 0 (0 : is_admissible_matrix.is_projective_tensor_power g r ℚ) 0 = 0 := by simpa using (F.block_add_smul (-1) 0 0 (0 : is_admissible_matrix.is_projective_tensor_power g r ℚ) 0 0 0).symm
      simpa [z0] using (F.block_add_smul t 0 p.1 0 p.2.1 0 p.2.2).symm⟩
theorem DifferentialGeneratingSystem.mk_iff (F : DifferentialGeneratingSystem) {𝔨 : Lie g} {B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)} {L} (exi_200 : IndicatorDecomposition 𝔨 B L) (A) :
    A ∈ is_admissible_matrix.mk false 𝔨 B L ↔ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = bounded_aeval_of_common_denominator 0 a v S :=
  (((F.m1 g r).2.2.2 false _ _ _ exi_200).1 A).trans ⟨fun ⟨_, h, k⟩ => h rfl ▸ k, fun k => ⟨0, fun _ => rfl, k⟩⟩

theorem dual_derivation_basis_comap (F : DifferentialGeneratingSystem) (exists_affine_fourth_power_repr : exponential_coordinate_list) : PointedDifferentialAlgebra.indicator_decomposition_locus_inclusion := fun g r T 𝔨 B L exi_200 exists_spanning_field_generators hL hB hw T' hT' => by
  have h := exists_spanning_field_generators.1
  have pm := (F.small_range_sequence_of_det h).2.1
  obtain ⟨w, wei_121, tez_100, twm_100, v, e⟩ := F.bracket_block_matrix_formula h
  have nhds_within_eq_of_generation_bounds : ∀ A ∈ is_admissible_matrix.mk false 𝔨 B L, A * w - w * A ∈ is_admissible_matrix.mk false 𝔨 B L := fun A hA => by
    simpa using neg_mem (mem_normalizer_iff_commutator.1 ((F.lie_compatible_iff_le_normalizer h exists_spanning_field_generators.2.1).1 exists_spanning_field_generators wei_121) A hA)
  let K := (is_admissible_matrix.subobject_of_weighted_submodule T).toSubmodule.comap (F.assemble_block_linear_map g r)
  have shifted_commutator_sandwich_eq_zero : ∀ b ∈ B, ∃ S, (0, b, S) ∈ K := fun b hb => by
    let D : Lie (g + r) := lie_of_predicate (fun A => A ∈ exists_bounded_integral_realization g r ∧ ∃ m ∈ is_admissible_matrix.subobject_of_weighted_submodule T, A - m ∈ bounded_doubled_coordinates g (valuation_subspace_2 r))
      ⟨zero_mem _, 0, zero_mem _, by simp⟩
      (fun _ _ ⟨a, m, b, c⟩ ⟨a', m', b', c'⟩ => ⟨add_mem a a', _, add_mem b b', add_sub_add_comm _ _ m m' ▸ add_mem c c'⟩)
      (fun t _ ⟨a, m, b, c⟩ => ⟨LieSubalgebra.smul_mem _ t a, _, LieSubalgebra.smul_mem _ t b,
        smul_sub t _ m ▸ LieSubalgebra.smul_mem _ t c⟩)
      fun _ _ ⟨a, m, b, c⟩ ⟨a', m', b', c'⟩ => ⟨ad_mem_of_mem_derivation_residue a a', _, ad_mem_of_mem_derivation_residue b b', by
        convert sub_mem (F.commutator_mem_doubled_coordinates (theta_elimination_iff.2 a) c') (F.commutator_mem_doubled_coordinates (pm m' b') c) using 1
        noncomm_ring⟩
    have : witt_lie_lift (valuation_subspace_2 r) T ≤ D := sup_le (fun A hA => ⟨theta_elimination_iff.1 (pm A hA), A, hA, by simp⟩) fun A hA =>
      ⟨theta_elimination_iff.1 ((F.witt_lift_sequence h valuation_subspace_splitting).2.1 A ((le_sup_right : bounded_doubled_coordinates g _ ≤ witt_lie_lift _ T) hA)), 0, zero_mem _, by simpa using hA⟩
    obtain ⟨-, m, m1, dot_product_singleton_words⟩ := this (hB b hb)
    obtain ⟨S, -, ad_cube_apply_eq_ad_apply⟩ := ((F.m1 g r).2.2.1 _ _).1 dot_product_singleton_words
    refine ⟨-S, ?_⟩
    rw [show ((0, b, -S) : upper_half_plane_relation g ℚ × is_admissible_matrix.is_projective_tensor_power g r ℚ × IteratedIdealBounds r ℚ) = (0, b, 0) - (0, 0, S) by simp, Submodule.mem_comap, map_sub]
    change bounded_aeval_of_common_denominator 0 0 b 0 - bounded_aeval_of_common_denominator 0 0 0 S ∈ _
    rwa [← ad_cube_apply_eq_ad_apply, sub_sub_cancel]
  have mul_106 : ∀ S ∈ L, (0, 0, S) ∈ K := fun S hS =>
    (Submodule.span_le (p := K.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _))).2 (by
      rintro _ ⟨b, hb, b', hb', rfl⟩
      obtain ⟨S, s⟩ := shifted_commutator_sandwich_eq_zero b hb
      obtain ⟨S', s'⟩ := shifted_commutator_sandwich_eq_zero b' hb'
      have : bounded_aeval_of_common_denominator 0 0 b S * bounded_aeval_of_common_denominator 0 0 b' S' - bounded_aeval_of_common_denominator 0 0 b' S' * bounded_aeval_of_common_denominator 0 0 b S ∈ is_admissible_matrix.subobject_of_weighted_submodule T := ad_mem_of_mem_derivation_residue s s'
      rw [F.block_matrix_commutator _ _ _ _ _ _ zero_family_of_tendsto_at_top zero_family_of_tendsto_at_top] at this
      change bounded_aeval_of_common_denominator 0 0 0 (bilinear_operation_bound b b') ∈ is_admissible_matrix.subobject_of_weighted_submodule T
      simpa using this) (hL hS)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ b ∈ B, (0, b, 0) ∈ K := fun b hb => by
    obtain ⟨S, s⟩ := shifted_commutator_sandwich_eq_zero b hb
    have s2 : (0, b, bilinear_operation_bound b v + (2 : ℚ) • S) ∈ K := (congrArg (· ∈ is_admissible_matrix.subobject_of_weighted_submodule T) (e b S)).mp (ad_mem_of_mem_derivation_residue s wei_121)
    obtain ⟨_, -, _, -, S', mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := (F.mk_iff exi_200 _).1 (nhds_within_eq_of_generation_bounds _ ((F.mk_iff exi_200 _).2
      ⟨0, zero_mem _, b, hb, 0, zero_mem _, rfl⟩))
    rw [e] at determinant_product_equations_of_pos
    convert add_mem (sub_mem (add_mem s s) s2) (mul_106 _ mul_vec_eq_zero_of_det_ne_zero) using 1
    rw [← (F.parameters_eq_of_evaluation_eq determinant_product_equations_of_pos).2.2]; simp [two_smul]
  have deformed_anticommutator : algebraic_descent_of_valuation_tests (transfer_invariant_valuation_predicate T' - transfer_invariant_valuation_predicate T) = exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T') - complex_of_rooted_direction_system (local_component_lifting T)) := by rw [valuation_descent_sub, matrix_transform_sub, F.projection_matrix_compatibility h, F.projection_matrix_compatibility hT'.1]
  refine ⟨hT'.1, lift_differential_mem_of_stable pm wei_121 tez_100 twm_100 (by simpa using (F.analytic_parametrization_neg_i hT'.1).fg_adjoin_and_is_transcendence_basis (F.analytic_parametrization_neg_i h)) ?_
    (map_scalar_extension_mem (U := (is_admissible_matrix.mk false 𝔨 B L).toSubmodule) (LinearMap.mulRight ℂ (arithmetic_analytic_parametrization_base_change ℂ w) - LinearMap.mulLeft ℂ (arithmetic_analytic_parametrization_base_change ℂ w)) _
      (fun A hA => ?_) _ hT'.2)⟩
  · let I : Lie g := lie_of_predicate (· ∈ (is_admissible_matrix.subobject_of_weighted_submodule T).toSubmodule.map (principal_block_linear_map ℚ)) (zero_mem _) (fun _ _ => add_mem)
      (fun c _ => Submodule.smul_mem _ c) (by
        rintro _ _ ⟨A, a, rfl⟩ ⟨A', a', rfl⟩
        obtain ⟨_, p⟩ := theta_elimination_iff.1 (pm A a)
        obtain ⟨_, p'⟩ := theta_elimination_iff.1 (pm A' a')
        exact ⟨_, ad_mem_of_mem_derivation_residue a a', (valuation_descent_sub _ _).trans (by rw [descent_mul_1 p p', descent_mul_1 p' p]; rfl)⟩)
    have : SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T) ≤ I := ((exists_affine_fourth_power_repr g).2.2.2.2 _ h.2).2 I ((mem_extended_matrix_subspace (U := I.toSubmodule)).1
      (F.projection_matrix_compatibility h ▸ mem_complex_span_iff_forall_linear_map.2 fun l => ⟨_, mem_complexification_iff.1 (F.small_range_sequence_of_det h).2.2 l, rfl⟩))
    rw [deformed_anticommutator]
    refine (mem_extended_matrix_subspace (U := I.toSubmodule)).2 (derivation_residue_set_mono_1 this (hw ⟨hT'.1.2, mem_residue_of_complex_lift (linear_map_mem_of_span (h_arg_6425 := local_property_of_uniform_presentations r 𝔨) (fun A hA =>
      ⟨theta_elimination_iff.1 (exists_spanning_field_generators.2.1 A hA), ?_⟩) hT'.2) deformed_anticommutator⟩).2)
    obtain ⟨a, ha, _, -, _, -, rfl⟩ := (F.mk_iff exi_200 _).1 hA
    rwa [F.recover_common_denominator_parameter]
  · change arithmetic_analytic_parametrization_base_change ℂ A * arithmetic_analytic_parametrization_base_change ℂ w - arithmetic_analytic_parametrization_base_change ℂ w * arithmetic_analytic_parametrization_base_change ℂ A ∈ _
    rw [← matrix_condition_base_change_mul, ← matrix_condition_base_change_mul, ← matrix_base_change_sub]
    obtain ⟨_, p⟩ := theta_elimination_iff.1 (exists_spanning_field_generators.2.1 A hA)
    obtain ⟨a, -, b, hb, S, hS, s⟩ := (F.mk_iff exi_200 _).1 (nhds_within_eq_of_generation_bounds A hA)
    have := congrArg algebraic_descent_of_valuation_tests s
    rw [F.recover_common_denominator_parameter, valuation_descent_sub, descent_mul_1 p tez_100, descent_mul_1 tez_100 p, twm_100, mul_zero, zero_mul, sub_self] at this
    rw [s, ← this]
    have k := add_mem (ad_mul_vec_eq_inclusion_mul_ad_mul_projection b hb) (mul_106 S hS)
    simp only [Prod.mk_add_mk, add_zero, zero_add] at k
    exact base_change_mem_complex_lie k

def lie_subspace_period_condition (𝔲 : Sub r) (𝔫 : Lie (g + r)) (T : WittCoordinateLift (g + r)) : Prop := is_admissible_matrix.lie_subspace_compatible 𝔫 T ∧ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔫 T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 T) T ∧
  ¬ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔫 T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T
theorem DifferentialGeneratingSystem.submodule_condition_transform (F : DifferentialGeneratingSystem) {𝔲 : Sub r} {α : upper_half_plane_relation (g + r) ℚ} (p : map_matrix_projector_formulas α) {𝔫 h_arg_8307 : Lie (g + r)} (c : SiegelGeometry.RationalAndLocalMatrixData α 𝔫 h_arg_8307) {T}
    (h : lie_subspace_period_condition 𝔲 𝔫 T) : lie_subspace_period_condition 𝔲 h_arg_8307 (upper_half_plane_action α T) := by
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := F.linear_independence_eq g r α p
  have m := h.1.1
  refine ⟨((le_one_sub_inv_mul _ _ c).2.2 T m).1 h.1, ?_, fun k => h.2.2 fun x hx => ?_⟩
  · rw [← ((le_one_sub_inv_mul _ _ c).2.2 T m).2.2.1, ← ((le_one_sub_inv_mul _ _ (a3 𝔲 T m)).2.2 T m).2.2.1]; exact Set.image_mono h.2.1
  · rw [← ((le_one_sub_inv_mul _ _ c).2.2 T m).2.2.1, ← ((le_one_sub_inv_mul _ _ (a2 𝔲)).2.2 T m).2.2.1] at k
    obtain ⟨y, hy, e⟩ := k ⟨x, hx, rfl⟩
    have i : ∀ z ∈ theta_coordinate_value_pow_four_transform g r, upper_half_plane_action α⁻¹ (upper_half_plane_action α z) = z := fun z hz => by
      rw [← ((F.number_field_polynomial_data_2 g r z hz).2.2.2 α p).2.2 _ a1, nonsing_inv_mul _ (SymplecticGroup.symplectic_det p.1),
        ((F.exists_square_decomposition_of_quartic _).2.2.1 z).1]
    rwa [← i x hx.1, ← e, i y hy.1]
theorem exists_local_matrix_data {G : ℕ} {α : upper_half_plane_relation G ℚ} (d : IsUnit α.det) (a : Lie G) : ∃ b, SiegelGeometry.RationalAndLocalMatrixData α a b :=
  ⟨lie_of_predicate (fun A => α⁻¹ * A * α ∈ a) (by simp) (fun _ _ h k => by simpa [mul_add, add_mul] using add_mem h k)
    (fun c _ h => by simpa using a.smul_mem c h) fun x y h k => by
      convert ad_mem_of_mem_derivation_residue h k using 1
      linear_combination (norm := noncomm_ring) α⁻¹ * y * mul_nonsing_inv _ d * x * α - α⁻¹ * x * mul_nonsing_inv _ d * y * α,
    fun A => by
      change _ ↔ α⁻¹ * (α * A * α⁻¹) * α ∈ a
      rw [← mul_assoc, ← mul_assoc, nonsing_inv_mul _ d, one_mul, mul_assoc, nonsing_inv_mul _ d, mul_one]⟩
section
variable {m n k : Type} {P a b : ℕ}
def rational_matrix_size_bound (K : ℕ) (A : Matrix m n ℚ) : Prop := ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ K) ∧ B.map (Int.cast : ℤ → ℚ) = A
theorem rational_matrix_size_bound.up {A : Matrix m n ℚ} (h : rational_matrix_size_bound a A) (k : a ≤ b) : rational_matrix_size_bound b A :=
  h.imp fun _ x => ⟨fun i j => (x.1 i j).trans (by exact_mod_cast k), x.2⟩
theorem rational_matrix_size_bound.mul [Fintype n] {A : Matrix m n ℚ} {B : Matrix n k ℚ} (hn : Fintype.card n ≤ P) (h : rational_matrix_size_bound (P ^ a) A)
    (k : rational_matrix_size_bound (P ^ b) B) : rational_matrix_size_bound (P ^ (a + b + 1)) (A * B) := by
  obtain ⟨A, a1, rfl⟩ := h
  obtain ⟨B, evr_100, rfl⟩ := k
  refine ⟨A * B, derivative_bounds_iff_list.1 (normalized_inverse_mono (normalized_inverse_data_mul_2 (derivative_bounds_iff_list.2 a1) (derivative_bounds_iff_list.2 evr_100)) ?_), Matrix.map_mul (f := Int.castRingHom ℚ)⟩
  rw [pow_succ', pow_add]; exact_mod_cast Nat.mul_le_mul_right _ hn
theorem rational_matrix_size_bound.fg_adjoin_and_is_transcendence_basis {A B : Matrix m n ℚ} (hP : 2 ≤ P) (h : rational_matrix_size_bound (P ^ a) A) (k : rational_matrix_size_bound (P ^ a) B) : rational_matrix_size_bound (P ^ (a + 1)) (A - B) := by
  obtain ⟨A, a1, rfl⟩ := h
  obtain ⟨B, evr_100, rfl⟩ := k
  refine ⟨A - B, derivative_bounds_iff_list.1 (normalized_inverse_mono (normalized_inverse_sub (derivative_bounds_iff_list.2 a1) (derivative_bounds_iff_list.2 evr_100)) ?_), by ext; simp⟩
  rw [pow_succ', ← two_mul]; exact_mod_cast Nat.mul_le_mul_right _ hP
theorem rational_matrix_size_bound.exi_106 {A : Matrix m n ℚ} (h : rational_matrix_size_bound a A) : rational_matrix_size_bound a (-A) := by
  obtain ⟨A, a1, rfl⟩ := h
  exact ⟨-A, by simpa using a1, by ext; simp⟩
theorem rational_matrix_size_bound.trdeg_of_independent_coordinate_polynomials {A : Matrix m n ℚ} (h : rational_matrix_size_bound a A) : rational_matrix_size_bound a Aᵀ := by
  obtain ⟨A, a1, rfl⟩ := h
  exact ⟨Aᵀ, fun i j => a1 j i, rfl⟩
theorem rational_matrix_size_bound.smul {A : Matrix m n ℚ} {c : ℕ} (hc : c ≤ P) (h : rational_matrix_size_bound (P ^ a) A) : rational_matrix_size_bound (P ^ (a + 1)) ((c : ℚ) • A) := by
  obtain ⟨A, a1, rfl⟩ := h
  refine ⟨(c : ℤ) • A, fun i j => ?_, by ext; simp⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, pow_succ', Nat.cast_mul]
  exact mul_le_mul (by exact_mod_cast hc) (a1 i j) (abs_nonneg _) (by positivity)
theorem matrix_condition_zero : rational_matrix_size_bound a (0 : Matrix m n ℚ) := ⟨0, by simp, Matrix.map_zero _ Int.cast_zero⟩
theorem matrix_condition_pow_zero : rational_matrix_size_bound (P ^ 0) (J (Fin g) ℚ) := ⟨J (Fin g) ℤ, by
  rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp, by
  ext (i | i) (j | j) <;> simp [J, one_apply]⟩
theorem rational_matrix_size_bound.bilinear_operation_bound {p q : is_admissible_matrix.is_projective_tensor_power g r ℚ} (hP : 2 ≤ P) (hn : Fintype.card (power_series_order_ideal g) ≤ P) (h : rational_matrix_size_bound (P ^ a) p) (k : rational_matrix_size_bound (P ^ a) q) :
    rational_matrix_size_bound (P ^ (a + 0 + 1 + a + 1 + 1)) (bilinear_operation_bound p q) := ((k.trdeg_of_independent_coordinate_polynomials.mul hn matrix_condition_pow_zero).mul hn h).fg_adjoin_and_is_transcendence_basis hP ((h.trdeg_of_independent_coordinate_polynomials.mul hn matrix_condition_pow_zero).mul hn k)
theorem rational_matrix_size_bound.bounded_aeval_of_common_denominator {x : upper_half_plane_relation g ℚ} {v : is_admissible_matrix.is_projective_tensor_power g r ℚ} {S : IteratedIdealBounds r ℚ} (hP : 2 ≤ P) (hn : Fintype.card (power_series_order_ideal g) ≤ P) (h1 : rational_matrix_size_bound (P ^ a) x)
    (h2 : rational_matrix_size_bound (P ^ a) v) (h3 : rational_matrix_size_bound (P ^ a) S) : rational_matrix_size_bound (P ^ (a + 0 + 1)) (bounded_aeval_of_common_denominator 0 x v S) := by
  have u : P ^ a ≤ P ^ (a + 0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (h2.trdeg_of_independent_coordinate_polynomials.mul hn matrix_condition_pow_zero).exi_106
  obtain ⟨x, x1, rfl⟩ := h1.up u
  obtain ⟨S, s1, rfl⟩ := h3.up u
  obtain ⟨V, v1, v2⟩ := h2.up u
  rw [is_admissible_matrix.bounded_aeval_of_common_denominator, ← determinant_product_equations_of_fintype, ← v2]
  generalize P ^ (a + 0 + 1) = K at *
  refine ⟨reindex (spe_100 g r) (spe_100 g r) (fromBlocks x (fromCols 0 V) (fromRows Z 0) (fromBlocks 0 S 0 0)), fun i j => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (spe_100 g r).surjective i
    obtain ⟨j, rfl⟩ := (spe_100 g r).surjective j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [x1, s1, v1, map_zeta_ratio_inv_action]
  · ext i j
    obtain ⟨i, rfl⟩ := (spe_100 g r).surjective i
    obtain ⟨j, rfl⟩ := (spe_100 g r).surjective j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [eval_sum_elim_eq_algebra_map_mul]
end

end is_admissible_matrix.galois_equivariant_correspondence_growth.G
