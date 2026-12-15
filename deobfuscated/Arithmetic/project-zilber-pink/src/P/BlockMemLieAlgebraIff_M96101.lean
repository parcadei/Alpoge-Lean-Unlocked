import P.FiniteSpanOfBoundedImages_M12830

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.scalar_extension_property
open Matrix Complex SiegelGeometry is_admissible_matrix.period_coordinate_list Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (is_projective_tensor_power g r ℚ)} {L : Sub r} {T T' : WittCoordinateLift (g + r)}

def PairedRepresentationBounds (𝔩 : Lie (g + r)) (𝔥 : Lie g) (B : Submodule ℚ (is_projective_tensor_power g r ℚ)) (L : Sub r) : Prop :=
  ∀ a v S, bounded_aeval_of_common_denominator 0 a v S ∈ 𝔩 ↔ a ∈ 𝔥 ∧ v ∈ B ∧ S ∈ L
def is_compatible_lie_extension (𝔥 : Lie g) (B : Submodule ℚ (is_projective_tensor_power g r ℚ)) (L : Sub r) (T : WittCoordinateLift (g + r)) : Prop :=
  SiegelGeometry.lie_subspace_compatible 𝔥 (local_component_lifting T) ∧ (∀ b ∈ B, complex_of_rooted_direction_system (local_component_lifting T) * exists_positive_trace_ratio b ∈ extend_matrix_subspace ℝ B ∧ bilinear_operation_bound (elliptic_quotient_parameter T) (exists_positive_trace_ratio b) ∈ extend_matrix_subspace ℝ L) ∧ ∀ a ∈ 𝔥, toR a * elliptic_quotient_parameter T ∈ extend_matrix_subspace ℝ B

theorem PairedRepresentationBounds.block_mem_lie_algebra_iff (h : PairedRepresentationBounds 𝔩 𝔥 B L) {a : upper_half_plane_relation g ℝ} {v : is_projective_tensor_power g r ℂ} {S : IteratedIdealBounds r ℂ} :
    bounded_aeval_of_common_denominator 0 (exists_nonzero_twisted_power_sum a) v S ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 ↔ a ∈ derivation_residue_set 𝔥 ∧ v ∈ extend_matrix_subspace ℂ B ∧ S ∈ extend_matrix_subspace ℂ L := by
  refine Iff.trans ?_ (and_congr_left' (parameter_pair_iff (U := 𝔥.toSubmodule)))
  refine (mem_extend_matrix_subspace_iff (U := 𝔩.toSubmodule)).trans ?_
  simp only [mem_extend_matrix_subspace_iff, ← forall_and]
  refine forall_congr' fun φ => ?_
  rw [show (bounded_aeval_of_common_denominator 0 (exists_nonzero_twisted_power_sum a) v S).map φ = _ from map_block_construction_1 φ.toAddMonoidHom _ _ _ _, map_zero]
  exact h _ _ _

theorem complexify_block_matrix_2 (c : ℚ) (a : upper_half_plane_relation g ℚ) (v : is_projective_tensor_power g r ℚ) (S : IteratedIdealBounds r ℚ) :
    toC (bounded_aeval_of_common_denominator c a v S) = bounded_aeval_of_common_denominator (c : ℂ) (exists_nonzero_twisted_power_sum (toR a)) (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio v)) (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio S)) :=
  (map_block_construction_1 (Rat.castHom ℂ).toAddMonoidHom c a v S).trans (by congr 1 <;> ext <;> simp [rc, exists_positive_trace_ratio, toR])

theorem real_matrix_map_mul {l m n : Type} [Fintype m] (x : Matrix l m ℝ) (y : Matrix m n ℝ) : exists_nonzero_twisted_power_sum (x * y) = exists_nonzero_twisted_power_sum x * exists_nonzero_twisted_power_sum y :=
  Matrix.map_mul (f := ofRealHom)
theorem matrix_transform_sub {m n : Type} (x y : Matrix m n ℝ) : exists_nonzero_twisted_power_sum (x - y) = exists_nonzero_twisted_power_sum x - exists_nonzero_twisted_power_sum y := by ext; simp [exists_nonzero_twisted_power_sum]
theorem complexify_zero_1 {m n : Type} : exists_nonzero_twisted_power_sum (0 : Matrix m n ℝ) = 0 := by ext; simp [exists_nonzero_twisted_power_sum]
theorem trace_ratio_zero {m n : Type} : exists_positive_trace_ratio (0 : Matrix m n ℚ) = 0 := by ext; simp [exists_positive_trace_ratio]
theorem transform_bilinear_operation (v w : is_projective_tensor_power g r ℝ) : exists_nonzero_twisted_power_sum (bilinear_operation_bound v w) = bilinear_operation_bound (exists_nonzero_twisted_power_sum v) (exists_nonzero_twisted_power_sum w) := bilinear_map_base_change ofRealHom v w
theorem real_matrix_mem_base_change {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {A} (h : A ∈ U) : exists_positive_trace_ratio A ∈ extend_matrix_subspace ℝ U :=
  Submodule.subset_span (Set.mem_image_of_mem _ h)

theorem mul_mem_extended_matrix_subspace (h : IndicatorDecomposition 𝔥 B L) {a : upper_half_plane_relation g ℝ} {v : is_projective_tensor_power g r ℝ} (ha : a ∈ derivation_residue_set 𝔥) (wed_100 : v ∈ extend_matrix_subspace ℝ B) : a * v ∈ extend_matrix_subspace ℝ B := by
  refine map_mem_of_mem_extend_matrix_subspace (U := 𝔥.toSubmodule) (V := extend_matrix_subspace ℝ B) (mulRightLinearMap _ ℝ v) (fun A hA => ?_) ha
  refine map_mem_of_mem_extend_matrix_subspace (V := extend_matrix_subspace ℝ B) (mulLeftLinearMap _ ℝ (A.map Rat.cast)) (fun b hb => ?_) wed_100
  exact (congrArg (· ∈ extend_matrix_subspace ℝ B) (Matrix.map_mul (f := Rat.castHom ℝ))).mp (real_matrix_mem_base_change (h.2.2.1 A hA b hb))
theorem bilinear_mem_extended_subspace (h : IndicatorDecomposition 𝔥 B L) {v w : is_projective_tensor_power g r ℝ} (wed_100 : v ∈ extend_matrix_subspace ℝ B) (hw : w ∈ extend_matrix_subspace ℝ B) : bilinear_operation_bound v w ∈ extend_matrix_subspace ℝ L := by
  refine map_mem_of_mem_extend_matrix_subspace (V := extend_matrix_subspace ℝ L) ((tensor_power_pairing ℝ).flip w) (fun A hA => ?_) wed_100
  refine map_mem_of_mem_extend_matrix_subspace (V := extend_matrix_subspace ℝ L) (tensor_power_pairing ℝ (A.map Rat.cast)) (fun b hb => ?_) hw
  exact (congrArg (· ∈ extend_matrix_subspace ℝ L) (bilinear_map_base_change (Rat.castHom ℝ) A b)).mp (real_matrix_mem_base_change (h.2.2.2 A hA b hb))
theorem is_compatible_lie_extension.mul_mem_of_compatible_extension (h : is_compatible_lie_extension 𝔥 B L T) {b : is_projective_tensor_power g r ℝ} (hb : b ∈ extend_matrix_subspace ℝ B) : complex_of_rooted_direction_system (local_component_lifting T) * b ∈ extend_matrix_subspace ℝ B :=
  map_mem_of_mem_extend_matrix_subspace (V := extend_matrix_subspace ℝ B) (mulLeftLinearMap _ ℝ (complex_of_rooted_direction_system (local_component_lifting T))) (fun b hb => (h.2.1 b hb).1) hb
theorem is_compatible_lie_extension.bilinear_map_mem_of_compatible (h : is_compatible_lie_extension 𝔥 B L T) {b : is_projective_tensor_power g r ℝ} (hb : b ∈ extend_matrix_subspace ℝ B) : bilinear_operation_bound (elliptic_quotient_parameter T) b ∈ extend_matrix_subspace ℝ L :=
  map_mem_of_mem_extend_matrix_subspace (V := extend_matrix_subspace ℝ L) (tensor_power_pairing ℝ (elliptic_quotient_parameter T)) (fun b hb => (h.2.1 b hb).2) hb
theorem is_compatible_lie_extension.v (h : is_compatible_lie_extension 𝔥 B L T) {a : upper_half_plane_relation g ℝ} (ha : a ∈ derivation_residue_set 𝔥) : a * elliptic_quotient_parameter T ∈ extend_matrix_subspace ℝ B :=
  map_mem_of_mem_extend_matrix_subspace (U := 𝔥.toSubmodule) (V := extend_matrix_subspace ℝ B) (mulRightLinearMap _ ℝ (elliptic_quotient_parameter T)) h.2.2 ha
theorem commutator_mem_chart {a b : upper_half_plane_relation g ℝ} (ha : PlaceSpecialization a) (hb : PlaceSpecialization b) : PlaceSpecialization (a * b - b * a) := by
  have e1 := eq_neg_of_add_eq_zero_left ha
  have e2 := eq_neg_of_add_eq_zero_left hb
  simp only [PlaceSpecialization, transpose_sub, transpose_mul, sub_mul, mul_assoc, e1, e2, mul_neg]
  simp only [← mul_assoc, e1, e2]
  noncomm_ring
theorem specialization_of_upper_half_plane (h : upper_half_plane_condition_1 𝔥) {a : upper_half_plane_relation g ℝ} (ha : a ∈ derivation_residue_set 𝔥) : PlaceSpecialization a := by
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact finite_span_of_bounded_images (Rat.castHom ℝ) (h A hA)
  | zero => exact zero_family_of_tendsto_at_top
  | add x y _ _ a b => rw [PlaceSpecialization, transpose_add, add_mul, mul_add, add_add_add_comm, a, b, add_zero]
  | smul t x _ a => rw [PlaceSpecialization, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, a, smul_zero]

variable (l1 : coefficientNorm_1) (m1 : block_coordinate_linearity_and_recovery) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (hT : T ∈ theta_coordinate_value_pow_four_transform g r)
include m1 in
theorem paired_bounds_and_rationality (ε : Bool) (h : IndicatorDecomposition 𝔥 B L) : PairedRepresentationBounds (mk ε 𝔥 B L) 𝔥 B L ∧ ∀ A ∈ mk ε 𝔥 B L, rational_block_condition A := by
  have k := ((m1 g r).2.2.2 ε 𝔥 B L h).1
  refine ⟨fun a v S => (k _).trans ⟨?_, fun e => ⟨0, fun _ => rfl, a, e.1, v, e.2.1, S, e.2.2, rfl⟩⟩, fun A hA => ?_⟩
  · rintro ⟨c, -, a', ha, v', wed_100, S', hS, e⟩
    obtain ⟨-, rfl, rfl, rfl⟩ := (parameters_eq_of_evaluation_eq _ _ _ _ _ _ _ _ m1).1 e
    exact ⟨ha, wed_100, hS⟩
  · obtain ⟨c, -, a, ha, v, -, S, hS, e⟩ := (k A).1 hA
    exact (theta_elimination_iff m1).2 ⟨c, a, v, S, h.1 a ha, h.2.1 S hS, e⟩

include l1 m1 number_field_polynomial_data_2 hT
theorem complex_scalar_evaluation_estimate (c : ℂ) {a : upper_half_plane_relation g ℝ} (ha : PlaceSpecialization a) (b : is_projective_tensor_power g r ℂ) (S : IteratedIdealBounds r ℂ) :
    ∃ X Y, ⁅transfer_invariant_valuation_predicate T, bounded_aeval_of_common_denominator c (exists_nonzero_twisted_power_sum a) b S⁆ = bounded_aeval_of_common_denominator 0 (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T) * a - a * complex_of_rooted_direction_system (local_component_lifting T))) X Y := by
  rw [matrix_transform_sub, real_matrix_map_mul, real_matrix_map_mul, (number_field_polynomial_data_2 g r T hT).2.2.1]
  exact ⟨_, _, block_matrix_commutator _ _ _ _ _ _ m1 (finite_span_of_bounded_images ofRealHom ((l1 g).1 (local_component_lifting T) hT.2).2.1) (finite_span_of_bounded_images ofRealHom ha)⟩

theorem ad_sum_eq_commutator {a : upper_half_plane_relation g ℝ} (ha : PlaceSpecialization a) (b : is_projective_tensor_power g r ℝ) (S : IteratedIdealBounds r ℂ) : ⁅transfer_invariant_valuation_predicate T, bounded_aeval_of_common_denominator 0 (exists_nonzero_twisted_power_sum a) (exists_nonzero_twisted_power_sum b) S⁆ =
    bounded_aeval_of_common_denominator 0 (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T) * a - a * complex_of_rooted_direction_system (local_component_lifting T)))
      (-(I • exists_nonzero_twisted_power_sum (a * elliptic_quotient_parameter T) - exists_nonzero_twisted_power_sum (a * (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T))) - (I • exists_nonzero_twisted_power_sum b - exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T) * b)))
      (I • exists_nonzero_twisted_power_sum (bilinear_operation_bound (elliptic_quotient_parameter T) b) - exists_nonzero_twisted_power_sum (bilinear_operation_bound (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T) b) - (2 * I) • S) := by
  rw [(number_field_polynomial_data_2 g r T hT).2.2.1, block_matrix_commutator _ _ _ _ _ _ m1 (a := exists_nonzero_twisted_power_sum _) (a' := exists_nonzero_twisted_power_sum a)
    (finite_span_of_bounded_images ofRealHom ((l1 g).1 (local_component_lifting T) hT.2).2.1) (finite_span_of_bounded_images ofRealHom ha)]
  congr 1
  · rw [matrix_transform_sub, real_matrix_map_mul, real_matrix_map_mul]
  · simp only [real_matrix_map_mul, Matrix.mul_sub, Matrix.mul_smul, zero_smul]; abel
  · simp only [transform_bilinear_operation]
    simp [block_sum_eq_reindex_1]

theorem compatible_lie_extension_of_subspace (hd : PairedRepresentationBounds 𝔩 𝔥 B L) (h : lie_subspace_compatible 𝔩 T) : is_compatible_lie_extension 𝔥 B L T := by
  have sp : upper_half_plane_condition_1 𝔥 := fun a ha => (exists_specialization_decomposition m1 (h.2.1 _ ((hd a 0 0).2 ⟨ha, zero_mem _, zero_mem _⟩))).1
  have k := fun a (ha : a ∈ 𝔥) b (hb : b ∈ B) => hd.block_mem_lie_algebra_iff.1 ((congrArg (· ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩)
    (ad_sum_eq_commutator l1 m1 number_field_polynomial_data_2 hT (a := toR a) (finite_span_of_bounded_images (Rat.castHom ℝ) (sp a ha)) (exists_positive_trace_ratio b) 0)).mp (by
      simpa only [complexify_block_matrix_2, Rat.cast_zero, trace_ratio_zero, complexify_zero_1, Ring.lie_def] using h.2.2 _ ((hd a b 0).2 ⟨ha, hb, zero_mem _⟩)))
  refine ⟨⟨hT.2, sp, fun a ha => (k a ha 0 (zero_mem _)).1⟩, fun b hb => ?_, fun a ha => ?_⟩
  · obtain ⟨-, shifted_commutator_sandwich_eq_zero, mul_106⟩ := k 0 (zero_mem _) b hb
    simp only [show toR (0 : upper_half_plane_relation g ℚ) = 0 from trace_ratio_zero, Matrix.zero_mul, complexify_zero_1, smul_zero, sub_zero, neg_zero,
      zero_sub, neg_mem_iff, window_weight_mem_unit_interval] at shifted_commutator_sandwich_eq_zero mul_106
    exact ⟨shifted_commutator_sandwich_eq_zero.2, mul_106.1⟩
  · have shifted_commutator_sandwich_eq_zero := (k a ha 0 (zero_mem _)).2.1
    simp only [trace_ratio_zero, Matrix.mul_zero, complexify_zero_1, smul_zero, sub_zero, neg_mem_iff, window_weight_mem_unit_interval] at shifted_commutator_sandwich_eq_zero
    exact shifted_commutator_sandwich_eq_zero.1

omit m1 number_field_polynomial_data_2 in
theorem is_compatible_lie_extension.exists_uniform_bound_of_bounded_displacement (h : is_compatible_lie_extension 𝔥 B L T) {b : is_projective_tensor_power g r ℝ} (hb : b ∈ extend_matrix_subspace ℝ B) : is_admissible_matrix.bilinear_operation_bound (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T) b ∈ extend_matrix_subspace ℝ L := by
  rw [tensor_power_pairing_invariant ((l1 g).1 (local_component_lifting T) hT.2).2.1]
  exact neg_mem (h.bilinear_map_mem_of_compatible (h.mul_mem_of_compatible_extension hb))

theorem lie_subspace_compatible_of_extension (ht : IndicatorDecomposition 𝔥 B L) (h : is_compatible_lie_extension 𝔥 B L T) : lie_subspace_compatible (mk false 𝔥 B L) T := by
  refine ⟨hT, (paired_bounds_and_rationality m1 _ ht).2, fun A hA => ?_⟩
  obtain ⟨c, hc, a, ha, b, hb, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ 𝔥 B L ht).1 A).1 hA
  rw [hc rfl, complexify_block_matrix_2, Rat.cast_zero, ← Ring.lie_def, ad_sum_eq_commutator l1 m1 number_field_polynomial_data_2 hT (a := toR a) (finite_span_of_bounded_images (Rat.castHom ℝ) (ht.1 a ha)),
    (paired_bounds_and_rationality m1 _ ht).1.block_mem_lie_algebra_iff]
  refine ⟨h.1.2.2 a ha, sub_mem (neg_mem (window_weight_mem_unit_interval.2 ⟨h.2.2 a ha, ?_⟩)) (window_weight_mem_unit_interval.2 ⟨real_matrix_mem_base_change hb, (h.2.1 b hb).1⟩),
    sub_mem (window_weight_mem_unit_interval.2 ⟨(h.2.1 b hb).2, h.exists_uniform_bound_of_bounded_displacement l1 hT (real_matrix_mem_base_change hb)⟩) (Submodule.smul_mem _ _ (mem_extended_matrix_subspace (real_matrix_mem_base_change hS)))⟩
  simpa only [Matrix.sub_mul, Matrix.mul_assoc, sub_sub_cancel] using sub_mem (h.mul_mem_of_compatible_extension (h.2.2 a ha)) (h.v (h.1.2.2 a ha))

omit l1 in
theorem estimate_of_small_range_sequence (ht : IndicatorDecomposition 𝔥 B L) : SmallRangeSequence (mk true 𝔥 B L) T ↔ SiegelGeometry.SmallRangeSequence 𝔥 (local_component_lifting T) ∧ elliptic_quotient_parameter T ∈ extend_matrix_subspace ℝ B ∧ is_semisimple_ad_of_commuting T ∈ extend_matrix_subspace ℂ L := by
  have w : I • toC (bounded_aeval_of_common_denominator 1 0 (0 : is_projective_tensor_power g r ℚ) 0) ∈ exists_uniform_bound_of_small_sq_integral (mk true 𝔥 B L) := Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, (((m1 g r).2.2.2 _ 𝔥 B L ht).1 _).2 ⟨1, nofun, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩, rfl⟩)
  have ite_101 : 2 * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [SmallRangeSequence, ← Submodule.sub_mem_iff_left _ w, (number_field_polynomial_data_2 g r T hT).2.2.1, complexify_block_matrix_2, smul_bounded_aeval _ _ _ _ _ m1, has_complexity_bound_subring _ _ _ _ _ _ _ _ m1]
  simp only [show toR (0 : upper_half_plane_relation g ℚ) = 0 from trace_ratio_zero, trace_ratio_zero, complexify_zero_1, smul_zero, sub_zero, Rat.cast_one, mul_one,
    sub_self, (paired_bounds_and_rationality m1 _ ht).1.block_mem_lie_algebra_iff, window_weight_mem_unit_interval]
  refine ⟨fun ⟨_, _, a, ⟨b, c⟩, d⟩ => ⟨⟨hT.2, ht.1, a⟩, b, (Submodule.smul_mem_iff _ ite_101).1
    ((Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (mem_extended_matrix_subspace (bilinear_mem_extended_subspace ht b c)))).1 d)⟩, fun ⟨a, b, d⟩ => ?_⟩
  have c := mul_mem_extended_matrix_subspace ht a.2.2 b
  exact ⟨hT, (paired_bounds_and_rationality m1 _ ht).2, a.2.2, ⟨b, c⟩,
    sub_mem (Submodule.smul_mem _ _ d) (Submodule.smul_mem _ _ (mem_extended_matrix_subspace (bilinear_mem_extended_subspace ht b c)))⟩

theorem elliptic_parameter_difference_mem (hd : PairedRepresentationBounds 𝔩 𝔥 B L) (ht : IndicatorDecomposition 𝔥 B L) (h : is_compatible_lie_extension 𝔥 B L T) (hT' : T' ∈ theta_coordinate_value_pow_four_transform g r) : transfer_invariant_valuation_predicate T' - transfer_invariant_valuation_predicate T ∈ exists_uniform_bound_of_small_sq_integral 𝔩 ↔
    local_component_lifting T' ∈ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔥 (local_component_lifting T) ∧ elliptic_quotient_parameter T' - elliptic_quotient_parameter T ∈ extend_matrix_subspace ℝ B ∧ is_semisimple_ad_of_commuting T' - is_semisimple_ad_of_commuting T ∈ extend_matrix_subspace ℂ L := by
  rw [(number_field_polynomial_data_2 g r T hT).2.2.1, (number_field_polynomial_data_2 g r T' hT').2.2.1, has_complexity_bound_subring _ _ _ _ _ _ _ _ m1, sub_self, ← matrix_transform_sub, hd.block_mem_lie_algebra_iff,
    sub_sub_sub_comm, ← smul_sub, ← matrix_transform_sub, ← matrix_transform_sub, window_weight_mem_unit_interval, sub_sub_sub_comm, ← smul_sub, ← smul_sub, ← matrix_transform_sub,
    show local_component_lifting T' ∈ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔥 (local_component_lifting T) ↔ _ from and_iff_right hT'.2, and_assoc]
  refine and_congr_right fun a => and_congr_right fun b => ?_
  have c : complex_of_rooted_direction_system (local_component_lifting T') * elliptic_quotient_parameter T' - complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T ∈ extend_matrix_subspace ℝ B := by
    convert add_mem (add_mem (h.v a) (h.mul_mem_of_compatible_extension b)) (mul_mem_extended_matrix_subspace ht a b) using 1
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have d : bilinear_operation_bound (elliptic_quotient_parameter T') (complex_of_rooted_direction_system (local_component_lifting T') * elliptic_quotient_parameter T') - bilinear_operation_bound (elliptic_quotient_parameter T) (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T) ∈ extend_matrix_subspace ℝ L := by
    convert add_mem (sub_mem (h.bilinear_map_mem_of_compatible c) (h.exists_uniform_bound_of_bounded_displacement l1 hT b)) (bilinear_mem_extended_subspace ht b c) using 1
    rw [bilinear_operation_skew (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T)]
    simp only [block_sum_eq_reindex_1, map_sub, LinearMap.sub_apply]; abel
  rw [and_iff_right c, Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (mem_extended_matrix_subspace d)),
    Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)]

end is_admissible_matrix.scalar_extension_property
