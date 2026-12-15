import P.ExistsFiniteFiberOffExceptionalSet_M64687
import P.IsIntegralOfPrimeLocalTests_M95580

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix Complex SiegelGeometry Filter Topology
open SiegelGeometry.holds_for_admissible_forms (integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data aeval_preserves_congruence)
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def uniform_transform_bound_2 (g r : ℕ) (c : ℝ) (N X : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T, period_matrix_bound_3 c T → is_admissible_matrix.SmallRangeSequence 𝔥 T → PolynomialExpressionBound 𝔥 N →
  ∃ h : power_series_order_ideal (g + r) × power_series_order_ideal (g + r) → upper_half_plane_relation (g + r) ℤ, (∀ k i j, |h k i j| ≤ X) ∧
    is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥 = Submodule.span ℂ (Set.range fun k => is_admissible_matrix.toC (exists_derivation_over_algebraic_extension (h k)))
def matrix_scale_bound_1 (g : ℕ) (c : ℝ) (X Y : ℕ) : Prop := ∀ (𝔥 𝔫 : Lie g) τ, Med_100 c τ → SiegelGeometry.lie_subspace_compatible 𝔥 τ → ultrafilter_bounded 𝔫 τ → 𝔫 ≤ 𝔥 →
  𝔥 ≤ 𝔫.normalizer → finite_index_span_condition 𝔥.toSubmodule X → ∃ N v, HomogeneousMetricData 𝔫 N v ∧ N ≤ Y ∧ ∀ a b, |v a b| ≤ Y
def finite_coordinate_bound_4 (κ : Type) [Fintype κ] (X Y : ℕ) : Prop := ∀ (ι : Type) (A : ι → κ → ℤ), (∀ i k, |A i k| ≤ X) →
  ∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ Y) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}

theorem abs_sum_smul_matrix_apply_le {κ : Type} [Fintype κ] {f h : κ → ℤ} {X Y : ℕ} (a : ∀ k, |f k| ≤ X) (b : ∀ k, |h k| ≤ Y) :
    |∑ k, f k * h k| ≤ (Fintype.card κ * (X * Y) : ℕ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℤ) * Y) fun k _ => (abs_mul _ _).trans_le
    (mul_le_mul (a k) (b k) (abs_nonneg _) (Int.natCast_nonneg _))).trans_eq (by simp))
theorem eq_zero_of_trace_orthogonal (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) {𝔩 : Lie g} {τ : WittCoordinateLift g} (n : SiegelGeometry.lie_subspace_compatible 𝔩 τ) {y : upper_half_plane_relation g ℚ} (hy : y ∈ 𝔩) (h : ∀ Y ∈ 𝔩, (y * Y).trace = 0) : y = 0 :=
  matrix_base_change_injective (K := ℝ) (((count_le_succ_height_mul_pi g 𝔩 τ n).2.1 (arithmetic_analytic_parametrization_base_change ℝ y) (map_mem_matrix_span (U := 𝔩.toSubmodule) hy) fun Z int_109 => (Submodule.span_le
    (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ (arithmetic_analytic_parametrization_base_change ℝ y)))).2 (by
      rintro _ ⟨A, a, rfl⟩
      change (arithmetic_analytic_parametrization_base_change ℝ y * arithmetic_analytic_parametrization_base_change ℝ A).trace = 0
      rw [← matrix_condition_base_change_mul, trace_matrix_base_change, h A a, Rat.cast_zero]) int_109).trans matrix_base_change_zero.symm)
theorem polynomial_expression_of_finite_index {𝔩 : Lie (g + r)} {N : ℕ} (s : finite_index_span_condition 𝔩.toSubmodule N) : PolynomialExpressionBound 𝔩 N := ⟨1, laurent_series_compatible_one, s.trans (Submodule.span_mono
  fun A h => And.intro h.1 (h.2.imp fun _ x => And.intro x.1 (x.2.trans (one_action_apply_2 A).symm)))⟩
def differential_lie_comparison_reindex (𝔮 : Lie (g + r)) (h : ∀ A ∈ 𝔮, rational_block_condition A) : Lie g := lie_of_predicate (fun a => ∃ A ∈ 𝔮, algebraic_descent_of_valuation_tests A = a) ⟨0, zero_mem _, rfl⟩
  (by rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩; exact ⟨A + B, add_mem a b, rfl⟩)
  (by rintro c _ ⟨A, a, rfl⟩; exact ⟨c • A, 𝔮.smul_mem c a, rfl⟩) (by
    rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
    obtain ⟨_, x⟩ := theta_elimination_iff.1 (h A a)
    obtain ⟨_, y⟩ := theta_elimination_iff.1 (h B b)
    exact ⟨A * B - B * A, ad_mem_of_mem_derivation_residue a b, by rw [valuation_descent_sub, descent_mul_1 x y, descent_mul_1 y x]⟩)
theorem DifferentialGeneratingSystem.small_range_sequence_of_lifting (F : DifferentialGeneratingSystem) {𝔮 : Lie (g + r)} {T : WittCoordinateLift (g + r)} (a : is_admissible_matrix.SmallRangeSequence 𝔮 T) : SiegelGeometry.SmallRangeSequence (differential_lie_comparison_reindex 𝔮 a.2.1) (local_component_lifting T) :=
  ⟨a.1.2, by
    rintro _ ⟨A, h, rfl⟩
    obtain ⟨_, x⟩ := theta_elimination_iff.1 (a.2.1 A h)
    exact (F.exists_symmetric_matrix_decomposition x).choose_spec.choose_spec.1, (mem_extended_matrix_subspace (U := (differential_lie_comparison_reindex 𝔮 a.2.1).toSubmodule)).1 (mem_complex_span_iff_forall_linear_map.2 fun l =>
      ⟨_, mem_complexification_iff.1 a.2.2 l, by rw [← F.projection_matrix_compatibility a.1]; rfl⟩)⟩
theorem DifferentialGeneratingSystem.rational_block_family_estimate (F : DifferentialGeneratingSystem) {𝒯 : Set (Bool → WittCoordinateLift (g + r))} (h : ∀ T ∈ 𝒯, ∀ j, T j ∈ theta_coordinate_value_pow_four_transform g r) {b} (hb : ∀ j, b j ∈ theta_coordinate_value_pow_four_transform g r)
    (cl : b ∈ closure 𝒯) {𝔮 : Lie ((g + g) + (r + r))} (p : ∀ A ∈ 𝔮, rational_block_condition A) (ad : ∀ T ∈ 𝒯, is_admissible_matrix.SmallRangeSequence 𝔮 (polynomial_sum_range_bound T)) : is_admissible_matrix.SmallRangeSequence 𝔮 (polynomial_sum_range_bound b) := by
  have c1 : Continuous (lie_comparison_of_root_relations : (Bool → upper_half_plane_relation (g + r) ℂ) → _) :=
    ((continuous_apply false).matrix_fromBlocks continuous_const continuous_const (continuous_apply true)).matrix_reindex _ _
  have co : ContinuousOn (fun (T : Bool → WittCoordinateLift (g + r)) j => transfer_invariant_valuation_predicate (T j)) {τ | ∀ j, τ j ∈ theta_coordinate_value_pow_four_transform g r} := continuousOn_pi.2 fun j =>
    F.continuous_at_of_det_ne_zero.comp (continuous_apply j).continuousOn fun _ h => h j
  refine ⟨(F.invariant_block_sum hb).1, p, (F.invariant_block_sum hb).2 ▸ (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔮).closed_of_finiteDimensional.closure_subset_iff.2 ?_
    (((c1.comp_continuousOn co b hb).mono h).mem_closure_image cl)⟩
  rintro _ ⟨T, hT, rfl⟩
  have := (ad T hT).2.2
  rwa [(F.invariant_block_sum (h T hT)).2] at this

theorem lie_trace_matrix_bound (F : DifferentialGeneratingSystem) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : lie_normalizer_reduction_2) {c : ℝ} {N X X₁ X₃ : ℕ} (h1 : uniform_transform_bound_2 g r c N X) (h2 : matrix_scale_bound_1 g c X X₁)
    (h3 : finite_coordinate_bound_4 (power_series_order_ideal (g + r) × power_series_order_ideal (g + r)) (Fintype.card (power_series_order_ideal g × power_series_order_ideal g) * (X₁ * X) + X₁ * X) X₃) {a β : WittCoordinateLift (g + r)}
    (ha : a ∈ theta_coordinate_value_pow_four_transform g r) (bifiltration_and_deriv_compatibility_of_over : period_matrix_bound_3 c β) (ad : is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ a) β) (sz : PolynomialExpressionBound (arithmetic_lie_lift ⊥ a) N) : ∃ 𝔠 : Lie (g + r), 𝔠 ≤ witt_lie_lift ⊥ a ∧
      arithmetic_lie_lift ⊥ a ≤ 𝔠.normalizer ∧ (∀ T, is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ a) T → transfer_invariant_valuation_predicate T - transfer_invariant_valuation_predicate β ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔠) ∧
      finite_index_span_condition 𝔠.toSubmodule (Fintype.card (power_series_order_ideal (g + r) × power_series_order_ideal (g + r)) * (X₃ * X)) := by
  obtain ⟨h, hb, e⟩ := h1 _ β bifiltration_and_deriv_compatibility_of_over ad sz
  have hq : ∀ k, exists_derivation_over_algebraic_extension (h k) ∈ arithmetic_lie_lift ⊥ a := fun k => mem_of_matrix_base_change_mem (K := ℂ) (U := (arithmetic_lie_lift ⊥ a).toSubmodule)
    (e.ge (Submodule.subset_span ⟨k, rfl⟩))
  have hx : ∀ A ∈ arithmetic_lie_lift ⊥ a, ∃ x : _ → ℚ, ∑ k, x k • exists_derivation_over_algebraic_extension (h k) = A := fun A hA =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (mem_of_matrix_base_change_mem (K := ℂ) ((Submodule.span_le (p := extend_matrix_subspace ℂ _)).2
      (by rintro _ ⟨k, rfl⟩; exact map_mem_matrix_span (Submodule.subset_span ⟨k, rfl⟩)) (e.le (base_change_mem_complex_lie hA))))
  have pb := F.small_range_sequence_of_lifting ad
  obtain ⟨𝔩, le, inu_100, w, nz⟩ := (lie_normalizer_reduction_1 g _ _).1 (small_range_sequence_spec pb)
  have h_loc_22979 : ∀ T, is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ a) T → local_component_lifting T ∈ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔩 (local_component_lifting β) := fun T k =>
    w ▸ ⟨k.1.2, sub_mem (F.small_range_sequence_of_lifting k).2.2 pb.2.2⟩
  have am := F.witt_lift_sequence ha orthogonal_splitting_bot
  have pm := F.small_range_sequence_of_lifting am
  have lm : 𝔩 ≤ differential_lie_comparison_reindex _ am.2.1 := (((lie_normalizer_reduction_1 g 𝔩 _).2 inu_100).1 _ (h_loc_22979 a (F.arithmetic_lie_lift_small_range ha orthogonal_splitting_bot))).2 _ fun Y hY =>
    mem_residue_of_commutator_mem ((F.l1 g).1 _ ha.2).1 pm.2.2 hY.2 (commutator_mem_residue_space (U := 𝔩) (by
      rintro A hA _ ⟨B, b, rfl⟩
      obtain ⟨A, a', rfl⟩ := le hA
      obtain ⟨_, x⟩ := theta_elimination_iff.1 (ad.2.1 A a')
      obtain ⟨_, y⟩ := theta_elimination_iff.1 (am.2.1 B b)
      exact ⟨_, (commutator_stability_of_lift.1 a').1 B b, by rw [valuation_descent_sub, descent_mul_1 x y, descent_mul_1 y x]⟩) Y hY.1 _ pm.2.2)
  obtain ⟨n, v, ⟨n0, pj⟩, n1, vb⟩ := h2 _ 𝔩 _ bifiltration_and_deriv_compatibility_of_over.2.1 (small_range_sequence_spec pb) inu_100 le nz (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨x, rfl⟩ := hx A hA
    rw [show algebraic_descent_of_valuation_tests (∑ k, x k • exists_derivation_over_algebraic_extension (h k)) = ∑ k, x k • exists_derivation_over_algebraic_extension (algebraic_descent_of_valuation_tests (h k)) from map_sum (principal_block_linear_map ℚ) _ _]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨_, hq k, rfl⟩, algebraic_descent_of_valuation_tests (h k), fun i j => hb k _ _, rfl⟩))
  have exists_integral_commutator_expansion : ∀ A ∈ arithmetic_lie_lift ⊥ a, ∀ B ∈ arithmetic_lie_lift ⊥ a, algebraic_descent_of_valuation_tests (A * B - B * A) = algebraic_descent_of_valuation_tests A * algebraic_descent_of_valuation_tests B - algebraic_descent_of_valuation_tests B * algebraic_descent_of_valuation_tests A := fun A x B y => by
    obtain ⟨_, x⟩ := theta_elimination_iff.1 (ad.2.1 A x)
    obtain ⟨_, y⟩ := theta_elimination_iff.1 (ad.2.1 B y)
    rw [valuation_descent_sub, descent_mul_1 x y, descent_mul_1 y x]
  refine ⟨lie_of_predicate (fun A => A ∈ arithmetic_lie_lift ⊥ a ∧ algebraic_descent_of_valuation_tests A ∈ 𝔩) ⟨zero_mem _, zero_mem _⟩ (fun _ _ x y => ⟨add_mem x.1 y.1, add_mem x.2 y.2⟩)
    (fun t _ x => ⟨LieSubalgebra.smul_mem _ t x.1, 𝔩.smul_mem t x.2⟩)
    fun A B x y => ⟨ad_mem_of_mem_derivation_residue x.1 y.1, exists_integral_commutator_expansion A x.1 B y.1 ▸ ad_mem_of_mem_derivation_residue x.2 y.2⟩, fun A hA => ?_, fun A x => mem_normalizer_iff_commutator.2 fun B y =>
      ⟨ad_mem_of_mem_derivation_residue x y.1, exists_integral_commutator_expansion A x B y.1 ▸ mem_normalizer_iff_commutator.1 (nz ⟨A, x, rfl⟩) _ y.2⟩, fun T k => mem_complexification_iff.2 fun l =>
      ⟨mem_complexification_iff.1 (sub_mem k.2.2 ad.2.2) l, ?_⟩, fun A hA => ?_⟩
  · obtain ⟨B, b, e⟩ := lm hA.2
    obtain ⟨u, u0, u1, mem_subfield_of_algebraic_sequence⟩ := F.exp_coordinate_formula ha
    have u0 : u ∈ witt_lie_lift ⊥ a := le_sup_left (b := bounded_doubled_coordinates g ⊥) u0
    have d := sub_mem hA.1 (F.witt_splitting_of_transform ha orthogonal_splitting_bot b)
    obtain ⟨t, x⟩ := theta_elimination_iff.1 (ad.2.1 _ d)
    have y : ArithmeticAnalyticParametrization 0 (A - B + t • u) := by simpa using x.add (u1.smul t)
    have z := mem_of_matrix_base_change_mem (U := (witt_lie_lift ⊥ a).toSubmodule) (lie_commutator_criterion u0 u1 mem_subfield_of_algebraic_sequence (by simpa using y.arithmetic_analytic_parametrization_base_change (K := ℂ)) (by
      change arithmetic_analytic_parametrization_base_change ℂ (algebraic_descent_of_valuation_tests A - algebraic_descent_of_valuation_tests B + t • algebraic_descent_of_valuation_tests u) = 0
      rw [e, mem_subfield_of_algebraic_sequence, sub_self, smul_zero, add_zero, matrix_base_change_zero]) (by
      rw [← matrix_condition_base_change_mul, ← matrix_condition_base_change_mul, ← matrix_base_change_sub]
      exact base_change_mem_complex_lie ((commutator_stability_of_lift.1 (add_mem d (LieSubalgebra.smul_mem _ t (F.witt_splitting_of_transform ha orthogonal_splitting_bot u0)))).1 u u0)))
    simpa using add_mem (sub_mem (show _ ∈ witt_lie_lift ⊥ a from z) (LieSubalgebra.smul_mem _ t u0)) b
  · have := mem_complex_span_iff_forall_linear_map.1 ((mem_extended_matrix_subspace (U := 𝔩.toSubmodule)).2 (h_loc_22979 T k).2) l
    rwa [matrix_transform_sub, ← F.projection_matrix_compatibility k.1, ← F.projection_matrix_compatibility ad.1] at this
  obtain ⟨x, rfl⟩ := hx A hA.1
  have lin : ∀ (x : _ → ℚ) (p : power_series_order_ideal g × power_series_order_ideal g), ∑ k, ((cont_diff_at_complex_linear_apply v (algebraic_descent_of_valuation_tests (h k)) - (n : ℤ) • algebraic_descent_of_valuation_tests (h k)) p.1 p.2 : ℤ) * x k =
      (∑ k, x k • exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v (algebraic_descent_of_valuation_tests (h k))) - (n : ℚ) • algebraic_descent_of_valuation_tests (∑ k, x k • exists_derivation_over_algebraic_extension (h k))) p.1 p.2 := fun x p => by
    rw [show algebraic_descent_of_valuation_tests (∑ k, x k • exists_derivation_over_algebraic_extension (h k)) = ∑ k, x k • exists_derivation_over_algebraic_extension (algebraic_descent_of_valuation_tests (h k)) from map_sum (principal_block_linear_map ℚ) _ _, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [exists_derivation_over_algebraic_extension, Matrix.sub_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
    push_cast; ring
  have scaled_det_eq_of_mem_span : ∀ x : _ → ℚ, ∑ k, x k • exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v (algebraic_descent_of_valuation_tests (h k))) ∈ 𝔩 := fun x => sum_mem fun k _ => 𝔩.smul_mem _ (pj _).1
  rw [← Fintype.linearCombination_apply, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_
    (h3 _ (fun (p : power_series_order_ideal g × power_series_order_ideal g) k => (cont_diff_at_complex_linear_apply v (algebraic_descent_of_valuation_tests (h k)) - (n : ℤ) • algebraic_descent_of_valuation_tests (h k)) p.1 p.2) (fun p k => ?_) x fun p => ?_)
  · rintro _ ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, rfl⟩
    refine Submodule.subset_span ⟨⟨sum_mem fun k _ => LieSubalgebra.smul_mem _ _ (hq k), ?_⟩, of fun i j => ∑ k, z k * h k i j,
      fun i j => abs_sum_smul_matrix_apply_le map_zeta_ratio_inv_action fun k => hb k i j, ?_⟩
    · refine (𝔩.toSubmodule.smul_mem_iff (show (n : ℚ) ≠ 0 from Nat.cast_ne_zero.2 n0.ne')).1 ?_
      have : ∑ k, (z k : ℚ) • exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v (algebraic_descent_of_valuation_tests (h k))) - (n : ℚ) • algebraic_descent_of_valuation_tests (∑ k, (z k : ℚ) • exists_derivation_over_algebraic_extension (h k)) = 0 :=
        Matrix.ext fun i j => (lin _ (i, j)).symm.trans (show _ = (0 : ℚ) by exact_mod_cast determinant_product_equations_of_fintype (i, j))
      exact sub_eq_zero.1 this ▸ scaled_det_eq_of_mem_span _
    · ext i j
      simp only [Fintype.linearCombination_apply, Matrix.sum_apply, exists_derivation_over_algebraic_extension, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul]
      push_cast; rfl
  · rw [Nat.cast_add]
    refine (abs_sub _ _).trans (add_le_add (abs_sum_smul_matrix_apply_le (fun q => vb _ q) fun q => hb k _ _) ?_)
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast n1) (hb k _ _) (abs_nonneg _) (Int.natCast_nonneg _)
  · rw [lin, eq_zero_of_trace_orthogonal count_le_succ_height_mul_pi inu_100.1 (sub_mem (scaled_det_eq_of_mem_span x) (𝔩.smul_mem _ hA.2)) fun Y hY => ?_]
    · rfl
    rw [show algebraic_descent_of_valuation_tests (∑ k, x k • exists_derivation_over_algebraic_extension (h k)) = ∑ k, x k • exists_derivation_over_algebraic_extension (algebraic_descent_of_valuation_tests (h k)) from map_sum (principal_block_linear_map ℚ) _ _, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [smul_comm, ← smul_sub, ← neg_sub, smul_mul_assoc, neg_mul, trace_smul, trace_neg, (pj _).2 Y hY, neg_zero, smul_zero]

theorem commutator_mem_of_span {A : Type} [Ring A] [Algebra ℚ A] {s t : Set A} {V : Submodule ℚ A} (h : ∀ y ∈ s, ∀ u ∈ t, y * u - u * y ∈ V) :
    ∀ y ∈ Submodule.span ℚ s, ∀ u ∈ Submodule.span ℚ t, y * u - u * y ∈ V := fun y hy u hu =>
  (Submodule.span_le (p := V.comap (LinearMap.mulRight ℚ u - LinearMap.mulLeft ℚ u))).2 (fun y hy =>
    (Submodule.span_le (p := V.comap (LinearMap.mulLeft ℚ y - LinearMap.mulRight ℚ y))).2 (h y hy) hu) hy
theorem exists_least_commutator_stable_submodule {n : Type} [Fintype n] [DecidableEq n] {S W : Submodule ℚ (Matrix n n ℚ)} {X : ℕ} (hS : finite_index_span_condition S X) (hW : finite_index_span_condition W X) :
    ∃ U : Submodule ℚ (Matrix n n ℚ), W ≤ U ∧ (∀ y ∈ S, ∀ u ∈ U, y * u - u * y ∈ U) ∧
      (∀ V, W ≤ V → (∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V) → U ≤ V) ∧
      finite_index_span_condition U ((2 * Fintype.card n * X + 1) ^ Fintype.card n ^ 2 * X) := by
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ : ∃ U : Submodule ℚ (Matrix n n ℚ), W ≤ U ∧ (∀ y ∈ S, ∀ u ∈ U, y * u - u * y ∈ U) ∧
      ∀ V, W ≤ V → (∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V) → U ≤ V :=
    ⟨sInf {V | W ≤ V ∧ ∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V}, le_sInf fun _ h => h.1, fun y hy u hu =>
      Submodule.mem_sInf.2 fun V h => h.2 y hy u (Submodule.mem_sInf.1 hu V h), fun V a b => sInf_le ⟨a, b⟩⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, ∀ j, β j = (2 * Fintype.card n * X + 1) ^ j * X := ⟨_, fun _ => rfl⟩
  obtain ⟨Z, int_109⟩ : ∃ Z : ℕ → Submodule ℚ (Matrix n n ℚ), ∀ j, Z j = Submodule.span ℚ {A ∈ U | ∃ B : Matrix n n ℤ,
    (∀ i k, |B i k| ≤ β j) ∧ B.map (Int.cast : ℤ → ℚ) = A} := ⟨_, fun _ => rfl⟩
  have mono : Monotone Z := fun i j h => by
    have : β i ≤ β j := by rw [hβ, hβ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)
    rw [int_109, int_109]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, B, b, e⟩
    exact ⟨a, B, fun p q => (b p q).trans (Int.ofNat_le.2 this), e⟩
  have st : ∀ j, ∀ y ∈ S, ∀ u ∈ Z j, y * u - u * y ∈ Z (j + 1) := fun j y hy u hu => by
    have : Fintype.card n * (X * β j) + Fintype.card n * (β j * X) ≤ β (j + 1) := by
      rw [hβ (j + 1), pow_succ, mul_right_comm, ← hβ]; nlinarith
    rw [int_109] at hu ⊢
    refine commutator_mem_of_span ?_ y (hS hy) u hu
    rintro _ ⟨a, A, a', rfl⟩ _ ⟨b, B, b', rfl⟩
    refine Submodule.subset_span ⟨mem_subfield_of_algebraic_sequence _ a _ b, A * B - B * A, fun p q => (abs_sub _ _).trans ((add_le_add
      (abs_sum_smul_matrix_apply_le (fun t => a' p t) fun t => b' t q) (abs_sum_smul_matrix_apply_le (fun t => b' p t) fun t => a' t q)).trans (by exact_mod_cast this)), ?_⟩
    ext p q; simp [Matrix.mul_apply]
  have wei_121 : W ≤ Z 0 := hW.trans (by
    rw [int_109, hβ, pow_zero, one_mul]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, b⟩
    exact ⟨u1 a, b⟩)
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ : ∃ j ≤ Fintype.card n ^ 2, Z (j + 1) ≤ Z j := by
    by_contra! c
    have : ∀ j ≤ Fintype.card n ^ 2 + 1, j ≤ Module.finrank ℚ (Z j) := fun j => by
      induction j with
      | zero => exact fun _ => Nat.zero_le _
      | succ j ih => exact fun h => (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge (mono j.le_succ) (c j (by omega))))
    have := (this _ le_rfl).trans (Submodule.finrank_le _)
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at this
    omega
  refine ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, ?_⟩
  rw [finite_index_span_condition, ← hβ, ← int_109]
  exact (triple_sub_one_mul_eq_zero (Z j) (wei_121.trans (mono j.zero_le)) fun y hy u hu => deriv_eq_sub_base_value (st j y hy u hu)).trans (mono derivation_coordinate_eq_sum)

def norm_sq_mul_pow_le_sum_of_squares (G X X₃ : ℕ) : ℕ := (2 * Fintype.card (power_series_order_ideal G) * (2 * (X₃ * X)) + 1) ^ Fintype.card (power_series_order_ideal G) ^ 2 * (2 * (X₃ * X))
section
variable (F : DifferentialGeneratingSystem) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : lie_normalizer_reduction_2) {c : ℝ} {Y X X₁ X₃ : ℕ} (red : ∀ τ ∈ exi_130 g, ∃ γ : GermExpressionBound g, Med_100 c (arithmeticAction_1 γ.1 τ))
  (h1 : uniform_transform_bound_2 (g + g) (r + r) c Y X) (h2 : matrix_scale_bound_1 (g + g) c X X₁) (h3 : finite_coordinate_bound_4 (power_series_order_ideal ((g + g) + (r + r)) × power_series_order_ideal ((g + g) + (r + r)))
    (Fintype.card (power_series_order_ideal (g + g) × power_series_order_ideal (g + g)) * (X₁ * X) + X₁ * X) X₃)
include F count_le_succ_height_mul_pi lie_normalizer_reduction_1 h1 h2 h3
theorem lie_lift_of_period_bound {b : WittCoordinateLift (g + r)} (bifiltration_and_deriv_compatibility_of_over : period_matrix_bound_3 c b) {a : Bool → WittCoordinateLift (g + r)} (ha : ∀ j, a j ∈ theta_coordinate_value_pow_four_transform g r) (sz : PolynomialExpressionBound (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) Y)
    (ad : is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) (polynomial_sum_range_bound fun _ => b)) {𝔞 : Lie (g + r)} (nonarchimedean_sum_le_one_mul : is_admissible_matrix.lie_subspace_compatible 𝔞 (a true))
    (x1 : transfer_invariant_valuation_predicate (a true) - transfer_invariant_valuation_predicate (a false) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔞) : ∃ 𝔫, lie_germ_condition (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) 1 𝔫 ∧ finite_index_span_condition 𝔫.toSubmodule
      (norm_sq_mul_pow_le_sum_of_squares (g + r) X (Fintype.card (power_series_order_ideal ((g + g) + (r + r)) × power_series_order_ideal ((g + g) + (r + r))) * X₃)) ∧ 𝔫 ≤ 𝔞 := by
  have map_tensor_action_1 := F.invariant_block_sum ha
  obtain ⟨𝔠, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := lie_trace_matrix_bound F count_le_succ_height_mul_pi lie_normalizer_reduction_1 h1 h2 h3 map_tensor_action_1.1 (((F.card_budget_le g r g r).1 b b).2.1 c bifiltration_and_deriv_compatibility_of_over bifiltration_and_deriv_compatibility_of_over) ad sz
  rw [← mul_assoc] at integer_ring_criterion_of_saturation
  generalize Fintype.card (power_series_order_ideal ((g + g) + (r + r)) × power_series_order_ideal ((g + g) + (r + r))) * X₃ = Z at integer_ring_criterion_of_saturation ⊢
  have cf : 𝔠 ≤ exi_113 1 𝔞 := c1.trans (sup_le (F.transform_subobject_le_lie map_tensor_action_1.1 (map_tensor_action_1.2 ▸ chart_coordinate_mem_uniform_bound.2 ⟨linear_map_mem_of_span ((F.lie_compatible_iff_le_normalizer nonarchimedean_sum_le_one_mul.1 nonarchimedean_sum_le_one_mul.2.1).1 nonarchimedean_sum_le_one_mul)
    (F.small_range_sequence_of_det nonarchimedean_sum_le_one_mul.1).2.2, by rwa [one_action_apply_2]⟩)) (doubled_bot_le _))
  have exists_integral_regular_representation : ∀ A ∈ 𝔠, ∃ t, ArithmeticAnalyticParametrization t A := fun A h => theta_elimination_iff.1 ((F.witt_lift_sequence map_tensor_action_1.1 orthogonal_splitting_bot).2.1 A (c1 h))
  have sp : ∀ (φ : upper_half_plane_relation ((g + g) + (r + r)) ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ) (V : Submodule ℚ _), 𝔠.toSubmodule.map φ ≤ V →
      (∀ B : upper_half_plane_relation _ ℤ, (∀ i j, |B i j| ≤ (Z * X : ℕ)) → ∃ B' : upper_half_plane_relation _ ℤ, (∀ i j, |B' i j| ≤ (2 * (Z * X) : ℕ)) ∧ exists_derivation_over_algebraic_extension B' = φ (exists_derivation_over_algebraic_extension B)) →
      𝔠.toSubmodule.map φ ≤ Submodule.span ℚ {A ∈ V | ∃ B : upper_half_plane_relation _ ℤ, (∀ i j, |B i j| ≤ (2 * (Z * X) : ℕ)) ∧
        B.map (Int.cast : ℤ → ℚ) = A} := fun φ V v h => Submodule.map_le_iff_le_comap.2 (integer_ring_criterion_of_saturation.trans (Submodule.span_le.2 (by
    rintro _ ⟨x, B, y, rfl⟩
    exact Submodule.subset_span ⟨v ⟨_, x, rfl⟩, h B y⟩)))
  have one : ∀ s, ∀ B : upper_half_plane_relation ((g + g) + (r + r)) ℤ, (∀ i j, |B i j| ≤ (Z * X : ℕ)) → ∃ B' : upper_half_plane_relation (g + r) ℤ,
      (∀ i j, |B' i j| ≤ (2 * (Z * X) : ℕ)) ∧ exists_derivation_over_algebraic_extension B' = block_projection s s (exists_derivation_over_algebraic_extension B) := fun s B h =>
    ⟨exists_subst_hom_preserving_constant s s B, fun i j => (h _ _).trans (Int.ofNat_le.2 (by omega)), rfl⟩
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := exists_least_commutator_stable_submodule (S := 𝔠.toSubmodule.map (block_projection true true) ⊔ 𝔠.toSubmodule.map (block_projection false false))
    (W := 𝔠.toSubmodule.map (block_projection true true - block_projection false false)) (X := 2 * (Z * X))
    (sup_le (sp _ _ le_sup_left (one true)) (sp _ _ le_sup_right (one false))) (sp _ _ le_rfl fun B h =>
      ⟨exists_subst_hom_preserving_constant true true B - exists_subst_hom_preserving_constant false false B, fun i j => (abs_sub _ _).trans ((add_le_add (h _ _) (h _ _)).trans_eq (by
        push_cast; ring)), by ext i j; exact Int.cast_sub _ _⟩)
  have complex_transform : ∀ s, ∀ A ∈ 𝔠, exists_subst_hom_preserving_constant s s A ∈ 𝔠.toSubmodule.map (block_projection true true) ⊔ 𝔠.toSubmodule.map (block_projection false false) := by
    rintro (_ | _) A h
    exacts [Submodule.mem_sup_right ⟨A, h, rfl⟩, Submodule.mem_sup_left ⟨A, h, rfl⟩]
  have low : ∀ V : Submodule ℚ (upper_half_plane_relation (g + r) ℚ), (∀ A ∈ 𝔠, exists_subst_hom_preserving_constant true true A - exists_subst_hom_preserving_constant false false A ∈ V) →
      (∀ s, ∀ A ∈ 𝔠, ∀ u ∈ V, exists_subst_hom_preserving_constant s s A * u - u * exists_subst_hom_preserving_constant s s A ∈ V) → U ≤ V := fun V p q => triple_sub_one_mul_eq_zero V
    (by rintro _ ⟨A, h, rfl⟩; exact p A h) fun y hy u hu => by
      obtain ⟨_, ⟨A, x, rfl⟩, _, ⟨B, z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_mul, mul_add, add_sub_add_comm]
      exact add_mem (q true A x u hu) (q false B z u hu)
  let 𝔑 : Lie (g + r) := lie_of_predicate (fun x => ∀ u ∈ U, x * u - u * x ∈ U) (by simp)
    (fun x y p q u h => by rw [add_mul, mul_add, add_sub_add_comm]; exact add_mem (p u h) (q u h))
    (fun t x p u h => by rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact U.smul_mem t (p u h))
    fun x y p q u h => by convert sub_mem (p _ (q u h)) (q _ (p u h)) using 1; noncomm_ring
  have finite_sequence_average : ∀ s, ∀ A ∈ 𝔠, exists_subst_hom_preserving_constant s s A ∈ 𝔑 := fun s A h => mem_subfield_of_algebraic_sequence _ (complex_transform s A h)
  have h_le_253 : U ≤ 𝔑.toSubmodule := low _ (fun A h => sub_mem (finite_sequence_average _ A h) (finite_sequence_average _ A h)) fun s A h u hu => ad_mem_of_mem_derivation_residue (finite_sequence_average s A h) hu
  have polynomial_valuation_at_point : U ≤ (eq_zero_of_pairing_vanishes 𝔞).toSubmodule := low _ (fun A h => ⟨by simpa only [one_action_apply_2] using (cf h).2.2.2, by
      obtain ⟨t, x⟩ := exists_integral_regular_representation A h
      simpa using (x.exists_subst_hom_preserving_constant true).fg_adjoin_and_is_transcendence_basis (x.exists_subst_hom_preserving_constant false)⟩) fun s A h u hu => ⟨mem_normalizer_iff_commutator.1 (by
      cases s
      · simpa only [one_action_apply_2, sub_sub_cancel] using sub_mem (cf h).2.2.1 (𝔞.le_normalizer (cf h).2.2.2)
      · exact (cf h).2.2.1) u hu.1, ((exists_integral_regular_representation A h).choose_spec.exists_subst_hom_preserving_constant s).exists_integral_commutator_expansion hu.2⟩
  refine ⟨lie_of_predicate (· ∈ U) (zero_mem _) (fun _ _ => add_mem) (fun t _ => U.smul_mem t) fun x y p q => h_le_253 p y q,
    ⟨fun A h => (polynomial_valuation_at_point h).2, fun T h k => ?_⟩, u4, fun A h => (polynomial_valuation_at_point h).1⟩
  have combine_algebra_blocks := F.invariant_block_sum (T := fun _ => b) fun _ => bifiltration_and_deriv_compatibility_of_over.1
  have d : ∀ l : ℂ →ₗ[ℚ] ℚ, ∃ A ∈ 𝔠, ∀ s, exists_subst_hom_preserving_constant s s A = (transfer_invariant_valuation_predicate (T s)).map l - (transfer_invariant_valuation_predicate b).map l := fun l =>
    ⟨_, mem_complexification_iff.1 (curve_point_vanishing_of_fiber_hypotheses _ k) l, fun s => by
      rw [(F.invariant_block_sum h).2, combine_algebra_blocks.2, map_sub_linear, map_mem_differential_space _ (map_zero l), map_mem_differential_space _ (map_zero l), substitution_sub, block_diagonal_entry, block_diagonal_entry, if_pos rfl, if_pos rfl]⟩
  refine ⟨mem_complexification_iff.2 fun l => mem_normalizer_iff_commutator.2 ?_, mem_complexification_iff.2 fun l => ?_⟩
  · obtain ⟨A, x, e⟩ := d l
    have j := mem_normalizer_iff_commutator.1 (c2 (mem_complexification_iff.1 ad.2.2 l))
    rw [combine_algebra_blocks.2, map_mem_differential_space _ (map_zero l)] at j
    generalize (transfer_invariant_valuation_predicate b).map l = y at e j
    have analytic_bound_of_sum : ∀ s, ∀ A, exists_subst_hom_preserving_constant s s (lie_comparison_of_root_relations (fun _ => y) * A - A * lie_comparison_of_root_relations fun _ => y) = y * exists_subst_hom_preserving_constant s s A - exists_subst_hom_preserving_constant s s A * y := fun s A => by
      rw [substitution_sub, subst_block_mul, block_mul_diagonal]
    have : y ∈ 𝔑 := fun u hu => (low (U ⊓ U.comap (LinearMap.mulLeft ℚ y - LinearMap.mulRight ℚ y)) (fun A h =>
      ⟨u1 ⟨A, h, rfl⟩, by
        have : exists_subst_hom_preserving_constant true true _ - exists_subst_hom_preserving_constant false false _ ∈ U := u1 ⟨_, j A h, rfl⟩
        rw [analytic_bound_of_sum, analytic_bound_of_sum] at this
        change y * _ - _ * y ∈ U
        convert this using 1; noncomm_ring⟩) (fun s A h u hu => ⟨finite_sequence_average s A h u hu.1, by
        have := add_mem (finite_sequence_average s _ (j A h) u hu.1) (finite_sequence_average s A h (y * u - u * y) hu.2)
        rw [analytic_bound_of_sum] at this
        change y * _ - _ * y ∈ U
        convert this using 1; noncomm_ring⟩) hu).2
    have z := add_mem (finite_sequence_average true A x) this
    rwa [e, sub_add_cancel] at z
  · obtain ⟨A, x, e⟩ := d l
    have : exists_subst_hom_preserving_constant true true A - exists_subst_hom_preserving_constant false false A ∈ U := u1 ⟨A, x, rfl⟩
    rwa [e, e, sub_sub_sub_cancel_right, ← map_sub_linear, ← one_action_apply_2 (transfer_invariant_valuation_predicate (T false))] at this
include red
theorem small_range_of_laurent_compatibility {κ : GermExpressionBound (g + r)} (hκ : laurent_series_compatible κ) {b : WittCoordinateLift (g + r)} (hb : b ∈ theta_coordinate_value_pow_four_transform g r) {a : Bool → WittCoordinateLift (g + r)}
    (ha : ∀ j, a j ∈ theta_coordinate_value_pow_four_transform g r) (sz : PolynomialExpressionBound (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) Y) (ad : is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) (polynomial_sum_range_bound fun j => cond j (arithmeticAction_1 κ.1 b) b))
    {𝔞 : Lie (g + r)} (nonarchimedean_sum_le_one_mul : is_admissible_matrix.lie_subspace_compatible 𝔞 (a true)) (x1 : transfer_invariant_valuation_predicate (a true) - period_relation_action ℂ κ (transfer_invariant_valuation_predicate (a false)) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔞) :
    ∃ 𝔫, lie_germ_condition (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) κ 𝔫 ∧ PolynomialExpressionBound 𝔫
      (norm_sq_mul_pow_le_sum_of_squares (g + r) X (Fintype.card (power_series_order_ideal ((g + g) + (r + r)) × power_series_order_ideal ((g + g) + (r + r))) * X₃)) ∧ 𝔫 ≤ 𝔞 := by
  obtain ⟨γ, hγ, bifiltration_and_deriv_compatibility_of_over⟩ := (F.ad_cube_apply_eq_ad_apply g r).2.2.2.2.2.2 c red _ (F.arithmetic_action_invariant_transform hb hκ).1
  have hβ : ∀ j : Bool, laurent_series_compatible (cond j γ (γ * κ)) := by rintro (_ | _); exacts [germ_condition_mul hγ hκ, hγ]
  obtain ⟨δ, d1, -, -, analytic_complexity_bound⟩ := F.homogeneous_span_bound_of_nullstellensatz hβ
  have q := F.arithmetic_lie_lift_equivariant (𝔲 := ⊥) (F.invariant_block_sum ha).1 d1
  have exists_uniform_fixed_space_bounds := F.trdeg_of_independent_coordinate_polynomials d1 q
  rw [analytic_complexity_bound a ha] at exists_uniform_fixed_space_bounds
  obtain ⟨h_arg_5467, coeff_add_2⟩ := exists_rational_local_matrix_data γ 𝔞
  have transfer_definable_iff_from_distinguished_model : ∀ T : Bool → WittCoordinateLift (g + r), (∀ j, T j ∈ theta_coordinate_value_pow_four_transform g r) → transfer_invariant_valuation_predicate (arithmeticAction_1 γ.1 (T true)) - transfer_invariant_valuation_predicate (arithmeticAction_1 (γ * κ).1 (T false)) =
      period_relation_action ℂ γ (transfer_invariant_valuation_predicate (T true) - period_relation_action ℂ κ (transfer_invariant_valuation_predicate (T false))) := fun T h => by
    rw [(F.arithmetic_action_invariant_transform (h true) hγ).2, (F.arithmetic_action_invariant_transform (h false) (germ_condition_mul hγ hκ)).2, period_action_sub, ← period_action_map_mul]
  obtain ⟨h_arg_8307, ⟨p0, inv_height_bound_iff_mul_mem⟩, s, le⟩ := lie_lift_of_period_bound F count_le_succ_height_mul_pi lie_normalizer_reduction_1 h1 h2 h3 bifiltration_and_deriv_compatibility_of_over (a := aeval_preserves_congruence (fun j => cond j γ (γ * κ)) a)
    (fun j => (F.arithmetic_action_invariant_transform (ha j) (hβ j)).1) (exists_uniform_fixed_space_bounds.1 Y sz) (by
      have := (exists_uniform_fixed_space_bounds.2 _).2 ad
      rw [analytic_complexity_bound _ (by rintro (_ | _); exacts [hb, (F.arithmetic_action_invariant_transform hb hκ).1])] at this
      convert this using 2
      ext1 j
      cases j
      exacts [(F.arithmetic_action_mul_of_compatible hb hγ hκ).symm, rfl]) (((F.trdeg_of_independent_coordinate_polynomials hγ coeff_add_2).2 _).1 nonarchimedean_sum_le_one_mul) (by
      have := (period_action_mem_iff coeff_add_2 _).1 x1
      rw [← transfer_definable_iff_from_distinguished_model a ha] at this
      exact this)
  obtain ⟨𝔫, cn⟩ := exists_rational_local_matrix_data γ⁻¹ h_arg_8307
  have h_cont_50 := lie_target_unique (conjugation_eq_of_commute cn) (inv_inv γ).symm
  refine ⟨𝔫, ⟨fun A h => ?_, fun T h k => ?_⟩, (F.trdeg_of_independent_coordinate_polynomials (admissible_inv hγ) cn).1 _ (polynomial_expression_of_finite_index s),
    fun A h => (intertwine_conj_iff coeff_add_2 A).2 (le ((intertwine_conj_iff h_cont_50 A).1 h))⟩
  · have := (p0 _ ((intertwine_conj_iff h_cont_50 A).1 h)).period_map_absolute_value_bound (admissible_inv hγ)
    rwa [← period_action_map_mul, inv_mul_cancel, one_action_apply_2] at this
  have m' := fun j => (F.arithmetic_action_invariant_transform (h j) (hβ j)).1
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := inv_height_bound_iff_mul_mem (aeval_preserves_congruence (fun j => cond j γ (γ * κ)) T) m' (by rw [← analytic_complexity_bound T h]; exact (exists_uniform_fixed_space_bounds.2 _).2 k)
  rw [one_action_apply_2] at y2
  refine ⟨?_, (period_action_mem_iff h_cont_50 _).2 (by rw [← transfer_definable_iff_from_distinguished_model T h]; exact y2)⟩
  have := ((F.trdeg_of_independent_coordinate_polynomials (admissible_inv hγ) cn).2 _).1 ((F.lie_compatible_iff_le_normalizer (m' true) fun A h => theta_elimination_iff.2 ⟨0, p0 A h⟩).2 (F.transform_subobject_le_lie (m' true) mixed_anticommutator_eq_scaled_delta))
  replace this : is_admissible_matrix.lie_subspace_compatible 𝔫 (T true) := F.inverse_arithmetic_action_apply (h true) hγ ▸ this
  exact linear_map_mem_of_span ((F.lie_compatible_iff_le_normalizer this.1 this.2.1).1 this) (F.small_range_sequence_of_det this.1).2.2
theorem paired_group_action_closure (M : ℕ) (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound (g + r)) π 𝒯 (𝔲 : Sub r) b (κ : GermExpressionBound (g + r)) (N : ℕ) t
    (D : PairedSiegelActions ρ π 𝒯) (u : OrthogonalMatrixSplitting 𝔲) (hκ : laurent_series_compatible κ) (hb : b ∈ theta_coordinate_value_pow_four_transform g r) (cl : (fun j => cond j (arithmeticAction_1 κ.1 b) b) ∈ closure 𝒯) a
    (ha : a ∈ 𝒯) (s1 : PolynomialExpressionBound (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) N) (s2 : PolynomialExpressionBound (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) Y) (ad : ∀ T ∈ 𝒯, is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) (polynomial_sum_range_bound T)) s (hs : s ∈ 𝒯)
    (exists_alg_equiv_of_fixed_values : ∀ γ, SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension (ρ true γ * κ * (ρ false γ)⁻¹).1) (arithmetic_lie_lift 𝔲 (s false)) (arithmetic_lie_lift 𝔲 (s true))) (α : Bool → GermExpressionBound (g + r))
    (hα : ∀ j, laurent_series_compatible (α j)) (st : (α true)⁻¹ * κ * α false ∈ iterated_ratio_analytic_criterion g r M) : LatticeSpanningWitness (M := M) 𝔲 N
      (norm_sq_mul_pow_le_sum_of_squares (g + r) X (Fintype.card (power_series_order_ideal ((g + g) + (r + r)) × power_series_order_ideal ((g + g) + (r + r))) * X₃))
      (arithmeticAction_1 (α false)⁻¹.1 (s false)) (arithmeticAction_1 (α true)⁻¹.1 (s true)) (.inl t) := by
  have m := D.mem s hs
  have le : lie_expression_transform (ρ true) (arithmetic_lie_lift 𝔲 (s true)) ≤ arithmetic_lie_lift 𝔲 (s true) := fun A h => by
    have := h 1
    rwa [map_one, one_action_apply_2] at this
  have x1 := paired_action_closed F D u hκ hb cl hs exists_alg_equiv_of_fixed_values ha
  have nonarchimedean_sum_le_one_mul := lie_compatible_of_orthogonal_splitting F D u hs a ha
  generalize lie_expression_transform (ρ true) (arithmetic_lie_lift 𝔲 (s true)) = 𝔞 at le x1 nonarchimedean_sum_le_one_mul
  have mollify_support_and_fderiv : ∀ T : Bool → WittCoordinateLift (g + r), (∀ j, T j ∈ theta_coordinate_value_pow_four_transform g r) → is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) (polynomial_sum_range_bound T) →
      transfer_invariant_valuation_predicate (T true) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔞.normalizer ∧ transfer_invariant_valuation_predicate (T true) - period_relation_action ℂ κ (transfer_invariant_valuation_predicate (T false)) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔞 := fun T h k => by
    have := F.prime_quotient_substitution_relations (F.invariant_block_sum (D.mem a ha)).1 k (𝔣 := exi_113 κ 𝔞) (by
      rw [(F.invariant_block_sum (D.mem a ha)).2]
      exact chart_coordinate_mem_uniform_bound.2 ⟨linear_map_mem_of_span ((F.lie_compatible_iff_le_normalizer nonarchimedean_sum_le_one_mul.1 nonarchimedean_sum_le_one_mul.2.1).1 nonarchimedean_sum_le_one_mul) (F.small_range_sequence_of_det nonarchimedean_sum_le_one_mul.1).2.2, x1⟩)
    rw [(F.invariant_block_sum h).2] at this
    exact chart_coordinate_mem_uniform_bound.1 this
  obtain ⟨h_arg_3991, ⟨p0, inv_height_bound_iff_mul_mem⟩, sz, na'⟩ := small_range_of_laurent_compatibility F count_le_succ_height_mul_pi lie_normalizer_reduction_1 red h1 h2 h3 hκ hb (D.mem a ha) s2 (F.rational_block_family_estimate D.mem
    (by rintro (_ | _); exacts [hb, (F.arithmetic_action_invariant_transform hb hκ).1]) cl (ad a ha).2.1 ad) nonarchimedean_sum_le_one_mul x1
  have hα' := fun j => admissible_inv (hα j)
  refine ⟨F.congruence_pair_condition hα' m ⟨_, N, le_rfl, ad s hs, s1, fun T₀ h₀ T₂ h₂ k => F.lie_lift_subset_witt_lift (m true) u ⟨h₂, ?_⟩⟩, ?_⟩
  · have shifted_commutator_sandwich_eq_zero := (mollify_support_and_fderiv (fun j => cond j T₂ T₀) (by rintro (_ | _); exacts [h₀.1, h₂]) k).2
    have mul_106 := (period_action_mem_iff ((F.linear_independence_eq g r _ (F.exists_coordinate_slice_degree_lt_three hκ)).2.1 𝔲) _).1 h₀.2
    convert add_mem (linear_map_mem_of_span le (sub_mem shifted_commutator_sandwich_eq_zero (mollify_support_and_fderiv s m (ad s hs)).2))
      (linear_map_mem_of_span ((le_sup_right : bounded_doubled_coordinates g 𝔲 ≤ witt_lie_lift 𝔲 _).trans (F.witt_splitting_of_transform (m true) u)) mul_106) using 1
    simp only [period_action_sub, cond_true, cond_false]; abel
  · obtain ⟨𝔫, c⟩ := exists_rational_local_matrix_data (α true)⁻¹ h_arg_3991
    have n1 : is_admissible_matrix.lie_subspace_compatible h_arg_3991 (s true) := (F.lie_compatible_iff_le_normalizer (m true) fun A h => theta_elimination_iff.2 ⟨0, p0 A h⟩).2
      (F.transform_subobject_le_lie (m true) (inv_height_bound_iff_mul_mem s m (ad s hs)).1)
    have mk := F.arithmetic_action_invariant_transform (m false) hκ
    refine ⟨𝔫, ((F.trdeg_of_independent_coordinate_polynomials (hα' true) c).2 _).1 n1, fun A hA j => ?_,
      (F.trdeg_of_independent_coordinate_polynomials (hα' true) c).1 _ sz, fun T hT => ?_,
      _, inv_mem st, _, (F.analytic_sequence_map (hα' true) c (m true) mk.1).1 ⟨mk.1, ?_⟩, ?_⟩
    · have := (p0 _ ((intertwine_conj_iff (conjugation_eq_of_commute c) A).1 hA)).period_map_absolute_value_bound (hα' true)
      rw [period_action_inv_cancel] at this
      rw [transform_eq_iff_restriction_eq.2 this.2 j, zero_smul]
    · obtain ⟨T, h, rfl⟩ := F.surjective_aeval_of_presentation_equiv (hα' true) hT.1
      exact (F.analytic_sequence_map (hα' true) (F.witt_lift_action_compatible (m true) (hα' true)) (m true) h).1 (F.lie_lift_subset_witt_lift (m true) u
        ⟨h, linear_map_mem_of_span (na'.trans le) ((F.analytic_sequence_map (hα' true) c (m true) h).2 hT).2⟩)
    · rw [mk.2, ← neg_sub]
      exact neg_mem (inv_height_bound_iff_mul_mem s m (ad s hs)).2
    · rw [← F.arithmetic_action_mul_of_compatible (m false) (hα' true) hκ, ← F.arithmetic_action_mul_of_compatible (m false)
        (admissible_inv (germ_condition_mul (germ_condition_mul (hα' true) hκ) (hα false))) (germ_condition_mul (hα' true) hκ)]
      exact congrArg (fun x : GermExpressionBound (g + r) => arithmeticAction_1 x.1 (s false)) (by group)
end
end is_admissible_matrix.galois_equivariant_correspondence_growth.G
