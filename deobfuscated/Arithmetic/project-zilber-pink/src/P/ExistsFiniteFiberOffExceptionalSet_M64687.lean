import P.ExistsSubstHomPreservingConstant_M96978
import P.ExistsBallEventuallyRegular_M33608
import P.ExistsFrameChangeDetAutomorphy_M21942
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix Complex SiegelGeometry Filter Topology
open SiegelGeometry.holds_for_admissible_forms (integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100 Inv_100 germ_derivation_polynomial is_term_add etale_solution_span_pow real_span_of_lattice DomainScaleBound conjugate_germ_representation aeval_preserves_congruence IsFractionFieldImage GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem differential_bound_of_generators (F : DifferentialGeneratingSystem) : uniform_transform_bound_3.normalizer_and_conjugation_compatibility := fun _ _ _ h =>
  have u : OrthogonalMatrixSplitting (⊥ : Sub _) := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
  ⟨F.arithmetic_lie_lift_small_range h u, F.lie_lift_subset_witt_lift h u, fun _ => F.mem_lift_of_mem_normalizer h u, fun _ => F.arithmetic_lie_lift_equivariant h⟩
theorem orthogonal_splitting_bot : OrthogonalMatrixSplitting (⊥ : Sub r) := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
theorem doubled_bot_le (𝔩 : Lie (g + r)) : bounded_doubled_coordinates g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, hS, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 hS]; simp)
theorem local_matrix_data_mul_1 {G : ℕ} {α β : GermExpressionBound G} {a b c : Lie G} (h : SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension α.1) b c) (k : SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension β.1) a b) :
    SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension (α * β).1) a c := level_monodromy_comparison fun A => by rw [period_action_map_mul, intertwine_conj_iff k, intertwine_conj_iff h]
theorem conjugation_eq_of_commute {G : ℕ} {α : GermExpressionBound G} {a b : Lie G} (h : SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension α.1) a b) : SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension (α⁻¹).1) b a :=
  level_monodromy_comparison fun A => by rw [intertwine_conj_iff h, period_action_inv_cancel]
theorem block_diagonal_mul_1 {R : Type} [CommRing R] (A B : Bool → upper_half_plane_relation (g + r) R) : lie_comparison_of_root_relations A * lie_comparison_of_root_relations B = lie_comparison_of_root_relations fun j => A j * B j :=
  ext_substitution fun s t => by rw [subst_block_mul, block_diagonal_entry, block_diagonal_entry]; split_ifs <;> simp
theorem block_comparison_one {R : Type} [CommRing R] : lie_comparison_of_root_relations (fun _ => (1 : upper_half_plane_relation (g + r) R)) = 1 := ext_substitution fun s t => by
  have := subst_block_mul (R := R) (g := g) (r := r) s t (fun _ => 1) 1
  rwa [mul_one, one_mul] at this
abbrev polynomial_sum_range_bound (T : Bool → WittCoordinateLift (g + r)) : WittCoordinateLift ((g + g) + (r + r)) := polynomial_sum_bound (T false) (T true)
theorem finite_bounded_int_matrices (G Y : ℕ) : {B : upper_half_plane_relation G ℤ | ∀ i j, |B i j| ≤ Y}.Finite :=
  (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-(Y : ℤ)) Y).subset fun _ h i j => abs_le.1 (h i j)
theorem finite_lie_of_bounded_index (G Y : ℕ) : {𝔮 : Lie G | finite_index_span_condition 𝔮.toSubmodule Y}.Finite := by
  have le : ∀ a b : Lie G, finite_index_span_condition a.toSubmodule Y → {B : upper_half_plane_relation G ℤ | (∀ i j, |B i j| ≤ Y) ∧ exists_derivation_over_algebraic_extension B ∈ a} =
      {B : upper_half_plane_relation G ℤ | (∀ i j, |B i j| ≤ Y) ∧ exists_derivation_over_algebraic_extension B ∈ b} → a ≤ b := fun a b h e x hx =>
    (Submodule.span_le (p := b.toSubmodule)).2 (by rintro _ ⟨h1, B, h2, rfl⟩; exact (e.subset ⟨h2, h1⟩).2) (h hx)
  exact Set.Finite.of_injOn (f := fun 𝔮 : Lie G => {B : upper_half_plane_relation G ℤ | (∀ i j, |B i j| ≤ Y) ∧ exists_derivation_over_algebraic_extension B ∈ 𝔮})
    (t := {s | s ⊆ {B : upper_half_plane_relation G ℤ | ∀ i j, |B i j| ≤ Y}}) (fun _ _ _ h => h.1) (fun a ha b hb e => le_antisymm (le a b ha e) (le b a hb e.symm)) (finite_bounded_int_matrices G Y).finite_subsets
theorem finite_germs_of_normalized_inverse (G Y : ℕ) : {κ : GermExpressionBound G | has_normalized_inverse_data Y κ.1}.Finite :=
  ((finite_bounded_int_matrices G Y).preimage Subtype.val_injective.injOn).subset fun κ h i j => by
    have := h i j
    rw [Int.norm_eq_abs] at this
    exact_mod_cast this
theorem vanishing_bound_le_of_approx {𝔩 : Lie (g + r)} {N N' : ℕ} (h : PolynomialExpressionBound 𝔩 N) (hN : N ≤ N') : PolynomialExpressionBound 𝔩 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (by exact_mod_cast hN), z⟩)⟩

namespace DifferentialGeneratingSystem
variable (F : DifferentialGeneratingSystem)
include F
theorem exists_descent_germ {γ : GermExpressionBound (g + r)} (k : laurent_series_compatible γ) : ∃ γ₀ : GermExpressionBound g, γ₀.1 = algebraic_descent_of_valuation_tests γ.1 :=
  let ⟨a, _, _, h, _⟩ := ((F.dot_product_singleton_words g r).2.2.1 γ k).2
  ⟨a, h⟩
theorem descent_inv {γ : GermExpressionBound (g + r)} (k : laurent_series_compatible γ) {γ₀ : GermExpressionBound g} (e : γ₀.1 = algebraic_descent_of_valuation_tests γ.1) : (γ₀⁻¹).1 = algebraic_descent_of_valuation_tests (γ⁻¹).1 := by
  obtain ⟨δ, h⟩ := F.exists_descent_germ (admissible_inv k)
  have := descent_mul_eq k (admissible_inv k) e h
  rw [mul_inv_cancel] at this
  rw [← h, ← eq_inv_of_mul_eq_one_right (Subtype.ext (this.trans descent_one_1) : γ₀ * δ = 1)]
theorem continuous_on_arithmetic_action_1 {γ : GermExpressionBound (g + r)} (k : laurent_series_compatible γ) : ContinuousOn (arithmeticAction_1 γ.1) (theta_coordinate_value_pow_four_transform g r) := fun T h => by
  obtain ⟨γ₀, e⟩ := F.exists_descent_germ k
  have d : (den γ.1 T).det ≠ 0 := by
    rw [(F.ad_cube_apply_eq_ad_apply g r).2.2.1 γ k, ← e]; exact (((F.exists_square_decomposition_of_quartic g).2.1 γ₀).2 _ h.2).1
  have c2 : Continuous (den γ.1) := (continuous_const.mul continuous_id).add continuous_const
  have e : (fun T : WittCoordinateLift (g + r) => (den γ.1 T)⁻¹) = fun T => ((den γ.1 T).det)⁻¹ • (den γ.1 T).adjugate := by
    funext σ; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have curve_point_vanishing_of_fiber_hypotheses : ContinuousAt (fun T : WittCoordinateLift (g + r) => (den γ.1 T)⁻¹) T :=
    e ▸ ((c2.matrix_det.continuousAt).inv₀ d).smul c2.matrix_adjugate.continuousAt
  exact ((((continuous_const.mul continuous_id).add continuous_const).continuousAt).mul curve_point_vanishing_of_fiber_hypotheses).continuousWithinAt
theorem action_mem_closure_image {α : Bool → GermExpressionBound (g + r)} (k : ∀ j, laurent_series_compatible (α j)) {𝒯 : Set (Bool → WittCoordinateLift (g + r))}
    (h : ∀ T ∈ 𝒯, ∀ j, T j ∈ theta_coordinate_value_pow_four_transform g r) {b} (hb : ∀ j, b j ∈ theta_coordinate_value_pow_four_transform g r) (cl : b ∈ closure 𝒯) :
    aeval_preserves_congruence α b ∈ closure (aeval_preserves_congruence α '' 𝒯) :=
  have co : ContinuousOn (aeval_preserves_congruence α) {τ | ∀ j, τ j ∈ theta_coordinate_value_pow_four_transform g r} := continuousOn_pi.2 fun j =>
    (F.continuous_on_arithmetic_action_1 (k j)).comp (continuous_apply j).continuousOn fun _ h => h j
  ((co b hb).mono h).mem_closure_image cl
theorem homogeneous_span_bound_of_nullstellensatz {α : Bool → GermExpressionBound (g + r)} (k : ∀ j, laurent_series_compatible (α j)) : ∃ δ : GermExpressionBound ((g + g) + (r + r)), laurent_series_compatible δ ∧
    δ.1 = lie_comparison_of_root_relations (fun j => (α j).1) ∧ (δ⁻¹).1 = lie_comparison_of_root_relations (fun j => ((α j)⁻¹).1) ∧
      ∀ T : Bool → WittCoordinateLift (g + r), (∀ j, T j ∈ theta_coordinate_value_pow_four_transform g r) → arithmeticAction_1 δ.1 (polynomial_sum_range_bound T) = polynomial_sum_range_bound (aeval_preserves_congruence α T) := by
  obtain ⟨δ, a, b, c⟩ := (F.card_budget_le g r g r).2.1 _ _ (k false) (k true)
  change δ.1 = lie_comparison_of_root_relations (fun j => (α j).1) at b
  refine ⟨δ, a, b, ?_, fun T h => c _ (h _) _ (h _)⟩
  have : δ.1 * lie_comparison_of_root_relations (fun j => ((α j)⁻¹).1) = 1 := by simp only [b, block_diagonal_mul_1, coe_mul_inv, block_comparison_one]
  rw [← mul_one (δ⁻¹).1, ← this, ← mul_assoc, inv_val_mul_val_1, one_mul]
theorem exists_congruent_matrix_lift {G : Type} [Group G] {ρ : Bool → G →* GermExpressionBound (g + r)} {π 𝒯} (M : PairedSiegelActions ρ π 𝒯) {α : Bool → GermExpressionBound (g + r)}
    (k : ∀ j, laurent_series_compatible (α j)) : ∃ π', PairedSiegelActions (fun j => conjugate_germ_representation (α j) (ρ j)) π' (aeval_preserves_congruence α '' 𝒯) := by
  choose α₀ e using fun j => F.exists_descent_germ (k j)
  have hP := fun j γ => (M.admissible_on_group j γ).1
  refine ⟨fun j => conjugate_germ_representation (α₀ j) (π j), ?_, fun j γ => ⟨germ_condition_mul (germ_condition_mul (k j) (hP j γ)) (admissible_inv (k j)),
    descent_mul_eq (germ_condition_mul (k j) (hP j γ)) (admissible_inv (k j)) (descent_mul_eq (k j) (hP j γ) (e j) (M.admissible_on_group j γ).2) (F.descent_inv (k j) (e j))⟩,
    ?_, ?_, ?_⟩
  · rintro _ ⟨T, h, rfl⟩ j; exact (F.arithmetic_action_invariant_transform (M.mem T h j) (k j)).1
  · rintro γ _ ⟨T, h, rfl⟩
    refine ⟨_, M.trace_span_of_paired_scalars γ T h, funext fun j => ?_⟩
    change arithmeticAction_1 _ (arithmeticAction_1 _ _) = arithmeticAction_1 (α j * ρ j γ * (α j)⁻¹).1 (arithmeticAction_1 _ _)
    rw [← F.arithmetic_action_mul_of_compatible (M.mem T h j) (k j) (hP j γ),
      ← F.arithmetic_action_mul_of_compatible (M.mem T h j) (germ_condition_mul (germ_condition_mul (k j) (hP j γ)) (admissible_inv (k j))) (k j), inv_mul_cancel_right]
  · convert weighted_degree_sequence_condition.germ_representation_image F.exists_square_decomposition_of_quartic M.pure α₀ using 1
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun T h => funext fun j => F.local_lift_equivariant (M.mem T h j) (k j) (e j)
  · rintro _ ⟨T, h, rfl⟩ _ ⟨T', h', rfl⟩
    obtain ⟨n, c, γ, m⟩ := M.mon T h T' h'
    obtain ⟨δ, d1, d2, d3, analytic_complexity_bound⟩ := F.homogeneous_span_bound_of_nullstellensatz k
    refine ⟨n, c, γ, fun Y hY => ?_⟩
    have := congrArg (period_relation_action ℂ δ) (m _ (rational_block_period_action hY (admissible_inv d1)))
    change period_relation_action ℂ δ (_ * arithmetic_analytic_parametrization_base_change ℂ _ - arithmetic_analytic_parametrization_base_change ℂ _ * _) = _ at this
    rw [period_action_bracket, base_change_period_action, period_action_inv_cancel, period_action_sub, ← (F.arithmetic_action_invariant_transform (F.invariant_block_sum (M.mem T h)).1 d1).2,
      ← (F.arithmetic_action_invariant_transform (F.invariant_block_sum (M.mem T' h')).1 d1).2, analytic_complexity_bound T (M.mem T h), analytic_complexity_bound T' (M.mem T' h')] at this
    refine this.trans ?_
    rw [period_relation_action, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (period_action_smul _ _ _).trans (congrArg _ ((base_change_period_action _ _).symm.trans (congrArg _ ?_)))
    have e1 : ∀ x : Bool → GermExpressionBound (g + r), exists_derivation_over_algebraic_extension (sum_root_multiplicity_eq_degree (α false * x false * (α false)⁻¹).1 (α true * x true * (α true)⁻¹).1) =
        period_relation_action ℚ δ (exists_derivation_over_algebraic_extension (sum_root_multiplicity_eq_degree (x false).1 (x true).1)) := fun x => by
      change exists_derivation_over_algebraic_extension (lie_comparison_of_root_relations fun j => (α j).1 * (x j).1 * ((α j)⁻¹).1) = exists_derivation_over_algebraic_extension δ.1 * exists_derivation_over_algebraic_extension (lie_comparison_of_root_relations fun j => (x j).1) * exists_derivation_over_algebraic_extension (δ⁻¹).1
      rw [← weighted_degree_sequence_condition.G.germ_value_mul, ← weighted_degree_sequence_condition.G.germ_value_mul, d2, d3, block_diagonal_mul_1, block_diagonal_mul_1]
    rw [period_action_sub, period_relation_action_mul_1, period_relation_action_mul_1, period_action_inv_cancel, ← e1 fun j => ρ j (γ i), ← e1 fun j => (ρ j (γ i))⁻¹]
    simp only [conjugate_representation_apply, _root_.conj_inv]
theorem analytic_sequence_map {γ : GermExpressionBound (g + r)} (k : laurent_series_compatible γ) {𝔩 h_arg_6425 : Lie (g + r)} (c : SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_6425) {T T' : WittCoordinateLift (g + r)}
    (h : T ∈ theta_coordinate_value_pow_four_transform g r) (h' : T' ∈ theta_coordinate_value_pow_four_transform g r) : T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T ↔ arithmeticAction_1 γ.1 T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses h_arg_6425 (arithmeticAction_1 γ.1 T) := by
  simp only [is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses, Set.mem_setOf_eq, h', (F.arithmetic_action_invariant_transform h' k).1, true_and, (F.arithmetic_action_invariant_transform h' k).2, (F.arithmetic_action_invariant_transform h k).2, ← period_action_sub]
  exact period_action_mem_iff c _
theorem surjective_aeval_of_presentation_equiv {γ : GermExpressionBound (g + r)} (k : laurent_series_compatible γ) {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) : ∃ T' ∈ theta_coordinate_value_pow_four_transform g r, T = arithmeticAction_1 γ.1 T' :=
  ⟨_, (F.arithmetic_action_invariant_transform h (admissible_inv k)).1, by simpa only [inv_inv] using (F.inverse_arithmetic_action_apply h (admissible_inv k)).symm⟩
theorem trdeg_of_independent_coordinate_polynomials {γ : GermExpressionBound (g + r)} (k : laurent_series_compatible γ) {𝔩 h_arg_6425 : Lie (g + r)} (c : SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_6425) : (∀ N, PolynomialExpressionBound 𝔩 N → PolynomialExpressionBound h_arg_6425 N) ∧
    ∀ T, (is_admissible_matrix.lie_subspace_compatible 𝔩 T → is_admissible_matrix.lie_subspace_compatible h_arg_6425 (arithmeticAction_1 γ.1 T)) ∧ (is_admissible_matrix.SmallRangeSequence 𝔩 T → is_admissible_matrix.SmallRangeSequence h_arg_6425 (arithmeticAction_1 γ.1 T)) := by
  obtain ⟨a, -, b⟩ := (F.linear_independence_eq g r _ (F.exists_coordinate_slice_degree_lt_three k)).2.2.2 _ _ c
  simp only [F.arithmetic_action_block_formula]
  exact ⟨a γ rfl, fun T => ⟨fun h => (b T h.1).1 h, fun h => (b T h.1).2.1 h⟩⟩
theorem congruence_pair_condition {α : Bool → GermExpressionBound (g + r)} (k : ∀ j, laurent_series_compatible (α j)) {𝔲 : Sub r} {X : ℝ} {T : Bool → WittCoordinateLift (g + r)}
    (h : ∀ j, T j ∈ theta_coordinate_value_pow_four_transform g r) : bounded_lift_relation 𝔲 X (T false) (T true) → bounded_lift_relation 𝔲 X (aeval_preserves_congruence α T false) (aeval_preserves_congruence α T true) := by
  rintro ⟨𝔮, N, a, b, c, d⟩
  obtain ⟨δ, d1, -, -, analytic_complexity_bound⟩ := F.homogeneous_span_bound_of_nullstellensatz k
  obtain ⟨h_arg_4013, q⟩ := exists_rational_local_matrix_data δ 𝔮
  refine ⟨h_arg_4013, N, a, (congrArg (is_admissible_matrix.SmallRangeSequence h_arg_4013) (analytic_complexity_bound T h)).mp (((F.trdeg_of_independent_coordinate_polynomials d1 q).2 _).2 b), (F.trdeg_of_independent_coordinate_polynomials d1 q).1 N c, fun T₀ h₀ T₂ h₂ ad => ?_⟩
  obtain ⟨T₀, k₀, rfl⟩ := F.surjective_aeval_of_presentation_equiv (k false) h₀.1
  obtain ⟨T₂, k₂, rfl⟩ := F.surjective_aeval_of_presentation_equiv (k true) h₂
  have m : ∀ j, cond j T₂ T₀ ∈ theta_coordinate_value_pow_four_transform g r := by rintro (_ | _); exacts [k₀, k₂]
  refine (F.analytic_sequence_map (k true) (F.witt_lift_action_compatible (h true) (k true)) (h true) k₂).1 (d T₀
    ((F.analytic_sequence_map (k false) ((F.linear_independence_eq g r _ (F.exists_coordinate_slice_degree_lt_three (k false))).2.1 𝔲) (h false) k₀).2 h₀) T₂ k₂ ?_)
  have := ((F.trdeg_of_independent_coordinate_polynomials (admissible_inv d1) (conjugation_eq_of_commute q)).2 _).2 ad
  rw [show polynomial_sum_bound (arithmeticAction_1 (α false).1 T₀) (arithmeticAction_1 (α true).1 T₂) = _ from (analytic_complexity_bound _ m).symm, F.inverse_arithmetic_action_apply (F.invariant_block_sum m).1 d1] at this
  exact this
theorem prime_quotient_substitution_relations {a X : WittCoordinateLift (g + r)} (h : a ∈ theta_coordinate_value_pow_four_transform g r) (k : is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ a) X) {𝔣 : Lie (g + r)} (f : transfer_invariant_valuation_predicate a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔣) :
    transfer_invariant_valuation_predicate X ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔣 := by
  have := add_mem (linear_map_mem_of_span (sup_le (F.transform_subobject_le_lie h f) (doubled_bot_le 𝔣))
    (F.lie_lift_subset_witt_lift h orthogonal_splitting_bot ⟨k.1, sub_mem k.2.2 (F.arithmetic_lie_lift_small_range h orthogonal_splitting_bot).2.2⟩).2) f
  rwa [sub_add_cancel] at this
end DifferentialGeneratingSystem

def exi_113 (κ : GermExpressionBound (g + r)) (𝔞 : Lie (g + r)) : Lie ((g + g) + (r + r)) := lie_of_predicate (fun Y => exists_subst_hom_preserving_constant false true Y = 0 ∧
    exists_subst_hom_preserving_constant true false Y = 0 ∧ exists_subst_hom_preserving_constant true true Y ∈ 𝔞.normalizer ∧ exists_subst_hom_preserving_constant true true Y - period_relation_action ℚ κ (exists_subst_hom_preserving_constant false false Y) ∈ 𝔞)
  ⟨rfl, rfl, zero_mem _, by change 0 - period_relation_action ℚ κ 0 ∈ _; simp [period_action_zero_1]⟩
  (fun a b h k => by
    simp only [substitution_map_add, period_relation_action_add_1, h.1, h.2.1, k.1, k.2.1, add_zero, true_and, add_sub_add_comm]
    exact ⟨add_mem h.2.2.1 k.2.2.1, add_mem h.2.2.2 k.2.2.2⟩)
  (fun c a h => by
    simp only [substitution_map_smul, period_action_smul, h.1, h.2.1, smul_zero, true_and, ← smul_sub]
    exact ⟨LieSubalgebra.smul_mem _ c h.2.2.1, 𝔞.smul_mem c h.2.2.2⟩)
  fun a b h k => by
    simp only [substitution_sub, subst_mul_3, h.1, h.2.1, k.1, k.2.1, mul_zero, zero_mul, add_zero, zero_add, sub_self, true_and, period_action_bracket]
    refine ⟨ad_mem_of_mem_derivation_residue h.2.2.1 k.2.2.1, ?_⟩
    convert sub_mem (sub_mem (mem_normalizer_iff_commutator.1 h.2.2.1 _ k.2.2.2) (mem_normalizer_iff_commutator.1 k.2.2.1 _ h.2.2.2)) (ad_mem_of_mem_derivation_residue h.2.2.2 k.2.2.2) using 1
    noncomm_ring
theorem chart_coordinate_mem_uniform_bound {κ : GermExpressionBound (g + r)} {𝔞 : Lie (g + r)} {x : Bool → upper_half_plane_relation (g + r) ℂ} : lie_comparison_of_root_relations x ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (exi_113 κ 𝔞) ↔
    x true ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔞.normalizer ∧ x true - period_relation_action ℂ κ (x false) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔞 := by
  simp only [mem_complexification_iff, ← forall_and, map_sub_linear, map_period_relation_action]
  refine forall_congr' fun l => ?_
  rw [map_mem_differential_space _ (map_zero l)]
  change _ ∧ _ ∧ _ ∧ _ ↔ _
  simp [block_diagonal_entry]
def lie_germ_condition (𝔮 : Lie ((g + g) + (r + r))) (κ : GermExpressionBound (g + r)) (𝔩 : Lie (g + r)) : Prop := (∀ A ∈ 𝔩, ArithmeticAnalyticParametrization 0 A) ∧
  ∀ T : Bool → WittCoordinateLift (g + r), (∀ j, T j ∈ theta_coordinate_value_pow_four_transform g r) → is_admissible_matrix.SmallRangeSequence 𝔮 (polynomial_sum_range_bound T) →
    transfer_invariant_valuation_predicate (T true) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩.normalizer ∧ transfer_invariant_valuation_predicate (T true) - period_relation_action ℂ κ (transfer_invariant_valuation_predicate (T false)) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩
def quadratic_forms_eq_sum_embeddings (𝔮 : Lie ((g + g) + (r + r))) (κ : GermExpressionBound (g + r)) : Lie (g + r) := lie_of_predicate (fun A => ∀ 𝔩, lie_germ_condition 𝔮 κ 𝔩 → A ∈ 𝔩)
  (fun _ _ => zero_mem _) (fun _ _ h k l m => add_mem (h l m) (k l m)) (fun c _ h l m => l.smul_mem c (h l m))
  fun _ _ h k l m => ad_mem_of_mem_derivation_residue (h l m) (k l m)
def eq_zero_of_pairing_vanishes (𝔞 : Lie (g + r)) : Lie (g + r) := lie_of_predicate (fun A => A ∈ 𝔞 ∧ ArithmeticAnalyticParametrization 0 A) ⟨zero_mem _, arithmetic_parametrization_zero⟩
  (fun _ _ h k => ⟨add_mem h.1 k.1, by simpa using h.2.add k.2⟩)
  (fun c _ h => ⟨𝔞.smul_mem c h.1, by simpa using h.2.smul c⟩) fun _ _ h k => ⟨ad_mem_of_mem_derivation_residue h.1 k.1, h.2.exists_integral_commutator_expansion k.2⟩

theorem lie_target_unique {G : ℕ} {α β : GermExpressionBound G} {a b : Lie G} (h : SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension α.1) a b) (e : β = α) : SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension β.1) a b := e ▸ h
theorem paired_action_closed (F : DifferentialGeneratingSystem) {G : Type} [Group G] {ρ : Bool → G →* GermExpressionBound (g + r)} {π 𝒯} (D : PairedSiegelActions ρ π 𝒯) {𝔲 : Sub r} (u : OrthogonalMatrixSplitting 𝔲)
    {κ : GermExpressionBound (g + r)} (hκ : laurent_series_compatible κ) {b} (hb : b ∈ theta_coordinate_value_pow_four_transform g r) (cl : (fun j => cond j (arithmeticAction_1 κ.1 b) b) ∈ closure 𝒯) {s}
    (hs : s ∈ 𝒯) (exists_alg_equiv_of_fixed_values : ∀ γ, SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension (ρ true γ * κ * (ρ false γ)⁻¹).1) (arithmetic_lie_lift 𝔲 (s false)) (arithmetic_lie_lift 𝔲 (s true))) {a}
    (ha : a ∈ 𝒯) : transfer_invariant_valuation_predicate (a true) - period_relation_action ℂ κ (transfer_invariant_valuation_predicate (a false)) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (lie_expression_transform (ρ true) (arithmetic_lie_lift 𝔲 (s true))) := by
  have hβ : ∀ j : Bool, laurent_series_compatible (cond j 1 κ) := by rintro (_ | _); exacts [hκ, laurent_series_compatible_one]
  obtain ⟨π', D'⟩ := F.exists_congruent_matrix_lift D hβ
  have combine_algebra_blocks := (F.arithmetic_action_invariant_transform hb hκ).1
  have e1 : ∀ T : Bool → WittCoordinateLift (g + r), aeval_preserves_congruence (fun j => cond j 1 κ) T true = T true := fun T => weighted_degree_sequence_condition.G.one_matrix_action F.exists_square_decomposition_of_quartic _
  have e2 : ∀ T : Bool → WittCoordinateLift (g + r), aeval_preserves_congruence (fun j => cond j 1 κ) T false = arithmeticAction_1 κ.1 (T false) := fun T => rfl
  have h_loc_25144 := F.action_mem_closure_image hβ D.mem (by rintro (_ | _); exacts [hb, combine_algebra_blocks]) cl
  rw [show aeval_preserves_congruence (fun j => cond j 1 κ) (fun j => cond j (arithmeticAction_1 κ.1 b) b) = fun _ => arithmeticAction_1 κ.1 b from
    funext fun j => by cases j; exacts [e2 _, e1 _]] at h_loc_25144
  refine mem_complexification_iff.2 fun l γ => ?_
  have c := F.arithmetic_lie_lift_equivariant (𝔲 := 𝔲) (D.mem s hs true) (D.admissible_on_group true γ⁻¹).1
  have := abs_val_form_le F g r G _ π' _ 𝔲 _ D' u combine_algebra_blocks h_loc_25144 _ ⟨_, D.trace_span_of_paired_scalars γ⁻¹ s hs, rfl⟩ (fun β => by
    rw [e1]
    refine lie_target_unique (local_matrix_data_mul_1 (local_matrix_data_mul_1 c (local_matrix_data_mul_1 (exists_alg_equiv_of_fixed_values (γ * β)) (conjugation_eq_of_commute (exists_alg_equiv_of_fixed_values γ)))) (conjugation_eq_of_commute c)) ?_
    simp only [cond_true, cond_false, conjugate_representation_apply, map_mul, map_inv]; group) _ ⟨a, ha, rfl⟩
  rw [e1, e1, e2, (F.arithmetic_action_invariant_transform (D.mem a ha false) hκ).2] at this
  rw [← map_period_relation_action]
  refine mem_complexification_iff.1 ((period_action_mem_iff c _).2 ?_) l
  rw [← period_action_map_mul, ← map_mul, inv_mul_cancel, map_one, one_action_apply_2]
  exact this

theorem subgroup_of_coordinate_polynomial (F : DifferentialGeneratingSystem) (matrix_coordinate_polynomial_of_nondegenerate : matrix_coordinate_polynomial) : paired_action_lattice_spanning_witness := fun g r M Y => by
  choose sz log_height_le_of_size_bound using (matrix_coordinate_polynomial_of_nondegenerate g r).1
  obtain ⟨B, hB⟩ := (((finite_lie_of_bounded_index ((g + g) + (r + r)) Y).prod (finite_germs_of_normalized_inverse (g + r) Y)).image
    fun p => sz (quadratic_forms_eq_sum_embeddings p.1 p.2)).bddAbove
  refine ⟨B, fun G _ ρ π 𝒯 𝔲 b κ N t D u hκ h_loc_7838 hb cl a ha s1 s2 ad s hs exists_alg_equiv_of_fixed_values α hα st => ?_⟩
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
  have inv_height_bound_iff_mul_mem : lie_germ_condition (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) κ (eq_zero_of_pairing_vanishes 𝔞) := ⟨fun _ h => h.2, fun T h k =>
    ⟨mem_complexification_iff.2 fun l => mem_normalizer_iff_commutator.2 fun A hA => ⟨mem_normalizer_iff_commutator.1 (mem_complexification_iff.1 (mollify_support_and_fderiv T h k).1 l) A hA.1, ((F.analytic_parametrization_neg_i (h true)).scaled_det_eq_of_mem_span l).exists_integral_commutator_expansion hA.2⟩,
      mem_complexification_iff.2 fun l => ⟨mem_complexification_iff.1 (mollify_support_and_fderiv T h k).2 l, by
        simpa using ((F.analytic_parametrization_neg_i (h true)).fg_adjoin_and_is_transcendence_basis ((F.analytic_parametrization_neg_i (h false)).period_map_absolute_value_bound hκ)).scaled_det_eq_of_mem_span l⟩⟩⟩
  have hα' := fun j => admissible_inv (hα j)
  refine ⟨F.congruence_pair_condition hα' m ⟨_, N, le_rfl, ad s hs, s1, fun T₀ h₀ T₂ h₂ k => F.lie_lift_subset_witt_lift (m true) u ⟨h₂, ?_⟩⟩, ?_⟩
  · have shifted_commutator_sandwich_eq_zero := (mollify_support_and_fderiv (fun j => cond j T₂ T₀) (by rintro (_ | _); exacts [h₀.1, h₂]) k).2
    have mul_106 := (period_action_mem_iff ((F.linear_independence_eq g r _ (F.exists_coordinate_slice_degree_lt_three hκ)).2.1 𝔲) _).1 h₀.2
    convert add_mem (linear_map_mem_of_span le (sub_mem shifted_commutator_sandwich_eq_zero (mollify_support_and_fderiv s m (ad s hs)).2))
      (linear_map_mem_of_span ((le_sup_right : bounded_doubled_coordinates g 𝔲 ≤ witt_lie_lift 𝔲 _).trans (F.witt_splitting_of_transform (m true) u)) mul_106) using 1
    simp only [period_action_sub, cond_true, cond_false]; abel
  · obtain ⟨𝔫, c⟩ := exists_rational_local_matrix_data (α true)⁻¹ (quadratic_forms_eq_sum_embeddings (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) κ)
    have p0 : ∀ A ∈ quadratic_forms_eq_sum_embeddings (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) κ, ArithmeticAnalyticParametrization 0 A := fun A h => (h _ inv_height_bound_iff_mul_mem).2
    have n1 : is_admissible_matrix.lie_subspace_compatible (quadratic_forms_eq_sum_embeddings (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) κ) (s true) := (F.lie_compatible_iff_le_normalizer (m true) fun A h => theta_elimination_iff.2 ⟨0, p0 A h⟩).2
      (F.transform_subobject_le_lie (m true) (mem_complexification_iff.2 fun l => mem_normalizer_iff_commutator.2 fun A hA 𝔩 h =>
        mem_normalizer_iff_commutator.1 (mem_complexification_iff.1 (h.2 s m (ad s hs)).1 l) A (hA 𝔩 h)))
    have mk := F.arithmetic_action_invariant_transform (m false) hκ
    refine ⟨𝔫, ((F.trdeg_of_independent_coordinate_polynomials (hα' true) c).2 _).1 n1, fun A hA j => ?_,
      (F.trdeg_of_independent_coordinate_polynomials (hα' true) c).1 B (vanishing_bound_le_of_approx (log_height_le_of_size_bound _) (hB ⟨(_, κ), ⟨s2, h_loc_7838⟩, rfl⟩)), fun T hT => ?_,
      _, inv_mem st, _, (F.analytic_sequence_map (hα' true) c (m true) mk.1).1 ⟨mk.1, ?_⟩, ?_⟩
    · have := (p0 _ ((intertwine_conj_iff (conjugation_eq_of_commute c) A).1 hA)).period_map_absolute_value_bound (hα' true)
      rw [period_action_inv_cancel] at this
      rw [transform_eq_iff_restriction_eq.2 this.2 j, zero_smul]
    · obtain ⟨T, h, rfl⟩ := F.surjective_aeval_of_presentation_equiv (hα' true) hT.1
      exact (F.analytic_sequence_map (hα' true) (F.witt_lift_action_compatible (m true) (hα' true)) (m true) h).1 (F.lie_lift_subset_witt_lift (m true) u
        ⟨h, linear_map_mem_of_span (fun A hA => le (hA _ inv_height_bound_iff_mul_mem).1) ((F.analytic_sequence_map (hα' true) c (m true) h).2 hT).2⟩)
    · rw [mk.2, ← neg_sub]
      exact neg_mem (mem_complexification_iff.2 fun l 𝔩 h => mem_complexification_iff.1 (h.2 s m (ad s hs)).2 l)
    · rw [← F.arithmetic_action_mul_of_compatible (m false) (hα' true) hκ, ← F.arithmetic_action_mul_of_compatible (m false)
        (admissible_inv (germ_condition_mul (germ_condition_mul (hα' true) hκ) (hα false))) (germ_condition_mul (hα' true) hκ)]
      exact congrArg (fun x : GermExpressionBound (g + r) => arithmeticAction_1 x.1 (s false)) (by group)

end is_admissible_matrix.galois_equivariant_correspondence_growth.G
