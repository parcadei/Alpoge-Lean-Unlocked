import P.TrdegOfIndependentCoordinatePolynomial_M96930
import P.EventuallyAndOfFieldExtensions_M32523
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data HasComplexityBound ArithmeticHypotheses SplitLieQuotient Inv_100 GeneratedSublattice Eqv conjugate_germ_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition.G

theorem box_divisibility_of_separation (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (determinant_bounds_of_local_subgroups : finite_place_chordal_distance_properties.valuation_normalization_condition) (matrix_submodule_bound_combined : weighted_degree_sequence_condition.finite_variable_elimination_condition) (exists_support_pairing : weighted_degree_sequence_condition.differentiability_condition_2) (mv_polynomial_differential_property : weighted_degree_sequence_condition.differential_reduction_polynomial_criterion) : exists_dvd_of_box_dimension := by
  intro g r
  obtain ⟨κ, hκ⟩ := determinant_bounds_of_local_subgroups g 1 one_pos
  obtain ⟨C, hC, hT⟩ := matrix_submodule_bound_combined g
  obtain ⟨cF, hF⟩ := exists_support_pairing g
  obtain ⟨c₂, h₂⟩ := mv_polynomial_differential_property g
  obtain ⟨e, he⟩ := exists_pow_bound C (2 * κ + 4)
  refine ⟨(e + 1) * (2 * cF + 1 + c₂), ?_⟩
  intro Γ _ ρ π 𝒯 A B ε N 𝔥 𝔮 T₀ F hA hB hN hS commuting_matrix_polynomial_relation hq h0 hm hb hact exists_computable_phase_bound hε eval2_smul_of_is_homogeneous
  have exists_spanning_field_generators : ∀ τ, SiegelGeometry.SmallRangeSequence 𝔥 τ → SiegelGeometry.lie_subspace_compatible 𝔥 τ := fun τ h => ((polynomial_matrix_data_5 g τ).2.1 𝔥 h).1
  have a0 := hq _ h0
  obtain ⟨N', hD, hN'⟩ := (hκ 𝔥 _ (exists_spanning_field_generators _ a0)).2 N (by positivity) fun x hx => Submodule.span_mono (by
    rintro y ⟨h1, z, h2, h3⟩
    exact ⟨h1, z, h3.symm, fun i j => by exact_mod_cast h2 i j⟩) (commuting_matrix_polynomial_relation hx)
  obtain ⟨v, wed_100⟩ := ((count_le_succ_height_mul_pi g 𝔥 _ (exists_spanning_field_generators _ a0)).2.2.2.1 N').1 hD
  have x1 : B ≤ B ^ (e + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have def_100 : has_normalized_inverse_data (B ^ (e + 1)) v := by
    refine normalized_inverse_mono ((hT 𝔥 _ N' v (exists_spanning_field_generators _ a0) wed_100).2.2.1 B (by linarith) hb.2.2.1)
      (le_trans ?_ ((he B hB).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))))
    have : (N' : ℝ) ≤ B ^ (2 * κ) := by
      rw [pow_mul]; exact hN'.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) κ)
    rw [pow_add, ← mul_assoc]
    gcongr
  rw [pow_mul] at eval2_smul_of_is_homogeneous
  generalize B ^ (e + 1) = X at x1 def_100 eval2_smul_of_is_homogeneous
  have hX : 2 ≤ X := hB.trans x1
  obtain ⟨Φ, hΦ, h_loc_13548⟩ := hF (weighted_degree_sequence_condition.etale_solution_span_pow v)
  have hw : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, holds_for_admissible_forms.scalar_tower_polynomial_comparison (local_component_lifting T) ∈ weight_submonoid g ∧ lift_paired_indices (holds_for_admissible_forms.scalar_tower_polynomial_comparison (local_component_lifting T)) = complex_of_rooted_direction_system (local_component_lifting T) := fun T hT => by
    have e1 := (deriv_eq_sub_base_value g).1 (local_component_lifting T) hT.2
    exact ⟨by change sym _ ∈ exi_130 g; rw [e1]; exact hT.2, congrArg complex_of_rooted_direction_system e1⟩
  have key := h₂ Γ (fun _ => π) 𝒯 A X (X ^ cF * (X ^ cF * X * ε)) v F hA hX
    (fun γ hγ => ⟨normalized_inverse_mono (hS γ hγ).1 x1, normalized_inverse_mono (hS γ hγ).2 x1⟩) def_100 _ hm (normalized_inverse_mono hb.2.2.1 x1)
    (hT 𝔥 _ N' v (exists_spanning_field_generators _ a0) wed_100).1 (le_trans (le_of_eq (by ring)) eval2_smul_of_is_homogeneous) fun γ ⟨L, tez_100, twm_100⟩ => by
      obtain ⟨evr_100, blm_100⟩ := exists_computable_phase_bound γ ⟨L, tez_100.trans (by nlinarith), twm_100⟩
      rw [← hact, ← (hw _ evr_100.1).2]
      refine ((h_loc_13548 _ (hw _ evr_100.1).1).2 X _ hX (by rw [(hw _ evr_100.1).2]; exact normalized_inverse_mono evr_100.2.2.1 x1)).2 fun p q => ?_
      refine blm_100 (fun T => Φ (holds_for_admissible_forms.scalar_tower_polynomial_comparison (local_component_lifting T)) p q) _
        (fun T hT => (hΦ p q).comp (differentiable_pi.2 fun a => hT _ _))
        (fun T hT => ((h_loc_13548 _ (hw _ hT.1).1).2 X X hX (by rw [(hw _ hT.1).2]; exact normalized_inverse_mono hT.2.2.1 x1)).1
          (normalized_inverse_cast_iff.2 def_100) p q) fun T h => ?_
      rw [(h_loc_13548 _ (hw _ h.1).1).1 (by rw [(hw _ h.1).2]; exact (hT 𝔥 _ N' v (exists_spanning_field_generators _ (hq T h)) wed_100).1)]
      rfl
  intro τ hτ
  obtain ⟨-, -, d1, d2, -⟩ := (polynomial_matrix_data_5 g _).2.1 𝔥 a0
  exact (d2 _).1 ((d1 _).2 ⟨F.mem τ hτ false, a0.2.1,
    ((exists_affine_fourth_power_repr g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N' v (exists_spanning_field_generators _ a0) wed_100).2.2.2.1 _ (key τ hτ))⟩)

theorem lie_target_unique {G : ℕ} (γ : GermExpressionBound G) {𝔩 h_arg_6425 : Lie G} (h : SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_6425) (hle : h_arg_6425 ≤ 𝔩) : h_arg_6425 = 𝔩 := by
  have e : ∀ A : upper_half_plane_relation G ℚ, period_relation_action ℚ γ A = exists_derivation_over_algebraic_extension γ.1 * A * (exists_derivation_over_algebraic_extension γ.1)⁻¹ := fun A => by rw [← inverse_matrix_mul_self]; rfl
  let φ : 𝔩.toSubmodule →ₗ[ℚ] 𝔩.toSubmodule :=
    { toFun := fun A => ⟨exists_derivation_over_algebraic_extension γ.1 * A.1 * (exists_derivation_over_algebraic_extension γ.1)⁻¹, hle ((h A.1).1 A.2)⟩
      map_add' := fun A B => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c A => Subtype.ext (by simp) }
  have hi : Function.Injective φ := fun A B hAB => Subtype.ext (by
    rw [← period_action_inv γ A.1, ← period_action_inv γ B.1, e A.1, e B.1]
    exact congrArg (fun x : 𝔩.toSubmodule => period_relation_action ℚ γ⁻¹ x.1) hAB)
  refine le_antisymm hle fun A hA => ?_
  obtain ⟨B, hB⟩ := LinearMap.injective_iff_surjective.1 hi ⟨A, hA⟩
  have : exists_derivation_over_algebraic_extension γ.1 * B.1 * (exists_derivation_over_algebraic_extension γ.1)⁻¹ = A := congrArg Subtype.val hB
  exact this ▸ (h B.1).1 B.2

theorem finite_type_of_linear_independence (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (dot_product_singleton_words : matrix_translation_half_bound) (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) (differential_bound_of_generators : normalizer_and_conjugation_compatibility) : finite_index_family_15 := by
  intro g r c₀ Γ _ ρ π 𝒯 A a lam Y D T hT h P hP
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := differential_bound_of_generators g r T (D.mem hT)
  have hb : ∀ S ∈ (⊥ : Sub r), S.IsSymm := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
  have h1 : ∀ γ ∈ A, ∀ x ∈ arithmetic_lie_lift ⊥ T, period_relation_action ℚ (ρ γ) x ∈ arithmetic_lie_lift ⊥ T := fun γ hγ x hx => by
    have a1 := (((core_condition_22 g r).2.2 T (D.mem hT)).2.2.2.2.2 ⊥ hb).1
    have a2 := a1.mem_auxiliary_sequence_of_small_range.1 (power_growth_estimate_of_le_pow (n1.mem_auxiliary_sequence_of_small_range.2 (h γ hγ)))
    have a3 := (linear_independence_eq g r _ ((dot_product_singleton_words g r).2.2.1 _ (D.admissible_on_group γ).1).1).2.2.1 ⊥ T (D.mem hT)
    rw [← (exists_square_decomposition_of_quartic (g + r)).1] at a3
    have le_one_sub_inv_mul := lie_target_unique _ a3 (sup_le (((core_condition_22 g r).2.2 _ a2.1).2.1 _ a2.2.2) le_sup_right)
    have iterate_two_pow_le_ack := (eight_mul_sq_le_add_three_cube _ (D.admissible_on_group γ).1 x).1 hx
    rw [arithmetic_lie_lift, le_one_sub_inv_mul, ← inverse_matrix_mul_self] at iterate_two_pow_le_ack
    exact iterate_two_pow_le_ack
  have h2 : ∀ γ, ∀ x ∈ arithmetic_lie_lift ⊥ T, period_relation_action ℚ (ρ γ) x ∈ arithmetic_lie_lift ⊥ T := fun γ => by
    have : γ ∈ Submonoid.closure A := D.gen ▸ Submonoid.mem_top γ
    induction this using Submonoid.closure_induction with
    | mem γ hγ => exact h1 γ hγ
    | one => intro x hx; rwa [map_one, one_action_apply_2]
    | mul γ δ _ _ a b => intro x hx; rw [map_mul, period_action_map_mul]; exact a _ (b x hx)
  obtain ⟨p1, -, -, p2, -⟩ := (core_condition_22 g r).2.2 P (D.mem hP)
  refine p1.up (fun x hx => polynomial_bound_by_sixth_power x (p1.2.1 x hx) ((p2 _ n1.2.1).1 ⟨D.mem hP, n1.2.1, fun y hy => ?_⟩ hx)) n1.2.1
  have a1 : _ ∈ exists_uniform_bound_of_small_sq_integral (arithmetic_lie_lift ⊥ T) := D.mon (arithmetic_lie_lift ⊥ T).toSubmodule (fun x hx => ⟨n1.2.1 x hx, fun γ => h2 γ x hx⟩) P hP T hT y hy
  have a2 := ((((core_condition_22 g r).2.2 T (D.mem hT)).2.2.1 _ n1).1).2.2 y hy
  convert add_mem a1 a2 using 1
  noncomm_ring

end is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
