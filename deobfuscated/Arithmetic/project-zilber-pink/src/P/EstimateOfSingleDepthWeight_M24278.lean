import P.FinrankLeSumLocalContributions_M40600
import P.AdMulResidueEqZero_M41786
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.MatrixTopology
open Matrix Filter Topology finite_scale_index.L NormedSpace
variable {D : IsHypersurfacePresentation} {x y : complex_coordinate_condition D.n ℝ} {r : ℝ}
theorem continuous_local_contribution (x : complex_coordinate_condition D.n ℝ) : Continuous (finrank_le_sum_local_contributions D.L x) := (N.ContinuousMatrix.exp_ad_mul_vec.2 D).1.matrix_mulVec continuous_const
theorem number_field_condition_of_modular_bounds : Continuous (affine_map_intertwines (R := ℝ) D.L) := continuous_const.add (((N.ContinuousMatrix.matrix_relation_combine D).pow 2).const_smul (2 : ℝ))
theorem continuous_bilinear_form (x : complex_coordinate_condition D.n ℝ) : Continuous (generated_degree_bound_one D.L x) := (continuous_const.mul number_field_condition_of_modular_bounds).matrix_trace
theorem rational_matrix_of_mem_extension {g : transform_compatible D.n ℚ} (m : g ∈ extend_with_witnesses D) : rational_transform_condition_1 D g := by
  have k : ∀ {g : transform_compatible D.n ℚ}, g.rank = D.n ↔ IsUnit g := fun {g} => ⟨fun e => mulVec_surjective_iff_isUnit.1
    (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range g.mulVecLin)
      (e.trans (Module.finrank_fin_fun ℚ).symm))), fun u => (rank_of_isUnit g u).trans (Fintype.card_fin _)⟩
  induction m using Submonoid.closure_induction with
  | mem g m => exact m.elim fun _ m => m.elim fun _ m => m.1
  | one => exact ⟨⟨k.2 isUnit_one, rfl, fun x => by rw [one_mulVec, one_mul, mul_one], fun y hy =>
      ((congrArg (· *ᵥ y) trace_ratio_one).trans (one_mulVec y)).symm ▸ hy⟩, fun x _ => one_mulVec x⟩
  | mul a b _ _ p q => exact ⟨⟨k.2 ((k.1 p.1.1).mul (k.1 q.1.1)), rfl, SurjectiveParabolicLieEndomorphism.mul p.1.2.2.1 q.1.2.2.1, fun y hy =>
      ((congrArg (· *ᵥ y) (matrix_transform_mul_1 a b)).trans (mulVec_mulVec y _ _).symm).symm ▸ p.1.2.2.2 _ (q.1.2.2.2 y hy)⟩,
      fun x h => by rw [← mulVec_mulVec, q.2 x h, p.2 x h]⟩
def analytic_continuity_criterion : Prop := ∀ (D : IsHypersurfacePresentation) y, D.complex_matrix_function_condition y → exp (ad D.L ℝ (Real.pi • y)) ∈ closure (exists_positive_trace_ratio '' {a | rational_transform_condition_1 D a})
theorem matrix_condition_of_eq_one (e : analytic_polynomial_series_condition) : analytic_continuity_criterion := fun D y m => (e D y m).2.elim fun _ k =>
  closure_mono (Set.image_mono fun _ i => rational_matrix_of_mem_extension (k.1 i)) (k.2.2.2.1 _)
variable (h : x ∈ D.X)
include h
theorem mem_closure_rational_image (sp : analytic_continuity_criterion) : affine_map_intertwines D.L x ∈ closure (exists_positive_trace_ratio '' {a | rational_transform_condition_1 D a}) := closure_closure.le (map_mem_closure number_field_condition_of_modular_bounds
  ((polynomial_continuity_of_matrix_extension lie_norm_bound lie_matrix_norm_bound D).2.2 ⊤ x ⟨h, fun _ _ _ _ => trivial, mem_derivation_residue_set_top⟩) fun y m =>
    mulVec_injective (funext (exp_pi_ad_mul_vec (mem_homogeneous_system_1 m.2.1))) ▸ sp D y m.2)
theorem mem_of_block_diagonal_mem : y ∈ block_diagonal_adjoint D x r ↔ y ∈ D.X ∧ generated_degree_bound_one D.L x y < r := by
  rw [generated_degree_bound_one, ← nonsing_inv_mul_cancel_left _ (affine_map_intertwines D.L x * affine_map_intertwines D.L y) (fiber_matrix_pos_def (mem_homogeneous_system_1 h)).det_pos.ne'.isUnit, eventually_bounded_family_relation_of_mem_adjoin (mem_homogeneous_system_1 h)]
  rfl
theorem cont_diff_and_polynomial_of_linear_generators (hy : y ∈ D.X) : ∃ Y, subset_polynomial D.L x Y ∧ y = finrank_le_sum_local_contributions D.L x Y := by
  obtain ⟨b, q, rfl⟩ := (map_mem_valuation_subring_iff (mem_homogeneous_system_1 h)).1.le (orbit_eq_of_mem h ▸ hy)
  exact (exists_normalized_orbit_representative (mem_homogeneous_system_1 h) q).imp fun _ k => ⟨k.1, k.2.1⟩
theorem is_compact_sublevel_1 (r : ℝ) : IsCompact {Y | subset_polynomial D.L x Y ∧ generated_degree_bound_one D.L x (finrank_le_sum_local_contributions D.L x Y) ≤ r} :=
  exists_finite_valuation_cover_2 (fiber_matrix_pos_def (mem_homogeneous_system_1 h)) (r - D.n) ((isClosed_eq (by fun_prop) continuous_neg).inter
    (isClosed_le ((continuous_bilinear_form x).comp (continuous_local_contribution x)) continuous_const)) fun _ m => le_sub_iff_add_le'.2 ((low (mem_homogeneous_system_1 h) m.1).trans m.2)
theorem is_compact_sublevel (r : ℝ) : IsCompact {y ∈ D.X | generated_degree_bound_one D.L x y ≤ r} := by
  convert (is_compact_sublevel_1 h r).image (continuous_local_contribution x) using 1
  refine Set.ext fun y => ⟨fun m => ?_, ?_⟩
  · obtain ⟨Y, p, rfl⟩ := cont_diff_and_polynomial_of_linear_generators h m.1
    exact ⟨Y, ⟨p, m.2⟩, rfl⟩
  · rintro ⟨Y, m, rfl⟩
    exact ⟨exp_ad_mem Y h, m.2⟩
theorem estimate_of_single_depth_weight {S : Set (complex_coordinate_condition D.n ℝ)} (a : S ⊆ D.X) (b : x ∈ S)
    (c : ∀ Y, subset_polynomial D.L x Y → finrank_le_sum_local_contributions D.L x Y ∈ S → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → finrank_le_sum_local_contributions D.L x (t • Y) ∈ S) : ContractibleSpace S := by
  have h0 := mem_homogeneous_system_1 h
  have c1 : Continuous fun Y : D.pp x => finrank_le_sum_local_contributions D.L x Y := (continuous_local_contribution x).comp continuous_subtype_val
  have e : IsClosedEmbedding fun Y : D.pp x => finrank_le_sum_local_contributions D.L x Y := .of_continuous_injective_isClosedMap c1
    (fun Y Y' e => Subtype.ext (inj h0 ((mem_fiber_iff h0).1 Y.2) ((mem_fiber_iff h0).1 Y'.2) e))
    (isProperMap_iff_isCompact_preimage.2 ⟨c1, fun K hK => by
      obtain ⟨r, hr⟩ := (hK.image (continuous_bilinear_form x)).bddAbove
      exact ((D.pp x).closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
        (is_compact_sublevel_1 h r)).of_isClosed_subset (hK.isClosed.preimage c1) fun Y m => ⟨(mem_fiber_iff h0).1 Y.2, hr ⟨_, m, rfl⟩⟩⟩).isClosedMap
  have := (starConvex_zero_iff.2 fun Y m t t0 t1 => c _ ((mem_fiber_iff h0).1 Y.2) m t t0 t1 :
    StarConvex ℝ 0 ((fun Y : D.pp x => finrank_le_sum_local_contributions D.L x Y) ⁻¹' S)).contractibleSpace ⟨0, show finrank_le_sum_local_contributions D.L x 0 ∈ S from domain_iff_le_exponent.symm ▸ b⟩
  exact (e.isEmbedding.homeomorphOfSubsetRange fun y m => (cont_diff_and_polynomial_of_linear_generators h (a m)).elim fun Y k =>
    ⟨⟨Y, (mem_fiber_iff h0).2 k.1⟩, k.2.symm⟩).symm.contractibleSpace
theorem den (sp : analytic_continuity_criterion) (hy : y ∈ D.X) : y ∈ closure ((fun a => exists_positive_trace_ratio a *ᵥ x) '' {a | rational_transform_condition_1 D a}) := by
  obtain ⟨Y, p, rfl⟩ := cont_diff_and_polynomial_of_linear_generators h hy
  have q := (smul_mem_of_ne_zero p 2⁻¹).ex (mem_homogeneous_system_1 h)
  have := map_mem_closure (f := (· *ᵥ x)) (t := (fun a => exists_positive_trace_ratio a *ᵥ x) '' {a | rational_transform_condition_1 D a}) (by fun_prop)
    (mem_closure_rational_image (exp_ad_mem ((2⁻¹ : ℝ) • Y) h) sp) (by
      rintro _ ⟨a, m, rfl⟩
      exact ⟨a, m, rfl⟩)
  beta_reduce at this
  rwa [q.1.affine_map_intertwines (exp_neg_mul_exp _), mul_assoc, ← q.2.1, ← mul_assoc, ← mulVec_mulVec, affine_matrix_mul_vec_self,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← ad_add_3, ← add_smul, show (2⁻¹ + 2⁻¹ : ℝ) = 1 by norm_num,
    one_smul] at this
theorem contractible_block_domain (l : D.n < r) : ContractibleSpace (block_diagonal_adjoint D x r) :=
  have k := (bilinear_form_self_eq_dimension (mem_homogeneous_system_1 h)).trans_lt l
  estimate_of_single_depth_weight h (fun _ m => m.1) ((mem_of_block_diagonal_mem h).2 ⟨h, k⟩) fun _ p m _ t0 t1 =>
    (mem_of_block_diagonal_mem h).2 ⟨exp_ad_mem _ h, conv (mem_homogeneous_system_1 h) p (mem_homogeneous_system_1 h) k ((mem_of_block_diagonal_mem h).1 m).2 t0 t1⟩
omit h
theorem exists_ball_differentiable_scaled_chart (sp : analytic_continuity_criterion) : adjoint_dilate_cover := fun D c h => by
  have h0 := mem_homogeneous_system_1 h
  refine ⟨fun r l => contractible_block_domain h (by exact_mod_cast l),
    estimate_of_single_depth_weight h le_rfl h fun Y _ _ _ _ _ => exp_ad_mem _ h, fun c' h' r => isPreconnected_of_forall_pair fun x m y m' => ?_,
    fun U hU => ?_⟩
  · obtain ⟨Y, p, rfl⟩ := cont_diff_and_polynomial_of_linear_generators m.1.1 m'.1.1
    have k : ∀ {c}, c ∈ D.X → x ∈ block_diagonal_adjoint D c r → finrank_le_sum_local_contributions D.L x Y ∈ block_diagonal_adjoint D c r → ∀ t ∈ Set.Icc (0 : ℝ) 1, finrank_le_sum_local_contributions D.L x (t • Y) ∈ block_diagonal_adjoint D c r :=
      fun h a b t i => (mem_of_block_diagonal_mem h).2 ⟨exp_ad_mem _ a.1, conv (mem_homogeneous_system_1 a.1) p (mem_homogeneous_system_1 h) ((mem_of_block_diagonal_mem h).1 a).2 ((mem_of_block_diagonal_mem h).1 b).2 i.1 i.2⟩
    exact ⟨(fun t : ℝ => finrank_le_sum_local_contributions D.L x (t • Y)) '' Set.Icc 0 1, Set.image_subset_iff.2 fun t i => ⟨k h m.1 m'.1 t i, k h' m.2 m'.2 t i⟩,
      ⟨0, Set.left_mem_Icc.2 zero_le_one, (congrArg _ (zero_smul _ _)).trans domain_iff_le_exponent⟩,
      ⟨1, Set.right_mem_Icc.2 zero_le_one, congrArg _ (one_smul _ _)⟩,
      isPreconnected_Icc.image _ ((continuous_local_contribution x).comp (by fun_prop)).continuousOn⟩
  obtain ⟨r₀, analytic_at_of_local_condition, sub⟩ : ∃ r₀ : ℝ, D.n < r₀ ∧ block_diagonal_adjoint D c r₀ ⊆ U := by
    obtain ⟨V, o, m, sub⟩ := mem_nhdsWithin.1 hU
    obtain ⟨r, l, k⟩ := ((is_compact_sublevel h (D.n + 1)).diff o).exists_forall_le' (continuous_bilinear_form c).continuousOn (a := D.n) fun y i => by
      obtain ⟨Y, p, rfl⟩ := cont_diff_and_polynomial_of_linear_generators h i.1.1
      exact (lt_add_of_pos_right _ ((fiber_matrix_pos_def h0).dotProduct_mulVec_pos fun e => i.2 (by rwa [e, domain_iff_le_exponent]))).trans_le (low h0 p)
    refine ⟨min r (D.n + 1), lt_min l (lt_add_one _), fun y i => sub ⟨by_contra fun j => ?_, i.1⟩⟩
    have := lt_min_iff.1 ((mem_of_block_diagonal_mem h).1 i).2
    exact this.1.not_ge (k y ⟨⟨i.1, this.2.le⟩, j⟩)
  obtain ⟨r₁, l1, exists_square_decomposition_of_quartic⟩ := exists_between analytic_at_of_local_condition
  obtain ⟨l, exi_119, exists_affine_fourth_power_repr⟩ : ∃ l : ℝ, l ^ 2 * D.n < r₁ ∧ 1 < l :=
    ((((by fun_prop : Continuous fun l : ℝ => l ^ 2 * D.n).tendsto' 1 D.n (by simp)).eventually_lt_const l1).filter_mono
      nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := Set.Ioi 1))).exists
  have cartier_operator_of_perfect_field : Continuous (finite_type_of_open_fiber_point D.L) := (continuous_const.mul number_field_condition_of_modular_bounds).neg
  have k : ∀ x ∈ {y ∈ D.X | generated_degree_bound_one D.L c y ≤ r₁}, ∃ a, (rational_transform_condition_1 D a ∧ exists_positive_trace_ratio a *ᵥ c ∈ block_diagonal_adjoint D c r₀) ∧
      ∀ᶠ z in 𝓝 x, z ∈ D.X → (l • finite_type_of_open_fiber_point D.L z - finite_type_of_open_fiber_point D.L (exists_positive_trace_ratio a *ᵥ c)).PosDef := fun x m => by
    have he : ∀ {z w}, z ∈ D.X → w ∈ D.X → (l • finite_type_of_open_fiber_point D.L z - finite_type_of_open_fiber_point D.L w).IsHermitian := fun a b =>
      ((fiber_matrix_pos_def (mem_homogeneous_system_1 a)).smul (zero_lt_one.trans exists_affine_fourth_power_repr)).1.sub (fiber_matrix_pos_def (mem_homogeneous_system_1 b)).1
    obtain ⟨_, ⟨a, q, rfl⟩, a1, a2⟩ := ((mem_closure_iff_frequently.1 (den h sp m.1)).and_eventually
      ((((continuous_bilinear_form c).tendsto x).eventually_lt_const (m.2.trans_lt exists_square_decomposition_of_quartic)).and (eventually_pos_def_of_hermitian_1 (M := fun w => l • finite_type_of_open_fiber_point D.L x - finite_type_of_open_fiber_point D.L w)
        (continuous_const.sub cartier_operator_of_perfect_field) (by
          convert (fiber_matrix_pos_def (mem_homogeneous_system_1 m.1)).smul (sub_pos.2 exists_affine_fourth_power_repr) using 1
          rw [sub_smul, one_smul])))).exists
    have a3 := q.1.2.2.2 c h
    exact ⟨a, ⟨q, (mem_of_block_diagonal_mem h).2 ⟨a3, a1⟩⟩, (eventually_pos_def_of_hermitian_1 (M := fun z => l • finite_type_of_open_fiber_point D.L z - finite_type_of_open_fiber_point D.L (exists_positive_trace_ratio a *ᵥ c))
      ((cartier_operator_of_perfect_field.const_smul l).sub continuous_const) (a2 (he m.1 a3))).mono fun z i j => i (he j a3)⟩
  choose! a a1 a2 using k
  obtain ⟨t, t1, t2⟩ := (is_compact_sublevel h r₁).elim_nhds_subcover _ a2
  refine ⟨r₀, l, analytic_at_of_local_condition, exists_affine_fourth_power_repr, sub, insert 1 (a '' t), (t.finite_toSet.image _).insert _, Set.mem_insert _ _, ?_, fun r hr y m => ?_⟩
  · rintro _ (rfl | ⟨x, m, rfl⟩)
    exacts [⟨rational_matrix_of_mem_extension (one_mem _), by rw [trace_ratio_one, one_mulVec]; exact (mem_of_block_diagonal_mem h).2 ⟨h, (bilinear_form_self_eq_dimension h0).trans_lt analytic_at_of_local_condition⟩⟩, a1 x (t1 x m)]
  obtain ⟨hy, m⟩ := (mem_of_block_diagonal_mem h).1 m
  rcases lt_or_ge (generated_degree_bound_one D.L c y) r with i | i
  · exact Set.mem_biUnion (Set.mem_insert _ _) ⟨y, (mem_of_block_diagonal_mem h).2 ⟨hy, i⟩, by rw [trace_ratio_one, one_mulVec]⟩
  obtain ⟨z, hz, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ : ∃ z ∈ D.X, generated_degree_bound_one D.L c z = r₁ ∧ r₁ * generated_degree_bound_one D.L z y ≤ D.n * generated_degree_bound_one D.L c y := by
    obtain ⟨Y, p, rfl⟩ := cont_diff_and_polynomial_of_linear_generators h hy
    obtain ⟨s, j, e⟩ := intermediate_value_Icc zero_le_one (f := fun s : ℝ => generated_degree_bound_one D.L c (finrank_le_sum_local_contributions D.L c (s • Y)))
      ((continuous_bilinear_form c).comp ((continuous_local_contribution c).comp (by fun_prop))).continuousOn (show r₁ ∈ _ by
        simp only [zero_smul, one_smul, domain_iff_le_exponent, bilinear_form_self_eq_dimension h0]
        exact ⟨l1.le, by linarith⟩)
    exact ⟨_, exp_ad_mem _ h, e, e ▸ generated_product_le h0 p j.1 j.2⟩
  obtain ⟨x, j, e⟩ := Set.mem_iUnion₂.1 (t2 ⟨hz, map_zeta_ratio_inv_action.le⟩)
  have q := (a1 x (t1 x j)).1.1
  obtain ⟨w, hw, rfl⟩ := (bijective_mul_vec_and_image_cover q).2 hy
  refine Set.mem_biUnion (Set.mem_insert_of_mem _ ⟨x, j, rfl⟩) ⟨w, (mem_of_block_diagonal_mem h).2 ⟨hw, ?_⟩, rfl⟩
  obtain ⟨g, u⟩ := (mulVec_injective_iff_isUnit.1 (bijective_mul_vec_and_image_cover q).1.1).exists_right_inv
  have h1 := height_bound_of_valuation_bounds (fiber_matrix_pos_def (mem_homogeneous_system_1 hy)) (T := l • (affine_map_intertwines D.L (exists_positive_trace_ratio (a x) *ᵥ w) * affine_map_intertwines D.L z) -
    affine_map_intertwines D.L (exists_positive_trace_ratio (a x) *ᵥ w) * affine_map_intertwines D.L (exists_positive_trace_ratio (a x) *ᵥ c)) (by
      rw [mul_sub, mul_smul_comm, eventually_bounded_family_relation_of_mem_adjoin (mem_homogeneous_system_1 hy), eventually_bounded_family_relation_of_mem_adjoin (mem_homogeneous_system_1 hy)]
      exact (e hz).posSemidef)
  have h2 : (affine_map_intertwines D.L (exists_positive_trace_ratio (a x) *ᵥ w) * affine_map_intertwines D.L (exists_positive_trace_ratio (a x) *ᵥ c)).trace = generated_degree_bound_one D.L c w := by
    rw [SurjectiveParabolicLieEndomorphism.affine_map_intertwines (hom_intertwines_ad q.2.2) u, SurjectiveParabolicLieEndomorphism.affine_map_intertwines (hom_intertwines_ad q.2.2) u, mul_assoc, ← mul_assoc g, ← mul_assoc g, mul_eq_one_comm.1 u,
      one_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 u, one_mul, trace_mul_comm, generated_degree_bound_one]
  rw [trace_sub, trace_smul, h2, trace_mul_comm, smul_eq_mul, ← generated_degree_bound_one, sub_nonneg] at h1
  have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
  have count_le_succ_height_mul_pi := zero_le_one.trans exists_affine_fourth_power_repr.le
  refine lt_of_mul_lt_mul_left (a := r₁) ?_ (n0.trans l1.le)
  linarith [mul_le_mul_of_nonneg_left h1 (n0.trans l1.le), mul_le_mul_of_nonneg_left determinant_product_equations_of_fintype count_le_succ_height_mul_pi,
    mul_le_mul_of_nonneg_left m.le (mul_nonneg count_le_succ_height_mul_pi n0), mul_lt_mul_of_pos_right exi_119 (n0.trans_lt (analytic_at_of_local_condition.trans_le hr))]
end finite_scale_index.analytic_matrix_data.MatrixTopology
