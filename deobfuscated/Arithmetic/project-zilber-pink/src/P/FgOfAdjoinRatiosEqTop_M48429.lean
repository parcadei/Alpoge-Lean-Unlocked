import P.CompatibleLevelOperators_M65533
import P.FinrankLeSumLocalContributions_M40600
import P.LocalOrbitComparison_M26824
import P.OneMatrixAction_M12715

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.ResidueContinuity
open Matrix Filter Topology finite_scale_index.L
variable {D : IsHypersurfacePresentation}

theorem exists_polynomial_relation_of_periodic (s1 : SiegelGeometry.coordinate_degree_condition) (mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.TypeARootRelations) (det_102 : SiegelGeometry.obs_100) (P P' : matrix_transformation_group D.n) {c : ℝ} (c0 : 0 < c) :
    {γ | real_matrix_condition D.L D.y₀ γ ∧ ∃ y, D.CompatibleValuationFamily P c y ∧ D.CompatibleValuationFamily P' c (arithmeticAction_1 γ y)}.Finite := by
  obtain ⟨C, hC⟩ := det_102 (Fin D.n ⊕ Fin D.n) c c0
  obtain ⟨c', -, pd⟩ := s1 (Fin D.n ⊕ Fin D.n) c c0
  refine ((local_approximation_bound.estimate_add_pairing_le (C * (D.n + D.n + 1 : ℕ))).preimage (f := fun γ : matrix_transformation_group D.n => (P'⁻¹ * γ * P).1)
    (Units.val_injective.comp ((mul_left_injective P).comp (mul_right_injective P'⁻¹))).injOn).subset ?_
  rintro γ ⟨a, y, ⟨-, χ, w⟩, -, χ', w'⟩ i j
  have e : (exists_congruent_lift_of_small_coordinates ℝ (P'⁻¹ * γ * P))ᵀ * ((exists_congruent_lift_of_small_coordinates ℝ P')ᵀ * D.exists_exponential_summability (arithmeticAction_1 γ y) * exists_congruent_lift_of_small_coordinates ℝ P') * exists_congruent_lift_of_small_coordinates ℝ (P'⁻¹ * γ * P) =
      (exists_congruent_lift_of_small_coordinates ℝ P)ᵀ * D.exists_exponential_summability y * exists_congruent_lift_of_small_coordinates ℝ P := by
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, ← lift_mul_eq_lift_add, mul_assoc P'⁻¹, mul_inv_cancel_left, lift_mul_eq_lift_add, transpose_mul,
      show D.exists_exponential_summability (arithmeticAction_1 γ y) = -(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L (exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ y)) from rfl, SurjectiveParabolicLieEndomorphism.affine_map_intertwines (mul_ad_eq_ad_mul a) (lift_mul_inv_and_inv_mul γ).1,
      show D.exists_exponential_summability y = -(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L y) from rfl]
    linear_combination (norm := noncomm_ring) -((exists_congruent_lift_of_small_coordinates ℝ P)ᵀ * transpose_mul_form_mul_eq_1 (R := ℝ) a * affine_map_intertwines D.L y * exists_congruent_lift_of_small_coordinates ℝ P) -
      (exists_congruent_lift_of_small_coordinates ℝ P)ᵀ * (exists_congruent_lift_of_small_coordinates ℝ γ)ᵀ * scaled_mul_mem_filtration D.L ℝ * exists_congruent_lift_of_small_coordinates ℝ γ * affine_map_intertwines D.L y * (lift_mul_inv_and_inv_mul (R := ℝ) γ).2 * exists_congruent_lift_of_small_coordinates ℝ P
  have W := ((mul_vec_eq_zero_of_det_ne_zero _ _ c _ _ c0 w).2 _ _ w').2
  have u := (pd _ _ W).1.det_pos.ne'.isUnit
  change |((P'⁻¹ * γ * P).1 i j : ℝ)| ≤ _
  generalize P'⁻¹ * γ * P = δ at e ⊢
  generalize (exists_congruent_lift_of_small_coordinates ℝ P)ᵀ * D.exists_exponential_summability y * exists_congruent_lift_of_small_coordinates ℝ P = Q at e W u
  generalize (exists_congruent_lift_of_small_coordinates ℝ P')ᵀ * D.exists_exponential_summability (arithmeticAction_1 γ y) * exists_congruent_lift_of_small_coordinates ℝ P' = Q' at e W u
  have ist_101 := (lift_mul_inv_and_inv_mul (R := ℝ) δ).1
  have z : SiegelGeometry.real_matrix_of_int (fromBlocks 0 δ⁻¹.1 δ.1 0) = fromBlocks 0 (exists_congruent_lift_of_small_coordinates ℝ δ⁻¹) (exists_congruent_lift_of_small_coordinates ℝ δ) 0 := by
    rw [SiegelGeometry.real_matrix_of_int, fromBlocks_map, Matrix.map_zero _ Int.cast_zero]
  have k : (SiegelGeometry.real_matrix_of_int (fromBlocks 0 δ⁻¹.1 δ.1 0))ᵀ * fromBlocks Q 0 0 Q' = fromBlocks Q 0 0 Q' * SiegelGeometry.real_matrix_of_int (fromBlocks 0 δ⁻¹.1 δ.1 0) := by
    rw [z, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
      show (exists_congruent_lift_of_small_coordinates ℝ δ)ᵀ * Q' = Q * exists_congruent_lift_of_small_coordinates ℝ δ⁻¹ by rw [← e, mul_assoc, ist_101, mul_one], show (exists_congruent_lift_of_small_coordinates ℝ δ⁻¹)ᵀ * Q = Q' * exists_congruent_lift_of_small_coordinates ℝ δ by
        rw [← e, ← mul_assoc, ← mul_assoc, ← transpose_mul, ist_101, transpose_one, one_mul]]
    simp
  refine hC _ _ _ {fromBlocks 0 δ⁻¹.1 δ.1 0} W (by positivity) ?_ _ rfl ?_ (.inr i) (.inl j)
  · rintro _ rfl
    rw [k, mul_assoc (fromBlocks Q 0 0 Q'), z, fromBlocks_multiply 0, ist_101, (lift_mul_inv_and_inv_mul δ).2]
    simp only [mul_zero, zero_mul, add_zero, zero_add, fromBlocks_one, mul_one, mul_nonsing_inv _ u, trace_one]
    simp
  · rw [mul_assoc, k, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.subset_span ⟨_, rfl, rfl⟩

theorem eventually_compatible_valuation_half {P : matrix_transformation_group D.n} {c : ℝ} (c0 : 0 < c) {y : complex_coordinate_condition D.n ℝ} (h : D.CompatibleValuationFamily P c y) : ∀ᶠ x in 𝓝 y, x ∈ D.X → D.CompatibleValuationFamily P (c / 2) x := by
  obtain ⟨-, χ, -, tez_100, twm_100, analytic_tensor_entry⟩ := h
  have cm : Continuous fun x => (exists_congruent_lift_of_small_coordinates ℝ P)ᵀ * D.exists_exponential_summability x * exists_congruent_lift_of_small_coordinates ℝ P := (continuous_const.mul (continuous_const.mul
    (continuous_const.add ((continuous_ad.pow 2).const_smul (2 : ℝ)))).neg).mul continuous_const
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (((cm.matrix_elem i j).abs.const_mul (c / 2)).tendsto y).eventually_le_const
    (u := χ i) (by linarith [tez_100 i, twm_100 i j]), (isCompact_sphere (0 : complex_coordinate_condition D.n ℝ) 1).eventually_forall_of_forall_eventually
    (x₀ := y) (P := fun x m => c / 2 * ∑ i, χ i * m i ^ 2 < m ⬝ᵥ ((exists_congruent_lift_of_small_coordinates ℝ P)ᵀ * D.exists_exponential_summability x * exists_congruent_lift_of_small_coordinates ℝ P) *ᵥ m) fun m s =>
      (isOpen_lt (by fun_prop) (continuous_snd.dotProduct ((cm.comp continuous_fst).matrix_mulVec continuous_snd))).mem_nhds
        (lt_of_lt_of_le (mul_lt_mul_of_pos_right (half_lt_self c0) ((Function.ne_iff.1 (Metric.ne_of_mem_sphere s one_ne_zero)).elim
          fun i z => Finset.sum_pos' (fun i _ => mul_nonneg (tez_100 i).le (sq_nonneg _))
            ⟨i, Finset.mem_univ i, mul_pos (tez_100 i) (sq_pos_of_ne_zero z)⟩)) (analytic_tensor_entry m))] with x a b m
  refine ⟨m, χ, isHermitian_conjTranspose_mul_mul _ (fiber_matrix_pos_def (mem_homogeneous_system_1 m)).1, tez_100, a, fun v => ?_⟩
  by_cases d : v = 0
  · simp [d]
  have := b _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
  have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left (le_trans (le_of_eq ?_) this.le) k) k
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id]; ring

theorem fg_of_adjoin_ratios_eq_top (s1 : SiegelGeometry.coordinate_degree_condition) (mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.TypeARootRelations) (det_102 : SiegelGeometry.obs_100) (red : valuation_reduction_principle) : complex_intermediate_field_bound := fun D M m0 => by
  obtain ⟨c, PP, c0, r⟩ := red D
  have l1 : ∀ γ, γ ∈ D.norm_kronecker_eq_mul 1 ↔ real_matrix_condition D.L D.y₀ γ := fun γ => ((canonical_heights D 1).1 γ).trans (and_iff_left fun _ _ => one_dvd _)
  have group_action_of_lie_data := PP.finite_toSet.biUnion fun P _ => PP.finite_toSet.biUnion fun P' _ => exists_polynomial_relation_of_periodic s1 mul_vec_eq_zero_of_det_ne_zero det_102 P P' (half_pos c0)
  have : Group.FG (D.norm_kronecker_eq_mul 1) := (Group.fg_iff_subgroup_fg _).2 ((Subgroup.fg_iff _).2 ⟨_, le_antisymm ((Subgroup.closure_le _).2
      (Set.iUnion₂_subset fun _ _ => Set.iUnion₂_subset fun _ _ γ a => (l1 γ).2 a.1)) fun γ a => by_contra fun z => by
    generalize hH : Subgroup.closure (G := matrix_transformation_group D.n) _ = H at z
    let V := interior {x | x ∈ D.X → ∃ P ∈ PP, D.CompatibleValuationFamily P (c / 2) x}
    have o : ∀ p : matrix_transformation_group D.n → Prop, IsOpen (⋃ δ ∈ {δ | δ ∈ D.norm_kronecker_eq_mul 1 ∧ p δ}, arithmeticAction_1 δ ⁻¹' V) := fun p => isOpen_biUnion fun δ _ =>
      isOpen_interior.preimage (continuous_const.matrix_mulVec continuous_id)
    have q : ∀ y ∈ D.X, ∃ δ ∈ D.norm_kronecker_eq_mul 1, arithmeticAction_1 δ y ∈ V := fun y hy => (r y hy).imp fun δ ⟨b, P, p, k⟩ =>
      ⟨(l1 δ).2 (((canonical_heights D 3).1 δ).1 b).1, mem_interior_iff_mem_nhds.2 ((eventually_compatible_valuation_half c0 k).mono fun x u v => ⟨P, p, u v⟩)⟩
    obtain ⟨β, b, k⟩ := q _ (mem_connectedComponentIn D.mem)
    have x := local_approximation_bound.aeval_mem_valuation_subring_2 ((l1 β).1 b) (mem_connectedComponentIn D.mem)
    obtain ⟨y, hy, u, v⟩ := (isPreconnected_connectedComponentIn : IsPreconnected D.X) _ _ (o (· ∈ H)) (o (· ∉ H))
      (fun y hy => (q y hy).elim fun δ k => (em (δ ∈ H)).imp (fun e => Set.mem_biUnion ⟨k.1, e⟩ k.2)
        fun e => Set.mem_biUnion ⟨k.1, e⟩ k.2)
      ⟨_, x, Set.mem_biUnion (x := 1) ⟨one_mem _, one_mem _⟩ (by rwa [Set.mem_preimage, local_approximation_bound.one_matrix_action])⟩
      ⟨_, local_approximation_bound.aeval_mem_valuation_subring_2 ((l1 _).1 (inv_mem a)) x, Set.mem_biUnion (x := γ) ⟨a, z⟩ (by
        rwa [Set.mem_preimage, ← local_approximation_bound.matrix_mul_action_eq_comp_apply, mul_inv_cancel, local_approximation_bound.one_matrix_action])⟩
    obtain ⟨δ, ⟨d1, d2⟩, d3⟩ := Set.mem_iUnion₂.1 u
    obtain ⟨ε, ⟨e1, e2⟩, spe_100⟩ := Set.mem_iUnion₂.1 v
    obtain ⟨P, p, p'⟩ := interior_subset d3 (local_approximation_bound.aeval_mem_valuation_subring_2 ((l1 δ).1 d1) hy)
    obtain ⟨P', s, s'⟩ := interior_subset spe_100 (local_approximation_bound.aeval_mem_valuation_subring_2 ((l1 ε).1 e1) hy)
    refine e2 ((H.mul_mem_cancel_right (inv_mem d2)).1 (hH.le (Subgroup.subset_closure (Set.mem_biUnion p (Set.mem_biUnion s
      ⟨(l1 _).1 (mul_mem e1 (inv_mem d1)), _, p', ?_⟩)))))
    rwa [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right], group_action_of_lie_data⟩)
  have : NeZero M := ⟨m0.ne'⟩
  have : ((D.norm_kronecker_eq_mul M).subgroupOf (D.norm_kronecker_eq_mul 1)).FiniteIndex := Subgroup.finiteIndex_of_le
    (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod M))).comp (D.norm_kronecker_eq_mul 1).subtype).ker) fun γ k =>
      ((canonical_heights D M).1 γ).2 ⟨(l1 γ).1 γ.2, fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by
        rw [show ((γ.1.1 i j : ℤ) : ZMod M) = (1 : transform_compatible D.n (ZMod M)) i j from congrArg (fun g : GL _ _ => g.1 i j) k]
        simp [one_apply])⟩
  exact (Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective (f := (Subgroup.subgroupOfEquivOfLe
    fun γ k => (l1 γ).2 (((canonical_heights D M).1 γ).1 k).1).toMonoidHom) (MulEquiv.surjective _))

end finite_scale_index.analytic_matrix_data.ResidueContinuity
