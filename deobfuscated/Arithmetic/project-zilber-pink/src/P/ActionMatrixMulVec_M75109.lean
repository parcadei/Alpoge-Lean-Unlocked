import P.GeneratedLeOfSubset_M15673
import P.ValuationBoundLeOfCompatible_M24189

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open finite_scale_index finite_scale_index.L Matrix Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {D : IsHypersurfacePresentation} {U V : RootCorootAxioms D.n} {y y' : complex_coordinate_condition D.n ℝ} {γ : matrix_transformation_group D.n}
theorem ad_mem_of_lie_compatible_1 (h : D.lie_subspace_compatible U y) : ∀ a ∈ D.subobject_of_weighted_submodule y, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U := by
  let N : RootCorootAxioms D.n :=
    { carrier := {a | ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U}
      add_mem' := fun a b x u => by rw [ad_add_3, add_mulVec]; exact add_mem (a x u) (b x u)
      zero_mem' := fun x _ => by rw [ad_zero_2, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c _ a x u => by rw [ad_smul_of_comm_ring, smul_mulVec]; exact U.smul_mem c (a x u) }
  suffices D.subobject_of_weighted_submodule y ≤ N from fun a u => this u
  refine sInf_le (show D.Sub N ∧ y ∈ derivation_residue_set N from ⟨fun a u b v x w => ?_, mem_real_span_of_rational_duals.2 fun φ x w => ?_⟩)
  · rw [ad_mul_vec_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact sub_mem (u _ (v x w)) (v _ (u x w))
  · rw [← linear_map_ad_mul_vec]; exact mem_real_span_of_rational_duals.1 (h.2.2 x w) φ
theorem action_matrix_mul_vec (γ : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ) *ᵥ y = arithmeticAction_1 γ y := by
  have : exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ) = γ.1.map (Int.cast : ℤ → ℝ) := by ext i j; simp [exists_positive_trace_ratio, inv_height_bound_iff_mul_mem]
  rw [this]; rfl
theorem analytic_locus_mono (h : U ≤ V) : D.analytic_sequence_of_auxiliary_hypotheses U y ⊆ D.analytic_sequence_of_auxiliary_hypotheses V y := fun _ a => ⟨a.1, derivation_residue_set_le_iff.2 h a.2⟩
variable (x : LieHeightHypotheses)
include x
theorem dyadic_bound_le_inf (h : D.lie_subspace_compatible U y) (h' : D.lie_subspace_compatible V y) (s : D.analytic_sequence_of_auxiliary_hypotheses U y ⊆ D.analytic_sequence_of_auxiliary_hypotheses V y) : D.dyadic_quadratic_valuation_bound U y ≤ D.dyadic_quadratic_valuation_bound (U ⊓ V) y :=
  ((x.polynomial_continuity_2 D U y h).2.1 _ (lie_subspace_compatible_inf h h') fun _ a => ⟨a.1, by rw [derivation_residue_inf]; exact ⟨a.2, (s a).2⟩⟩).1
theorem auxiliary_family_mono (h : D.lie_subspace_compatible U y) (h' : D.lie_subspace_compatible V y) (s : D.dyadic_quadratic_valuation_bound U y ≤ D.dyadic_quadratic_valuation_bound (U ⊓ V) y) : D.analytic_sequence_of_auxiliary_hypotheses U y ⊆ D.analytic_sequence_of_auxiliary_hypotheses V y :=
  (((x.polynomial_continuity_2 D _ y (lie_subspace_compatible_inf h h')).2.1 U h (analytic_locus_mono inf_le_left)).2 s).ge.trans (analytic_locus_mono inf_le_right)
omit x in
theorem exists_factorial_weight_bound (h : D.lie_subspace_compatible U y) (h' : D.lie_subspace_compatible V y) (s : D.dyadic_quadratic_valuation_bound U y ≤ D.dyadic_quadratic_valuation_bound (U ⊓ V) y) : derivation_residue_set U ⊓ D.pp y ≤ derivation_residue_set V :=
  (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (derivation_residue_set_le_iff.2 inf_le_left))
    (by rw [finrank_residue_inf_plane h, finrank_residue_inf_plane (lie_subspace_compatible_inf h h')]; omega)).ge.trans (inf_le_left.trans (derivation_residue_set_le_iff.2 inf_le_right))
theorem lie_compatibility_of_action (g : finite_scale_index.real_matrix_condition D.L D.y₀ γ) (h : D.lie_subspace_compatible U y) : D.lie_subspace_compatible (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (arithmeticAction_1 γ y) ∧
    arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y = D.analytic_sequence_of_auxiliary_hypotheses (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (arithmeticAction_1 γ y) ∧ D.dyadic_quadratic_valuation_bound (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (arithmeticAction_1 γ y) = D.dyadic_quadratic_valuation_bound U y ∧
    D.subobject_of_weighted_submodule (arithmeticAction_1 γ y) = (D.subobject_of_weighted_submodule y).map (inv_height_bound_iff_mul_mem γ).mulVecLin ∧ (D.ultrafilter_bounded U y → D.ultrafilter_bounded (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (arithmeticAction_1 γ y)) := by
  have := x.lie_compatible_arithmetic_action D D _ U y ((x.lv D 1).2 γ g) h
  rwa [show (exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ)).mulVec = arithmeticAction_1 γ from funext (action_matrix_mul_vec γ)] at this
theorem degree_arithmetic_action (g : finite_scale_index.real_matrix_condition D.L D.y₀ γ) (h : y ∈ D.X) : D.sd (arithmeticAction_1 γ y) = D.sd y := by
  obtain ⟨-, -, a, b, -⟩ := lie_compatibility_of_action x g (lie_compatible_of_small_range (small_range_sequence_of_det h))
  rw [IsHypersurfacePresentation.sd, b, a]; rfl
omit x in
theorem ultrafilter_map_inv (γ : matrix_transformation_group D.n) (U : RootCorootAxioms D.n) : (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin).map (inv_height_bound_iff_mul_mem γ⁻¹).mulVecLin = U := by
  rw [← Submodule.map_comp, ← mulVecLin_mul, show inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 from (lift_mul_inv_and_inv_mul (R := ℚ) γ).2, mulVecLin_one, Submodule.map_id]
theorem compatibility_of_transformed_subspace (proj_comp_smul_add : lie_matrix_subgroup.modular_matrix_condition_3) (g : γ ∈ D.norm_kronecker_eq_mul 3) (h : D.lie_subspace_compatible U y) {n : ℕ} (d : D.subalgebra_compatibility U n) : D.subalgebra_compatibility (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) n := by
  obtain ⟨v, wed_100⟩ := ((x.count_le_succ_height_mul_pi D U y h).2.1 n).1 d
  exact ((x.count_le_succ_height_mul_pi D _ _ (lie_compatibility_of_action x (((x.lv D 3).1 γ).1 g).1 h).1).2.1 n).2 ⟨_, ((proj_comp_smul_add D).choose_spec U y n v h wed_100).2.2 γ g⟩
theorem projective_point_field_arithmetic_action_1 (proj_comp_smul_add : lie_matrix_subgroup.modular_matrix_condition_3) (g : γ ∈ D.norm_kronecker_eq_mul 3) {c : ℝ} (h : H.projective_point_field_condition D y c) : H.projective_point_field_condition D (arithmeticAction_1 γ y) c := by
  obtain ⟨U, X, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := h
  obtain ⟨-, -, -, evr_100, blm_100⟩ := lie_compatibility_of_action x (((x.lv D 3).1 γ).1 g).1 a2.1
  exact ⟨_, X, fun e => a1 (by rw [← ultrafilter_map_inv γ U, e, Submodule.map_bot]), blm_100 a2, evr_100 ▸ Submodule.map_mono a3, compatibility_of_transformed_subspace x proj_comp_smul_add g a2.1 le_one_sub_inv_mul, iterate_two_pow_le_ack⟩
theorem subalgebra_compatibility_sup_1 (proj_comp_smul_add : lie_matrix_subgroup.modular_matrix_condition_3) (D : IsHypersurfacePresentation) (N : ℕ) : ∃ N', ∀ (U V : RootCorootAxioms D.n) y, D.lie_subspace_compatible U y → D.lie_subspace_compatible V y → D.lie_subspace_compatible (U ⊔ V) y →
    (∃ n ≤ N, D.subalgebra_compatibility U n) → (∃ n ≤ N, D.subalgebra_compatibility V n) → ∃ n ≤ N', D.subalgebra_compatibility (U ⊔ V) n := by
  classical
  obtain ⟨c, PP, c0, hr⟩ := x.red D
  have f := PP.finite_toSet.biUnion fun P _ => (Set.finite_Iic N).biUnion fun n _ => x.find D P c n c0
  obtain ⟨N', hN⟩ := ((f.prod f).image fun p => if h : ∃ n, D.subalgebra_compatibility (p.1 ⊔ p.2) n then h.choose else 0).bddAbove
  refine ⟨N', fun U V y a b s ⟨n, n1, power_growth_estimate_of_le_pow⟩ ⟨m, m1, dot_product_singleton_words⟩ => ?_⟩
  obtain ⟨γ, g, P, p, r⟩ := hr y a.1
  have g' := (((x.lv D 3).1 γ).1 g).1
  have s' := (lie_compatibility_of_action x g' s).1
  have e := (x.count_le_succ_height_mul_pi D _ _ s').1
  have d := compatibility_of_transformed_subspace x proj_comp_smul_add (inv_mem g) s' e.choose_spec
  rw [ultrafilter_map_inv] at d
  refine ⟨_, hN ⟨(U.map (inv_height_bound_iff_mul_mem γ).mulVecLin, V.map (inv_height_bound_iff_mul_mem γ).mulVecLin), ⟨Set.mem_biUnion p (Set.mem_biUnion n1 ⟨compatibility_of_transformed_subspace x proj_comp_smul_add g a power_growth_estimate_of_le_pow, _, r, (lie_compatibility_of_action x g' a).1⟩),
    Set.mem_biUnion p (Set.mem_biUnion m1 ⟨compatibility_of_transformed_subspace x proj_comp_smul_add g b dot_product_singleton_words, _, r, (lie_compatibility_of_action x g' b).1⟩)⟩, ?_⟩, d⟩
  simp only [← Submodule.map_sup, dif_pos e]
theorem fiber_pair_of_auxiliary (proj_comp_smul_add : lie_matrix_subgroup.modular_matrix_condition_3) (weighted_monomial_mem : fib_100.tagged_matrix_inverse_separation_condition) (D : IsHypersurfacePresentation) (N c : ℕ) : ∃ N', ∀ (U : RootCorootAxioms D.n) y y' t, D.lie_subspace_compatible U y →
    D.analytic_sequence_of_auxiliary_hypotheses U y ⊆ D.analytic_sequence_of_auxiliary_hypotheses (D.subobject_of_weighted_submodule y) y → y' ∈ D.analytic_sequence_of_auxiliary_hypotheses U y → fib_100.ComplexVectorPairData D U t y' → (∃ n ≤ N, D.subalgebra_compatibility U n) → H.projective_point_field_condition D y' c →
      ∃ V, D.lie_subspace_compatible V y ∧ D.analytic_sequence_of_auxiliary_hypotheses V y ⊆ D.analytic_sequence_of_auxiliary_hypotheses (D.subobject_of_weighted_submodule y) y ∧ D.dyadic_quadratic_valuation_bound U y < D.dyadic_quadratic_valuation_bound V y ∧ ∃ n ≤ N', D.subalgebra_compatibility V n := by
  obtain ⟨N', hN⟩ := subalgebra_compatibility_sup_1 x proj_comp_smul_add D (max N c)
  refine ⟨N', fun U y y' t h s w p ⟨n, n1, power_growth_estimate_of_le_pow⟩ ⟨V, m, v0, v1, v2, v3, le_mul_pow_succ_of_div_le⟩ => ?_⟩
  have h' := lie_subspace_compatibility_transfer h w
  have nm := lie_compatible_of_small_range (small_range_sequence_of_det h.1)
  have am := ((x.polynomial_matrix_data_5 D _ y).1 (small_range_sequence_of_det h.1)).1 y' (s w)
  have homogeneous_eval_ne_zero_and_place : V ≤ D.subobject_of_weighted_submodule y := v2.trans (sInf_le ⟨am.2.1, am.2.2⟩)
  have k : D.lie_subspace_compatible (U ⊔ V) y' := by
    refine ⟨w.1, fun a ha b hb => ?_, fun a ha => ?_⟩
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨b, evr_100, b', blm_100, rfl⟩ := Submodule.mem_sup.1 hb
      rw [ad_add_3, add_mulVec, mulVec_add, mulVec_add, ad_mul_vec_eq_neg_swap a b']
      exact add_mem (Submodule.mem_sup_left (add_mem (h.2.1 a a1 b evr_100) (neg_mem (ad_mem_of_lie_compatible_1 h' b' (v2 blm_100) a a1))))
        (add_mem (Submodule.mem_sup_left (ad_mem_of_lie_compatible_1 h' a' (v2 a2) b evr_100)) (Submodule.mem_sup_right (v1.1.2.1 a' a2 b' blm_100)))
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      rw [perfect_field_map_add, mulVec_add, derivation_residue_sup]
      exact Submodule.add_mem_sup (h'.2.2 a a1) (v1.1.2.2 a' a2)
  have k' : D.lie_subspace_compatible (U ⊔ V) y := lie_subspace_compatibility_transfer k ⟨h.1, derivation_residue_set_le_iff.2 le_sup_left (by simpa using neg_mem w.2)⟩
  refine ⟨_, k', analytic_sequence_mono x.hc x.coe k' nm fun z hz => ?_, not_le.1 fun le => v0 ?_,
    hN U V y' h' v1.1 k ⟨n, le_max_of_le_left n1, power_growth_estimate_of_le_pow⟩ ⟨m, le_max_of_le_right (by exact_mod_cast le_mul_pow_succ_of_div_le), v3⟩⟩
  · obtain ⟨a, a1, b, evr_100, rfl⟩ := Submodule.mem_sup.1 (derivation_residue_sup.le hz.1)
    rw [← neg_mem_iff, ← ad_sq_eq_neg h.1 hz.2, mulVec_add, mulVec_add]
    exact add_mem (exists_factorial_weight_bound h nm (dyadic_bound_le_inf x h nm s) ⟨ad_mem_of_mem_derivation_residue h.2.2 _ (ad_mem_of_mem_derivation_residue h.2.2 a a1), _, rfl⟩)
      (ad_mem_of_mem_derivation_residue nm.2.2 _ (ad_mem_of_mem_derivation_residue nm.2.2 b (derivation_residue_set_le_iff.2 homogeneous_eval_ne_zero_and_place evr_100)))
  · have e := ((x.polynomial_continuity_2 D U y' h').2.1 _ k (analytic_locus_mono le_sup_left)).2 (((valuation_bound_le_of_compatible k' w.1).trans le).trans (valuation_bound_le_of_compatible h' h.1))
    have valuation_eq_one_iff_mem_and_inv := ((x.lie_normalizer_reduction_1 D V y').2 v1).2.2 U y' h' ((analytic_locus_mono le_sup_right).trans e.ge)
    have scaled_matrix_product_expansion := mem_matrix_centralizer_iff.1 ((((weighted_monomial_mem D).2 y' w.1).1 _).2 (p.2 _ p.1 (ad_mul_vec_self_1 _)))
    refine le_bot_iff.1 (v1.2 ⊥ (fun a _ b hb => by rw [show b = 0 from hb, mulVec_zero]; exact zero_mem _) fun z hz => ?_)
    have : ad D.L ℝ y' *ᵥ z = 0 := ad_mem_of_mem_derivation_residue (W := ⊥) (fun a ha => p.2 a (valuation_eq_one_iff_mem_and_inv ha) (scaled_matrix_product_expansion a (v2 ha))) z hz.1
    rw [← neg_mem_iff, ← ad_sq_eq_neg w.1 hz.2, this, mulVec_zero]; exact zero_mem _
end

section
open is_admissible_matrix SiegelGeometry
variable {g r M : ℕ} {𝔩 𝔨 𝔪 : Lie (g + r)} {T : WittCoordinateLift (g + r)} (a : EmbeddingWeightHypotheses)
theorem le_normalizer_of_rational_blocks (l : ComplexMatrixIdentities) (𝔲 : Sub r) (h : ∀ A ∈ 𝔩, rational_block_condition A) : 𝔩 ≤ (bounded_doubled_coordinates g 𝔲).normalizer := fun A hA => by
  obtain ⟨a1, a2, a3, -⟩ := l.scalar_field_condition g r
  obtain ⟨b, c, hc⟩ := h A hA
  obtain ⟨a, v, S, evr_100, -, rfl⟩ := (a2 ℚ A (-c)).1 ⟨b, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', blm_100, rfl⟩ := (a3 𝔲 B).1 hB
  exact (a3 𝔲 _).2 ⟨_, 𝔲.smul_mem (2 * c) blm_100, ((a1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 evr_100 (by simp [PlaceSpecialization])).trans (by simp [bilinear_operation_bound])⟩
theorem evaluation_bound_mono (h : 𝔩 ≤ 𝔨) (T : WittCoordinateLift (g + r)) : eval_eq_sum_of_degree_cover 𝔩 T ≤ eval_eq_sum_of_degree_cover 𝔨 T := Submodule.span_mono (Set.image_mono h)
include a
theorem lie_inclusion_iff_evaluation_le (h : is_admissible_matrix.lie_subspace_compatible 𝔩 T) (h' : is_admissible_matrix.lie_subspace_compatible 𝔨 T) : is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔨 T ↔ eval_eq_sum_of_degree_cover 𝔩 T ≤ eval_eq_sum_of_degree_cover 𝔨 T := by
  obtain ⟨-, -, e, i, -⟩ := (a.l.analytic_continuity_2 g r 𝔩 T h).2.2.2.1 𝔨 h'
  rw [i]
  show finrank ℂ (eval_eq_sum_of_degree_cover 𝔩 T) ≤ finrank ℂ (eval_eq_sum_of_degree_cover (𝔩 ⊓ 𝔨) T) ↔ _
  rw [e]
  exact ⟨fun u => (Submodule.eq_of_le_of_finrank_le inf_le_left u).ge.trans inf_le_right, fun u => by rw [inf_eq_left.2 u]⟩
theorem normalizer_sup_subset (h : is_admissible_matrix.lie_subspace_compatible 𝔩 T) (h' : is_admissible_matrix.lie_subspace_compatible 𝔨 T) (n : 𝔨 ≤ 𝔩.normalizer) (m : is_admissible_matrix.lie_subspace_compatible 𝔪 T) (s : is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔪 T)
    (s' : is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔨 T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔪 T) : is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (𝔩 ⊔ 𝔨) T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔪 T := by
  obtain ⟨-, -, e, -, i⟩ := (a.l.analytic_continuity_2 g r 𝔩 T h).2.2.2.1 𝔨 h'
  obtain ⟨ist_101, ite_101⟩ := i n
  have ite_102 : finrank ℂ (eval_eq_sum_of_degree_cover (𝔩 ⊔ 𝔨) T) + finrank ℂ (eval_eq_sum_of_degree_cover (𝔩 ⊓ 𝔨) T) = finrank ℂ (eval_eq_sum_of_degree_cover 𝔩 T) + finrank ℂ (eval_eq_sum_of_degree_cover 𝔨 T) := ite_101
  have fou_104 := Submodule.finrank_sup_add_finrank_inf_eq (eval_eq_sum_of_degree_cover 𝔩 T) (eval_eq_sum_of_degree_cover 𝔨 T)
  rw [e] at ite_102
  exact (lie_inclusion_iff_evaluation_le a ist_101 m).2 ((Submodule.eq_of_le_of_finrank_le (sup_le (evaluation_bound_mono le_sup_left T) (evaluation_bound_mono le_sup_right T)) (by omega)).ge.trans
    (sup_le ((lie_inclusion_iff_evaluation_le a h m).1 s) ((lie_inclusion_iff_evaluation_le a h' m).1 s')))
theorem bounded_period_arithmetic_action {𝔲 : Sub r} (auxiliary_polynomial_substitution_1 : galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲) {γ : GermExpressionBound (g + r)} (i : laurent_series_compatible γ) {c : ℕ} (h : galois_equivariant_correspondence_growth.bounded_period_condition 𝔲 c T) : galois_equivariant_correspondence_growth.bounded_period_condition 𝔲 c (SiegelGeometry.arithmeticAction_1 γ.1 T) := by
  obtain ⟨𝔫, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := h
  obtain ⟨h_arg_8307, c1⟩ := exists_rational_local_matrix_data a.G γ 𝔫
  obtain ⟨t1, -, t2⟩ := transfer_lie_bounds a.G a.l i c1
  obtain ⟨matrix_submodule_bound_combined, -, integral_base_of_positive_level, -⟩ := t2 T n1.1
  have valuation_of_lie_reduction_1 := ((transfer_lie_bounds a.G a.l i (witt_lift_action_compatible a.G a.l i 𝔲 n1.1)).2.2 T n1.1).2.2.1
  have polynomial_criterion_of_valuation_reduction := ((transfer_lie_bounds a.G a.l i ((a.l.analytic_matrix_condition_3 g r _ ((a.l.group_field_condition g r).2.2.1 γ i).1).2.1 𝔲)).2.2 T n1.1).2.2.1
  refine ⟨h_arg_8307, matrix_submodule_bound_combined n1, by rw [← integral_base_of_positive_level, ← valuation_of_lie_reduction_1]; exact Set.image_mono power_growth_estimate_of_le_pow, fun u => polynomial_bound_by_sixth_power fun Z z => ?_, t1 c eight_mul_sq_le_add_three_cube⟩
  obtain ⟨Z', map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := polynomial_criterion_of_valuation_reduction.ge (u (integral_base_of_positive_level.le ⟨Z, z, rfl⟩))
  rwa [← inverse_action_action a.G a.l i z.1, ← determinant_product_equations_of_fintype, inverse_action_action a.G a.l i map_zeta_ratio_inv_action.1]
theorem admissible_small_range_transform (g r N c : ℕ) : ∃ N', ∀ (𝔮 𝔫 h_arg_4013 : Lie (g + r)) (𝔲 admissible_subobject : Sub r) T T', galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲 → galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting admissible_subobject → LieSubalgebraReduction 𝔮 𝔫 h_arg_4013 admissible_subobject → bounded_doubled_coordinates g 𝔲 ≤ 𝔫 → is_admissible_matrix.SmallRangeSequence 𝔮 T →
    is_admissible_matrix.lie_subspace_compatible 𝔫 T → T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔫 T → is_admissible_matrix.SmallRangeSequence h_arg_4013 T' → is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔫 T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 T) T → PolynomialExpressionBound 𝔫 N → galois_equivariant_correspondence_growth.bounded_period_condition admissible_subobject c T' →
      ∃ 𝔪, is_admissible_matrix.lie_subspace_compatible 𝔪 T ∧ bounded_doubled_coordinates g 𝔲 ≤ 𝔪 ∧ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔪 T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 T) T ∧ is_admissible_matrix.dyadic_quadratic_valuation_bound 𝔫 T < is_admissible_matrix.dyadic_quadratic_valuation_bound 𝔪 T ∧ PolynomialExpressionBound 𝔪 N' := by
  obtain ⟨c₀, c0, red⟩ := a.G.red g
  obtain ⟨𝒩, f, hN⟩ := (a.l.coordinate_polynomial_5 g r).2.1 c₀ (max N c) c0
  choose z hz using (a.l.coordinate_polynomial_5 g r).1
  obtain ⟨N', b⟩ := ((f.prod f).image fun p => z (p.1 ⊔ p.2 ⊓ p.1.normalizer)).bddAbove
  refine ⟨N', fun 𝔮 𝔫 h_arg_4013 𝔲 admissible_subobject T T' auxiliary_polynomial_substitution_1 h_arg_13083 s u matrix_relation_of_mem n w h_arg_13866 g_of_lefschetz_and_symmetric_operators sz ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ => ?_⟩
  have polynomial_continuity_condition_17 := a.l.analytic_continuity_2 g r
  have lie_trace_nondegeneracy := (a.l.module_condition_1 g r).2.2
  obtain ⟨n', tez_100, twm_100⟩ := (polynomial_continuity_condition_17 𝔫 T n).2.1 T' w
  obtain ⟨γ, i, hr⟩ := (a.l.continuous_group_condition g r).2.2.2.2.2.2 c₀ red T' w.1
  have i' := admissible_inv a.l i
  have back : ∀ 𝔩, is_admissible_matrix.lie_subspace_compatible 𝔩 T' → PolynomialExpressionBound 𝔩 (max N c) → ∃ h_arg_1111 ∈ 𝒩, ∃ h_arg_8577, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ⁻¹.1) h_arg_1111 h_arg_8577 ∧ is_admissible_matrix.lie_subspace_compatible h_arg_1111 (SiegelGeometry.arithmeticAction_1 γ.1 T') ∧
      is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses h_arg_1111 (SiegelGeometry.arithmeticAction_1 γ.1 T') = SiegelGeometry.arithmeticAction_1 γ.1 '' is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T' ∧ ∀ 𝔲, bounded_doubled_coordinates g 𝔲 ≤ 𝔩 → bounded_doubled_coordinates g 𝔲 ≤ h_arg_1111 := fun 𝔩 h z => by
    obtain ⟨h_arg_6425, c1⟩ := exists_rational_local_matrix_data a.G γ 𝔩
    obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := transfer_lie_bounds a.G a.l i c1
    obtain ⟨h_arg_1111, m, -, x1, deformed_anticommutator, cubic_parameter_bound⟩ := (hN _ _ hr (t1 _ z)).2 ((matrix_submodule_bound_combined T' w.1).1 h)
    exact ⟨h_arg_1111, m, _, (exists_rational_local_matrix_data a.G γ⁻¹ h_arg_1111).choose_spec, x1, deformed_anticommutator.trans (matrix_submodule_bound_combined T' w.1).2.2.1.symm, fun 𝔲 e => cubic_parameter_bound 𝔲 (t2 𝔲 e)⟩
  obtain ⟨h_arg_2042, m1, -, -, x1, deformed_anticommutator, cubic_parameter_bound⟩ := back 𝔫 n' (homogeneous_bound_prod_pow sz (le_max_left _ _))
  obtain ⟨h_arg_1948, dot_product_singleton_words, -, -, mixed_anticommutator_eq_scaled_delta, y2, -⟩ := back 𝔨 shifted_commutator_sandwich_eq_zero (homogeneous_bound_prod_pow scaled_product_le_scaled_sq (le_max_right _ _))
  have u1 : bounded_doubled_coordinates g admissible_subobject ≤ 𝔫 := s.le.2.2.2.trans inf_le_right
  have am := (lie_trace_nondegeneracy T n.1).2.2.2.2.2 𝔲 auxiliary_polynomial_substitution_1 |>.1
  have am' := am.mem_auxiliary_sequence_of_small_range.1 (g_of_lefschetz_and_symmetric_operators w)
  have transport_cartan_weight := ((polynomial_continuity_condition_17 _ T (am.exists_spanning_field_generators a.l)).2.1 T' (g_of_lefschetz_and_symmetric_operators w)).2.1
  have km : is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔨 T' ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 T) T' := mul_106.trans (by
    rw [witt_lie_lift, sup_comm]
    exact normalizer_sup_subset a ((lie_trace_nondegeneracy T' w.1).2.2.2.2.2 admissible_subobject h_arg_13083).2.1 ((lie_trace_nondegeneracy T' w.1).1.exists_spanning_field_generators a.l) (le_normalizer_of_rational_blocks a.l admissible_subobject (lie_trace_nondegeneracy T' w.1).1.2.1) (am'.exists_spanning_field_generators a.l)
      ((auxiliary_set_mono u1 _).trans (by rw [tez_100, transport_cartan_weight]; exact g_of_lefschetz_and_symmetric_operators)) (auxiliary_set_mono (am'.transform_subobject_le_lie a.l) _))
  have local_test_mul_left : is_admissible_matrix.lie_subspace_compatible (h_arg_1948 ⊓ h_arg_2042.normalizer) (SiegelGeometry.arithmeticAction_1 γ.1 T') ∧ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses h_arg_1948 (SiegelGeometry.arithmeticAction_1 γ.1 T') ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (h_arg_1948 ⊓ h_arg_2042.normalizer) (SiegelGeometry.arithmeticAction_1 γ.1 T') := by
    obtain ⟨𝔭, p1, p2⟩ := (a.l.module_condition_1 g r).2.1
    have ap := (p2 _ x1.1).1.small_range_inf_normalizer a.l x1
    obtain ⟨e1, e2, -⟩ := (polynomial_continuity_condition_17 h_arg_1948 _ mixed_anticommutator_eq_scaled_delta).2.2.2.1 _ (ap.exists_spanning_field_generators a.l)
    rw [← inf_assoc, inf_eq_left.2 (show h_arg_1948 ≤ 𝔭 from fun A h => (p1 A).2 (mixed_anticommutator_eq_scaled_delta.2.1 A h))] at e1 e2
    refine ⟨e1, e2.ge.trans' (Set.subset_inter subset_rfl ?_)⟩
    rw [y2]
    refine (Set.image_mono mul_106).trans (((transfer_lie_bounds a.G a.l i (witt_lift_action_compatible a.G a.l i admissible_subobject w.1)).2.2 T' w.1).2.2.1.le.trans (auxiliary_set_mono (sup_le (ap.transform_subobject_le_lie a.l) ?_) _))
    exact le_inf (fun A h => (p1 A).2 (x1.2.1 A (cubic_parameter_bound _ u1 h))) ((cubic_parameter_bound _ u1).trans h_arg_2042.le_normalizer)
  have exists_bezout_on_zero_locus := (((polynomial_continuity_condition_17 h_arg_2042 _ x1).2.2.2.1 _ local_test_mul_left.1).2.2.2.2 inf_le_right).1
  obtain ⟨𝔪, c1⟩ := exists_rational_local_matrix_data a.G γ⁻¹ (h_arg_2042 ⊔ h_arg_1948 ⊓ h_arg_2042.normalizer)
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := transfer_lie_bounds a.G a.l i' c1
  obtain ⟨integral_base_of_positive_level, -, valuation_of_lie_reduction_1, -⟩ := matrix_submodule_bound_combined _ x1.1
  rw [inverse_action_action a.G a.l i w.1] at integral_base_of_positive_level valuation_of_lie_reduction_1
  have up : ∀ 𝔩, SiegelGeometry.arithmeticAction_1 γ.1 '' is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T' ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (h_arg_2042 ⊔ h_arg_1948 ⊓ h_arg_2042.normalizer) (SiegelGeometry.arithmeticAction_1 γ.1 T') → is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T' ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔪 T' :=
    fun 𝔩 h Z z => valuation_of_lie_reduction_1.le ⟨_, h ⟨Z, z, rfl⟩, inverse_action_action a.G a.l i z.1⟩
  have s1 := up 𝔫 (deformed_anticommutator.ge.trans (auxiliary_set_mono le_sup_left _))
  have s2 := up 𝔨 (y2.ge.trans (local_test_mul_left.2.trans (auxiliary_set_mono le_sup_right _)))
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := (polynomial_continuity_condition_17 𝔪 T' (integral_base_of_positive_level exists_bezout_on_zero_locus)).2.1 T (s1 (tez_100.ge (mem_analytic_sequence_of_transform _ n.1)))
  refine ⟨𝔪, bracket_quadratic_form_le, t2 _ ((cubic_parameter_bound _ u).trans le_sup_left), ?_, not_le.1 fun le => ad_mul_vec_eq_inclusion_mul_ad_mul_projection ?_, homogeneous_bound_prod_pow (t1 _ (hz _)) (b ⟨(h_arg_2042, h_arg_1948), ⟨m1, dot_product_singleton_words⟩, rfl⟩)⟩
  · obtain ⟨h_arg_1812, c2⟩ := exists_rational_local_matrix_data a.G γ (witt_lie_lift 𝔲 T)
    obtain ⟨r1, -, r2, -⟩ := (transfer_lie_bounds a.G a.l i c2).2.2 T' w.1
    have := normalizer_sup_subset a x1 local_test_mul_left.1 inf_le_right (r1 (am'.exists_spanning_field_generators a.l)) (by rw [deformed_anticommutator, ← r2, tez_100, transport_cartan_weight]; exact Set.image_mono g_of_lefschetz_and_symmetric_operators)
      ((auxiliary_set_mono inf_le_left _).trans (by rw [y2, ← r2]; exact Set.image_mono km))
    rw [definable_formula_exists_arrays, ← transport_cartan_weight, ← valuation_of_lie_reduction_1]
    rintro _ ⟨Z, map_zeta_ratio_inv_action, rfl⟩
    obtain ⟨Z', determinant_product_equations_of_fintype, rfl⟩ := r2.ge (this map_zeta_ratio_inv_action)
    rwa [inverse_action_action a.G a.l i determinant_product_equations_of_fintype.1]
  · have e1 := compatible_lie_subspaces a.l n' (integral_base_of_positive_level exists_bezout_on_zero_locus) s1
    have e2 := ((polynomial_continuity_condition_17 𝔪 T' (integral_base_of_positive_level exists_bezout_on_zero_locus)).2.2.2.1 𝔫 n').2.2.2.1.2 (by rw [inf_comm]; omega)
    rw [← (a.l.modular_compatibility_1 g r _ _ _ 𝔲 admissible_subobject T T' s u matrix_relation_of_mem w h_arg_13866).2.2]
    exact Set.subset_inter ((s2.trans e2).trans tez_100.le) (mul_106.trans (auxiliary_set_mono (sup_le (h_arg_13866.transform_subobject_le_lie a.l) (s.le.2.2.2.trans inf_le_left)) _))
end
end ArithmeticMatrix
