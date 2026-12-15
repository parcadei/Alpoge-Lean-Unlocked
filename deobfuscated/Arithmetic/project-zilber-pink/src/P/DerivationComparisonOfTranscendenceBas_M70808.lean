import P.SeparatingLevelsOfArithmeticBounds_M78849
import P.PolynomialDegreeCondition_M20384

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor
open Matrix Set finite_scale_index.RationalBoxApproximation finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison
open differential_continuity_condition.ControlledDifferentialFactorization (closed_subset_cone)
variable {D D' E : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {𝓕 : Set (complex_coordinate_condition D.n ℝ → ℂ)} (v : RationalMatrixAlgebraConditions)
include v

theorem Ari_100.degree_arithmetic_action (h : Ari_100 D Γ 𝓕) {γ p} (g : γ ∈ Γ) (u : p ∈ D.X) : D.sd (arithmeticAction_1 γ p) ≤ D.sd p :=
  have k := h.affine_lie_morphism_of_torsion_fixed _ p (L.lie_compatible_of_small_range (L.small_range_sequence_of_det u))
  (h.linearized_chart_bound v (h.exists_local_analytic_factorization v u).1.1 (h.exi_104 k.1.1 g (h.exists_local_analytic_factorization v u).1.2)).trans k.2.le
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : complex_coordinate_condition D.n ℝ} (h : analytic_polynomial_principle e) (u : x ∈ D.X)
include h u
theorem valuation_bound_le_dimension_add {K y z} (k : D'.lie_subspace_compatible K y) (m : z ∈ D'.analytic_sequence_of_auxiliary_hypotheses K y) : E.sd (bound_succ_of_transfer e x z) ≤ E.sd (bound_succ_of_transfer e x y) + D'.dyadic_quadratic_valuation_bound K y := by
  have r : derivation_residue_set (K.map ((append_linear_map ℚ e).comp (LinearMap.inr ℚ _ _))) = (derivation_residue_set K).map ((append_linear_map ℝ e).comp (LinearMap.inr ℝ _ _)) := by
    simp only [derivation_residue_set, Submodule.map_span, Submodule.map_coe, image_image]
    exact congrArg _ (image_congr fun a _ => (transfer_complexification 0 a).trans (congrArg (bound_succ_of_transfer e · _) (funext fun _ => Rat.cast_zero)))
  have n : E.lie_subspace_compatible (K.map ((append_linear_map ℚ e).comp (LinearMap.inr ℚ _ _))) (bound_succ_of_transfer e x y) := ⟨(mem_product_domain_iff h x y).2 ⟨u, k.1⟩, by
    rintro _ ⟨a, i, rfl⟩ _ ⟨b, j, rfl⟩
    exact ⟨_, k.2.1 a i b j, ((ad_pair_apply h 0 0 a b).trans (congrArg (bound_succ_of_transfer e · _) (mulVec_zero _))).symm⟩, fun a i => by
    obtain ⟨b, j, o⟩ := r.le (L.rational_cast_mem_real_span i)
    exact r.ge ⟨_, L.ad_mem_of_mem_derivation_residue k.2.2 b j, o ▸ ((ad_pair_apply h x 0 y b).trans (congrArg (bound_succ_of_transfer e · _) (mulVec_zero _))).symm⟩⟩
  obtain ⟨a, b⟩ := (v.polynomial_matrix_data_5 E _ _).2 n
  have w : bound_succ_of_transfer e x z ∈ E.analytic_sequence_of_auxiliary_hypotheses _ (bound_succ_of_transfer e x y) := ⟨(mem_product_domain_iff h x z).2 ⟨u, m.1⟩, L.derivation_residue_set_le_iff.2 (le_sup_left (b := E.subobject_of_weighted_submodule (bound_succ_of_transfer e x y)))
    (r.ge ⟨_, m.2, ((transfer_sub _ _ _ _).trans (congrArg (bound_succ_of_transfer e · _) (sub_self x))).symm⟩)⟩
  have c := (sandwiched_adjoint_mem (transform_subobject_le_lie (((v.polynomial_matrix_data_5 E _ _).1 a).1 _ w))).trans ((v.polynomial_continuity_2 E _ _ (L.lie_compatible_of_small_range a)).1 _ w).2.le
  have d : E.dyadic_quadratic_valuation_bound (K.map ((append_linear_map ℚ e).comp (LinearMap.inr ℚ _ _))) (bound_succ_of_transfer e x y) ≤ D'.dyadic_quadratic_valuation_bound K y := by
    refine Nat.div_le_div_right (le_trans (Submodule.finrank_mono fun t s => ?_)
      (Submodule.finrank_map_le ((append_linear_map ℝ e).comp (LinearMap.inr ℝ _ _)) (derivation_residue_set K ⊓ D'.pp y)))
    obtain ⟨p, i, rfl⟩ := r.le s.1
    exact ⟨p, ⟨i, ((transfer_mem_iff h (a := 0)).1 s.2).2⟩, rfl⟩
  change E.sd _ ≤ _ at c
  omega
theorem derivation_comparison_of_transcendence_basis (zp : matrix_differential_hypothesis_1) {Γ' Δ 𝓕' 𝓖} (g : subgroup_correspondence e Γ Γ' Δ) (a : Ari_100 D Γ 𝓕) (a' : Ari_100 D' Γ' 𝓕') (b : Ari_100 E Δ 𝓖) {V S}
    (w : SiegelGeometry.F.matrix_domain_condition D'.X 𝓕' V) (l : ∀ U y, D'.lie_subspace_compatible U y → V ⊆ mem_of_iterate_smul_relation Γ' (D'.analytic_sequence_of_auxiliary_hypotheses U y) → S ⊆ mem_of_iterate_smul_relation Γ' (D'.analytic_sequence_of_auxiliary_hypotheses U y)) :
    ∃ W, SiegelGeometry.F.Closed_1 D'.X 𝓕' W ∧ ¬ V ⊆ W ∧ ∀ T, (∃ U y, D'.lie_subspace_compatible U y ∧ T = mem_of_iterate_smul_relation Γ' (D'.analytic_sequence_of_auxiliary_hypotheses U y)) →
      (T ∩ parameter_fiber D'.L D.L x).Nonempty → SiegelGeometry.F.dim D'.X 𝓕' V + SiegelGeometry.F.dim D'.X 𝓕' T < SiegelGeometry.F.dim D'.X 𝓕' S → V ∩ T ⊆ W := by
  obtain ⟨s, s1, s2⟩ := uniform_bounds_subset_of_nhds v h g a a' b u w
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := b.exists_common_exceptional_integer v zp s
  refine ⟨_, closed_fiber_of_closed h v g a' b map_zeta_ratio_inv_action u, fun l => determinant_product_equations_of_fintype (s2 Z map_zeta_ratio_inv_action l), ?_⟩
  rintro _ ⟨K, y, k, rfl⟩ ⟨_, ⟨β, i, p, j, rfl⟩, f⟩ d _ ⟨y2, γ, i', q, j', rfl⟩
  by_contra h_le_4472
  obtain ⟨T, t⟩ := (b.snd v).2 _ s
  have o : ∀ y ∈ V, bound_succ_of_transfer e x y ∈ uniform_arithmetic_bounds e (mem_of_iterate_smul_relation Γ {x}) V := fun y m => transfer_mem_product_iff.2 ⟨subset_group_saturation _ _ rfl, m⟩
  have com_109 := unit_equation_ratio_height_le _ (o _ y2) h_le_4472
  rw [defect_eq_dim_sub_of_is_least v.n1 b.n t] at com_109
  obtain ⟨G, m, rfl, c⟩ := addition_formula_derivatives h v g a' b t.1.1 w (fun y m => t.1.2 (o y m)) y2
  rw [(b.affine_lie_morphism_of_torsion_fixed _ _ (L.lie_compatible_of_small_range m)).2, paired_quadratic_form_add h m] at com_109
  rw [(a'.affine_lie_morphism_of_torsion_fixed _ _ k).2] at d
  have shifted_commutator_sandwich_eq_zero : D.sd x ≤ _ := sandwiched_adjoint_mem (transform_subobject_le_lie (small_range_sequence_restrict h m))
  have mul_106 := (bounded_arithmetic_theta_mono v.n1 a'.n (l _ _ (auxiliary_kernel_bound h m).1 c)).trans (a'.affine_lie_morphism_of_torsion_fixed _ _ (auxiliary_kernel_bound h m).1).2.le
  have mv : ∀ γ ∈ Γ', ∀ y ∈ D'.X, E.sd (bound_succ_of_transfer e x (arithmeticAction_1 γ y)) ≤ E.sd (bound_succ_of_transfer e x y) := fun γ i y j => by
    have := b.degree_arithmetic_action v ((g _).2 ⟨1, one_mem _, γ, i, rfl⟩) ((mem_product_domain_iff h x y).2 ⟨u, j⟩)
    rwa [arithmetic_action_block_sum, one_matrix_action] at this
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mv γ i' q j'.1
  have scaled_product_le_scaled_sq := mv _ (inv_mem i) _ (matrix_action_mem_of_maps_le v.lv (a'.g1 i) j.1)
  have connected_invariant_open_comparison := special_dimension_pair_le h u (matrix_action_mem_of_maps_le v.lv (a'.g1 i) j.1) f
  obtain ⟨n, card_orthogonal_set_le⟩ := (v.polynomial_continuity_2 D' K y k).1 p j
  have differential_generating_system_seven := valuation_bound_le_dimension_add v h u n (z := q) ⟨j'.1, by simpa using sub_mem j'.2 j.2⟩
  rw [inverse_action_action] at scaled_product_le_scaled_sq
  omega
omit h u in
theorem finite_bound_of_arithmetic (zp : matrix_differential_hypothesis_1) (h : Ari_100 D Γ 𝓕) : finite_index_condition_63 D.L D.y₀ Γ := fun m L' P p V S w s => by
  obtain ⟨E, e, valuation_bound_polynomial_eval⟩ := deriv_eval_eq_sum_linear_coeff_mul_deriv ⟨m, L', P, p⟩ D
  have a := exists_uniform_integral_span_bound v.lv ((v.reindex_sigma_of_admissible ⟨m, L', P, p⟩).1 3 three_pos)
  obtain ⟨Δ, g, b⟩ := exists_compatible_arithmetic_subgroup valuation_bound_polynomial_eval v a h.ar
  unfold matrix_domain_condition at w
  unfold real_coordinate_set_condition at s ⊢
  unfold dim exists_convex_interpolation_data matrix_domain_condition
  rw [h.e] at w ⊢
  rw [conjugate_projector_eq] at s ⊢
  exact derivation_comparison_of_transcendence_basis v valuation_bound_polynomial_eval (exists_valuation_adapted_coordinates _) zp g (field_tower_polynomial_criterion v a) h (field_tower_polynomial_criterion v b) w fun U y k l => s.2 ⟨⟨U, y, k, rfl⟩, l⟩

end finite_scale_index.WeightedAutomorphyFactor
