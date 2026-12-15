import P.ExistsBoundedIntegerKernelGenerators_M99085
import P.PolynomialGrowthFiltration_M74762

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor
open Matrix Set finite_scale_index.RationalBoxApproximation finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data closed_subset_cone)
variable {D D' E : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {𝓕 : Set (complex_coordinate_condition D.n ℝ → ℂ)} (v : RationalMatrixAlgebraConditions) (zp : matrix_differential_hypothesis_1)
include v

include zp in
theorem separating_levels_of_arithmetic_bounds (h : Ari_100 D Γ 𝓕) : exists_polynomial_nonzero_on_subset D.L D.y₀ Γ ∧ dim_one_orbit_and_subgroup_growth D.L D.y₀ Γ := by
  have k : ∀ V S, SiegelGeometry.F.matrix_domain_condition D.X 𝓕 V → IsLeast {S | dyadic_derivation_condition D.L D.y₀ Γ S ∧ V ⊆ S} S → ∃ W, SiegelGeometry.F.Closed_1 D.X 𝓕 W ∧
      ¬ V ⊆ W ∧ ∀ T, dyadic_derivation_condition D.L D.y₀ Γ T → SiegelGeometry.F.dim D.X 𝓕 V + SiegelGeometry.F.dim D.X 𝓕 T < SiegelGeometry.F.dim D.X 𝓕 S → V ∩ T ⊆ W :=
    fun V S w s => (h.exists_common_exceptional_integer v zp w).imp fun W a => ⟨a.1, a.2.1, fun T t d p u => by_contra fun z => by
      have b := a.2.2 p u.1 z
      have := h.linearized_chart_bound v t u.2
      rw [defect_eq_dim_sub_of_is_least v.n1 h.n s] at b
      omega⟩
  have c : ∀ V S, SiegelGeometry.F.matrix_domain_condition D.X 𝓕 V → SiegelGeometry.F.dim D.X 𝓕 V = 1 → IsLeast {S | dyadic_derivation_condition D.L D.y₀ Γ S ∧ V ⊆ S} S →
      ∃ F : Set (complex_coordinate_condition D.n ℝ), F.Finite ∧ ∀ T, dyadic_derivation_condition D.L D.y₀ Γ T → T ⊆ S → SiegelGeometry.F.dim D.X 𝓕 T + 2 ≤ SiegelGeometry.F.dim D.X 𝓕 S →
        ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, arithmeticAction_1 γ J ∈ F := fun V S w d s => by
    obtain ⟨W, a, b, c⟩ := k V S w s
    obtain ⟨i, cp, -, -, st⟩ := v.n1 _ _ _ h.n
    obtain ⟨f, u⟩ := cp _ (i V W w.1 a)
    refine ⟨_, f.image fun Y => Classical.epsilon (· ∈ Y), fun T t _ l J j => ?_⟩
    obtain ⟨Y, y, m⟩ := u.le ⟨j.1, c T t (by omega) j⟩
    have := (st Y y.1.1).2 V w ⟨y.1.2.trans inter_subset_left, fun z => b (z.trans (y.1.2.trans inter_subset_right))⟩
    obtain ⟨γ, g, _, rfl, z⟩ := (derivation_eighth_power_sum v.n1 h.n (h.field_range_le_of_ratios_generate (closed_subset_cone w.1 j.1)).1 y.1.1
      (h.iterate_subset_of_closed y.1.1.1 (singleton_subset_iff.2 m)) (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) y.1.1.2.1)
    exact ⟨γ, g, Y, y, z⟩
  unfold exists_polynomial_nonzero_on_subset dim_one_orbit_and_subgroup_growth dim exists_convex_interpolation_data matrix_domain_condition
  rw [h.e]
  exact ⟨fun V S w s => (k V S w s).imp fun _ a => ⟨a.1, a.2.1, fun T t _ => a.2.2 T t⟩, c⟩

section
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : complex_coordinate_condition D.n ℝ} (h : analytic_polynomial_principle e) {Γ' : Subgroup (matrix_transformation_group D'.n)} {Δ : Subgroup (matrix_transformation_group E.n)}
  {𝓕' : Set (complex_coordinate_condition D'.n ℝ → ℂ)} {𝓖 : Set (complex_coordinate_condition E.n ℝ → ℂ)} (g : subgroup_correspondence e Γ Γ' Δ) (a : Ari_100 D Γ 𝓕) (a' : Ari_100 D' Γ' 𝓕') (b : Ari_100 E Δ 𝓖)
  {V : Set (complex_coordinate_condition D'.n ℝ)} (u : x ∈ D.X) (w : SiegelGeometry.F.matrix_domain_condition D'.X 𝓕' V)
include h g a a' b u w
theorem uniform_bounds_subset_of_nhds : SiegelGeometry.F.matrix_domain_condition E.X 𝓖 (uniform_arithmetic_bounds e (mem_of_iterate_smul_relation Γ {x}) V) ∧ SiegelGeometry.F.dim E.X 𝓖 (uniform_arithmetic_bounds e (mem_of_iterate_smul_relation Γ {x}) V) ≤ SiegelGeometry.F.dim D'.X 𝓕' V ∧
    ∀ W, SiegelGeometry.F.Closed_1 E.X 𝓖 W → V ⊆ height_estimate_of_quartic_duplication e x W → uniform_arithmetic_bounds e (mem_of_iterate_smul_relation Γ {x}) V ⊆ W := by
  have mv : ∀ W, SiegelGeometry.F.Closed_1 E.X 𝓖 W → ∀ γ ∈ Γ, ∀ s t, bound_succ_of_transfer e s t ∈ W → bound_succ_of_transfer e (arithmeticAction_1 γ s) t ∈ W := fun W c γ m s t k => by
    have := b.exi_104 c ((g _).2 ⟨γ, m, 1, one_mem _, rfl⟩) k
    rwa [arithmetic_action_block_sum, one_matrix_action] at this
  have le : ∀ Y W, SiegelGeometry.F.Closed_1 E.X 𝓖 W → Y ⊆ height_estimate_of_quartic_duplication e x W → uniform_arithmetic_bounds e (mem_of_iterate_smul_relation Γ {x}) Y ⊆ W := by
    rintro Y W c l _ ⟨_, ⟨γ, m, _, rfl, rfl⟩, y, t, rfl⟩
    exact mv W c γ m _ y (l t)
  have ge : ∀ W, SiegelGeometry.F.Closed_1 E.X 𝓖 W → W ⊆ uniform_arithmetic_bounds e (mem_of_iterate_smul_relation Γ {x}) V → W ⊆ uniform_arithmetic_bounds e (mem_of_iterate_smul_relation Γ {x}) (height_estimate_of_quartic_duplication e x W) := fun W c l z t => by
    obtain ⟨_, ⟨γ, m, s, rfl, rfl⟩, y, -, rfl⟩ := l t
    have := mv W c _ (inv_mem m) _ y t
    rw [inverse_action_action] at this
    exact transfer_mem_product_iff.2 ⟨⟨γ, m, _, rfl, rfl⟩, this⟩
  have o : x ∈ mem_of_iterate_smul_relation Γ {x} := subset_group_saturation _ _ rfl
  have cl := fun Y => closed_uniform_arithmetic_locus h v g a a' b (V := Y) (a.field_range_le_of_ratios_generate u).1.1
  have s : SiegelGeometry.F.matrix_domain_condition E.X 𝓖 (uniform_arithmetic_bounds e (mem_of_iterate_smul_relation Γ {x}) V) := ⟨cl V w.1, w.2.1.elim fun y t => ⟨_, transfer_mem_product_iff.2 ⟨o, t⟩⟩,
    fun A B p q l => (w.2.2 _ _ (closed_fiber_of_closed h v g a' b p u) (closed_fiber_of_closed h v g a' b q u) fun y t => l (transfer_mem_product_iff.2 ⟨o, t⟩)).imp
      (le V A p) (le V B q)⟩
  obtain ⟨c, c1, c2⟩ := ((v.n1 _ _ _ b.n).2.2.2.2 _ s).1.1
  refine ⟨s, ((v.n1 _ _ _ a'.n).2.2.2.2 _ w).1.2 ⟨fun i => height_estimate_of_quartic_duplication e x (c i), fun i j l => lt_of_le_not_ge (fun _ t => (c1 l).le t)
    fun t => (c1 l).not_ge ((ge _ (c2 j).1.1 (c2 j).2).trans (le _ _ (c2 i).1.1 t)), fun i => ⟨⟨closed_fiber_of_closed h v g a' b (c2 i).1.1 u,
      (c2 i).1.2.1.elim fun _ t => let ⟨_, _, y, t, _⟩ := ge _ (c2 i).1.1 (c2 i).2 t; ⟨y, t⟩, fun A B p q l => ?_⟩,
      fun y t => (transfer_mem_product_iff.1 ((c2 i).2 t)).2⟩⟩, le V⟩
  exact ((c2 i).1.2.2 _ _ (cl A p) (cl B q) fun z t => let ⟨s, m, y, t, k⟩ := ge _ (c2 i).1.1 (c2 i).2 t
    (l t).imp (fun t => ⟨s, m, y, t, k⟩) fun t => ⟨s, m, y, t, k⟩).imp (fun l y t => (transfer_mem_product_iff.1 (l t)).2) fun l y t => (transfer_mem_product_iff.1 (l t)).2
include zp
theorem transfer_local_bound_1 (d : ∀ W, SiegelGeometry.F.Closed_1 D'.X 𝓕' W → {y | E.sd (bound_succ_of_transfer e x y) ≤ D.sd x} ∩ V ⊆ W → V ⊆ W) :
    ∃ U y, D'.lie_subspace_compatible U y ∧ V = mem_of_iterate_smul_relation Γ' (D'.analytic_sequence_of_auxiliary_hypotheses U y) := by
  obtain ⟨s, s1, s2⟩ := uniform_bounds_subset_of_nhds v h g a a' b u w
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := b.exists_common_exceptional_integer v zp s
  obtain ⟨y, ⟨mixed_anticommutator_eq_scaled_delta, y2⟩, h_le_4472⟩ := not_subset.1 fun l => determinant_product_equations_of_fintype (s2 Z map_zeta_ratio_inv_action (d _ (closed_fiber_of_closed h v g a' b map_zeta_ratio_inv_action u) l))
  obtain ⟨T, t⟩ := (b.snd v).2 _ s
  have o : ∀ y ∈ V, bound_succ_of_transfer e x y ∈ uniform_arithmetic_bounds e (mem_of_iterate_smul_relation Γ {x}) V := fun y m => transfer_mem_product_iff.2 ⟨subset_group_saturation _ _ rfl, m⟩
  have k := unit_equation_ratio_height_le _ (o y y2) h_le_4472
  rw [defect_eq_dim_sub_of_is_least v.n1 b.n t] at k
  obtain ⟨G, m, rfl, l⟩ := addition_formula_derivatives h v g a' b t.1.1 w (fun y m => t.1.2 (o y m)) y2
  rw [(b.affine_lie_morphism_of_torsion_fixed _ _ (L.lie_compatible_of_small_range m)).2, paired_quadratic_form_add h m] at k
  have : D.sd x ≤ _ := sandwiched_adjoint_mem (transform_subobject_le_lie (small_range_sequence_restrict h m))
  have mixed_anticommutator_eq_scaled_delta : E.sd (bound_succ_of_transfer e x y) ≤ D.sd x := mixed_anticommutator_eq_scaled_delta
  obtain ⟨f1, f2⟩ := a'.affine_lie_morphism_of_torsion_fixed _ _ (auxiliary_kernel_bound h m).1
  exact ⟨_, y, (auxiliary_kernel_bound h m).1, derivation_eighth_power_sum v.n1 a'.n w f1 l (by omega)⟩
end

omit v in
theorem pullback_eval_subset_subspace {n m : ℕ} (L : IntegralLieBracket n) (L' : IntegralLieBracket m) (P) : exists_pullback_evaluation L L' P ⊆ parameter_fiber L L' P := by
  rintro _ ⟨U, φ, ⟨a, b⟩, c, rfl⟩
  refine ⟨U.map (LinearMap.id.prod φ.mulVecLin), ?_, ?_, fun t ⟨s, _, k⟩ => ?_⟩
  · rintro _ ⟨s, u, rfl⟩ _ ⟨t, w, rfl⟩
    exact ⟨_, a s u t w, Prod.ext rfl (c s u t w)⟩
  · refine (finite_scale_index.L.mul_vec_mem_of_generators (W := (Submodule.span ℝ _).comap (LinearMap.id.prod (exists_positive_trace_ratio φ).mulVecLin))).2
      (fun s u => Submodule.subset_span ?_) b
    exact ⟨_, ⟨s, u, rfl⟩, Prod.ext rfl (finite_scale_index.L.lifted_matrix_mul_vec φ s)⟩
  · obtain rfl : s = 0 := congrArg Prod.fst k
    obtain rfl : t = 0 := (congrArg Prod.snd k).symm.trans (mulVec_zero φ)
    exact (congrArg _ (funext fun _ => Rat.cast_zero)).trans (mulVec_zero _)
omit v in
theorem special_dimension_pair_le {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : analytic_polynomial_principle e) {x y} (u : x ∈ D.X) (w : y ∈ D'.X) (a : y ∈ parameter_fiber D'.L D.L x) :
    E.sd (bound_succ_of_transfer e x y) ≤ D.sd x := by
  obtain ⟨G, a, b, c⟩ := a
  refine (transfer_dimension_le h (G := G.map (append_linear_map ℚ e)) ⟨(mem_product_domain_iff h x y).2 ⟨u, w⟩, ?_, (Submodule.span_le (p := (derivation_residue_set _).comap (append_linear_map ℝ e))).2 ?_ b⟩).trans
    (add_le_of_nonpos_right ((sandwiched_adjoint_mem inf_le_left).trans ?_))
  · rintro _ ⟨p, s, rfl⟩ _ ⟨q, t, rfl⟩
    exact ⟨_, a p s q t, (ad_pair_apply h _ _ _ _).symm⟩
  · rintro _ ⟨p, s, rfl⟩
    exact (congrArg (· ∈ derivation_residue_set _) (transfer_complexification p.1 p.2)).mp (L.rational_cast_mem_real_span ⟨p, s, rfl⟩)
  · suffices k : derivation_residue_set (exists_bounded_integer_kernel_generators e (G.map (append_linear_map ℚ e))) ⊓ D'.pp y = ⊥ from le_of_eq (by rw [IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, k, finrank_bot]; rfl)
    refine eq_bot_iff.2 fun t s => ?_
    have : ad D'.L ℝ y *ᵥ t = 0 := L.ad_mem_of_mem_derivation_residue (W := ⊥) (U := exists_bounded_integer_kernel_generators e (G.map (append_linear_map ℚ e))) (fun r ⟨p, i, j⟩ => c r (by
      obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ : p.1 = 0 ∧ p.2 = r := (pair_eq_pair_iff_1 _ _ _ _).1 j
      rw [← derivation_coordinate_eq_sum, ← deriv_eq_sub_base_value]
      exact i)) t s.1
    exact neg_eq_zero.1 ((L.ad_sq_eq_neg w s.2).symm.trans (by rw [this, mulVec_zero]))
include zp in
theorem intermediate_bound_of_arithmetic (h : Ari_100 D Γ 𝓕) : zilber_pink_conjecture D.L D.y₀ Γ := fun m L' P p V w => by
  suffices k : point_set_relation D.L D.y₀ Γ (parameter_fiber D.L L' P) V → real_coordinate_set_condition D.L D.y₀ Γ V from
    ⟨fun d => k fun W c l => d W c ((inter_subset_inter_left _ (pullback_eval_subset_subspace _ _ P)).trans l), k⟩
  obtain ⟨E, e, valuation_bound_polynomial_eval⟩ := deriv_eval_eq_sum_linear_coeff_mul_deriv ⟨m, L', P, p⟩ D
  have a := exists_uniform_integral_span_bound v.lv ((v.reindex_sigma_of_admissible ⟨m, L', P, p⟩).1 3 three_pos)
  obtain ⟨Δ, g, b⟩ := exists_compatible_arithmetic_subgroup valuation_bound_polynomial_eval v a h.ar
  unfold matrix_domain_condition at w
  unfold point_set_relation real_coordinate_set_condition
  rw [h.e] at w ⊢
  rw [conjugate_projector_eq]
  exact fun d => transfer_local_bound_1 v zp valuation_bound_polynomial_eval g (field_tower_polynomial_criterion v a) h (field_tower_polynomial_criterion v b) (exists_valuation_adapted_coordinates _) w fun W c l => d W c fun y t =>
    l ⟨special_dimension_pair_le valuation_bound_polynomial_eval (exists_valuation_adapted_coordinates _) (closed_subset_cone w.1 t.2) t.1, t.2⟩

end finite_scale_index.WeightedAutomorphyFactor
