import P.MapCoefficientsOfAlgebraCompatibility_M60563
import P.ExistsBoundedAnnihilatorOfAeval_M13361
import P.ExistsUniformTraceBound_M21989

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.exponential_coordinate_list
open Matrix Complex finite_scale_index Filter Topology Module PeriodDomainRepresentation ArithmeticMatrix.L
open SiegelGeometry (WittCoordinateLift stacked_period_matrix disjoint_average_norm_dist_bounds)
open is_admissible_matrix (local_component_lifting theta_coordinate_value_pow_four_transform exists_homogeneous_of_bounded_polynomial)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {T T' Y Y' : WittCoordinateLift (g + r)} {B : PeriodDomainRepresentation g} {x : B.P r}

def Bou_100 (T T' Y : WittCoordinateLift (g + r)) : Prop := ∃ k : WittCoordinateLift (g + r), k.det ≠ 0 ∧ stacked_period_matrix T' * k = exists_homogeneous_of_bounded_polynomial T * fromRows (1 : WittCoordinateLift (g + r)) Y
theorem Bou_100.norm_bound_operator_action (d : (exists_homogeneous_of_bounded_polynomial T).det ≠ 0) (h : Bou_100 T T' Y) : ((exists_homogeneous_of_bounded_polynomial T)⁻¹ * stacked_period_matrix T').toRows₁.det ≠ 0 ∧
    Y * ((exists_homogeneous_of_bounded_polynomial T)⁻¹ * stacked_period_matrix T').toRows₁ = ((exists_homogeneous_of_bounded_polynomial T)⁻¹ * stacked_period_matrix T').toRows₂ := by
  obtain ⟨k, -, e⟩ := h
  replace e := congrArg (fun X : Matrix (SiegelGeometry.power_series_order_ideal (g + r)) (Fin (g + r)) ℂ => (exists_homogeneous_of_bounded_polynomial T)⁻¹ * X) e
  simp only [← Matrix.mul_assoc, nonsing_inv_mul _ d.isUnit, Matrix.one_mul] at e
  rw [← fromRows_toRows ((exists_homogeneous_of_bounded_polynomial T)⁻¹ * stacked_period_matrix T'), fromRows_mul, fromRows_ext_iff] at e
  exact ⟨det_ne_zero_of_right_inverse e.1, by rw [← e.2, mul_assoc, mul_eq_one_comm.1 e.1, mul_one]⟩
theorem Bou_100.lift_unique_of_jacobian (d : (exists_homogeneous_of_bounded_polynomial T).det ≠ 0) (h : Bou_100 T T' Y) (h' : Bou_100 T T' Y') : Y = Y' :=
  ((isUnit_iff_isUnit_det _).2 (h.norm_bound_operator_action d).1.isUnit).mul_right_cancel ((h.norm_bound_operator_action d).2.trans (h'.norm_bound_operator_action d).2.symm)
theorem Bou_100.integral_factor_of_commuting_transform (h : Bou_100 T T' Y) : local_component_lifting T' * (1 + local_component_lifting Y) = local_component_lifting T + disjoint_average_norm_dist_bounds (local_component_lifting T) * local_component_lifting Y := by
  obtain ⟨k, -, e⟩ := h
  have n : ∀ (i : Fin g) (j : Fin r), Fin.natAdd g j ≠ Fin.castAdd r i := fun i j e => by have := congrArg Fin.val e; simp at this; omega
  rw [exists_homogeneous_of_bounded_polynomial, fromCols_mul_fromRows, Matrix.mul_one, stacked_period_matrix, fromRows_mul, Matrix.one_mul] at e
  have e1 : ∀ i j, k (Fin.castAdd r i) (Fin.castAdd r j) = (1 + local_component_lifting Y) i j := fun i j => by
    simpa [mul_apply, Fin.sum_univ_add, stacked_period_matrix, is_admissible_matrix.low, local_component_lifting, one_apply] using congrFun (congrFun e (.inr (Fin.castAdd r i))) (Fin.castAdd r j)
  have e2 : ∀ i j, k (Fin.natAdd g i) (Fin.castAdd r j) = 0 := fun i j => by
    simpa [mul_apply, Fin.sum_univ_add, stacked_period_matrix, is_admissible_matrix.low, one_apply, n] using congrFun (congrFun e (.inr (Fin.natAdd g i))) (Fin.castAdd r j)
  ext i j
  simpa [mul_apply, Fin.sum_univ_add, stacked_period_matrix, is_admissible_matrix.low, local_component_lifting, disjoint_average_norm_dist_bounds, e1, e2, (n _ _).symm] using
    congrFun (congrFun e (.inl (Fin.castAdd r i))) (Fin.castAdd r j)

theorem valuation_cover_of_finite_family (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (h : x ∈ B.X r) : ∃ (m : ℕ) (ch : B.P r → Fin m ⊕ Fin B.D.n → ℂ) (V₀ V φ : _)
    (Y : (Fin m → ℂ) →ₗ[ℂ] WittCoordinateLift (g + r)) (L : _ →ₗ[ℂ] complex_coordinate_condition B.E.n ℂ), GradedAnalyticSystem (B.X r) x smooth_transition_chain_rule ch V₀ V φ ∧ (∀ v, v ∘ Sum.inr = 0 → v ∈ V) ∧
    (∀ z ∈ B.X r, L (ch z) = B.E.co (B.image_kernel_factorizations x) (B.image_kernel_factorizations z) ∧ ch z ∘ Sum.inr = B.D.co x.2 z.2 ∧ ∀ w, ch z ∘ Sum.inl = w ↔ Bou_100 x.1 z.1 (Y w)) ∧
    ∀ 𝔨, is_admissible_matrix.lie_subspace_compatible 𝔨 x.1 → ∃ U : Submodule ℂ (Fin m → ℂ), finrank ℂ U = is_admissible_matrix.dyadic_quadratic_valuation_bound 𝔨 x.1 ∧
      ∀ z ∈ B.X r, z.1 ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔨 x.1 ↔ ch z ∘ Sum.inl ∈ U := by
  obtain ⟨𝔭, p, q⟩ := (a.l.module_condition_1 g r).2.1
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, -⟩ := q _ h.1
  obtain ⟨Ω, Φ, Ξ, ⟨o, commuting_span_involution_bound, zero_dependent_over_transport, h_loc_6272, im⟩, ana_103, ind, definable_coordinate_bounds, -, sub⟩ := a.l.admissible_continuity g r 𝔭 _ (bracket_quadratic_form_le.exists_spanning_field_generators a.l)
  have d := (a.l.analytic_matrix_condition_20 g r _ h.1).1
  have frame_residual : B.D.y₀ ∈ B.D.X := mem_connectedComponentIn B.D.mem
  let Y := Fintype.linearCombination ℂ Ξ
  have iY : Function.Injective Y := (injective_iff_map_eq_zero Y).2 fun w e => funext (Fintype.linearIndependent_iff.1 ind w e)
  replace definable_coordinate_bounds : ∀ w ∈ Ω, Bou_100 x.1 (Φ w) (Y w) := definable_coordinate_bounds
  let ω := Function.invFunOn Φ Ω
  have tez_100 : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ω T ∈ Ω ∧ Φ (ω T) = T := fun T m => Function.invFunOn_pos ((im.trans definable_formula_exists_arrays).ge m)
  have twm_100 : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, Bou_100 x.1 T (Y (ω T)) := fun T m => by simpa only [(tez_100 T m).2] using definable_coordinate_bounds _ (tez_100 T m).1
  have analytic_tensor_entry : ∀ w ∈ Ω, Φ w ∈ theta_coordinate_value_pow_four_transform g r ∧ ω (Φ w) = w := fun w m =>
    have := (im.trans definable_formula_exists_arrays).le ⟨w, m, rfl⟩
    ⟨this, iY ((twm_100 _ this).lift_unique_of_jacobian d (definable_coordinate_bounds w m))⟩
  obtain ⟨b, -, s⟩ := fib_100.coordinate_neighborhood.exists_differential_span_certificate_1 B.real_bound_of_theta_relations
  obtain ⟨Λ, hΛ⟩ := coordinate_extensionality s a.G.f.coefficient_norm_1 a.G.f.matrix_polynomials y.ch y.aut (τ := local_component_lifting x.1) h.1.2
  obtain ⟨ψ, hψ⟩ := exists_analytic_coordinate_factorization fun k => analytic_orbit_coordinates_comp y.ch y.aut h.2 frame_residual (p := id) (fun _ => id) (.wei_100 fun i => .reindex_bounded_family (coordinate_mem_frame i)) (LinearMap.proj k)
  obtain ⟨l, hl⟩ := Y.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 iY)
  let ch := fun z : B.P r => Sum.elim (ω z.1) (B.D.co x.2 z.2)
  have imaginary_part_valuation : ch '' B.X r = LinearMap.funLeft ℝ ℂ Sum.inl ⁻¹' Ω ∩ LinearMap.funLeft ℝ ℂ Sum.inr ⁻¹' (B.D.co x.2 '' B.D.X) :=
    Set.ext fun v => ⟨fun ⟨z, m, e⟩ => e ▸ ⟨(tez_100 _ m.1).1, _, m.2, rfl⟩, fun ⟨m, u, m', e⟩ => ⟨(Φ _, u), ⟨(analytic_tensor_entry _ m).1, m'⟩,
      funext (Sum.rec (congrFun (analytic_tensor_entry _ m).2) (congrFun e))⟩⟩
  have matrix_reduction_of_auxiliary_bounds : ∀ {α β : Type} (f : α → β) (v : β → ℂ), Tendsto (· ∘ f) (𝓝 v) (𝓝 (v ∘ f)) := fun f v =>
    (continuous_pi fun i => continuous_apply (f i)).tendsto v
  have is_term_eval_section : ∀ {α β : Type} [Fintype α] [Fintype β] (f : α → β) (v : β → ℂ), AnalyticAt ℂ (fun v : β → ℂ => v ∘ f) v := fun f v =>
    (LinearMap.toContinuousLinearMap (LinearMap.funLeft ℂ ℂ f)).analyticAt v
  let F := fun {α : Type} u => (LinearMap.eqLocus (B.D.pm u).mulVecLin .id).comap (LinearMap.funLeft ℂ ℂ (Sum.inr (α := α)))
  refine ⟨_, ch, LinearMap.eqLocus (LinearMap.funLeft ℂ ℂ (Sum.inl ∘ Prod.swap)) (LinearMap.funLeft ℂ ℂ Sum.inl) ⊓ F B.D.y₀, F x.2,
    fun v => Sum.elim (is_admissible_matrix.zpow_mul_mem_padic_int_iff (Φ (v ∘ Sum.inl))) (ψ (v ∘ Sum.inr)), Y, fib_100.BoundedMatrixComparison.append_linear_map ℂ B.e ∘ₗ LinearMap.prod
      (Λ ∘ₗ ⟨⟨local_component_lifting, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ Y ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inl) (LinearMap.funLeft ℂ ℂ Sum.inr),
    ⟨h, funext (Sum.rec (congrFun ((congrArg ω h_loc_6272).symm.trans (analytic_tensor_entry 0 zero_dependent_over_transport).2)) (congrFun co_self)), fun z m z' m' e => Prod.ext ?g1
      (base_coordinates_injective y.ch y.aut h.2 m.2 m'.2 (congrArg (· ∘ Sum.inr) e)), imaginary_part_valuation ▸ (commuting_span_involution_bound.linear_preimage _).inter
        ((convex_coordinate_image y.hc y.coe h.2).linear_preimage _), fun z m => ⟨(eventually_mem_coordinate_image y.ch h.2 m.2).1, ?g2⟩,
      ⟨fun z m => ⟨funext fun i => m.1.1.apply i.1 i.2, (eventually_mem_coordinate_image y.ch frame_residual m.2).1⟩, ?lift_compatibility_of_intertwining⟩, .wei_100 (Sum.rec (fun i => ?level_subgroup_of_matrix_and_polynomial) fun i => ?polynomial_bound_of_joint_filtration),
      fun z m => ⟨analyticAt_pi_iff.2 (Sum.rec (fun i => ?determinant_bounds_of_local_subgroups) fun i => ?continuous_polynomial_of_lie_reduction), ?matrix_bound_of_auxiliary_estimates⟩⟩, fun v e => ?local_valuation_bound_holds_2,
    fun z m => ⟨?le_add_left_1, rfl, fun w => ⟨fun e => e ▸ twm_100 _ m.1, fun e => iY ((twm_100 _ m.1).lift_unique_of_jacobian d e)⟩⟩, fun 𝔨 n => ?bracket_mem_second_step⟩
  case g1 => exact (tez_100 _ m.1).2.symm.trans ((congrArg (fun v => Φ (v ∘ Sum.inl)) e).trans (tez_100 _ m'.1).2)
  case g2 =>
    rw [imaginary_part_valuation]
    filter_upwards [(matrix_reduction_of_auxiliary_bounds Sum.inl (ch z)).eventually (o.mem_nhds (tez_100 _ m.1).1), (matrix_reduction_of_auxiliary_bounds Sum.inr (ch z)).eventually (eventually_mem_coordinate_image y.ch h.2 m.2).2]
      with v i j k using ⟨i, j k⟩
  case lift_compatibility_of_intertwining =>
    filter_upwards [(matrix_reduction_of_auxiliary_bounds Sum.inr (smooth_transition_chain_rule x)).eventually (eventually_mem_coordinate_image y.ch frame_residual h.2).2, ((continuous_pi fun i => continuous_pi fun j =>
      continuous_apply (Sum.inl (Fin.castAdd r i, Fin.castAdd r j))).tendsto (smooth_transition_chain_rule x)).eventually
        (differential_continuity_condition.ClosedProjectiveEmbedding.aeval_orthogonal_splitting ((differential_continuity_condition.ClosedProjectiveEmbedding.auxiliary_substitution_eq_2 h.1.2).symm ▸ h.1.2))] with v i j k
    obtain ⟨u, m, e⟩ := i k.2
    have s : ∀ i j, v (.inl (j, i)) = v (.inl (i, j)) := fun i j => congrFun k.1 (i, j)
    refine ⟨(of fun i j => v (.inl (i, j)), u), ⟨⟨Matrix.ext s, ?_⟩, m⟩, funext (Sum.rec (fun _ => rfl) (congrFun e))⟩
    convert j using 1
    ext i j
    simp only [differential_continuity_condition.ClosedProjectiveEmbedding.auxiliary_polynomial_substitution_1, of_apply, submatrix_apply, s (Fin.castAdd r i)]
    ring
  case level_subgroup_of_matrix_and_polynomial =>
    have tendsto_inv_pow_at_top_zero : is_analytic_over (exists_intermediate_field_with_indep_generators (B.X r) smooth_transition_chain_rule) fun z => stacked_period_matrix z.1 :=
      .wei_100 (Sum.rec (fun i => .wei_100 fun j => .reindex_bounded_family (coordinate_mem_frame (Sum.inl (i, j)))) fun i => .const ((1 : WittCoordinateLift (g + r)) i))
    have r1 := tendsto_inv_pow_at_top_zero.polynomial_expression_bound_map_of_monomials (mulLeftLinearMap _ ℂ (exists_homogeneous_of_bounded_polynomial x.1)⁻¹)
    have r2 : is_analytic_over (exists_intermediate_field_with_indep_generators (B.X r) smooth_transition_chain_rule) fun z => Y (ω z.1) := .wei_100 fun i => .solve (M := fun z : B.P r => ((exists_homogeneous_of_bounded_polynomial x.1)⁻¹ * stacked_period_matrix z.1).toRows₁ᵀ)
      (b := fun z : B.P r => ((exists_homogeneous_of_bounded_polynomial x.1)⁻¹ * stacked_period_matrix z.1).toRows₂ i)
      (.wei_100 fun i => .wei_100 fun j => .reindex_bounded_family (r1 (entryLinearMap ℂ ℂ (Sum.inl j) i))) (.wei_100 fun j => .reindex_bounded_family (r1 (entryLinearMap ℂ ℂ (Sum.inr i) j)))
      fun z m => ⟨(det_transpose _).trans_ne ((twm_100 _ m.1).norm_bound_operator_action d).1, (mulVec_transpose _ _).trans (congrFun ((twm_100 _ m.1).norm_bound_operator_action d).2 i)⟩
    replace r2 := (r2.polynomial_expression_bound_map_of_monomials l).polynomial_expression_bound_map_of_monomials (LinearMap.proj i)
    simp only [← LinearMap.comp_apply l, hl] at r2
    exact r2
  case polynomial_bound_of_joint_filtration =>
    exact (analytic_orbit_coordinates_comp y.ch y.aut frame_residual h.2 (S := B.X r) (c := smooth_transition_chain_rule) (fun _ m => m.2) (.wei_100 fun i => .reindex_bounded_family (coordinate_mem_frame (Sum.inr i)))).polynomial_expression_bound_map_of_monomials (LinearMap.proj i)
  case determinant_bounds_of_local_subgroups => exact (ana_103 i.1 i.2 _ (tez_100 _ m.1).1).comp_of_eq (is_term_eval_section Sum.inl (ch z)) rfl
  case continuous_polynomial_of_lie_reduction => exact (analyticAt_pi_iff.1 (hψ _ m.2).1 i).comp_of_eq (is_term_eval_section Sum.inr (ch z)) rfl
  case matrix_bound_of_auxiliary_estimates => exact congrArg₂ Sum.elim (congrArg is_admissible_matrix.zpow_mul_mem_padic_int_iff (tez_100 _ m.1).2) (hψ _ m.2).2
  case local_valuation_bound_holds_2 =>
    change B.D.pm x.2 *ᵥ (v ∘ Sum.inr) = v ∘ Sum.inr
    rw [e, mulVec_zero]
  case le_add_left_1 =>
    exact ((fib_100.BoundedMatrixComparison.product_chart_coordinate_action B.prod_map_permuted_ratio y.ch (indexed_comap_inf_mem h.1) (indexed_comap_inf_mem m.1) h.2 m.2).trans
      (congrArg (fib_100.BoundedMatrixComparison.bound_succ_of_transfer B.e · _) (hΛ _ m.1.2 _ (twm_100 _ m.1).integral_factor_of_commuting_transform))).symm
  case bracket_mem_second_step =>
    obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, -⟩ := sub 𝔨 n
    rw [inf_eq_right.2 fun A u => (p A).2 (n.2.1 A u)] at u1
    exact ⟨U, u1, fun z m => (tez_100 _ m.1).2.subst (motive := fun T => T ∈ _ ↔ _) (mem_subfield_of_algebraic_sequence _ (tez_100 _ m.1).1)⟩

theorem exists_analytic_chart (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (d : form_zero_locus_characterization) (h : x ∈ B.X r) : ∃ (m : ℕ) (ch : B.P r → Fin m ⊕ Fin B.D.n → ℂ) (V₀ V φ : _)
    (Y : (Fin m → ℂ) →ₗ[ℂ] WittCoordinateLift (g + r)), GradedAnalyticSystem (B.X r) x smooth_transition_chain_rule ch V₀ V φ ∧
    (∀ z ∈ B.X r, ch z ∘ Sum.inr = B.D.co x.2 z.2 ∧ ∀ w, ch z ∘ Sum.inl = w ↔ Bou_100 x.1 z.1 (Y w)) ∧
    ∀ l, lie_subspace_compatible l x → ∃ W ≤ V, finrank ℂ W = dyadic_quadratic_valuation_bound l x ∧ analytic_sequence_of_auxiliary_hypotheses l x = {z ∈ B.X r | ch z ∈ W} := by
  obtain ⟨m, ch, V₀, V, φ, Y, L, t, v0, c, sub⟩ := valuation_cover_of_finite_family a y h
  refine ⟨m, ch, V₀, V, φ, Y, t, fun z u => (c z u).2, fun l n => ?_⟩
  obtain ⟨U, -, u⟩ := sub _ n.1
  obtain ⟨n', e', -⟩ := (a.l.analytic_continuity_2 g r _ _ n.1).2.2.2.1 _ (lie_subspace_compatible_of_mem_1 a h.1)
  obtain ⟨U', r', u'⟩ := sub _ n'
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_kernel_factorization_preimage a d n
  have s := fun U n => (y.count_le_succ_height_mul_pi B.E U (B.image_kernel_factorizations x) n).2.2.2.2.2
  let p := LinearMap.funLeft ℂ ℂ (Sum.inl : Fin m → Fin m ⊕ Fin B.D.n)
  let W := V ⊓ (U.comap p ⊓ (B.E.slice l.2 (B.image_kernel_factorizations x)).comap L)
  have e : ∀ z ∈ B.X r, ch z ∈ W ↔ z ∈ analytic_sequence_of_auxiliary_hypotheses l x := fun z m => (and_iff_right (t.op z m).1).trans (and_congr (u z m).symm
    (((s _ n.2).1 _ (image_mem_iff_of_transform m)).trans (by rw [← (c z m).1]; rfl)).symm)
  have X : ∀ z ∈ analytic_sequence_of_auxiliary_hypotheses l x, z ∈ B.X r := fun z k => mem_of_image_kernel k.1.1 k.2.1
  refine ⟨W, inf_le_left, ?_, Set.ext fun z => ⟨fun k => ⟨X z k, (e z (X z k)).2 k⟩, fun k => (e z k.1).1 k.2⟩⟩
  have shifted_commutator_sandwich_eq_zero : W ⊓ LinearMap.ker L = U'.comap p ⊓ LinearMap.ker (LinearMap.funLeft ℂ ℂ Sum.inr) := by
    refine le_antisymm (t.le (inf_le_left.trans inf_le_left) fun z m k => ?_) (t.le (fun v k => v0 v k.2) fun z m k => ?_)
    · obtain ⟨i, j⟩ := (fib_100.BoundedMatrixComparison.pair_eq_pair_iff_1 _ _ _ _).1 (base_coordinates_injective y.ch y.aut (image_mem_iff_of_transform h) (image_mem_iff_of_transform m) (image_mem_iff_of_transform h)
        (((c z m).1.symm.trans k.2).trans co_self.symm))
      exact ⟨(u' z m).1 (e'.ge ⟨((e z m).1 k.1).1, analytic_sequence_of_component a h.1 m.1 (B.real_bound_of_theta_relations.2.2.2.2.1.injOn m.1.2 h.1.2 i)⟩),
        (c z m).2.1.trans (j ▸ co_self)⟩
    · obtain ⟨i, i'⟩ := e'.le ((u' z m).2 k.1)
      have j := ((lie_compatibility_and_bound_decomposition (B := B) a d (lie_subspace_compatible_of_mem_1 a h.1)).2.2 _ i').2
      rw [det_rename_update_eq_update_row, value_eq_of_sub_lt, le_bot_iff.1 (annihilator_le_subalgebra a), LieSubalgebra.bot_toSubmodule, Submodule.comap_bot, LinearMap.ker_eq_bot.2 B.real_bound_of_theta_relations.1, eq_zero_of_mem_bot_residue,
        Submodule.mem_bot, sub_eq_zero] at j
      have j' : B.image_kernel_factorizations z = B.image_kernel_factorizations x := congrArg₂ _ j (base_coordinates_injective y.ch y.aut h.2 m.2 h.2 (((c z m).2.1.symm.trans k.2).trans co_self.symm))
      exact ⟨(e z m).2 ⟨i, image_mem_iff_of_transform m, by rw [j', sub_self]; exact zero_mem _⟩, (c z m).1.trans (j' ▸ co_self)⟩
  have mul_106 : W.map L = B.E.slice (affine_lie_morphism_of_torsion_fixed l) (B.image_kernel_factorizations x) := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 (t.le inf_le_left fun z m k => ?_)) fun ζ k => ?_
    · exact (c z m).1.symm.subst (motive := (· ∈ _)) (((s _ f1).1 _ (image_mem_iff_of_transform m)).1 (f2 z ((e z m).1 k)))
    · obtain ⟨q, i, j⟩ := ((((tendsto_affine_line_zero _ ζ).eventually (eventually_mem_coordinate_image y.ch f1.1 f1.1).2).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {0}ᶜ))).exists
      obtain ⟨ξ, rfl⟩ := k.2
      rw [co_self, zero_add, mulVec_smul, mulVecLin_apply, mulVec_mulVec, (finite_scale_index.L.bounded_annihilator_idempotent f1.1).1] at i
      obtain ⟨b, i, i'⟩ := i rfl
      obtain ⟨z, o, rfl⟩ := map_ring_bifiltration_exp_mul_exp b (((s _ f1).1 b i).2 (i' ▸ Submodule.smul_mem _ q k))
      exact (Submodule.smul_mem_iff _ j).1 ⟨_, (e z (X z o)).2 o, (c z (X z o)).1.trans i'⟩
  rw [finrank_add_one_of_cyclic_ker L W, twice_valuation_bound_eq_lift_add_finrank a n.1.2.1, ← r', ← (s _ f1).2.1, shifted_commutator_sandwich_eq_zero, mul_106, finrank_add_one_of_cyclic_ker p, add_left_inj, ← zero_add (finrank ℂ U')]
  exact congrArg₂ _ (Submodule.finrank_eq_zero.2 (le_bot_iff.1 fun v k => funext (Sum.rec (congrFun k.2) (congrFun k.1.2))))
    (congrArg (fun U : Submodule ℂ (Fin m → ℂ) => finrank ℂ U)
      (le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_left) fun w k => ⟨Sum.elim w 0, ⟨k, rfl⟩, rfl⟩))

theorem analytic_of_height_hypotheses (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (d : form_zero_locus_characterization) : analytic_hypothesis_2 := fun g r B l x n => by
  obtain ⟨m, ch, V₀, V, φ, Y, t, c, s⟩ := exists_analytic_chart a y d (mem_of_image_kernel n.1.1 n.2.1)
  obtain ⟨W, w, k, e⟩ := s l n
  have ta : ∀ W ≤ V, sum_eval_partial_derivatives {z ∈ B.X r | ch z ∈ W} x = W.map (fderiv ℂ φ (ch x)).toLinearMap := fun W w => t.sum_eval_partial_derivatives w
  refine ⟨?_, ?_, fun l' n' => ?_, {P | ∀ z ∈ analytic_sequence_of_auxiliary_hypotheses l x, MvPolynomial.eval (smooth_transition_chain_rule z) P = 0}, fun _ => id, fun Δ u => ?_⟩
  · obtain ⟨Ω, Φ, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1, cubic_threshold_le, order_dvd_two_pow, mul_count_le_two_pow_succ, b, parameter_product_le_degree⟩ := t.exists_chart_for_parameter_fiber w k
    refine ⟨Ω, Φ, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1, cubic_threshold_le.trans e.symm, order_dvd_two_pow, mul_count_le_two_pow_succ, fun i => Y (b i ∘ Sum.inl), fun i => b i ∘ Sum.inr,
      fun u z m => (parameter_product_le_degree u z m).trans ?_⟩
    simp only [← map_smul, ← map_sum]
    rw [← (c z m).1]
    exact .trans (by simp [funext_iff]) (and_congr_left' ((c z m).2 _))
  · rw [e, ta W w, ← k, finrank_add_one_of_cyclic_ker (fderiv ℂ φ (ch x)).toLinearMap W, right_eq_add, Submodule.finrank_eq_zero]
    exact le_bot_iff.1 fun v i => t.restricted_derivative_kernel_trivial t.mem (w i.1) i.2
  · obtain ⟨W', w', -, e'⟩ := s l' n'
    rw [(analytic_set_eq_inter a n n').2, e, e', ta W w, ta W' w', ← Set.sep_and]
    refine (ta (W ⊓ W') (inf_le_left.trans w)).trans (le_antisymm (Submodule.map_inf_le _) ?_)
    rintro _ ⟨⟨v, i, rfl⟩, v', i', j⟩
    obtain rfl := sub_eq_zero.1 (t.restricted_derivative_kernel_trivial t.mem (sub_mem (w' i') (w i)) ((map_sub _ _ _).trans (sub_eq_zero.2 j)))
    exact ⟨_, ⟨i, i'⟩, rfl⟩
  · rw [e] at u ⊢
    exact (ta W w).ge (t.exists_polynomial_relations_of_integral fun P i => u P fun z m => i z m.1 m.2)

theorem analytic_polynomial_of_relation (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (d : form_zero_locus_characterization) : relation_witness_polynomial_condition := fun g r B κ _ Ω β 𝒳 o k ana_103 s c h => exists_finite_galois_separator o k.2 c fun Z m => by
  obtain ⟨l, x, n, rfl⟩ := h Z m
  obtain ⟨m, ch, V₀, V, φ, Y, t, -, u⟩ := exists_analytic_chart a y d (mem_of_image_kernel n.1.1 n.2.1)
  obtain ⟨W, -, -, e⟩ := u l n
  exact e ▸ t.integral_of_derivation_valuation_bounds ana_103 s
end ArithmeticMatrix.exponential_coordinate_list
