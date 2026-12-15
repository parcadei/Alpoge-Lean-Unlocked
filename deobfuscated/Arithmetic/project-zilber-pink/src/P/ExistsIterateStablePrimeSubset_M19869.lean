import P.ExistsHolomorphicPhase_M85079
import P.NormBoundOperatorAction_M92925
import P.GeneratedLeOfSubset_M15673
import P.FieldRangeLeOfRatiosGenerate_M72342

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.exponential_coordinate_list
open Matrix Complex finite_scale_index Filter Topology PeriodDomainRepresentation ArithmeticMatrix.L
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData)
open SiegelGeometry.holds_for_admissible_forms (sym scalar_tower_polynomial_comparison invariant_form_coordinates_1 sym_of_symmetric comparison_sym)
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {x z : B.P r} {l : B.L r} {γ : SiegelGeometry.GermExpressionBound (g + r)} {δ : matrix_transformation_group B.D.n}

structure AnalyticActionHypotheses : Prop where
  (deriv_eq_sub_base_value : SiegelGeometry.holds_for_admissible_forms.analytic_coordinate_action_laws) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : SiegelGeometry.holds_for_admissible_forms.analytic_differential_hypothesis_6) (h_arg_8005 : is_admissible_matrix.holds_for_admissible_forms.analytic_differential_condition_52) (lattice_span_locus_mono : is_admissible_matrix.holds_for_admissible_forms.siegel_domain_cover_and_ideal_condition) (reduction_to_complete_local_rings : is_admissible_matrix.holds_for_admissible_forms.number_field_prime_condition_58) (analytic_compatibility : is_admissible_matrix.holds_for_admissible_forms.analytic_family_condition_8)
variable (M) in
structure ConvexEquivariantParametrization (W : Set (B.P r)) (G : holds_after_finite_extension.TranslatedThresholdFamily) (Φ : holds_after_finite_extension.invariant_forms_submodule G → B.P r) (π : holds_after_finite_extension.GermExpressionBound G →* SiegelGeometry.GermExpressionBound (g + r) × matrix_transformation_group B.D.n) : Prop where
  maps_ball_of_dense_sphere : Convex ℝ G.X
  im : Φ '' G.X = W ∧ W ⊆ B.X r
  mem_adjoin_iff_exists_preimage : ∀ h, h ∈ π.range ↔ (h.1 ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M ∧ h.2 ∈ B.D.norm_kronecker_eq_mul M) ∧ ∀ z ∈ B.X r, z ∈ W ↔ aeval_preserves_congruence h.1 h.2 z ∈ W
  ana_103 : ∀ v ∈ G.X, AnalyticAt ℂ (fun v => smooth_transition_chain_rule (Φ v)) v ∧ Function.Injective (fderiv ℂ (fun v => smooth_transition_chain_rule (Φ v)) v) ∧
    ∀ h, Φ (holds_after_finite_extension.act_on_analytic_coordinates h v) = aeval_preserves_congruence (π h).1 (π h).2 (Φ v)
  homogeneous_dehomogenization_bound : ∀ K ⊆ B.X r, IsCompact K → ∃ K' ⊆ G.X ∩ Φ ⁻¹' mem_of_iterate_smul_relation M K, IsCompact K' ∧ ∀ v ∈ G.X, ∀ γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M, ∀ δ ∈ B.D.norm_kronecker_eq_mul M,
    aeval_preserves_congruence γ δ (Φ v) ∈ K → ∃ h, holds_after_finite_extension.act_on_analytic_coordinates h v ∈ K'
theorem mem_of_auxiliary_hypotheses (h : z ∈ analytic_sequence_of_auxiliary_hypotheses l x) : z ∈ B.X r := mem_of_image_kernel h.1.1 h.2.1
theorem continuous_on_transition (y : LieHeightHypotheses) : ContinuousOn smooth_transition_chain_rule (B.X r) := continuousOn_pi.2 (Sum.rec
  (fun i => (continuous_fst.matrix_elem i.1 i.2).continuousOn)
  fun i => continuousOn_pi.1 ((y.h_arg_5161 B.D).1.comp continuousOn_snd fun _ m => m.2) i)
theorem split (c : holds_after_finite_extension.HomogeneousConePresentation B.D) : ∃ (L₁ : _ →L[ℂ] SiegelGeometry.holds_for_admissible_forms.invariant_forms_submodule (g + r)) (L₂ : _ →L[ℂ] Fin c.N → ℂ) (R : _ × _ →L[ℂ] _),
    ∀ z ∈ B.X r, L₁ (smooth_transition_chain_rule z) = scalar_tower_polynomial_comparison z.1 ∧ L₂ (smooth_transition_chain_rule z) = c.cd z.2 ∧ R (scalar_tower_polynomial_comparison z.1, c.cd z.2) = smooth_transition_chain_rule z := by
  obtain ⟨L, h⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  refine ⟨LinearMap.toContinuousLinearMap (LinearMap.funLeft ℂ ℂ fun p => Sum.inl p.1),
    LinearMap.toContinuousLinearMap (L ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr), LinearMap.toContinuousLinearMap (LinearMap.pi (Sum.elim
      (fun p : is_admissible_matrix.double_block_equiv (g + r) => entryLinearMap ℂ ℂ p.1 p.2 ∘ₗ invariant_form_coordinates_1 ∘ₗ .fst ℂ _ _) fun i => .proj i ∘ₗ c.B.mulVecLin ∘ₗ .snd ℂ _ _)),
    fun z m => ⟨rfl, (congrArg L (c.bij.2 _ m.2).2.2).symm.trans (LinearMap.congr_fun h _), funext (Sum.rec
      (fun p => congrFun (congrFun (sym_of_symmetric m.1.1) p.1) p.2) (congrFun (c.bij.2 _ m.2).2.2))⟩⟩
variable (a : EmbeddingWeightHypotheses)
include a
theorem det_den_ne_zero (h : is_admissible_matrix.laurent_series_compatible γ) {T : WittCoordinateLift (g + r)} (m : T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) : (SiegelGeometry.den γ.1 T).det ≠ 0 := by
  obtain ⟨-, γ₀, -, -, e, -⟩ := (a.l.group_field_condition g r).2.2.1 γ h
  rw [(a.l.continuous_group_condition g r).2.2.1 γ h, ← e]
  exact (((a.G.f.matrix_nondegenerate g).2.1 γ₀).2 _ m.2).1
variable (y : LieHeightHypotheses)
include y
theorem transform_mem_domain (h : γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (h' : δ ∈ B.D.norm_kronecker_eq_mul M) (m : z ∈ B.X r) : aeval_preserves_congruence γ δ z ∈ B.X r :=
  ⟨is_admissible_matrix.matrix_action_mem_of_maps_le a.G a.l (is_admissible_matrix.germ_computable_of_mem a.l h) m.1, (((y.lv _ M).1 δ).1 h').1.2.le ⟨_, m.2, rfl⟩⟩
omit y in
theorem inverse_action_mem_auxiliary (h : γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (m : z ∈ B.X r) : z ∈ aeval_preserves_congruence γ δ '' analytic_sequence_of_auxiliary_hypotheses l x ↔ aeval_preserves_congruence γ⁻¹ δ⁻¹ z ∈ analytic_sequence_of_auxiliary_hypotheses l x :=
  ⟨fun ⟨_, u, e⟩ => by rwa [← e, exists_monomial_phase_transform a (is_admissible_matrix.germ_computable_of_mem a.l h) _ (mem_of_auxiliary_hypotheses u)],
    fun u => ⟨_, u, by simpa only [inv_inv] using exists_monomial_phase_transform a (is_admissible_matrix.germ_computable_of_mem a.l (inv_mem h)) δ⁻¹ m⟩⟩
theorem exists_analytic_action_lift (j : SiegelGeometry.holds_for_admissible_forms.analytic_coordinate_action_laws) (h : γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (h' : δ ∈ B.D.norm_kronecker_eq_mul M) : ∃ ψ : _ → is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n → ℂ,
    ∀ z ∈ B.X r, AnalyticAt ℂ ψ (smooth_transition_chain_rule z) ∧ ψ (smooth_transition_chain_rule z) = smooth_transition_chain_rule (aeval_preserves_congruence γ δ z) := by
  obtain ⟨c, -⟩ := y.analytic_condition_of_graded_generators B.D
  obtain ⟨L₁, L₂, R, s⟩ := split (r := r) c
  refine ⟨fun u => R (SiegelGeometry.holds_for_admissible_forms.act_on_analytic_coordinates γ (L₁ u), c.cd (arithmeticAction_1 δ (c.pt (L₂ u)))), fun z m => ⟨(R.analyticAt _).comp (.prod
    (((j _ _).2 γ ((sym_of_symmetric m.1.1).symm ▸ det_den_ne_zero a (is_admissible_matrix.germ_computable_of_mem a.l h) m.1)).1.comp_of_eq (L₁.analyticAt _) (s z m).1)
    ((c.integral_of_derivation_valuation_bounds δ (((y.lv _ M).1 δ).1 h').1 _ (c.bij.2 _ m.2).1).comp_of_eq (L₂.analyticAt _) (s z m).2.1)), ?_⟩⟩
  simp only [(s z m).1, (s z m).2.1, (c.bij.2 _ m.2).2.1, SiegelGeometry.holds_for_admissible_forms.act_on_analytic_coordinates, sym_of_symmetric m.1.1]
  exact (s _ (transform_mem_domain a y h h' m)).2.2
variable (M) in
def trace_span_of_paired_scalars (W : Set (B.P r)) : Subgroup (SiegelGeometry.GermExpressionBound (g + r) × matrix_transformation_group B.D.n) where
  carrier := {h | (h.1 ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M ∧ h.2 ∈ B.D.norm_kronecker_eq_mul M) ∧ ∀ z ∈ B.X r, z ∈ W ↔ aeval_preserves_congruence h.1 h.2 z ∈ W}
  one_mem' := ⟨⟨one_mem _, one_mem _⟩, fun z _ => (one_action_eq z).symm.subst (motive := fun u => z ∈ W ↔ u ∈ W) .rfl⟩
  mul_mem' := fun u v => ⟨⟨mul_mem u.1.1 v.1.1, mul_mem u.1.2 v.1.2⟩, fun z m => ((v.2 z m).trans (u.2 _ (transform_mem_domain a y v.1.1 v.1.2 m))).trans
    (by rw [← paired_matrix_action_mul a (is_admissible_matrix.germ_computable_of_mem a.l v.1.1) (is_admissible_matrix.germ_computable_of_mem a.l u.1.1) _ _ m]; rfl)⟩
  inv_mem' := fun u => ⟨⟨inv_mem u.1.1, inv_mem u.1.2⟩, fun z m => ((u.2 _ (transform_mem_domain a y (inv_mem u.1.1) (inv_mem u.1.2) m)).trans
    (by rw [← paired_matrix_action_mul a (is_admissible_matrix.germ_computable_of_mem a.l (inv_mem u.1.1)) (is_admissible_matrix.germ_computable_of_mem a.l u.1.1) _ _ m, mul_inv_cancel, mul_inv_cancel, one_action_eq])).symm⟩
theorem exists_iterate_stable_prime_subset (d : form_zero_locus_characterization) (t : hypersurface_action_compatibility) (lc : analytic_polynomial_condition_11) (j : SiegelGeometry.holds_for_admissible_forms.analytic_coordinate_action_laws) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (n : lie_subspace_compatible l x) :
    ∃ G Φ π, ConvexEquivariantParametrization M (analytic_sequence_of_auxiliary_hypotheses l x) G Φ π := by
  obtain ⟨m, ch, V₀, V, φ, -, A, -, s⟩ := exists_analytic_chart a y d (mem_of_image_kernel n.1.1 n.2.1)
  obtain ⟨W, w, k, e⟩ := s l n
  obtain ⟨Ω, Φ, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1, cubic_threshold_le, order_dvd_two_pow, mul_count_le_two_pow_succ, b, parameter_product_le_degree⟩ := A.exists_chart_for_parameter_fiber w k
  rw [← e] at cubic_threshold_le
  obtain ⟨ψ, p⟩ := A.exists_bounded_degree_map
  obtain ⟨L, hL⟩ := (Fintype.linearCombination ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun u e => mul_count_le_two_pow_succ 0 matrix_criterion_of_valuation_reduction
    (((value_direct_sum_ge_log_card (order_dvd_two_pow 0 matrix_criterion_of_valuation_reduction) (exists_branched_fibers_and_pullback 0 u) (by simp)).unique ((hasDerivAt_const 0 (smooth_transition_chain_rule x)).congr_of_eventuallyEq (.of_forall fun q =>
      congrArg smooth_transition_chain_rule ((parameter_product_le_degree _ x A.mem).2 (A.zero.trans (show Fintype.linearCombination ℂ b _ = 0 by simp [e]).symm)).2))).trans
        (map_zero _).symm))
  have ist_101 : ∀ v ∈ Ω, Φ v ∈ analytic_sequence_of_auxiliary_hypotheses l x := fun v m => cubic_threshold_le.le ⟨v, m, rfl⟩
  have ite_101 : ∀ v ∈ Ω, L (ψ (smooth_transition_chain_rule (Φ v))) = v := fun v m => by
    rw [(p _ (mem_of_auxiliary_hypotheses (ist_101 v m))).2, (parameter_product_le_degree v _ (mem_of_auxiliary_hypotheses (ist_101 v m))).1 ⟨m, rfl⟩]; exact LinearMap.congr_fun hL v
  have ite_102 : ∀ z ∈ analytic_sequence_of_auxiliary_hypotheses l x, L (ψ (smooth_transition_chain_rule z)) ∈ Ω ∧ Φ (L (ψ (smooth_transition_chain_rule z))) = z := fun z m => by
    obtain ⟨v, m', rfl⟩ := cubic_threshold_le.ge m
    rw [ite_101 v m']; exact ⟨m', rfl⟩
  have fou_104 := fun (h : trace_span_of_paired_scalars M a y (analytic_sequence_of_auxiliary_hypotheses l x)) v m => ite_102 _ ((h.2.2 _ (mem_of_auxiliary_hypotheses (ist_101 v m))).1 (ist_101 v m))
  have ana_103 : ∀ γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M, ∀ δ ∈ B.D.norm_kronecker_eq_mul M, ∃ ρ : _ → Fin (dyadic_quadratic_valuation_bound l x) → ℂ, ∀ z ∈ B.X r, AnalyticAt ℂ ρ (smooth_transition_chain_rule z) ∧
      ρ (smooth_transition_chain_rule z) = L (ψ (smooth_transition_chain_rule (aeval_preserves_congruence γ δ z))) := fun γ u δ v =>
    let ⟨ρ, h⟩ := exists_analytic_action_lift a y j u v
    ⟨fun q => L (ψ (ρ q)), fun z m => ⟨((LinearMap.toContinuousLinearMap L).analyticAt _).comp
      ((p _ (transform_mem_domain a y u v m)).1.comp_of_eq (h z m).1 (h z m).2), congrArg (L ∘ ψ) (h z m).2⟩⟩
  let G : holds_after_finite_extension.TranslatedThresholdFamily := ⟨_, Empty, trace_span_of_paired_scalars M a y (analytic_sequence_of_auxiliary_hypotheses l x), Ω, fun h v => L (ψ (smooth_transition_chain_rule (aeval_preserves_congruence h.1.1 h.1.2 (Φ v)))), 1, 1, 1, 1, def_101, fun v m =>
    ⟨(congrArg (L ∘ ψ ∘ smooth_transition_chain_rule) (one_action_eq _)).trans (ite_101 v m), fun h => ⟨(fou_104 h v m).1,
      let ⟨ρ, k⟩ := ana_103 _ h.2.1.1 _ h.2.1.2
      ((k _ (mem_of_auxiliary_hypotheses (ist_101 v m))).1.comp (f := fun v => smooth_transition_chain_rule (Φ v)) (order_dvd_two_pow v m)).congr ((def_101.eventually_mem m).mono fun v m =>
        (k _ (mem_of_auxiliary_hypotheses (ist_101 v m))).2), fun h' => by
      rw [(fou_104 h v m).2, ← paired_matrix_action_mul a (is_admissible_matrix.germ_computable_of_mem a.l h.2.1.1) (is_admissible_matrix.germ_computable_of_mem a.l h'.2.1.1) _ _ (mem_of_auxiliary_hypotheses (ist_101 v m))]; rfl⟩⟩,
    one_mul _, one_mul _⟩
  refine ⟨G, Φ, Subgroup.subtype _, ist_100, ⟨cubic_threshold_le, fun _ => mem_of_auxiliary_hypotheses⟩, Subgroup.ext_iff.1 (Subgroup.range_subtype _), fun v m => ⟨order_dvd_two_pow v m, mul_count_le_two_pow_succ v m, fun h =>
    (congrArg Φ (holds_after_finite_extension.act_on_analytic_coordinates_eq (g := G) h m)).trans (fou_104 h v m).2⟩, fun K s k => ?_⟩
  have f := (lc g r B M l x M0 n K s k).1
  choose! β u δ v e using fun Z (h : Z ∈ {Z | (∃ γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M, ∃ δ ∈ B.D.norm_kronecker_eq_mul M, Z = aeval_preserves_congruence γ δ '' analytic_sequence_of_auxiliary_hypotheses l x) ∧ (Z ∩ K).Nonempty}) => h.1
  have iterate_five_apply := fun Z h z m => (Set.ext_iff.1 (e Z h) z).trans (inverse_action_mem_auxiliary a (u Z h) m)
  refine ⟨⋃ Z ∈ _, (fun z => L (ψ (smooth_transition_chain_rule (aeval_preserves_congruence (β Z)⁻¹ (δ Z)⁻¹ z)))) '' (Z ∩ K), Set.iUnion₂_subset fun Z h => Set.image_subset_iff.2
    fun z m => ?_, f.isCompact_biUnion fun Z h => IsCompact.image_of_continuousOn ?_ ?_, fun w m γ' u' δ' v' q => ?_⟩
  · have := ite_102 _ ((iterate_five_apply Z h z (s m.2)).1 m.1)
    exact ⟨this.1, _, inv_mem (u Z h), _, inv_mem (v Z h), z, m.2, this.2⟩
  · obtain ⟨η, -, -, -, t⟩ := (t g r B).1 _ (is_admissible_matrix.germ_computable_of_mem a.l (u Z h)) _ (generated_le_of_subset y.lv _ lie_word_functional_list (v Z h))
    obtain ⟨l', -, -, -, t⟩ := t l
    rw [e Z h, (t x n).2.2.1]
    exact k.of_isClosed_subset (lc g r B M l' _ M0 (t x n).1 K s k).2 Set.inter_subset_right
  · obtain ⟨ρ, k⟩ := ana_103 _ (inv_mem (u Z h)) _ (inv_mem (v Z h))
    exact ContinuousOn.congr (f := fun z => ρ (smooth_transition_chain_rule z)) (fun z m => (k z (s m.2)).1.continuousAt.comp_continuousWithinAt
      ((continuous_on_transition y z (s m.2)).mono fun _ m => s m.2)) fun z m => (k z (s m.2)).2.symm
  · have h : aeval_preserves_congruence γ' δ' '' analytic_sequence_of_auxiliary_hypotheses l x ∈ {Z | (∃ γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M, ∃ δ ∈ B.D.norm_kronecker_eq_mul M, Z = aeval_preserves_congruence γ δ '' analytic_sequence_of_auxiliary_hypotheses l x) ∧ (Z ∩ K).Nonempty} :=
      ⟨⟨γ', u', δ', v', rfl⟩, _, ⟨_, ist_101 w m, rfl⟩, q⟩
    have mu := fun z m => paired_matrix_action_mul a (is_admissible_matrix.germ_computable_of_mem a.l u') (is_admissible_matrix.germ_computable_of_mem a.l (inv_mem (u _ h))) δ' (δ (aeval_preserves_congruence γ' δ' '' analytic_sequence_of_auxiliary_hypotheses l x))⁻¹ (x := z) m
    refine ⟨⟨(_, _), ⟨mul_mem (inv_mem (u _ h)) u', mul_mem (inv_mem (v _ h)) v'⟩, fun z m => ?_⟩,
      Set.mem_biUnion h ⟨_, ⟨⟨_, ist_101 w m, rfl⟩, q⟩, by rw [holds_after_finite_extension.act_on_analytic_coordinates_eq (g := G) _ m]; simp only [G, mu _ (mem_of_auxiliary_hypotheses (ist_101 w m))]⟩⟩
    rw [mu z m, ← iterate_five_apply _ h _ (transform_mem_domain a y u' v' m), inverse_action_mem_auxiliary a u' (transform_mem_domain a y u' v' m), exists_monomial_phase_transform a (is_admissible_matrix.germ_computable_of_mem a.l u') _ m]
end ArithmeticMatrix.exponential_coordinate_list
