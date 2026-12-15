import P.ExistsIterateStablePrimeSubset_M19869

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.exponential_coordinate_list
open Matrix Complex finite_scale_index Filter Topology PeriodDomainRepresentation ArithmeticMatrix.L
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData complex_of_rooted_direction_system)
open SiegelGeometry.holds_for_admissible_forms (sym scalar_tower_polynomial_comparison invariant_form_coordinates_1 sym_of_symmetric comparison_sym matrix_point_compatibility exists_integral_lift_of_integer)
open is_admissible_matrix (co exists_nonzero_twisted_power_sum local_component_lifting elliptic_quotient_parameter adjoint_conjugate_bracket_coordinates is_semisimple_ad_of_commuting theta_coordinate_value_pow_four_transform)
open is_admissible_matrix.holds_for_admissible_forms (coordinate_locus coe_div_eq_coeff_div exists_product_ratio_preserving_choice)
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} {W : Set (B.P r)} {G : holds_after_finite_extension.TranslatedThresholdFamily} {Φ : holds_after_finite_extension.invariant_forms_submodule G → B.P r}

theorem analytic_over_ex_transfer (a : EmbeddingWeightHypotheses) {A : Set ℂ} {T : ℂ → WittCoordinateLift (g + r)} (m : ∀ u ∈ matrix_point_compatibility, T u ∈ theta_coordinate_value_pow_four_transform g r) (h : is_analytic_over (ex A) T)
    (j : is_analytic_over (ex A) fun u => exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting (T u)))) : is_analytic_over (ex A) fun u => is_admissible_matrix.transfer_invariant_valuation_predicate (T u) := by
  have mu : ∀ {a b c : Type} [Fintype b] (P : Matrix a b ℝ) (Q : Matrix b c ℝ), exists_nonzero_twisted_power_sum (P * Q) = exists_nonzero_twisted_power_sum P * exists_nonzero_twisted_power_sum Q :=
    fun _ _ => Matrix.map_mul (f := ofRealHom)
  have exists_injective_matrix_extension : ∀ {a b : Type} (P Q : Matrix a b ℝ), exists_nonzero_twisted_power_sum (P - Q) = exists_nonzero_twisted_power_sum P - exists_nonzero_twisted_power_sum Q := fun _ _ => Matrix.ext fun _ _ => ofReal_sub _ _
  have z : is_analytic_over (ex A) fun u => adjoint_conjugate_bracket_coordinates (T u) := .exists_invertible_matrix_of_embeddings fun i j => h.exists_uniform_residue_bound _ _
  have z' : ∀ f : ℂ → ℝ, (∀ t, |f t| ≤ ‖t‖) → is_analytic_over (ex A) fun u => exists_nonzero_twisted_power_sum (fromRows ((adjoint_conjugate_bracket_coordinates (T u)).map f) (0 : Matrix (Fin g) _ ℝ)) := fun f b =>
    .exists_invertible_matrix_of_embeddings (Sum.rec (fun i j => ex_le_exp_mul (z.exists_uniform_residue_bound i j) fun u _ _ => (norm_real _).trans_le (b _)) fun i j => (ex A).zero_mem)
  have v : is_analytic_over (ex A) fun u => exists_nonzero_twisted_power_sum (elliptic_quotient_parameter (T u)) := ((z' re abs_re_le_norm).fg_adjoin_and_is_transcendence_basis (j.mul (z' im abs_im_le_norm))).eventually_common_zero_condition fun u _ => by
    rw [← mu, ← exists_injective_matrix_extension, complex_of_rooted_direction_system, fromBlocks_mul_fromRows]
    congr 1
    ext (i | i) k <;> simp [elliptic_quotient_parameter, Matrix.mul_assoc]
  have v2 : is_analytic_over (ex A) fun u => exists_nonzero_twisted_power_sum (elliptic_quotient_parameter (T u)).toRows₂ := .exists_invertible_matrix_of_embeddings fun i j => v.exists_uniform_residue_bound (Sum.inr i) j
  have s : is_analytic_over (ex A) fun u => is_semisimple_ad_of_commuting (T u) := (is_analytic_over.exists_invertible_matrix_of_embeddings fun i j => h.exists_uniform_residue_bound _ _).add (((v2.trdeg_of_independent_coordinate_polynomials.mul z).add (z.trdeg_of_independent_coordinate_polynomials.mul v2)).smul _)
  have w : is_analytic_over (ex A) fun u => exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting (T u)) * elliptic_quotient_parameter (T u)) := (j.mul v).eventually_common_zero_condition fun u _ => mu _ _
  have b : is_analytic_over (ex A) fun u => exists_nonzero_twisted_power_sum (is_admissible_matrix.bilinear_operation_bound (elliptic_quotient_parameter (T u)) (complex_of_rooted_direction_system (local_component_lifting (T u)) * elliptic_quotient_parameter (T u))) :=
    (((w.trdeg_of_independent_coordinate_polynomials.mul (.const (exists_nonzero_twisted_power_sum (J (Fin g) ℝ)))).mul v).fg_adjoin_and_is_transcendence_basis ((v.trdeg_of_independent_coordinate_polynomials.mul (.const (exists_nonzero_twisted_power_sum (J (Fin g) ℝ)))).mul w)).eventually_common_zero_condition fun u _ => by
      rw [is_admissible_matrix.bilinear_operation_bound, exists_injective_matrix_extension, mu _ (elliptic_quotient_parameter _), mu _ (J _ _), mu _ (_ * _), mu _ (J _ _)]; rfl
  have p := (v.smul I).fg_adjoin_and_is_transcendence_basis w
  refine is_analytic_over.eventually_common_zero_condition (.exists_invertible_matrix_of_embeddings fun i k => ?_) fun u h => (a.l.analytic_matrix_condition_20 g r _ (m u h)).2.2.1
  obtain ⟨i, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective i
  obtain ⟨k, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective k
  simp only [is_admissible_matrix.bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  have c := (ex A).algebraMap_mem
  rcases i with i | i | i <;> rcases k with k | k | k
  exacts [j.exists_uniform_residue_bound i k, c _, p.exists_uniform_residue_bound i k, neg_mem ((p.trdeg_of_independent_coordinate_polynomials.mul (.const _)).exists_uniform_residue_bound i k), c _, ((s.smul _).fg_adjoin_and_is_transcendence_basis (b.smul _)).exists_uniform_residue_bound i k, c _, c _, c _]

variable (θ Φ) in
structure Loc (c₀ : is_admissible_matrix.is_admissible_complex_matrix g r M × κ) (𝒰 : Finset (is_admissible_matrix.is_admissible_complex_matrix g r M × κ)) (U : holds_after_finite_extension.siegel_uniformization_1 G (Option (is_admissible_matrix.is_admissible_complex_matrix g r M × κ))) : Prop where
  top : U.Γ = ⊤
  om : U.Ω = G.X ∩ Φ ⁻¹' coordinate_locus (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) 𝒰
  x : U.x = fun v => coe_div_eq_coeff_div (exists_generators_with_coordinate_ratios (co M) θ) c₀ 𝒰 (Φ v)
  ana_103 : ∀ v ∈ G.X, (∀ k, AnalyticAt ℂ (fun v => co M (Φ v).1 k) v) ∧ ∀ i, AnalyticAt ℂ (fun v => θ (Φ v).2 i) v
  analytic_coordinates_of_injective_deriv : U.Ω.Nonempty → ∃ P, holds_after_finite_extension.uniformization_ideal_condition U P
  conn : IsPreconnected U.Ω
  sep : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → Φ v' ∈ mem_of_iterate_smul_relation M {Φ v}
  reduction_to_complete_local_rings : ∀ β, holds_after_finite_extension.differential_terms U β → (is_analytic_over (ex optional_place_transition) fun u => (is_admissible_matrix.transfer_invariant_valuation_predicate (Φ (β u)).1, block_mem_lie_algebra_iff (Φ (β u)).2)) ∧
    (∀ i j, (fun u => (Real.exp |(is_semisimple_ad_of_commuting (Φ (β u)).1 i j).im| : ℂ)) ∈ ex optional_place_transition) ∧
    (fun u => (co M (Φ (β u)).1 c₀.1)⁻¹) ∈ ex optional_place_transition ∧ (fun u => (θ (Φ (β u)).2 c₀.2)⁻¹) ∈ ex optional_place_transition
theorem exists_homogeneous_elimination_1 {𝒯 h_arg_14064} (y : LieHeightHypotheses) (combine_algebra_blocks : is_admissible_matrix.ThetaMonodromyCriterion g r M 𝒯) (b : B.D.Base M θ h_arg_14064) {z z' : B.P r} (m : z ∈ B.X r) (h : z' ∈ mem_of_iterate_smul_relation M {z}) :
    HomogeneousEliminationData (exists_generators_with_coordinate_ratios (co M) θ z) (exists_generators_with_coordinate_ratios (co M) θ z') ∧ HomogeneousEliminationData (exists_generators_with_coordinate_ratios (co M) θ z') (exists_generators_with_coordinate_ratios (co M) θ z) := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  obtain ⟨s, s0, e⟩ := ((combine_algebra_blocks.mem γ).1 u).2 _ m.1
  obtain ⟨t, t0, e'⟩ := (b.sep _ m.2 _ ((((y.lv _ M).1 δ).1 v).1.2.le ⟨_, m.2, rfl⟩)).2 ⟨δ, v, rfl⟩
  refine ⟨⟨s * t, mul_ne_zero s0 t0, funext fun i => ?_⟩, s⁻¹ * t⁻¹, by simp [s0, t0], funext fun i => ?_⟩ <;>
    simp only [exists_generators_with_coordinate_ratios, e, e', Pi.smul_apply, smul_eq_mul] <;> field_simp
theorem eventually_norm_sub_fderiv_le_second_variable (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (analytic_action_of_algebraic_data : AnalyticActionHypotheses) (M0 : 0 < M) {c h_arg_1246 h_arg_1630 𝒯} (g_of_lefschetz_and_symmetric_operators : is_admissible_matrix.Num_100 g M c h_arg_1246) (b : B.D.Base M θ h_arg_1630)
    (local_congruence_of_intertwining : SiegelGeometry.F.ProjectiveImageCriterion (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) 𝒯) {p} (elimination_ideal : p ∈ B.X r) : ∃ c₀ 𝒰, c₀ ∈ 𝒰 ∧ p ∈ coordinate_locus (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) 𝒰 ∧
      ∀ W G Φ π, ConvexEquivariantParametrization M W G Φ π → SiegelGeometry.F.matrix_domain_condition (B.X r) (SiegelGeometry.F.exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (co M) θ)) (mem_of_iterate_smul_relation M W) → ∃ U, Loc θ Φ c₀ 𝒰 U := by
  classical
  have combine_algebra_blocks := a.b.adm_100 g r M c h_arg_1246 g_of_lefschetz_and_symmetric_operators
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (local_congruence_of_intertwining.ne p elimination_ideal)
  obtain ⟨h_arg_651, u₁⟩ : ∃ 𝒰 : Finset _, ∀ k, k ∈ 𝒰 ↔ co M p.1 k ≠ 0 := ⟨Finset.univ.filter _, fun k => Finset.mem_filter_univ k⟩
  obtain ⟨h_arg_438, finite_index_system_data⟩ : ∃ 𝒰 : Finset _, ∀ k, k ∈ 𝒰 ↔ θ p.2 k ≠ 0 := ⟨Finset.univ.filter _, fun k => Finset.mem_filter_univ k⟩
  have u : ∀ k, k ∈ h_arg_651 ×ˢ h_arg_438 ↔ exists_generators_with_coordinate_ratios (co M) θ p k ≠ 0 := fun k => by rw [Finset.mem_product, u₁, finite_index_system_data, exists_generators_with_coordinate_ratios, mul_ne_zero_iff]
  have c0 := (u c₀).2 n₀
  obtain ⟨c1, c2⟩ := Finset.mem_product.1 c0
  refine ⟨c₀, _, c0, ⟨elimination_ideal, Finset.prod_ne_zero_iff.2 fun k => (u k).1⟩, fun W G Φ π h sum_mul_map_sub_sum => ?_⟩
  have X : ∀ v ∈ G.X, Φ v ∈ B.X r := fun v m => h.im.2 (h.im.1.le ⟨v, m, rfl⟩)
  have om : ∀ z, z ∈ coordinate_locus (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) (h_arg_651 ×ˢ h_arg_438) ↔ z.1 ∈ coordinate_locus (theta_coordinate_value_pow_four_transform g r) (co M) h_arg_651 ∧ z.2 ∈ coordinate_locus B.D.X θ h_arg_438 := fun z => by
    simp only [coordinate_locus, Set.mem_ofPred, Finset.prod_ne_zero_iff, Finset.mem_product, exists_generators_with_coordinate_ratios, mul_ne_zero_iff]
    exact ⟨fun m => ⟨⟨m.1.1, fun k i => (m.2 (k, c₀.2) ⟨i, c2⟩).1⟩, m.1.2, fun k i => (m.2 (c₀.1, k) ⟨c1, i⟩).2⟩,
      fun m => ⟨⟨m.1.1, m.2.1⟩, fun k i => ⟨m.1.2 _ i.1, m.2.2 _ i.2⟩⟩⟩
  have exi_138 : is_admissible_matrix.holds_for_admissible_forms.ContainsSpecialLinear_1 h_arg_1246 h_arg_651 := ⟨(combine_algebra_blocks.off _ elimination_ideal.1).1.imp fun T i => ⟨i.1, fun k j => (u₁ _).2 (Finset.prod_ne_zero_iff.1 i.2 k j)⟩,
    fun o => ((combine_algebra_blocks.off _ elimination_ideal.1).2 o).imp fun k => (u₁ _).2⟩
  obtain ⟨U₁, i₁, mu, -⟩ := (analytic_action_of_algebraic_data.lattice_span_locus_mono g r M c h_arg_1246 g_of_lefschetz_and_symmetric_operators).2 _ exi_138 _ c1
  obtain ⟨C, hC⟩ := y.analytic_condition_of_graded_generators B.D
  obtain ⟨a', ρ, LocalConjugateCompatibility, IsTerm, compatible_lift_of_unit_eval, h₁, h₂⟩ := hC M
  obtain ⟨T, t1, t2⟩ := b.model.exists_bounded_eliminant_of_invariant_family _ elimination_ideal.2
  obtain ⟨U₂, -, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, -⟩ := y.ub B.D C M a' ρ LocalConjugateCompatibility IsTerm h₁ h₂ compatible_lift_of_unit_eval κ θ h_arg_1630 M0 b T t1 h_arg_438
    (fun k j => (finite_index_system_data _).2 (Finset.prod_ne_zero_iff.1 t2 k j)) _ c2
  obtain ⟨Q₁, q₁⟩ := exists_projective_coordinate_polynomials (.sectL _ c₀.2) (𝒰 := h_arg_651 ×ˢ h_arg_438) (𝒰' := h_arg_651) (Finset.map_subset_iff_subset_preimage.2 fun k i => by simpa [c2])
  obtain ⟨Q₂, q₂⟩ := exists_projective_coordinate_polynomials (.sectR c₀.1 _) (𝒰 := h_arg_651 ×ˢ h_arg_438) (𝒰' := h_arg_438) (Finset.map_subset_iff_subset_preimage.2 fun k i => by simpa [c1])
  obtain ⟨L₁, L₂, R, s⟩ := split (r := r) C
  have e1 := fun v m => sym_of_symmetric (X v m).1.1
  have e2 := fun v m => C.bij.2 _ (X v m).2
  have a1 : ∀ v ∈ G.X, AnalyticAt ℂ (fun v => scalar_tower_polynomial_comparison (Φ v).1) v ∧ AnalyticAt ℂ (fun v => C.cd (Φ v).2) v := fun v m =>
    ⟨((L₁.analyticAt _).comp (h.ana_103 v m).1).congr ((G.op.eventually_mem m).mono fun v m => (s _ (X v m)).1),
      ((L₂.analyticAt _).comp (h.ana_103 v m).1).congr ((G.op.eventually_mem m).mono fun v m => (s _ (X v m)).2.1)⟩
  have ana_103 : ∀ v ∈ G.X, (∀ k, AnalyticAt ℂ (fun v => co M (Φ v).1 k) v) ∧ ∀ i, AnalyticAt ℂ (fun v => θ (Φ v).2 i) v := fun v m => by
    obtain ⟨-, -, 𝓗, H, -, -, H', -⟩ := a.homogeneous_relation_matrix g r
    obtain ⟨h_arg_6674, -, -, -, H''⟩ := y.mod B.D C
    exact ⟨fun k => ((((H _).1 (H' M k)).1 _ ((e1 v m).symm.subst (motive := (· ∈ theta_coordinate_value_pow_four_transform g r)) (X v m).1)).comp
      (f := fun v => scalar_tower_polynomial_comparison (Φ v).1) (a1 v m).1).congr ((G.op.eventually_mem m).mono fun v m => congrArg (co M · k) (e1 v m)), fun i =>
      (((H'' _).1 (b.integral_of_derivation_valuation_bounds i).1 _ (e2 v m).1).comp (f := fun v => C.cd (Φ v).2) (a1 v m).2).congr
        ((G.op.eventually_mem m).mono fun v m => congrArg (θ · i) (e2 v m).2.1)⟩
  have a2 : ∀ k, ∀ v ∈ G.X, AnalyticAt ℂ (fun v => exists_generators_with_coordinate_ratios (co M) θ (Φ v) k) v := fun k v m => ((ana_103 v m).1 k.1).mul ((ana_103 v m).2 k.2)
  have a3 : AnalyticOnNhd ℂ (fun v => ∏ k ∈ h_arg_651 ×ˢ h_arg_438, exists_generators_with_coordinate_ratios (co M) θ (Φ v) k) G.X := fun v m =>
    Finset.analyticAt_fun_prod _ fun k _ => a2 k v m
  generalize h_arg_651 ×ˢ h_arg_438 = 𝒰 at *
  set Ω := G.X ∩ Φ ⁻¹' coordinate_locus (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) 𝒰
  have o : IsOpen Ω := isOpen_iff_mem_nhds.2 fun v m => ((G.op.eventually_mem m.1).and
    ((a3 v m.1).continuousAt.eventually_ne m.2.2)).mono fun v m => ⟨m.1, X v m.1, m.2⟩
  have n := fun v (m : v ∈ Ω) => Finset.prod_ne_zero_iff.1 m.2.2 _ c0
  have le_one_sub_inv_mul : AnalyticOnNhd ℂ (fun v => coe_div_eq_coeff_div (exists_generators_with_coordinate_ratios (co M) θ) c₀ 𝒰 (Φ v)) Ω := fun v m => analyticAt_pi_iff.2 (Option.rec
    (((a2 _ v m.1).pow _).div (a3 v m.1) m.2.2) fun k => (a2 k v m.1).div (a2 _ v m.1) (n v m))
  have f1 : ∀ v ∈ Ω, scalar_tower_polynomial_comparison (Φ v).1 ∈ U₁.Ω ∧ U₁.x (scalar_tower_polynomial_comparison (Φ v).1) = fun o => MvPolynomial.eval (coe_div_eq_coeff_div (exists_generators_with_coordinate_ratios (co M) θ) c₀ 𝒰 (Φ v)) (Q₁ o) :=
    fun v m => by
      simp only [i₁.2.1, i₁.2.2, Set.mem_preimage, e1 v m.1]
      exact ⟨((om _).1 m.2).1, q₁ _ _ _ _ _ _ _ (θ (Φ v).2 c₀.2) c1 (fun _ => rfl) m.2.2⟩
  have f2 : ∀ v ∈ Ω, C.cd (Φ v).2 ∈ U₂.Ω ∧ U₂.x (C.cd (Φ v).2) = fun o => MvPolynomial.eval (coe_div_eq_coeff_div (exists_generators_with_coordinate_ratios (co M) θ) c₀ 𝒰 (Φ v)) (Q₂ o) :=
    fun v m => by
      simp only [derivation_coordinate_eq_sum, deriv_eq_sub_base_value, Set.mem_inter_iff, Set.mem_preimage, (e2 v m.1).2.1]
      exact ⟨⟨(e2 v m.1).1, ((om _).1 m.2).2⟩, q₂ _ _ _ _ _ _ _ _ c2 (fun k => mul_comm (co M (Φ v).1 c₀.1) (θ (Φ v).2 k)) m.2.2⟩
  have pa := fun z m z' i => exists_product_ratio_preserving_choice c₀ 𝒰 (exists_homogeneous_elimination_1 y combine_algebra_blocks b (z := z) (z' := z') m i).1
  refine ⟨⟨⊤, Ω, _, o, fun _ _ _ m => m.1, fun γ _ v m => ?g1, le_one_sub_inv_mul, fun v m => ?g2, fun K k => ?lift_compatibility_of_intertwining⟩,
    rfl, rfl, rfl, ana_103, fun ne => ?level_subgroup_of_matrix_and_polynomial, ?polynomial_bound_of_joint_filtration, fun v m v' m' e => ?determinant_bounds_of_local_subgroups, fun β xl => ?continuous_polynomial_of_lie_reduction⟩
  case g1 =>
    have i := (((holds_after_finite_extension.analytic_criterion G v).2 γ m.1).2.2.2 1).1
    have j := ((h.mem_adjoin_iff_exists_preimage _).1 ⟨γ, rfl⟩).1
    have := pa _ m.2.1 _ ⟨_, j.1, _, j.2, _, rfl, (h.ana_103 v m.1).2.2 γ⟩
    exact ⟨⟨i, X _ i, this.1 m.2.2⟩, this.2⟩
  case g2 =>
    have d := fun k => (analyticAt_pi_iff.1 (le_one_sub_inv_mul v m) k).differentiableAt
    obtain ⟨f, hf⟩ := is_admissible_matrix.holds_for_admissible_forms.exists_separating_subfamily (fun k => (fderiv ℂ (fun v => coe_div_eq_coeff_div (exists_generators_with_coordinate_ratios (co M) θ) c₀ 𝒰 (Φ v) k) v).toLinearMap)
      fun z e => (h.ana_103 v m.1).2.1 (by
        replace e : fderiv ℂ (fun v => coe_div_eq_coeff_div (exists_generators_with_coordinate_ratios (co M) θ) c₀ 𝒰 (Φ v)) v z = 0 := by rw [fderiv_pi d]; exact funext e
        rw [((R.hasFDerivAt.comp v ((a1 v m.1).1.differentiableAt.hasFDerivAt.prodMk (a1 v m.1).2.differentiableAt.hasFDerivAt)
          ).congr_of_eventuallyEq ((G.op.eventually_mem m.1).mono fun v m => (s _ (X v m)).2.2.symm)).fderiv, map_zero]
        exact (congrArg R (Prod.ext (derivation_eq_on_transcendence_basis (le_one_sub_inv_mul v m) (a1 v m.1).1 (U₁.ana_103 _ (f1 v m).1) ((o.eventually_mem m).mono fun v m => (f1 v m).2)
          (U₁.scalar_eq_zero_of_tangent_relation _ (f1 v m).1) e) (derivation_eq_on_transcendence_basis (le_one_sub_inv_mul v m) (a1 v m.1).2 (U₂.ana_103 _ (f2 v m).1) ((o.eventually_mem m).mono fun v m => (f2 v m).2)
            (U₂.scalar_eq_zero_of_tangent_relation _ (f2 v m).1) e))).trans R.map_zero)
    refine ⟨f, ?_⟩
    rw [fderiv_pi fun p => d (f p)]
    exact (injective_iff_map_eq_zero _).2 fun z e => hf z (congrFun e)
  case lift_compatibility_of_intertwining =>
    obtain ⟨K₁, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := U₁.proper _ (k.image (continuous_pi fun o => MvPolynomial.continuous_eval (Q₁ o)))
    obtain ⟨K₂, l1, exists_square_decomposition_of_quartic, exi_119⟩ := U₂.proper _ (k.image (continuous_pi fun o => MvPolynomial.continuous_eval (Q₂ o)))
    have i : (sym '' K₁) ×ˢ (C.pt '' K₂) ⊆ coordinate_locus (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) 𝒰 := fun z ⟨⟨_, i, e⟩, _, j, e'⟩ =>
      (om z).2 ⟨e ▸ i₁.2.1.le (shifted_commutator_sandwich_eq_zero i), e' ▸ (derivation_coordinate_eq_sum.le (l1 j)).2⟩
    obtain ⟨K', m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := h.homogeneous_dehomogenization_bound _ (fun z m => (i m).1) ((mul_106.image invariant_form_coordinates_1.continuous_of_finiteDimensional).prod
      (exists_square_decomposition_of_quartic.image_of_continuousOn (C.ana_103.1.continuousOn.mono fun v m => (derivation_coordinate_eq_sum.le (l1 m)).1)))
    refine ⟨K', fun v m => ?_, dot_product_singleton_words, fun v m e => ?_⟩
    · obtain ⟨m, γ, u, δ, w, z, j, e⟩ := m1 m
      exact ⟨m, X v m, (pa z (i j).1 _ ⟨γ, u, δ, w, z, rfl, e⟩).1 (i j).2⟩
    · obtain ⟨γ, u, j⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (f1 v m).1 ⟨_, e, (f1 v m).2.symm⟩
      obtain ⟨δ, -, j'⟩ := exi_119 _ (f2 v m).1 ⟨_, e, (f2 v m).2.symm⟩
      refine (ad_cube_apply_eq_ad_apply v m.1 γ (i₁.1.le u) δ.1 δ.2 ⟨⟨_, j, ?_⟩, _, j', ?_⟩).imp fun _ i => ⟨trivial, i⟩
      · exact ((analytic_action_of_algebraic_data.deriv_eq_sub_base_value _ _).2 γ (U₁.valuation_compatibility_holds_2 γ u _ (f1 v m).1)).2.1.trans (congrArg _ (e1 v m.1))
      · exact ((congrArg _ (holds_after_finite_extension.act_on_analytic_coordinates_eq δ (e2 v m.1).1)).trans (compatible_lift_of_unit_eval.field_range_le_of_ratios_generate δ (e2 v m.1).1)).trans (congrArg _ (e2 v m.1).2.1)
  case level_subgroup_of_matrix_and_polynomial =>
    obtain ⟨v₀, m₀⟩ := ne
    obtain ⟨T, t1, t2⟩ := local_congruence_of_intertwining.exists_bounded_eliminant_of_invariant_family p elimination_ideal
    obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := (is_admissible_matrix.holds_for_admissible_forms.analytic_differential_condition_holds_7 _ _ (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) 𝒰 c₀ c0).2 (fun x e => local_congruence_of_intertwining.image x
      (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 e _ c0⟩) ⟨T, t1, Finset.prod_ne_zero_iff.2 fun k i =>
        Finset.prod_ne_zero_iff.1 e _ ((u k).2 (Finset.prod_ne_zero_iff.1 t2 k i))⟩) _ sum_mul_map_sub_sum
      ⟨_, mem_orbit_closure_of_mem (h.im.1.le ⟨v₀, m₀.1, rfl⟩), m₀.2⟩
    refine ⟨P, p1, Set.ext fun x => ⟨fun i => ?_, fun ⟨v, m, e⟩ => e ▸ (projection_eq_of_bracket_eq_zero _ m.2).2 (mem_orbit_closure_of_mem (h.im.1.le ⟨v, m.1, rfl⟩))⟩⟩
    obtain ⟨z, m, rfl⟩ := p2 i
    obtain ⟨γ, u, δ, w, z', j, e⟩ := (projection_eq_of_bracket_eq_zero z m).1 i
    obtain ⟨v, j', rfl⟩ := h.im.1.ge j
    have := exists_product_ratio_preserving_choice c₀ 𝒰 (exists_homogeneous_elimination_1 y combine_algebra_blocks b (X v j') ⟨γ, u, δ, w, _, rfl, e⟩).2
    exact ⟨v, ⟨j', X v j', this.1 m.2⟩, this.2⟩
  case polynomial_bound_of_joint_filtration =>
    convert is_admissible_matrix.holds_for_admissible_forms.P.analytic_finite_family_condition_1 _ _ _ G.op h.maps_ball_of_dense_sphere a3 using 1
    exact Set.ext fun v => and_congr_right fun m => and_iff_right (X v m)
  case determinant_bounds_of_local_subgroups =>
    have i := fun k => (div_eq_div_iff (n v m) (n v' m')).1 (congrFun e (some k))
    obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := mul_ne_zero_iff.1 (n v m)
    obtain ⟨polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := mul_ne_zero_iff.1 (n v' m')
    obtain ⟨γ, u, e⟩ := combine_algebra_blocks.sep _ m.2.1.1 _ m'.2.1.1 ⟨_, div_ne_zero polynomial_bound_by_sixth_power n1, funext fun k => by
      have := i (k, c₀.2); simp only [exists_generators_with_coordinate_ratios, Pi.smul_apply, smul_eq_mul] at this ⊢; field_simp at this ⊢; linear_combination -this⟩
    obtain ⟨δ, w, e'⟩ := (b.sep _ m.2.1.2 _ m'.2.1.2).1 ⟨_, div_ne_zero eight_mul_sq_le_add_three_cube power_growth_estimate_of_le_pow, funext fun k => by
      have := i (c₀.1, k); simp only [exists_generators_with_coordinate_ratios, Pi.smul_apply, smul_eq_mul] at this ⊢; field_simp at this ⊢; linear_combination -this⟩
    exact ⟨γ, u, δ, w, _, rfl, Prod.ext e e'⟩
  case continuous_polynomial_of_lie_reduction =>
    obtain ⟨evr_100, blm_100, t, def_100⟩ := xl
    have d1 : AnalyticOnNhd ℂ (fun u => scalar_tower_polynomial_comparison (Φ (β u)).1) matrix_point_compatibility := fun u m => (a1 _ (blm_100 m).1).1.comp (evr_100 u m)
    obtain ⟨t', -, par_102⟩ := norm_mem_iff_coordinates_mem.2 fun o => polynomial_evaluation_closed (norm_mem_iff_coordinates_mem.1 (mem_ex_of_exp_bound (A := matrix_point_compatibility) fun u m _ =>
      ((norm_real _).trans (norm_norm _)).trans_le (def_100 u m))) (Q₁ o)
    have xl : is_admissible_matrix.holds_for_admissible_forms.differential_terms U₁ fun u => scalar_tower_polynomial_comparison (Φ (β u)).1 := ⟨d1, fun u m => (f1 _ (blm_100 m)).1, t', fun u m =>
      (f1 _ (blm_100 m)).2 ▸ ((norm_real _).trans (norm_norm _)).symm.trans_le (par_102 u m m)⟩
    obtain ⟨t1, -, s1⟩ := analytic_action_of_algebraic_data.reduction_to_complete_local_rings g r _ U₁ mu _ xl
    obtain ⟨𝓜, -, s2, mul_vec_eq_zero_of_det_ne_zero, -⟩ := analytic_action_of_algebraic_data.analytic_compatibility g r M c h_arg_1246 g_of_lefschetz_and_symmetric_operators _ exi_138 _ c1 U₁ i₁ mu
    have spe_100 := fun u (m : u ∈ matrix_point_compatibility) => sym_of_symmetric (A := local_component_lifting (Φ (β u)).1) (blm_100 m).2.1.1.2.1
    obtain ⟨t2, determinant_product_equations_of_pos⟩ := analytic_action_of_algebraic_data.h_arg_8005 g (fun u => scalar_tower_polynomial_comparison (local_component_lifting (Φ (β u)).1)) (fun u m => analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1
      ((h.ana_103 _ (blm_100 m).1).1.comp (evr_100 u m)) (Sum.inl (_, _))) fun u m => (spe_100 u m).symm.subst (motive := (· ∈ SiegelGeometry.exi_130 g)) (blm_100 m).2.1.1.2
    obtain ⟨matrix_submodule_bound_combined, k, det_102⟩ := y.exists_scalar_matrix B.D (fun u => (Φ (β u)).2) (fun u m => (blm_100 m).2.1.2) fun u m => analyticAt_pi_iff.2 fun i =>
      analyticAt_pi_iff.1 ((h.ana_103 _ (blm_100 m).1).1.comp (evr_100 u m)) (Sum.inr i)
    have mem_level_three_of_related : ∀ (t : ℝ) (k : ℕ), (fun u => ((t * exists_integral_lift_of_integer u ^ k : ℝ) : ℂ)) ∈ ex optional_place_transition := fun t k => by
      simp only [ofReal_mul, ofReal_pow]; exact (ex optional_place_transition).smul_mem (pow_mem integer_lift_mem_function_space k) (t : ℂ)
    obtain ⟨-, integral_base_of_positive_level, k', dominates_ackermann_of_graded_generators⟩ := b.integral_of_derivation_valuation_bounds c₀.2
    refine ⟨(((analytic_over_ex_transfer a (fun u m => (blm_100 m).2.1.1) (((is_analytic_over.wei_100 fun p => .reindex_bounded_family (mem_entire_iff.2 ⟨t1, fun u i j => (s1 u i j).2.1 p⟩)).polynomial_expression_bound_map_of_monomials invariant_form_coordinates_1).eventually_common_zero_condition
      fun u m => (e1 _ (blm_100 m).1).symm) (.exists_invertible_matrix_of_embeddings fun i j => mem_of_norm_le (mem_level_three_of_related t2 1) fun u _ m => (norm_real _).trans_le ?_)).polynomial_expression_bound_map_of_monomials (.inl ℂ _ _)).add
        ((is_analytic_over.wei_100 fun i => .reindex_bounded_family (mem_of_norm_le (mem_level_three_of_related matrix_submodule_bound_combined k) fun u _ m => (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (det_102 u m)))).polynomial_expression_bound_map_of_monomials
          (.inr ℂ _ _))).eventually_common_zero_condition fun u _ => Prod.ext (add_zero _).symm (zero_add _).symm, fun i j => mem_ex_of_exp_bound (C := t1) fun u m m' => ?_,
      ex_le_exp_mul (mem_entire_iff.2 ((mul_vec_eq_zero_of_det_ne_zero _ (s2 _ c1)).1 _ xl)) fun u _ m => by simp only [e1 _ (blm_100 m).1, le_refl], inv_mem_of_lower_bound analytic_action_of_algebraic_data.ad_mul_vec_eq_inclusion_mul_ad_mul_projection (C := |integral_base_of_positive_level| * (1 + |matrix_submodule_bound_combined|) ^ k') (c := k * k')
        (fun u m => (((ana_103 _ (blm_100 m).1).2 _).comp (evr_100 u m)).differentiableAt.differentiableWithinAt)
        (fun u m => right_ne_zero_of_mul (n _ (blm_100 m))) fun u m => (dominates_ackermann_of_graded_generators _ (blm_100 m).2.1.2).trans ?_⟩
    · rw [pow_one, ← spe_100 u m]; exact (determinant_product_equations_of_pos u m).2 i j
    · rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← e1 _ (blm_100 m').1]; exact (s1 u m.1 m.2).2.2 i j
    · have i : 1 ≤ exists_integral_lift_of_integer u ^ k := one_le_pow₀ (by
        rw [exists_integral_lift_of_integer, le_div_iff₀ m, Complex.sq_norm, normSq_apply]; simp; nlinarith [mul_self_nonneg u.re, show 0 < u.im from m])
      rw [pow_mul, mul_assoc, ← mul_pow, add_mul, one_mul]
      exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) (add_le_add i ((det_102 u m).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (zero_le_one.trans i)))) _) (by positivity) (abs_nonneg _)
end ArithmeticMatrix.exponential_coordinate_list
