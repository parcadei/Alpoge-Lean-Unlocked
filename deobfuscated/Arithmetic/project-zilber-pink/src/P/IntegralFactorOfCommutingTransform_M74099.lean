import P.ExistsIntermediateFieldDescent_M42255
import P.ExistsFiniteValuationCover_M96737
import P.ExistsMultipleOfEigenvalueMem_M60058
import P.PolynomialExpressionBoundMapOfMonomial_M41213
import P.ExistsUniformValuationBoundOfIsAlgebra_M38006

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.T
open MvPolynomial Filter Topology Set Function finite_scale_index finite_scale_index.fib_100.BoundedMatrixComparison ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation ArithmeticMatrix.T ArithmeticMatrix.M PolynomialMethods.U
open SiegelGeometry (HomogeneousEliminationData WittCoordinateLift)
open SiegelGeometry.F (Closed_1 exists_valuation_comparison_family SubspaceCorrespondence exists_intermediate_field_with_indep_generators)
open is_admissible_matrix (co theta_coordinate_value_pow_four_transform laurent_series_compatible ThetaMonodromyCriterion)
open ArithmeticMatrix.observable_filtration_of_binary_height_bound (polarization_symm div_eq_of_homogeneous_elimination_1 projective_ratio_map right_coordinate_ne_zero)
variable {g r j M : ℕ}

theorem integral_factor_of_commuting_transform (x : LieHeightHypotheses) {D : IsHypersurfacePresentation} (ad_cube_apply_eq_ad_apply : 3 ∣ M) (j : ℕ) : ∀ (E : IsHypersurfacePresentation) (e : Fin j × Fin D.n ≃ Fin E.n), ProjectivePolynomial.TupleClosureAxioms e →
    (∀ w (f : Fin j → complex_coordinate_condition D.n ℝ → ℂ), (∀ i, D.OrthogonalTripotentDecomposition M w (f i)) → ∃ F, E.OrthogonalTripotentDecomposition M w F ∧ ∀ p, F (ProjectivePolynomial.block_diagonal_adjoint e p) = ∏ i, f i (p i)) ∧
    ∀ δ : Fin j → matrix_transformation_group D.n, (∀ i, δ i ∈ D.norm_kronecker_eq_mul M) → ∃ η ∈ E.norm_kronecker_eq_mul M, ∀ p, arithmeticAction_1 η (ProjectivePolynomial.block_diagonal_adjoint e p) = ProjectivePolynomial.block_diagonal_adjoint e fun i => arithmeticAction_1 (δ i) (p i) := by
  induction j with
  | zero =>
    intro E e _
    have := e.symm.isEmpty
    exact ⟨fun w f _ => ⟨1, ⟨(analytic_on_complex_ball.P.intertwining_condition E).one_mem, fun γ _ y _ => by simp [IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous]⟩, fun _ => rfl⟩,
      fun _ _ => ⟨1, one_mem _, fun _ => Subsingleton.elim _ _⟩⟩
  | succ j ih =>
    intro E' e' h'
    obtain ⟨E, e, h⟩ := ProjectivePolynomial.exists_uniform_valuation_bound_of_is_algebraic D j
    obtain ⟨a, b⟩ := ih E e h
    have h := h.prod_map_permuted_ratio.2 h'
    refine ⟨fun w f u => ?_, fun δ u => ?_⟩
    · obtain ⟨F, v, q⟩ := a w (Fin.tail f) fun i => u _
      refine ⟨fun z => f 0 (fun i => z (((ProjectivePolynomial.exists_uniform_bound_of_small_sq_integral e).trans e') (.inl i))) * F fun i => z (((ProjectivePolynomial.exists_uniform_bound_of_small_sq_integral e).trans e') (.inr i)),
        ⟨analytic_on_complex_ball.P.mem_of_eq_on_domain ((analytic_on_complex_ball.P.intertwining_condition E').mul_mem (left_coordinate_pullback_mem h x.ch (u 0).1) (right_coordinate_pullback_mem h x.ch v.1)) fun _ _ => rfl, fun γ k z m => ?_⟩,
        fun p => ?_⟩
      · obtain ⟨α, s, β, t, rfl⟩ := (mem_block_group_iff h x.lv ad_cube_apply_eq_ad_apply γ).1 k
        obtain ⟨y, y', rfl⟩ := exists_split_fin_vector ((ProjectivePolynomial.exists_uniform_bound_of_small_sq_integral e).trans e') z
        obtain ⟨c, c'⟩ := (mem_product_domain_iff h y y').1 m
        beta_reduce
        rw [arithmetic_action_block_sum, transfer_inl, transfer_inr, transfer_inl, transfer_inr, integral_matrix_pair_condition_2, automorphy_factor_prod_eq_mul h x.ch c c', (u 0).2 α s y c, v.2 β t y' c']
        ring
      · beta_reduce
        rw [ProjectivePolynomial.block_diagonal_eq_head_tail e, transfer_inl, transfer_inr, q, Fin.prod_univ_succ]; rfl
    · obtain ⟨η, v, q⟩ := b (Fin.tail δ) fun i => u _
      exact ⟨_, (mem_block_group_iff h x.lv ad_cube_apply_eq_ad_apply _).2 ⟨_, u 0, η, v, rfl⟩, fun p => by rw [ProjectivePolynomial.block_diagonal_eq_head_tail e, ProjectivePolynomial.block_diagonal_eq_head_tail e, arithmetic_action_block_sum, q]; rfl⟩

theorem continuous_block_diagonal_adjoint_1 : ∀ j, Continuous (is_admissible_matrix.period_block_projection.block_diagonal_adjoint (g := g) (r := r) j)
  | 0 => continuous_const
  | j + 1 => (((continuous_block_diagonal_adjoint_1 j).comp (continuous_pi fun i => continuous_apply i.castSucc)).matrix_fromBlocks continuous_const continuous_const
      (continuous_apply (Fin.last j))).matrix_reindex (is_admissible_matrix.cone_add_add_swap _ _ g r) (is_admissible_matrix.cone_add_add_swap _ _ g r)
theorem block_matrix_pos_def (map_polynomial_family_comp : is_admissible_matrix.period_block_projection.local_basis_condition) (j) (T : Fin j → WittCoordinateLift (g + r)) (h : ∀ i, T i ∈ theta_coordinate_value_pow_four_transform g r) : is_admissible_matrix.period_block_projection.block_diagonal_adjoint j T ∈ theta_coordinate_value_pow_four_transform (g * j) (r * j) :=
  ((map_polynomial_family_comp g r j 0).1.choose_spec T h).1
variable (a : EmbeddingWeightHypotheses) (map_polynomial_family_comp : is_admissible_matrix.period_block_projection.local_basis_condition)
include a
include map_polynomial_family_comp in
theorem block_adjoint_projection_identity : ∀ j (γ : Fin j → SiegelGeometry.GermExpressionBound (g + r)), (∀ i, laurent_series_compatible (γ i)) → ∃ β : SiegelGeometry.GermExpressionBound (g * j + r * j), laurent_series_compatible β ∧
    ∀ T, (∀ i, T i ∈ theta_coordinate_value_pow_four_transform g r) → SiegelGeometry.arithmeticAction_1 β.1 (is_admissible_matrix.period_block_projection.block_diagonal_adjoint j T) = is_admissible_matrix.period_block_projection.block_diagonal_adjoint j fun i => SiegelGeometry.arithmeticAction_1 (γ i).1 (T i)
  | 0, _, _ => ⟨1, fun _ => Matrix.one_mulVec _, fun _ _ => Matrix.ext fun i => i.elim0⟩
  | j + 1, γ, u => by
    obtain ⟨β, v, q⟩ := block_adjoint_projection_identity j (Fin.init γ) fun _ => u _
    obtain ⟨δ, w, -, k⟩ := (a.l.analytic_continuity_1 (g * j) (r * j) g r).2.1 β _ v (u (Fin.last j))
    exact ⟨δ, w, fun T m => (k _ (block_matrix_pos_def map_polynomial_family_comp j _ fun _ => m _) _ (m _)).trans (congrArg (is_admissible_matrix.polynomial_sum_bound · _) (q _ fun _ => m _))⟩
variable (m0 : 0 < M) (dot_product_singleton_words : 2 ∣ M)
include m0 dot_product_singleton_words
theorem exists_evaluation_ne_zero_1 {T : WittCoordinateLift (g + r)} (m : T ∈ theta_coordinate_value_pow_four_transform g r) : ∃ c, co M T (none, c) ≠ 0 := by
  obtain ⟨c, u⟩ := ne_iff.1 ((a.b.integral_polynomial_condition_33 g M m0 dot_product_singleton_words (is_admissible_matrix.local_component_lifting T) m.2).1 ((is_admissible_matrix.elliptic_quotient_parameter T).mulVec fun j => is_admissible_matrix.exi_110 none j))
  refine ⟨c, ?_⟩
  rw [(((a.b.hB1 g r).1 T m).2.2.2 M (none, c)).1, SiegelGeometry.ex]
  exact mul_ne_zero u (Complex.exp_ne_zero _)
include map_polynomial_family_comp in
theorem block_adjoint_coefficient_formula : ∀ j (T₀ : Fin j → WittCoordinateLift (g + r)), (∀ i, T₀ i ∈ theta_coordinate_value_pow_four_transform g r) → ∀ i, ∃ μ : (Fin j → WittCoordinateLift (g + r)) → ℂ, μ T₀ ≠ 0 ∧
    ∀ k, ∃ k', ∀ T, (∀ i, T i ∈ theta_coordinate_value_pow_four_transform g r) → co M (is_admissible_matrix.period_block_projection.block_diagonal_adjoint j T) k' = μ T * co M (T i) k
  | 0, _, _, i => i.elim0
  | j + 1, T₀, u, i => by
    obtain ⟨π₁, π₂, h1, h2⟩ := (a.b.hB1 g r).2 (g * j) (r * j) M
    have h : ∀ T : Fin (j + 1) → WittCoordinateLift (g + r), (∀ i, T i ∈ theta_coordinate_value_pow_four_transform g r) → ∀ k, co M (is_admissible_matrix.period_block_projection.block_diagonal_adjoint (j + 1) T) k =
      co M (is_admissible_matrix.period_block_projection.block_diagonal_adjoint j (Fin.init T)) (π₁ k) * co M (T (Fin.last j)) (π₂ k) := fun T m => h1 _ (block_matrix_pos_def map_polynomial_family_comp j _ fun _ => m _) _ (m _)
    cases i using Fin.lastCases with
    | last =>
      obtain ⟨c, v⟩ := exists_evaluation_ne_zero_1 a m0 dot_product_singleton_words (block_matrix_pos_def map_polynomial_family_comp j (Fin.init T₀) fun _ => u _)
      exact ⟨fun T => co M (is_admissible_matrix.period_block_projection.block_diagonal_adjoint j (Fin.init T)) (none, c), v, fun k => (h2 (none, c) k (.inl rfl)).imp fun k' w T m => by
        rw [h T m, w.1, w.2]⟩
    | cast i =>
      obtain ⟨c, v⟩ := exists_evaluation_ne_zero_1 a m0 dot_product_singleton_words (u (Fin.last j))
      obtain ⟨μ, n, q⟩ := block_adjoint_coefficient_formula j (Fin.init T₀) (fun _ => u _) i
      refine ⟨fun T => μ (Fin.init T) * co M (T (Fin.last j)) (none, c), mul_ne_zero n v, fun k => ?_⟩
      obtain ⟨k₁, q⟩ := q k
      exact (h2 k₁ (none, c) (.inr rfl)).imp fun k' w T m => by rw [h T m, w.1, w.2, q (Fin.init T) fun _ => m _, mul_right_comm]; rfl
omit dot_product_singleton_words

variable (x : LieHeightHypotheses) {B : PeriodDomainRepresentation g} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {𝒮 : Finset (Finset (SiegelGeometry.FiniteRelationWitnesses g M))}
  (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒮) (b : B.D.Base M θ 𝒯)
include x
omit m0 in
theorem mul_vec_apply_mem_subring {N γ δ} (u : laurent_series_compatible γ) (v : δ ∈ B.D.norm_kronecker_eq_mul N) {p} (h : p ∈ B.X r) : aeval_preserves_congruence γ δ p ∈ B.X r :=
  ⟨is_admissible_matrix.matrix_action_mem_of_maps_le a.G a.l u h.1, RationalBoxApproximation.matrix_action_mem_of_maps_le x.lv v h.2⟩
include combine_algebra_blocks b
omit m0 in
theorem place_interpolation_coeff {γ δ} (u : laurent_series_compatible γ) (v : δ ∈ B.D.norm_kronecker_eq_mul 1) : SubspaceCorrespondence (B.X r) (exists_valuation_comparison_family (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios (co M) θ)) fun p z => p ∈ B.X r ∧ z = aeval_preserves_congruence γ δ p := by
  have fwd : ∀ {γ δ}, laurent_series_compatible γ → δ ∈ B.D.norm_kronecker_eq_mul 1 → ∀ f ∈ exists_valuation_comparison_family (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios (co M) θ), ∃ f' ∈ exists_valuation_comparison_family (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios (co M) θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (aeval_preserves_congruence γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨e, e0, m⟩ := combine_algebra_blocks.mono
    obtain ⟨π, ζ, h1, -, h3⟩ := m γ u
    obtain ⟨G, g1, g2⟩ := polynomial_expression_bound_map_of_monomials x b v
    refine ⟨_, ⟨_, bind₁ (fun i => C (ζ i.1)⁻¹ * rename ((i.1.1, π i.1.1 i.1.2), ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    obtain ⟨s, -, hs⟩ := h3 _ w.1
    have h : HomogeneousEliminationData (co M p.1) fun i => (ζ i)⁻¹ * co M (SiegelGeometry.arithmeticAction_1 γ.1 p.1) (i.1, π i.1 i.2) :=
      ⟨s, fun z => is_admissible_matrix.C.coeff_ne_zero_of_det_transform combine_algebra_blocks (is_admissible_matrix.matrix_action_mem_of_maps_le a.G a.l u w.1) (funext fun i => by simpa [z] using hs (i.1, (π i.1).symm i.2)),
        funext fun i => by
          rw [inv_mul_eq_iff_eq_mul₀ fun z => by simpa [z, e0.ne'] using h1 i, hs, Pi.smul_apply, smul_eq_mul]; ring⟩
    refine (elimination_on_chart_overlap hP (homogeneous_elimination_sum h (g2 _ w.2))).symm.trans (Eq.congr_left ((is_admissible_matrix.eval_bind_2 _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, sum_vanishes_iff_on_uniqueness_sets, mul_assoc]
    exact congrArg _ ((eval_renamed_homogeneous_polynomial (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  have u' := is_admissible_matrix.admissible_inv a.l u
  exact ⟨fun p z h => ⟨h.1, h.2 ▸ mul_vec_apply_mem_subring a x u v h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, mul_vec_apply_mem_subring a x u' (inv_mem v) h, by
    simpa only [inv_inv] using (exists_monomial_phase_transform a u' δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y => ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩,
    fun f h => (fwd u' (inv_mem v) f h).imp fun f' y => ⟨y.1, fun p z h => by rw [h.2, y.2 _ (mul_vec_apply_mem_subring a x u v h.1), exists_monomial_phase_transform a u δ h.1]⟩⟩
theorem finite_chart_images {W : Set (B.P r)} (c : Closed_1 (B.X r) (exists_valuation_comparison_family (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios (co M) θ)) W) :
    {Y | ∃ γ, laurent_series_compatible γ ∧ ∃ δ ∈ B.D.norm_kronecker_eq_mul 1, Y = aeval_preserves_congruence γ δ '' W}.Finite := by
  obtain ⟨G, hG⟩ := combine_algebra_blocks.fin
  have := ((x.idx B.D).1 M m0).2
  have s := (saturation_of_divisor_data.1 c).1
  have k : ∀ {γ γ' δ δ'}, laurent_series_compatible γ' → γ'⁻¹ * γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M → δ'⁻¹ * δ ∈ B.D.norm_kronecker_eq_mul M → aeval_preserves_congruence γ δ '' W ⊆ aeval_preserves_congruence γ' δ' '' W := by
    rintro γ γ' δ δ' u v w _ ⟨p, m, rfl⟩
    have o := mul_vec_apply_mem_subring a x (is_admissible_matrix.germ_computable_of_mem a.l v) w (s m)
    exact ⟨_, mem_closed_of_equivalent c m o ((ArithmeticMatrix.observable_filtration_of_binary_height_bound.coefficient_property_of_finite_expansion combine_algebra_blocks b (s m) o).2 ⟨_, v, _, w, p, rfl, rfl⟩), by
      rw [← paired_matrix_action_mul a (is_admissible_matrix.germ_computable_of_mem a.l v) u _ _ (s m), mul_inv_cancel_left, mul_inv_cancel_left]⟩
  refine ((G.finite_toSet.prod (finite_univ (α := B.D.norm_kronecker_eq_mul 1 ⧸ (B.D.norm_kronecker_eq_mul M).subgroupOf (B.D.norm_kronecker_eq_mul 1)))).image
    fun t => aeval_preserves_congruence t.1 t.2.out.1 '' W).subset ?_
  rintro _ ⟨γ, u, δ, v, rfl⟩
  obtain ⟨γ', m, u', w⟩ := (hG γ u).2
  have w' := QuotientGroup.out_eq' (s := (B.D.norm_kronecker_eq_mul M).subgroupOf (B.D.norm_kronecker_eq_mul 1)) (QuotientGroup.mk ⟨δ, v⟩)
  have tez_100 := QuotientGroup.eq.1 w'
  have twm_100 := QuotientGroup.eq.1 w'.symm
  exact ⟨(γ', QuotientGroup.mk ⟨δ, v⟩), ⟨m, trivial⟩, (k u (by simpa using inv_mem w) twm_100).antisymm (k u' w tez_100)⟩

omit m0 combine_algebra_blocks b
omit a x in
theorem product_frame_update {A ι : Type} {φ : A → ι → ℂ} {p : Fin j → A} {c : Fin j → ι} (h : ∏ i, φ (p i) (c i) ≠ 0) (i t) :
    exists_intermediate_field_with_indep_generators (fun (p : Fin j → A) (c : Fin j → ι) => ∏ i, φ (p i) (c i)) c p (update c i t) = exists_intermediate_field_with_indep_generators φ (c i) (p i) t := by
  have := ProjectivePolynomial.valuation_of_transcendence_basis (fun i => φ (p i)) c i (c i)
  rw [update_eq_self] at this
  rw [exists_intermediate_field_with_indep_generators, ProjectivePolynomial.valuation_of_transcendence_basis fun i => φ (p i), this]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul (this ▸ h))

end ArithmeticAlgebra.T
