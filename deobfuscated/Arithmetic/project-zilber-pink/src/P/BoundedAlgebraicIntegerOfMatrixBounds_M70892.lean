import P.ExistsAdNilpotentEigenvectorOfRowPairi_M72773

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.P
open Matrix Finset Complex Filter Topology finite_scale_index.L
open analytic_matrix_data (ScaledLaurentMonomialData)
open holds_after_finite_extension.NaturalScalarFamilyCondition (mem_homogeneous_system_of_mem_domain)
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K} {n : ℕ} (c : WeightedAutomorphyFactor μ n) {y : complex_coordinate_condition D.n ℝ} {ι : Type}

theorem exists_projection_commuting_ad (D : IsHypersurfacePresentation) : ∃ e : transform_compatible D.n ℂ, ∀ x, (is_admissible_complex_vector D x ↔ e *ᵥ x = 0) ∧ e * ad D.L ℂ x = ad D.L ℂ (e *ᵥ x) ∧
    ad D.L ℂ x * e = ad D.L ℂ (e *ᵥ x) := by
  obtain ⟨e, contract_wedge⟩ := analytic_matrix_data.MatrixNorms.ex D
  refine ⟨_, fun x => ⟨⟨fun h => analytic_matrix_data.MatrixNorms.eval_eq_zero_of_mapped_theta_vanishing contract_wedge analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients (neg_ne_zero.2 I_ne_zero) analytic_matrix_data.MatrixNorms.ad_preserves_vector_locus
    (fun w m => m.self_of_nhdsWithin analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients) x (eventually_mem_nhdsWithin.mono fun z m => by
      simp [show ad D.L ℂ (block_mem_lie_algebra_iff z) *ᵥ x = 0 from h z m]), fun h y hy => ?_⟩, (analytic_matrix_data.MatrixNorms.real_matrix_estimate_1 D e contract_wedge).2.1 x⟩⟩
  rw [IsHypersurfacePresentation.complex_structure_intertwine, ← analytic_matrix_data.MatrixNorms.map_mul_vec_fixed contract_wedge hy, ← ((analytic_matrix_data.MatrixNorms.real_matrix_estimate_1 D e contract_wedge).2.1 _).2, ← mulVec_mulVec, h, mulVec_zero]
theorem eq_of_common_local_values [Fintype ι] (a : ι → μ.M) {u u' : μ.M} (h : ∀ y, c.EquivariantDomainMap y → (∀ i, a i ∈ μ.O y) → ∃ z, IntegralMatrixHypotheses μ y u z ∧ IntegralMatrixHypotheses μ y u' z) :
    u = u' := by
  obtain ⟨y, m, p⟩ := exists_field_of_partial_mem_ideal (Sum.elim a (Sum.elim c.t fun q : Fin n × Fin K.N => c.δ q.1 (μ.v q.2)))
  exact eq_of_common_integral_witnesses m (((eventually_equivariant_domain_map_1 (c := c) ⟨m, fun b => ⟨p (.inr (.inl b)), fun z o => c.sp b z ▸ sum_mem fun q _ =>
    mul_mem (p (.inr (.inr (b, q)))) (orbit_stable_under_action m o _)⟩⟩).and (eventually_mem_finite_family m fun i => p (.inl i))).mono fun x q => h x q.1 q.2)
variable {c} in
theorem row_dot_admissible_eq_zero (tendsto_diagonal_of_uniform : dedekind_ideal_property) (r : c.EquivariantDomainMap y) {x : complex_coordinate_condition D.n ℂ} (h : is_admissible_complex_vector D x) (w : List (Fin n)) (b : Fin n) :
    (μ.val y ∘ c.row w b) ⬝ᵥ x = 0 := (integral_matrix_fold r w b _).2.symm.trans
  ((congrArg _ ((coefficient_linear_combination c _ _ _).symm.trans ((tendsto_diagonal_of_uniform D K μ n c).1 _ h _ _))).trans (IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion r.1).2)
theorem is_complex_matrix_lift.ad (hy : y ∈ D.X) {ζ : complex_coordinate_condition D.n μ.M} {z} (h : ∀ i, IntegralMatrixHypotheses μ y (ζ i) (z i)) : is_complex_matrix_lift μ y (ad D.L μ.M ζ) (ad D.L ℂ z) :=
  is_complex_matrix_lift.matrix_relation_combine hy (fun _ _ _ => IntegralMatrixHypotheses.int hy _) h
theorem transformed_monomial_mem (hy : y ∈ D.X) {p : complex_coordinate_condition D.n ℂ} (e : D.complex_structure_intertwine y *ᵥ p = I • p) (z : complex_coordinate_condition D.n ℂ) :
    D.pm y *ᵥ (ad D.L ℂ (-I • block_mem_lie_algebra_iff y + p) *ᵥ z + z) = 0 := by
  have a : D.pm y *ᵥ ad D.L ℂ p *ᵥ z = 0 := eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem)
    (funext fun j => (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (by
      change holds_after_finite_extension.AnalyticContinuation_1.killing_pairing_ne_zero D _ _ = 0
      rw [holds_after_finite_extension.AnalyticContinuation_1.pairing_projection_adjoint, holds_after_finite_extension.AnalyticContinuation_1.killing_pairing_ad_skew, mulVec_mulVec, analytic_on_complex_ball.P.norm_bound_operator_action hy e, zero_mulVec]
      simp)))
  rw [ad_add_3, add_mulVec, add_right_comm, mulVec_add, a, add_zero, ad_smul_of_comm_ring, smul_mulVec, holds_after_finite_extension.NaturalScalarFamilyCondition.pm_mul_vec_apply]
  simp only [IsHypersurfacePresentation.complex_structure_intertwine, mulVec_add, mulVec_smul, holds_after_finite_extension.NaturalScalarFamilyCondition.mem_of_coordinate_extension (mem_homogeneous_system_of_mem_domain hy)]
  match_scalars <;> ring_nf <;> simp

theorem bounded_algebraic_integer_of_matrix_bounds (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (tendsto_diagonal_of_uniform : dedekind_ideal_property) {ζ : complex_coordinate_condition D.n μ.M} (h0 : ∀ b, c.row [] b ⬝ᵥ ζ = 0)
    (h1 : ∀ i b, c.row [i] b ⬝ᵥ ζ = if i = b then -1 else 0) :
    (∀ u e, c.row u e ᵥ* ad D.L μ.M ζ ^ 3 = c.row u e ᵥ* ad D.L μ.M ζ) ∧ (∀ e, c.row [] e ᵥ* ad D.L μ.M ζ = -c.row [] e) ∧
      ∀ v, (∀ u e, u.length ≤ 1 → c.row u e ⬝ᵥ v = 0) → ∀ u e, c.row u e ⬝ᵥ ad D.L μ.M ζ *ᵥ v = c.row u e ⬝ᵥ v := by
  obtain ⟨ε, hε⟩ := exists_projection_commuting_ad D
  have transformed_chart_value := fun y (r : c.EquivariantDomainMap y) u e k => (⟨matrix_action_apply_mem r u e k, rfl⟩ : IntegralMatrixHypotheses μ y _ ((μ.val y ∘ c.row u e) k))
  have pt : ∀ y, c.EquivariantDomainMap y → (∀ i, ζ i ∈ μ.O y) → is_complex_matrix_lift μ y (ad D.L μ.M ζ) (ad D.L ℂ (μ.val y ∘ ζ)) ∧ ∃ p, D.complex_structure_intertwine y *ᵥ p = I • p ∧
      ad D.L ℂ (-I • block_mem_lie_algebra_iff y + p) ^ 3 = ad D.L ℂ (-I • block_mem_lie_algebra_iff y + p) ∧ ε * ad D.L ℂ (μ.val y ∘ ζ) = ε * ad D.L ℂ (-I • block_mem_lie_algebra_iff y + p) :=
    fun y r o => by
      have d := fun u e => (IntegralMatrixHypotheses.dot_singleton_coordinate r.1 (transformed_chart_value y r u e) fun i => ⟨o i, rfl⟩).2.symm
      obtain ⟨p, p1, -, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings weighted_projectors_mul_inverse tendsto_diagonal_of_uniform r (fun b => (d _ b).trans (h0 b ▸ (IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion r.1).2)) fun i b => (d _ b).trans (by
        rw [h1]; split_ifs; exacts [((IntegralMatrixHypotheses.tendsto_of_flat_valuation_transfer r.1).exi_106 r.1).2, (IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion r.1).2])
      refine ⟨is_complex_matrix_lift.ad r.1 fun i => ⟨o i, rfl⟩, p, p1, ((isUnit_iff_isUnit_det _).2 projection_eq_of_bracket_eq_zero.1).mul_right_cancel ?_, ?_⟩
      · rw [← transpose_mul_form_eq_form_mul, ← (SemiconjBy.pow_right (projection_eq_of_bracket_eq_zero.2 _) 3).eq, ← projection_eq_of_bracket_eq_zero.2, ad_smul_of_comm_ring, _root_.smul_pow, ad_cube_eq_neg (mem_homogeneous_system_of_mem_domain r.1), smul_neg, ← neg_smul]
        congr 2
        rw [pow_three, holds_after_finite_extension.NaturalScalarFamilyCondition.local_polynomial]; ring
      · rw [(hε _).1, mulVec_sub, sub_eq_zero] at closed_pair_orbit_bound
        rw [(hε _).2.1, (hε _).2.1]; exact congrArg _ closed_pair_orbit_bound
  have kl : ∀ y, c.EquivariantDomainMap y → ∀ u e x x', ε *ᵥ x = ε *ᵥ x' → (μ.val y ∘ c.row u e) ⬝ᵥ x = (μ.val y ∘ c.row u e) ⬝ᵥ x' :=
    fun y r u e x x' h => sub_eq_zero.1 ((dotProduct_sub _ _ _).symm.trans (row_dot_admissible_eq_zero tendsto_diagonal_of_uniform r ((hε _).1.2 (by
      rw [mulVec_sub, h, sub_self])) u e))
  have cm := fun x => (hε x).2.1.trans (hε x).2.2.symm
  refine ⟨fun u e => funext fun j => eq_of_common_local_values c ζ fun y r o => ?_, fun e => funext fun j => eq_of_common_local_values c ζ fun y r o => ?_,
    fun v h u e => eq_of_common_local_values c (Sum.elim ζ v) fun y r o => ?_⟩
  · obtain ⟨a, p, -, p2, projection_eq_of_bracket_eq_zero⟩ := pt y r o
    refine ⟨_, pow_three (ad D.L μ.M ζ) ▸ IntegralMatrixHypotheses.dot_singleton_coordinate r.1 (transformed_chart_value y r u e) fun k => a.mul r.1 (a.mul r.1 a) k j,
      (congrArg (IntegralMatrixHypotheses μ y _) (kl y r u e _ _ (funext fun k => congrFun (congrFun (?_ : ε * _ = ε * _) k) j))).mp
        (IntegralMatrixHypotheses.dot_singleton_coordinate r.1 (transformed_chart_value y r u e) fun k => a k j)⟩
    rw [← mul_assoc, projection_eq_of_bracket_eq_zero, cm, mul_assoc, ← mul_assoc ε, projection_eq_of_bracket_eq_zero, cm, mul_assoc, projection_eq_of_bracket_eq_zero, cm, ← mul_assoc, ← mul_assoc, ← pow_three', p2]
  · obtain ⟨a, p, p1, -, projection_eq_of_bracket_eq_zero⟩ := pt y r o
    refine ⟨_, IntegralMatrixHypotheses.dot_singleton_coordinate r.1 (transformed_chart_value y r [] e) fun k => a k j, (congrArg (IntegralMatrixHypotheses μ y _) ?_).mp (IntegralMatrixHypotheses.exi_106 r.1 (transformed_chart_value y r [] e j))⟩
    have := (((tendsto_diagonal_of_uniform D K μ n c).2 y r).1 _).1.2 (transformed_monomial_mem r.1 p1 (Pi.single j 1)) [] e le_rfl
    rw [dotProduct_add, dotProduct_single_one, mulVec_single_one] at this
    exact (eq_neg_of_add_eq_zero_left this).symm.trans (kl y r [] e _ _ (funext fun k => congrFun (congrFun projection_eq_of_bracket_eq_zero.symm k) j))
  · obtain ⟨a, p, p1, -, projection_eq_of_bracket_eq_zero⟩ := pt y r fun i => o (.inl i)
    have exists_invariant_of_bounded_degree := fun i => (⟨o (.inr i), rfl⟩ : IntegralMatrixHypotheses μ y (v i) ((μ.val y ∘ v) i))
    refine ⟨_, IntegralMatrixHypotheses.dot_singleton_coordinate r.1 (transformed_chart_value y r u e) fun k => IntegralMatrixHypotheses.dot_singleton_coordinate r.1 (a k) exists_invariant_of_bounded_degree, (congrArg (IntegralMatrixHypotheses μ y _) (kl y r u e _ _ ?_)).mp
      (IntegralMatrixHypotheses.dot_singleton_coordinate r.1 (transformed_chart_value y r u e) exists_invariant_of_bounded_degree)⟩
    have := (hε _).1.1 ((((tendsto_diagonal_of_uniform D K μ n c).2 y r).1 (μ.val y ∘ v)).2.1.1 fun u e l =>
      (IntegralMatrixHypotheses.dot_singleton_coordinate r.1 (transformed_chart_value y r u e) exists_invariant_of_bounded_degree).2.symm.trans (h u e l ▸ (IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion r.1).2))
    rw [mulVec_sub, sub_eq_zero] at this
    change _ = ε *ᵥ ad D.L ℂ _ *ᵥ _
    rw [mulVec_mulVec, projection_eq_of_bracket_eq_zero, cm, ← mulVec_mulVec, this, mulVec_mulVec _ (ad _ _ _) ε, ← cm, ← mulVec_mulVec, ad_add_3, add_mulVec,
      mulVec_mulVec _ (ad _ _ p), analytic_on_complex_ball.P.norm_bound_operator_action r.1 p1, zero_mulVec, add_zero, ad_smul_of_comm_ring, smul_mulVec,
      show ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ _ = _ from holds_after_finite_extension.NaturalScalarFamilyCondition.complex_structure_mul_projection (mem_homogeneous_system_of_mem_domain r.1) _, smul_smul]
    simp

end finite_scale_index.valuation_matrix_subring.P
