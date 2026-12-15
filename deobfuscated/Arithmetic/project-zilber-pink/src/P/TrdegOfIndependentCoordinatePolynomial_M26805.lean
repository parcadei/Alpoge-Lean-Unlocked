import P.OrthogonalMatrixSplitting_M54230
import P.AutomorphyFactorAction_M72960
import P.ExistsUniformResidueBound_M58449

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.MatrixEvaluation
open Matrix Complex Filter Topology Set
open MvPolynomial (eval)
open analytic_on_complex_ball (differential_height_family_condition)
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} {k r : ℕ} {θ θ' θ₁ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {f f' φ φ' : differential_generation_condition D} {c d : RationalAndLocalMatrixData D} {g : transform_compatible D.n ℝ}
  {x x' : complex_coordinate_condition D.n ℝ} {S T : Set (complex_coordinate_condition D.n ℝ)} {σ : ℂ ≃+* ℂ}

theorem exists_uniform_lattice_bound_1 (R : Polynomial (MvPolynomial (Fin r) ℂ)) (m : R.Monic) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w z, ‖w‖ ≤ 1 → (R.map (eval w)).eval z = 0 → ‖z‖ ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin r → ℂ) 1).exists_bound_of_continuousOn
    (f := fun w (i : Fin R.natDegree) => eval w (R.coeff i)) (continuous_pi fun i => MvPolynomial.continuous_eval _).continuousOn
  refine ⟨(B.toNNReal + 1 : NNReal), NNReal.coe_nonneg _, fun w z a e => ?_⟩
  have := Polynomial.IsRoot.norm_lt_cauchyBound (m.map (eval w)).ne_zero e
  rw [Polynomial.cauchyBound, (m.map _).leadingCoeff, nnnorm_one, div_one, m.natDegree_map] at this
  refine NNReal.coe_le_coe.2 (this.le.trans (add_le_add (Finset.sup_le fun i h => NNReal.coe_le_coe.1 ?_) le_rfl))
  rw [Polynomial.coeff_map]
  exact ((norm_le_pi_norm (fun i : Fin R.natDegree => eval w (R.coeff i)) ⟨i, Finset.mem_range.1 h⟩).trans
    (hB w (mem_closedBall_zero_iff.2 a))).trans (Real.le_coe_toNNReal B)
theorem flat_bound_of_surjective_tests {α β ι : Type} [Zero β] {S : ι → Set α} {ψ : ι → α → β} (h : ∀ i j, EqOn (ψ i) (ψ j) (S i ∩ S j)) :
    ∃ φ, ∀ i, EqOn φ (ψ i) (S i) := by
  classical
  exact ⟨fun x => if h : ∃ i, x ∈ S i then ψ h.choose x else 0, fun i x m =>
    (dif_pos ⟨i, m⟩).trans (h _ _ ⟨Exists.choose_spec (p := fun i => x ∈ S i) _, m⟩)⟩
theorem generation_bounds_inter (a : NumberFieldGenerationBounds D S) (b : NumberFieldGenerationBounds D T) : NumberFieldGenerationBounds D (S ∩ T) := fun x m => ⟨(a x m.1).1, inter_mem (a x m.1).2 (b x m.2).2⟩
theorem number_field_generation_bounds_self : NumberFieldGenerationBounds D D.X := fun _ m => ⟨m, self_mem_nhdsWithin⟩
theorem block_diagonal_sets_monotone {s t : ℝ} (h : s ≤ t) : block_diagonal_adjoint D x s ⊆ block_diagonal_adjoint D x t := fun _ m => ⟨m.1, m.2.trans_le h⟩
theorem slash_eventually_eq (a : differential_height_family_condition D g) (h : f =ᶠ[𝓝[D.X] (g *ᵥ x)] f') : height_estimate_of_quartic_duplication D g k f =ᶠ[𝓝[D.X] x] height_estimate_of_quartic_duplication D g k f' :=
  (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin a.2).eventually h).mono
    fun y e => congrArg (· / D.automorphy_factor_pow_ne_zero_and_continuous (g.map ofReal) y ^ k) e
variable (K k θ σ S θ') in
def AffineRelationSystem : Prop := ∀ x ∈ S, ∃ d, EtaleSolution K k θ θ' σ x d

variable (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (jacobian_matrix_identity : analytic_continuity_condition_9) (complex_of_rooted_direction_system : theta_relations_field_condition) (det_pow_mul_prod_det_eq : analytic_differentiability_condition_5) (rk : etale_solution_power_invariance) (affine_lie_morphism_of_torsion_fixed : compatible_etale_solutions_in_towers) (bounded_aeval_int : adjoint_dilate_cover) (blm_100 : analytic_polynomial_hypothesis_8)
include cn in
theorem analytic_growth_of_local_bounds (a : differential_height_family_condition D g) : EqOn (height_estimate_of_quartic_duplication D g⁻¹ k (height_estimate_of_quartic_duplication D g k f)) f D.X := fun y hy => by
  rw [analytic_matrix_data.K.weight_action_mul cn _ ((cn D).2.1 g a).1 hy, mul_nonsing_inv _ a.1.1, analytic_matrix_data.K.variable_sub_one_mem cn hy]
include cn in
theorem finite_evaluation_comparison (B : AnalyticParametrization 3 k θ) (i : Fin r) : FinitelyGeneratedRelAlgClosedBase D k (θ · i) := ⟨(B.2.2.1 i).1, (finite_singleton fun y : D.X => θ y i).subset (by
  rintro _ ⟨γ, h, rfl⟩
  refine funext fun y => (congrArg (· / _) ((B.2.2.1 i).2 γ h y y.2)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k ?_))
  exact (congrArg (D.automorphy_factor_pow_ne_zero_and_continuous · y) (Matrix.ext fun _ _ => (ofReal_intCast _).symm)).trans_ne (analytic_matrix_data.K.automorphy_factor_action cn (analytic_matrix_data.K.lift_satisfies_family_condition cn h) y.2).1)⟩
include cn in
theorem automorphy_factor_norm_le (G : transform_compatible D.n ℂ) : ∃ C, ∀ y ∈ D.X, ‖D.automorphy_factor_pow_ne_zero_and_continuous G y‖ ≤ C := by
  obtain ⟨C, _, h, -⟩ := (cn D).2.2.2.2
  exact ((isCompact_closedBall (0 : complex_coordinate_condition D.n ℂ) C).exists_bound_of_continuousOn (((continuous_const.mul analytic_on_complex_ball.P.negated_matrix_parameter_bound).mul
    continuous_const).add continuous_const).matrix_det.continuousOn).imp fun _ e y m =>
      e _ (mem_closedBall_zero_iff.2 (h y m).2.2.2.2)
include rk in
theorem weight_transform_theta (K : ScaledLaurentMonomialData D) (B : AnalyticParametrization 3 k θ) {w : ℕ} (e : k ∣ w) (h : FinitelyGeneratedRelAlgClosedBase D w f) {a : transform_compatible D.n ℚ} (q : rational_transform_condition_1 D a) : FinitelyGeneratedRelAlgClosedBase D w (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a) w f) := by
  obtain ⟨j, rfl⟩ := e
  exact ((rk D K k r θ B).1 j f).1 h a q
include affine_lie_morphism_of_torsion_fixed in
theorem lift (B : AnalyticParametrization 3 k θ) {ι : Type} [Finite ι] (w : ι → ℕ) (F : ι → differential_generation_condition D) (o : NumberFieldGenerationBounds D S) (t : ContractibleSpace S)
    (a : AffineRelationSystem K k θ θ' S c.σ) (m : c.y' ∈ S) (j : K.theta_pair_condition c k θ θ') (h : ∀ i, k ∣ w i ∧ FinitelyGeneratedRelAlgClosedBase D (w i) (F i)) : ∃ F' : ι → differential_generation_condition D,
      (∀ i, K.J c (w i) (F i) (F' i)) ∧ ∀ x ∈ S, ∃ d, EtaleSolution K k θ θ' c.σ x d ∧ ∀ i, K.J d (w i) (F i) (F' i) := by
  have := Fintype.ofFinite ι
  choose u hu using fun i => (h i).1
  obtain rfl : w = fun i => k * u i := funext hu
  exact affine_lie_morphism_of_torsion_fixed D K k r θ B c θ' S ι u F o t a m j fun i => (h i).2
include jacobian_matrix_identity
theorem paired_splitting_comparison (h : K.J d k f f') : K.J d k f φ' ↔ f' =ᶠ[𝓝[D.X] d.y'] φ' := ((jacobian_matrix_identity D K d).2.2.2.1 k f f' h).2.2.2.1 φ'
theorem integral_of_derivation_valuation_bounds (h : K.J d k f f') : analytic_at_point D f' d.y' := ((jacobian_matrix_identity D K d).2.2.2.1 k f f' h).2.1
theorem symmetric_lift_of_box (h : K.J d k f f') (a : EqOn f φ D.X) : K.J d k φ f' := by
  obtain ⟨e, -, -, -, -, -, i⟩ := (jacobian_matrix_identity D K d).2.2.2.2.2.2.1
  exact (i _ _ _).2 ((paired_splitting_comparison jacobian_matrix_identity ((i _ _ _).1 h)).2 (a.eventuallyEq_of_mem self_mem_nhdsWithin))
theorem ad_intertwine_mul_vec (h : K.J d k f f') (o : NumberFieldGenerationBounds D S) (m : d.y' ∈ S) (a : EqOn f' φ' S) : K.J d k f φ' :=
  (paired_splitting_comparison jacobian_matrix_identity h).2 (a.eventuallyEq_of_mem (o _ m).2)
theorem EtaleSolution.symplectic_similitude_restriction (h : EtaleSolution K k θ θ' σ x d) (o : NumberFieldGenerationBounds D S) (m : x ∈ S) (a : EqOn θ₁ θ' S) : EtaleSolution K k θ θ₁ σ x d :=
  ⟨h.1, h.2.1, fun i => ad_intertwine_mul_vec jacobian_matrix_identity (h.2.2 i) o (h.2.1.symm ▸ m) fun _ z => (congrFun (a z) i).symm⟩
theorem AffineRelationSystem.integral_of_derivation_valuation_bounds (a : AffineRelationSystem K k θ θ' S σ) (i : Fin r) : ∀ y ∈ S, analytic_at_point D (θ' · i) y := fun y m =>
  (a y m).elim fun _ e => e.2.1 ▸ MatrixEvaluation.integral_of_derivation_valuation_bounds jacobian_matrix_identity (e.2.2 i)
include det_pow_mul_prod_det_eq in
theorem eq_on_inter_of_eventually_eq (o : NumberFieldGenerationBounds D (S ∩ T)) (p : IsPreconnected (S ∩ T)) (a : AffineRelationSystem K k θ θ' S σ) (b : AffineRelationSystem K k θ θ₁ T σ) (m : x ∈ S ∩ T)
    (e : ∀ i, (θ' · i) =ᶠ[𝓝[D.X] x] (θ₁ · i)) : EqOn θ' θ₁ (S ∩ T) := fun _ z => funext fun i =>
  (det_pow_mul_prod_det_eq D _).2.2 _ _ o p (fun y u => ⟨a.integral_of_derivation_valuation_bounds jacobian_matrix_identity i y u.1, b.integral_of_derivation_valuation_bounds jacobian_matrix_identity i y u.2⟩) x m (e i) z
include rk in
theorem int (B : AnalyticParametrization 3 k θ) {j : ℕ} (h : FinitelyGeneratedRelAlgClosedBase D (k * j) f) (σ : ℂ ≃+* ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x d θ' f', EtaleSolution K k θ θ' σ x d →
    K.J d (k * j) f f' → ‖f' x‖ ≤ C * (1 + ‖θ' x‖) ^ j := by
  obtain ⟨_, _, _, _, _, R, -, -, -, -, -, m, e⟩ := (rk D K k r θ B).2 Unit (fun _ => j) (fun _ => f) (fun _ => h) _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients
  obtain ⟨C, c0, hC⟩ := exists_uniform_lattice_bound_1 _ ((m ()).map (MvPolynomial.map (σ : ℂ →+* ℂ)))
  refine ⟨C, c0, ?_⟩
  rintro _ d θ' f' ⟨rfl, rfl, a⟩ b
  have p : 0 < 1 + ‖θ' d.y'‖ := by positivity
  have s0 := d.ok.2.2.2.1
  have := hC ((((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) • θ' d.y') ((((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) ^ j * f' d.y') (by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_pos.2 p).le, inv_mul_le_iff₀ p]; linarith) (by
    generalize (((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) = t
    have := congrArg (d.σ : ℂ →+* ℂ) ((e (d.σ.symm (t / d.s ^ k)) d.y d.ok.1).2 ()).1
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂] at this
    rw [Polynomial.map_map, Polynomial.eval_map, ← this]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun a => by simp) fun i => ?_
      have := ((jacobian_matrix_identity D K d).2.2.2.1 _ _ _ (a i)).2.2.1
      simp only [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.coe_coe,
        RingEquiv.apply_symm_apply, this]
      field_simp
    · simp only [map_mul, map_pow, RingHom.coe_coe, RingEquiv.apply_symm_apply, ((jacobian_matrix_identity D K d).2.2.2.1 _ _ _ b).2.2.1, div_pow, pow_mul]
      field_simp)
  rwa [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (inv_pos.2 p).le, inv_pow, inv_mul_le_iff₀' (pow_pos p j)] at this
include cn complex_of_rooted_direction_system
theorem trdeg_of_independent_coordinate_polynomials (a : differential_height_family_condition D g) (m : x ∈ D.X) (m' : x' ∈ D.X) (e : g *ᵥ x = d.y) (e' : g *ᵥ x' = d.y') : ∃ d' : RationalAndLocalMatrixData D, d'.σ = d.σ ∧
    d'.y = x ∧ d'.y' = x' ∧ ∀ k f f', K.J d k f f' → K.J d' k (height_estimate_of_quartic_duplication D g k f) (height_estimate_of_quartic_duplication D g k f') := by
  have t := ((cn D).2.1 g a).2
  have u : ∀ x ∈ D.X, ∃ e : RationalAndLocalMatrixData D, e.σ = .refl ℂ ∧ e.y = x ∧ e.y' = g *ᵥ x ∧ ∀ k f, analytic_at_point D f (g *ᵥ x) → K.J e k (height_estimate_of_quartic_duplication D g k f) f :=
    fun x m => by
      obtain ⟨e, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := (jacobian_matrix_identity D K d).2.2.2.2.2.2.2.2.2 _ (analytic_on_complex_ball.G.differential_height_family_condition.c a) x m _ (t x m)
      refine ⟨e, e1, e2, spe_100, fun k f h => (((jacobian_matrix_identity D K e).2.2.2.2.2.2.2.2.1 e1).2 k _ f).2
        ⟨spe_100 ▸ h, eventuallyEq_of_mem self_mem_nhdsWithin fun z q => ?_⟩⟩
      rw [integral_polynomial_hypothesis_of_aux_conditions, one_pow, one_smul, finite_prime_condition_of_max_valuation_diff, exists_homogeneous_block_restriction, (complex_of_rooted_direction_system D K _ (analytic_on_complex_ball.G.differential_height_family_condition.c a) z q _ (t z q)).1]; rfl
  obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := u x m
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := u x' m'
  obtain ⟨q', s1, s2, mul_vec_eq_zero_of_det_ne_zero, -, -, determinant_product_equations_of_pos⟩ := (jacobian_matrix_identity D K q).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, -, -, -, le_mul_pow_succ_of_div_le⟩ := (jacobian_matrix_identity D K p).2.2.2.2.2.2.2.1 d (e.symm.trans projection_eq_of_bracket_eq_zero.symm)
  obtain ⟨w, tez_100, twm_100, analytic_tensor_entry, -, -, -, invariant_period_coefficient⟩ := (jacobian_matrix_identity D K v).2.2.2.2.2.2.2.1 q' (by rw [s2, eva_104, v3, e'])
  exact ⟨w, by rw [tez_100, v1, s1, p1, bracket_quadratic_form_le]; rfl, by rw [twm_100, v2, p2], by rw [analytic_tensor_entry, mul_vec_eq_zero_of_det_ne_zero, definable_formula_exists_arrays], fun k f f' h =>
    invariant_period_coefficient _ _ _ _ (le_mul_pow_succ_of_div_le _ _ _ _ (transpose_mul_form_eq_form_mul k f (e ▸ ((jacobian_matrix_identity D K d).2.2.2.1 k f f' h).1)) h) ((determinant_product_equations_of_pos _ _ _).1 (definable_exists_finite_coefficient_data k f' (e' ▸ integral_of_derivation_valuation_bounds jacobian_matrix_identity h)))⟩
theorem exists_transformed_matrix_data (a : differential_height_family_condition D g) (d : RationalAndLocalMatrixData D) : ∃ d' : RationalAndLocalMatrixData D, d'.σ = d.σ ∧ d'.y = g *ᵥ d.y ∧ d'.y' = g *ᵥ d.y' ∧
    ∀ k f f', K.J d k (height_estimate_of_quartic_duplication D g k f) f' → K.J d' k f (height_estimate_of_quartic_duplication D g⁻¹ k f') :=
  have i : ∀ y, g⁻¹ *ᵥ g *ᵥ y = y := fun y => by rw [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]
  (trdeg_of_independent_coordinate_polynomials cn jacobian_matrix_identity complex_of_rooted_direction_system ((cn D).2.1 g a).1 (a.2 _ d.ok.1) (a.2 _ d.ok.2.1) (i _) (i _)).imp fun _ e =>
    ⟨e.1, e.2.1, e.2.2.1, fun k _ _ h => symmetric_lift_of_box jacobian_matrix_identity (e.2.2.2 k _ _ h) (analytic_growth_of_local_bounds cn a)⟩
theorem exists_bounded_automorphy_factor_1 (a : differential_height_family_condition D g) (m : x ∈ D.X) (e : d.y' = g *ᵥ x) (h : K.J d k f f') : analytic_at_point D (height_estimate_of_quartic_duplication D g k f') x := by
  obtain ⟨d', -, -, rfl, t⟩ := trdeg_of_independent_coordinate_polynomials (K := K) (d := d) cn jacobian_matrix_identity complex_of_rooted_direction_system a (((cn D).2.1 g a).1.2 _ d.ok.1) m
    (by rw [mulVec_mulVec, mul_nonsing_inv _ a.1.1, one_mulVec]) e.symm
  exact integral_of_derivation_valuation_bounds jacobian_matrix_identity (t _ _ _ h)
include det_pow_mul_prod_det_eq rk affine_lie_morphism_of_torsion_fixed bounded_aeval_int blm_100
theorem con_101 (B : AnalyticParametrization 3 k θ) {ρ : ℝ} {𝒜 : Set (transform_compatible D.n ℚ)} (n : D.n < ρ) (group_action_of_lie_data : 𝒜.Finite) (one : 1 ∈ 𝒜) (j : K.theta_pair_condition c k θ θ')
    (A : ∀ a ∈ 𝒜, rational_transform_condition_1 D a ∧ exists_positive_trace_ratio a *ᵥ c.y' ∈ block_diagonal_adjoint D c.y' ρ ∧ K.theta_pair_condition c k (analytic_coordinate_value D a k θ) (analytic_coordinate_value D a k θ')) (o : AffineRelationSystem K k θ θ' (block_diagonal_adjoint D c.y' ρ) c.σ) :
    ∃ θ₂, EqOn θ₂ θ' (block_diagonal_adjoint D c.y' ρ) ∧ AffineRelationSystem K k θ θ₂ (⋃ a ∈ 𝒜, (exists_positive_trace_ratio a).mulVec '' block_diagonal_adjoint D c.y' ρ) c.σ := by
  have := group_action_of_lie_data.to_subtype
  have p := c.ok.2.1
  obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction, -, parameter_product_le_1, -⟩ := blm_100 D _ p ρ
  have bounded_relation_complexity_of_section_coordinate := fun a : 𝒜 => analytic_matrix_data.K.finite_family_of_ordered_iso (A a a.2).1.1
  have op := fun a : 𝒜 => blm_100 D _ ((bounded_relation_complexity_of_section_coordinate a).2 _ p) ρ
  obtain ⟨φ, h_loc_3617, h_mem_2215⟩ := lift affine_lie_morphism_of_torsion_fixed B (fun _ : 𝒜 × Fin r => k) (fun t => height_estimate_of_quartic_duplication D (exists_positive_trace_ratio t.1.1) k (θ · t.2)) def_101 (ist_100 n).2 o (ist_100 n).1 j
    fun t => ⟨dvd_rfl, weight_transform_theta rk K B dvd_rfl (finite_evaluation_comparison cn B _) (A _ t.1.2).1⟩
  have ok : ∀ a : 𝒜, AffineRelationSystem K k θ (fun x i => height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a.1)⁻¹ k (φ (a, i)) x) (block_diagonal_adjoint D (exists_positive_trace_ratio a.1 *ᵥ c.y') ρ) c.σ := fun a x m => by
    obtain ⟨y, q, rfl⟩ := (matrix_criterion_of_valuation_reduction _ (bounded_relation_complexity_of_section_coordinate a)).ge m
    obtain ⟨d, ⟨d1, rfl, -⟩, d2⟩ := h_mem_2215 y q
    obtain ⟨e, e1, -, e2, spe_100⟩ := exists_transformed_matrix_data (K := K) cn jacobian_matrix_identity complex_of_rooted_direction_system (bounded_relation_complexity_of_section_coordinate a) d
    exact ⟨e, e1.trans d1, e2, fun i => spe_100 _ _ _ (d2 (a, i))⟩
  have e1 := fun a : 𝒜 => eq_on_inter_of_eventually_eq jacobian_matrix_identity det_pow_mul_prod_det_eq (generation_bounds_inter (op a).1 def_101) ((bounded_aeval_int D _ ((bounded_relation_complexity_of_section_coordinate a).2 _ p)).2.2.1 _ p ρ) (ok a) o
    ⟨((op a).2.1 n).1, (A a a.2).2.1⟩ fun i => (slash_eventually_eq ((cn D).2.1 _ (bounded_relation_complexity_of_section_coordinate a)).1 (by
      rw [mulVec_mulVec, nonsing_inv_mul _ (bounded_relation_complexity_of_section_coordinate a).1.1, one_mulVec]
      exact (paired_splitting_comparison jacobian_matrix_identity (h_loc_3617 (a, i))).1 ((A a a.2).2.2 i))).trans ((analytic_growth_of_local_bounds cn (bounded_relation_complexity_of_section_coordinate a)).eventuallyEq_of_mem self_mem_nhdsWithin)
  have pm := fun a : 𝒜 => (parameter_product_le_1 _ ((bounded_relation_complexity_of_section_coordinate a).2 _ p)).1 (A a a.2).2.1
  have e2 := fun a : 𝒜 => (e1 a).eventuallyEq_of_mem (generation_bounds_inter (op a).1 def_101 _ ⟨pm a, (ist_100 n).1⟩).2
  obtain ⟨ψ, e⟩ := flat_bound_of_surjective_tests fun a b : 𝒜 => eq_on_inter_of_eventually_eq jacobian_matrix_identity det_pow_mul_prod_det_eq (generation_bounds_inter (op a).1 (op b).1) ((bounded_aeval_int D _ ((bounded_relation_complexity_of_section_coordinate a).2 _ p)).2.2.1 _ ((bounded_relation_complexity_of_section_coordinate b).2 _ p) ρ)
    (ok a) (ok b) ⟨pm a, pm b⟩ fun i => ((e2 a).trans (e2 b).symm).mono fun _ z => congrFun z i
  refine ⟨ψ, fun x m => ?_, fun x m => ?_⟩
  · have : x ∈ block_diagonal_adjoint D (exists_positive_trace_ratio (1 : transform_compatible D.n ℚ) *ᵥ c.y') ρ := by rwa [L.trace_ratio_one, one_mulVec]
    exact (e ⟨1, one⟩ this).trans (e1 ⟨1, one⟩ ⟨this, m⟩)
  · obtain ⟨a, q, m⟩ := mem_iUnion₂.1 m
    have := (matrix_criterion_of_valuation_reduction _ (bounded_relation_complexity_of_section_coordinate ⟨a, q⟩)).le m
    exact (ok ⟨a, q⟩ x this).imp fun d z => EtaleSolution.symplectic_similitude_restriction jacobian_matrix_identity z (op _).1 this (e ⟨a, q⟩)

theorem definable_exists_bounded_degree : global_etale_solution_extension := fun D K k r θ B c θ' r₀ l 𝒜 n l1 group_action_of_lie_data one j A commuting_span_involution_bound o => by
  have p := c.ok.2.1
  have tendsto_inv_pow_at_top_zero : 0 < r₀ := (Nat.cast_nonneg _).trans_lt n
  have le : ∀ m : ℕ, r₀ ≤ l ^ m * r₀ := fun m => le_mul_of_one_le_left tendsto_inv_pow_at_top_zero.le (one_le_pow₀ l1.le)
  have op := fun ρ => (blm_100 D _ p ρ).1
  have p0 := ((blm_100 D _ p r₀).2.1 n).1
  have bounded_relation_complexity_of_section_coordinate := fun a q => analytic_matrix_data.K.finite_family_of_ordered_iso (A a q).1.1
  have sec_103 : ∀ {θ₁}, EqOn θ₁ θ' (block_diagonal_adjoint D c.y' r₀) → K.theta_pair_condition c k θ θ₁ ∧ ∀ a ∈ 𝒜, K.theta_pair_condition c k (analytic_coordinate_value D a k θ) (analytic_coordinate_value D a k θ₁) := fun e =>
    ⟨(EtaleSolution.symplectic_similitude_restriction jacobian_matrix_identity ⟨rfl, rfl, j⟩ (op _) p0 e).2.2, fun a q i => (paired_splitting_comparison jacobian_matrix_identity ((A a q).2.2 i)).2 (slash_eventually_eq (bounded_relation_complexity_of_section_coordinate a q)
      (eventuallyEq_of_mem (op _ _ (A a q).2.1).2 fun _ z => (congrFun (e z) i).symm))⟩
  choose t t1 t2 using show ∀ m : ℕ, ∃ θ₁, EqOn θ₁ θ' (block_diagonal_adjoint D c.y' r₀) ∧ AffineRelationSystem K k θ θ₁ (block_diagonal_adjoint D c.y' (l ^ m * r₀)) c.σ from fun m => by
    induction m with
    | zero => exact ⟨θ', eqOn_refl _ _, by rwa [pow_zero, one_mul]⟩
    | succ m ih =>
      obtain ⟨θ₁, a, b⟩ := ih
      obtain ⟨θ₂, u, v⟩ := con_101 cn jacobian_matrix_identity complex_of_rooted_direction_system det_pow_mul_prod_det_eq rk affine_lie_morphism_of_torsion_fixed bounded_aeval_int blm_100 B (n.trans_le (le m)) group_action_of_lie_data one (sec_103 a).1
        (fun x q => ⟨(A x q).1, block_diagonal_sets_monotone (le m) (A x q).2.1, (sec_103 a).2 x q⟩) b
      exact ⟨θ₂, (u.mono (block_diagonal_sets_monotone (le m))).trans a, fun x q => v x (commuting_span_involution_bound _ (le m) (by rwa [← mul_assoc, ← pow_succ']))⟩
  obtain ⟨ψ, e⟩ := flat_bound_of_surjective_tests fun a b => eq_on_inter_of_eventually_eq jacobian_matrix_identity det_pow_mul_prod_det_eq (generation_bounds_inter (op _) (op _)) (by
    have := (bounded_aeval_int D _ p).2.2.1 _ p (min (l ^ a * r₀) (l ^ b * r₀))
    rw [inter_self] at this
    exact (Set.ext fun y => (and_congr_right' lt_min_iff).trans and_and_left : block_diagonal_adjoint D _ _ = block_diagonal_adjoint D _ _ ∩ block_diagonal_adjoint D _ _) ▸ this)
    (t2 a) (t2 b) ⟨block_diagonal_sets_monotone (le a) p0, block_diagonal_sets_monotone (le b) p0⟩ fun i =>
      eventuallyEq_of_mem (op _ _ p0).2 fun _ z => congrFun ((t1 a z).trans (t1 b z).symm) i
  obtain ⟨C, hC⟩ := (blm_100 D _ p 0).2.2.2.2.2
  have ex : ∀ y ∈ D.X, ∃ m : ℕ, l ^ m ≤ (|C| / r₀ + 1) * (1 + ‖y‖) ^ 2 ∧ y ∈ block_diagonal_adjoint D c.y' (l ^ (m + 1) * r₀) := fun y q => by
    have a : 1 ≤ (1 + ‖y‖) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg y))
    refine (exists_nat_pow_near (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) a) l1).imp
      fun m z => ⟨z.1, block_diagonal_sets_monotone (le_trans ?_ (mul_le_mul_of_nonneg_right z.2.le tendsto_inv_pow_at_top_zero.le)) (hC y q).1⟩
    rw [mul_right_comm, add_mul, div_mul_cancel₀ _ tendsto_inv_pow_at_top_zero.ne']
    exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (by positivity)
  have ok : AffineRelationSystem K k θ ψ D.X c.σ := fun y q => (ex y q).elim fun m z => (t2 _ y z.2).imp fun d u => EtaleSolution.symplectic_similitude_restriction jacobian_matrix_identity u (op _) z.2 (e _)
  have e0 : EqOn ψ θ' (block_diagonal_adjoint D c.y' r₀) := ((e 0).mono (block_diagonal_sets_monotone (le 0))).trans (t1 0)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, ∀ a ∈ 𝒜, ∀ i, ∀ x ∈ D.X, ‖ψ (exists_positive_trace_ratio a *ᵥ x) i‖ ≤ E * (1 + ‖ψ x‖) := by
    refine (((eventually_all_finite group_action_of_lie_data).2 fun a q => eventually_all.2 fun i => ?_ : ∀ᶠ E : ℝ in atTop, _)).exists
    have derivation_residue_set := weight_transform_theta rk K B dvd_rfl (finite_evaluation_comparison cn B i) (A a q).1
    obtain ⟨φ, h_loc_3617, h_mem_2215⟩ := lift affine_lie_morphism_of_torsion_fixed B (fun _ : Unit => k) _ number_field_generation_bounds_self (bounded_aeval_int D _ p).2.1 ok p (sec_103 e0).1 fun _ => ⟨dvd_rfl, derivation_residue_set⟩
    have := (det_pow_mul_prod_det_eq D _).2.2 _ _ number_field_generation_bounds_self isPreconnected_connectedComponentIn (fun y z => ⟨(h_mem_2215 y z).elim fun d u => u.1.2.1 ▸ integral_of_derivation_valuation_bounds jacobian_matrix_identity (u.2 ()),
      (ok _ ((bounded_relation_complexity_of_section_coordinate a q).2 y z)).elim fun d u => exists_bounded_automorphy_factor_1 cn jacobian_matrix_identity complex_of_rooted_direction_system (bounded_relation_complexity_of_section_coordinate a q) z u.2.1 (u.2.2 i)⟩) _ p ((paired_splitting_comparison jacobian_matrix_identity (h_loc_3617 ())).1 ((sec_103 e0).2 a q i))
    obtain ⟨F, pair_eq_code_of_equality, hF⟩ := int (K := K) (j := 1) jacobian_matrix_identity rk B (by rw [mul_one]; exact derivation_residue_set) c.σ
    obtain ⟨G, hG⟩ := automorphy_factor_norm_le cn ((exists_positive_trace_ratio a).map ofReal)
    refine (eventually_ge_atTop (F * G ^ k)).mono fun E u x z => le_trans ?_ (mul_le_mul_of_nonneg_right u (by positivity))
    obtain ⟨d, d1, d2⟩ := h_mem_2215 x z
    have v := hF x d _ _ d1 (by rw [mul_one]; exact d2 ())
    rw [this z, height_estimate_of_quartic_duplication, norm_div, div_le_iff₀ (norm_pos_iff.2 (pow_ne_zero k (analytic_matrix_data.K.automorphy_factor_action cn (bounded_relation_complexity_of_section_coordinate a q) z).1)), pow_one, norm_pow] at v
    rw [mul_right_comm]
    exact v.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG x z) k) (by positivity))
  obtain ⟨T, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := (blm_100 D _ p r₀).2.2.2.1 _ (lt_add_one r₀)
  obtain ⟨F, hF⟩ := c1.exists_bound_of_continuousOn (f := ψ) (continuousOn_pi.2 fun i y z =>
    ((det_pow_mul_prod_det_eq D _).2.1 y (curve_point_vanishing_of_fiber_hypotheses z).1 (ok.integral_of_derivation_valuation_bounds jacobian_matrix_identity i y (curve_point_vanishing_of_fiber_hypotheses z).1)).1.mono fun _ z => (curve_point_vanishing_of_fiber_hypotheses z).1)
  obtain ⟨u, hu⟩ := pow_unbounded_of_one_lt (1 + |E|) l1
  have transfer_invariant_valuation_predicate : ∀ m : ℕ, ∀ y ∈ block_diagonal_adjoint D c.y' (l ^ m * r₀), 1 + ‖ψ y‖ ≤ (1 + |F|) * (l ^ m) ^ u := fun m => by
    induction m with
    | zero => exact fun y z => by simpa using (hF y (c2 (by simpa using z))).trans (le_abs_self F)
    | succ m ih =>
      intro y z
      obtain ⟨a, q, x, v, rfl⟩ := mem_iUnion₂.1 (commuting_span_involution_bound _ (le m) (by rwa [← mul_assoc, ← pow_succ']))
      have := (pi_norm_le_iff_of_nonneg (x := ψ (exists_positive_trace_ratio a *ᵥ x)) (by positivity)).2 fun i => (hE a q i x v.1).trans
        (mul_le_mul_of_nonneg_right (le_abs_self E) (by positivity))
      rw [pow_succ, mul_pow, ← mul_assoc]
      exact le_trans (by nlinarith [norm_nonneg (ψ x)]) (mul_le_mul (ih x v) hu.le (by positivity) (by positivity))
  refine ⟨ψ, e0, fun i => ⟨(det_pow_mul_prod_det_eq D _).1.2 (ok.integral_of_derivation_valuation_bounds jacobian_matrix_identity i), (1 + |F|) * ((|C| / r₀ + 1) * l) ^ u, 2 * u, fun y q => ?_⟩, ok⟩
  obtain ⟨m, a, b⟩ := ex y q
  refine ((norm_le_pi_norm (ψ y) i).trans (le_add_of_nonneg_left zero_le_one)).trans ((transfer_invariant_valuation_predicate _ y b).trans ?_)
  rw [mul_assoc, pow_mul, ← mul_pow, mul_right_comm, pow_succ]
  gcongr

end finite_scale_index.analytic_matrix_data.MatrixEvaluation
