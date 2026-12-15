import P.IsIntegralOfPrimeLocalTests_M79204
import P.EvalComplexityBound_M90390
import P.AlgebraicAdjoinOfDimensionGap_M05710
set_option autoImplicit false
noncomputable section

namespace finite_scale_index.idempotent_component_hom.Q
open Matrix Complex Filter Topology Asymptotics MvPolynomial
open multivariate_polynomial_analytic_hypothesis (valuation_neighborhood_condition)
open W (BoundedArithmeticTheta Le)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.analytic_on_complex_ball (height_estimate_of_quartic_duplication local_parameter smooth_continuity_condition_2)
open finite_scale_index.analytic_on_complex_ball.P (intertwining_condition matrix_mul_action_eq_comp_apply one_matrix_action matrix_action_mem_of_maps_le valuation_subring_coordinate_criterion local_parameter_mul pull_differentiable_germ_iff continuous_on_directional_derivative automorphy_factor_mem)
open Z.Moc_103 (algebraic_adjoin_of_dimension_gap period_matrix_norm_estimate quadratic_matrix_transformation)
open weight_submonoid.P (coordinate_decomposition)
variable {D : IsHypersurfacePresentation} {f g : complex_coordinate_condition D.n ℝ → ℂ} {x : complex_coordinate_condition D.n ℝ} {m m' : ℕ} {ι κ : Type}

theorem valuation_exponent_mul (a : valuation_neighborhood_condition D f x m) (b : valuation_neighborhood_condition D g x m') : valuation_neighborhood_condition D (fun y => f y * g y) x (m + m') :=
  (IsBigO.mul a b).congr_right fun _ => (pow_add _ _ _).symm
theorem valuation_eq_exp_neg_order (a : ContinuousWithinAt f D.X x) : valuation_neighborhood_condition D f x 0 := (a.tendsto.isBigO_one ℝ).congr_right fun _ => (pow_zero _).symm
theorem submodule_exponent_prod (t : Finset ι) {F : ι → complex_coordinate_condition D.n ℝ → ℂ} (h : ∀ i ∈ t, valuation_neighborhood_condition D (F i) x m) :
    valuation_neighborhood_condition D (fun y => ∏ i ∈ t, F i y) x (t.card * m) :=
  (IsBigO.finsetProd h).congr_right fun _ => by rw [Finset.prod_const, ← pow_mul, mul_comm]
theorem valuation_exponent_pow (a : valuation_neighborhood_condition D f x m) (r : ℕ) : valuation_neighborhood_condition D (fun y => f y ^ r) x (r * m) :=
  (IsBigO.pow a r).congr_right fun _ => by rw [← pow_mul, mul_comm]
theorem neighborhood_condition_prod (t : Finset ι) {F : ι → complex_coordinate_condition D.n ℝ → ℂ} (h : ∀ i ∈ t, ContinuousWithinAt (F i) D.X x) {i : ι} (q : i ∈ t)
    (a : valuation_neighborhood_condition D (F i) x m) : valuation_neighborhood_condition D (fun y => ∏ i ∈ t, F i y) x m := by
  classical
  exact (valuation_exponent_mul a (submodule_exponent_prod (t.erase i) fun j e => valuation_eq_exp_neg_order (h j (Finset.mem_of_mem_erase e)))).congr_left
    fun y => Finset.mul_prod_erase t (F · y) q
theorem valuation_neighborhood_comp_mul_vec {D₀ : IsHypersurfacePresentation} (A : Matrix (Fin D.n) (Fin D₀.n) ℝ) (h : ∀ y ∈ D₀.X, A *ᵥ y ∈ D.X) {x : complex_coordinate_condition D₀.n ℝ}
    (a : valuation_neighborhood_condition D f (A *ᵥ x) m) : valuation_neighborhood_condition D₀ (fun y => f (A *ᵥ y)) x m :=
  (IsBigO.comp_tendsto a (A.mulVecLin.toContinuousLinearMap.continuous.continuousWithinAt.tendsto_nhdsWithin h)).trans
    ((A.mulVecLin.toContinuousLinearMap.differentiableAt.isBigO_sub.mono nhdsWithin_le_nhds).norm_norm.pow m)
theorem exists_differentiable_local_chart (c : HomogeneousConePresentation D) {a b : ι → complex_coordinate_condition D.n ℝ → ℂ} (ha : ∀ i, D.DifferentiablePointGerm (a i)) (hb : ∀ i, D.DifferentiablePointGerm (b i))
    (n : ∀ x ∈ D.X, ∃ i, b i x ≠ 0) (e : ∀ x ∈ D.X, ∀ i, f x * b i x = a i x) : D.DifferentiablePointGerm f := (pull_differentiable_germ_iff c).2 fun v h => by
  obtain ⟨i, z⟩ := n _ (c.bij.1 v h).1
  have d : DifferentiableWithinAt ℂ (fun v => a i (c.pt v) / b i (c.pt v)) c.Ω v := by
    simp only [div_eq_mul_inv]
    exact ((pull_differentiable_germ_iff c).1 (ha i) v h).mul (((pull_differentiable_germ_iff c).1 (hb i) v h).inv z)
  exact d.congr_of_eventuallyEq
    (((((pull_differentiable_germ_iff c).1 (hb i) v h).continuousWithinAt.tendsto.eventually_ne z).and eventually_mem_nhdsWithin).mono
      fun w q => eq_div_of_mul_eq q.1 (e _ (c.bij.1 w q.2).1 i)) (eq_div_of_mul_eq z (e _ (c.bij.1 v h).1 i))
variable [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {B : ℝ} {w : ℕ}
theorem pullback_mem_of_germ_bound (t : ∀ i, (fun y => θ y i) ∈ D.affine_pullback_mem) (h : D.DifferentiablePointGerm f) (l : ∀ x ∈ D.X, Le B w (f x) (θ x)) : f ∈ D.affine_pullback_mem := by
  obtain ⟨A, e, -, b⟩ := period_matrix_norm_estimate t
  refine ⟨h, Real.exp B * A ^ w, e * w, fun y hy => ((l y hy).2 (.refl ℂ)).trans ?_⟩
  rw [mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b y hy) w) (Real.exp_pos _).le
theorem integral_family_over_fraction_field (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (t : ∀ i, (fun y => θ y i) ∈ D.affine_pullback_mem) {P : Polynomial (MvPolynomial κ ℂ)} (h : P.Monic) :
    {φ : D.X → ℂ | (∃ f ∈ D.affine_pullback_mem, (fun x : D.X => f x) = φ) ∧ ∀ x : D.X, P.eval₂ (eval (θ x)) (φ x) = 0}.Finite := by
  let T : Subalgebra ℂ (D.X → ℂ) := (intertwining_condition D).map (Pi.algHom ℂ _ fun x : D.X => Pi.evalAlgHom ℂ _ x.1)
  haveI : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  haveI : NoZeroDivisors T := ⟨by
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ e
    exact (weight_submonoid.P.minimal_relation_of_independent_eval count_le_succ_height_mul_pi a ha b hb fun x q => congrFun (congrArg Subtype.val e) ⟨x, q⟩).imp
      (fun z => Subtype.ext (funext fun x => z x.1 x.2)) fun z => Subtype.ext (funext fun x => z x.1 x.2)⟩
  haveI := NoZeroDivisors.to_isDomain T
  let j : MvPolynomial κ ℂ →+* T := (aeval fun i => (⟨_, _, t i, rfl⟩ : T)).toRingHom
  refine ((Polynomial.finite_setOf_isRoot (h.map j).ne_zero).image Subtype.val).subset ?_
  rintro _ ⟨⟨f, a, rfl⟩, e⟩
  refine ⟨⟨_, f, a, rfl⟩, (Polynomial.eval_map _ _).trans (Subtype.ext (funext fun x => ?_)), rfl⟩
  refine (Polynomial.hom_eval₂ P j ((Pi.evalRingHom _ x).comp T.val.toRingHom) _).trans (Eq.trans ?_ (e x))
  congr 1
  exact ringHom_ext (fun r => by simp [j]) fun i => by simp [j]

theorem coordinate_dependence (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (uniform_bound_self_adjoint_integral_matrix : analytic_on_complex_ball.analytic_matrix_hypothesis) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) : polynomial_specialization_condition_7 := by
  intro D κ _ θ N k w n B ψ t h r tendsto_inv_pow_at_top_zero
  classical
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  have m := fun i => pullback_mem_of_germ_bound (fun i => (t i).1) (h i).1 fun _ => theta_bound_apply (h i).2
  have ms := fun γ (q : γ ∈ D.norm_kronecker_eq_mul N) i => ((uniform_bound_self_adjoint_integral_matrix D).2.2 γ (k * w) _ (algebraic_adjoin_of_dimension_gap q)).1 (m i)
  have e0 : ∀ γ ∈ D.norm_kronecker_eq_mul N, ∀ x ∈ D.X, (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ k)⁻¹ • θ (arithmeticAction_1 γ x) = θ x ∧
      ∀ i, (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ k)⁻¹ ^ w * ψ i (arithmeticAction_1 γ x) = height_estimate_of_quartic_duplication D γ (k * w) (ψ i) x := fun γ q x hx =>
    ⟨by rw [quadratic_matrix_transformation t q hx, inv_smul_smul₀ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap q) hx).1)],
      fun i => by rw [height_estimate_of_quartic_duplication, inv_pow, ← pow_mul, inv_mul_eq_div]⟩
  let F : matrix_transformation_group D.n → Fin n → D.X → ℂ := fun γ i x => height_estimate_of_quartic_duplication D γ (k * w) (ψ i) x
  have fin : (F '' D.norm_kronecker_eq_mul N).Finite := by
    choose P p1 p2 projection_eq_of_bracket_eq_zero _ using fun i => (h i).2
    refine (Set.Finite.pi' fun i => integral_family_over_fraction_field count_le_succ_height_mul_pi (fun i => (t i).1) (p1 i)).subset ?_
    rintro _ ⟨γ, q, rfl⟩ i
    refine ⟨⟨_, ms γ q i, rfl⟩, fun x => ?_⟩
    have := (W.ValuedFieldIntegration.eval_weighted_homogeneous_smul_1 (RingHom.id ℂ) (fun n => (p2 i n).1) (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ k)⁻¹ _ _).trans
      (mul_eq_zero_of_right _ (projection_eq_of_bracket_eq_zero i _ (matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap q) x.2)))
    rw [(e0 γ q x x.2).2] at this
    rw [← (e0 γ q x x.2).1]
    exact this
  choose! g g1 g2 using fun φ (q : φ ∈ fin.toFinset) => fin.mem_toFinset.1 q
  have cc : ∀ γ, ∀ δ ∈ D.norm_kronecker_eq_mul N, ∀ i, ∀ x ∈ D.X, height_estimate_of_quartic_duplication D γ (k * w) (ψ i) (arithmeticAction_1 δ x) =
      D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D δ) x ^ (k * w) * height_estimate_of_quartic_duplication D (γ * δ) (k * w) (ψ i) x := fun γ δ q i x hx => by
    rw [height_estimate_of_quartic_duplication, height_estimate_of_quartic_duplication, matrix_mul_action_eq_comp_apply, local_parameter_mul, (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap q) hx).2.1, mul_pow, ← div_div,
      mul_div_cancel₀ _ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap q) hx).1)]
  have c1 : ∀ γ γ', F γ = F γ' → ∀ δ ∈ D.norm_kronecker_eq_mul N, F (γ * δ) = F (γ' * δ) := fun γ γ' e δ q => funext fun i => funext fun x =>
    mul_left_cancel₀ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap q) x.2).1) ((cc γ δ q i x x.2).symm.trans
      ((congrFun (congrFun e i) ⟨_, matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap q) x.2⟩).trans (cc γ' δ q i x x.2)))
  have c2 : ∀ φ ∈ fin.toFinset, ∀ δ ∈ D.norm_kronecker_eq_mul N, F (g φ * δ) ∈ fin.toFinset := fun φ a δ q =>
    fin.mem_toFinset.2 ⟨_, mul_mem (g1 φ a) q, rfl⟩
  have curve_point_vanishing_of_fiber_hypotheses : ∀ φ ∈ fin.toFinset, ∀ δ ∈ D.norm_kronecker_eq_mul N, F (g (F (g φ * δ)) * δ⁻¹) = φ := fun φ a δ q => by
    rw [c1 _ _ (g2 _ (c2 φ a δ q)) _ (inv_mem q), mul_inv_cancel_right, g2 φ a]
  refine ⟨fin.toFinset.card, fun x => (∏ φ ∈ fin.toFinset, ∏ i, height_estimate_of_quartic_duplication D (g φ) (k * w) (ψ i) x) ^ r,
    Finset.card_pos.2 ⟨_, fin.mem_toFinset.2 ⟨1, one_mem _, rfl⟩⟩, ⟨?_, fun δ q x hx => ?_⟩, fun x hx => ⟨?_, fun z => ?_,
      fun m o => valuation_exponent_pow (submodule_exponent_prod _ fun φ a => ?_) r⟩⟩
  · exact analytic_on_complex_ball.P.mem_of_eq_on_domain ((intertwining_condition D).pow_mem ((intertwining_condition D).prod_mem fun φ a => (intertwining_condition D).prod_mem (t := Finset.univ) fun i _ =>
      ms _ (g1 φ a) i) r) fun y _ => by simp only [Pi.pow_apply, Finset.prod_apply]
  · simp only [cc _ δ q _ x hx, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_pow, ← pow_mul]
    refine congrArg₂ (· * ·) (congrArg _ (by ring)) (congrArg (· ^ r) (Finset.prod_nbij' (fun φ => F (g φ * δ))
      (fun φ => F (g φ * δ⁻¹)) (fun φ a => c2 φ a δ q) (fun φ a => c2 φ a _ (inv_mem q)) (fun φ a => curve_point_vanishing_of_fiber_hypotheses φ a δ q)
      (fun φ a => by simpa only [inv_inv] using curve_point_vanishing_of_fiber_hypotheses φ a _ (inv_mem q)) fun φ a => Finset.prod_congr rfl fun i _ => ?_))
    exact (congrFun (congrFun (g2 _ (c2 φ a δ q)) i) ⟨x, hx⟩).symm
  · have := exists_uniform_power_bound (le_prod_of_one_le fin.toFinset fun φ a => le_prod_of_one_le Finset.univ fun i _ => (congrArg₂ (Le B w) ((e0 _ (g1 φ a) x hx).2 i)
      (e0 _ (g1 φ a) x hx).1).mp (le_smul (theta_bound_apply (h i).2 (matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (g1 φ a)) hx)) _)) r
    rwa [Finset.card_fin, ← mul_assoc _ (n : ℝ), ← mul_assoc _ n] at this
  · obtain ⟨φ, a, z⟩ := Finset.prod_eq_zero_iff.1 (eq_zero_of_pow_eq_zero z)
    obtain ⟨i, -, z⟩ := Finset.prod_eq_zero_iff.1 z
    exact ⟨_, g1 φ a, i, (div_eq_zero_iff.1 z).resolve_right (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap (g1 φ a)) hx).1)⟩
  · obtain ⟨i, o⟩ := o _ (g1 φ a)
    exact neighborhood_condition_prod _ (fun i _ => continuous_on_directional_derivative c (ms _ (g1 φ a) i).1 x hx) (Finset.mem_univ i) ((valuation_exponent_mul (valuation_neighborhood_comp_mul_vec _
      (fun y => matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (g1 φ a))) o) (valuation_eq_exp_neg_order (((continuous_on_directional_derivative c (automorphy_factor_mem cn _).1 x hx).pow _).inv₀
        (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap (g1 φ a)) hx).1)))).congr_left fun y => (div_eq_mul_inv _ _).symm)

theorem exists_theta_mem_mul_with_smul_identity (C : D.LevelIndexedCoordinateFamily) {σ y y' u N} (p : 0 < N) (d : 3 ∣ N) (h : C.GaloisLevelCompatibility σ y y' u) : ∀ x' ∈ D.X, ∃ x, C.conjugate_orbit_condition σ u N x x' := by
  obtain ⟨u', -, a, b⟩ := (fib_100.local_matrix_mul_vec_mem D (fib_100.graded_matrix_ring C) σ y y' u h).1
  exact fun x' q => ((C.lin N _ _ _ _ p d a).choose_spec.2 x' q).1.imp fun x e => (b N p x x').2 e

theorem cont_diff_and_polynomial_of_linear_generators {j : ℕ} (A : Matrix κ κ ℂ) (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) :
    ∃ P' : MvPolynomial κ ℂ, P'.IsHomogeneous j ∧ ∀ (z z' : κ → ℂ) (a : ℂ), A *ᵥ z' = a • (fun i => σ (z i)) →
      eval z' P' = a ^ j * σ (eval z P) := by
  refine ⟨aeval A.toMvPolynomial (map (σ : ℂ →+* ℂ) P), one_mul j ▸ (h.map _).aeval _ A.toMvPolynomial_isHomogeneous,
    fun z z' a b => ?_⟩
  have g : ∀ p : MvPolynomial κ ℂ, aeval z' p = eval z' p := fun _ => rfl
  rw [fib_100.ContinuousAnalyticMaps_1.eval_frobenius_scaling, ← Z.Ari_100.ev_algebra_map_mul (h.map _), ← b]
  exact (comp_aeval_apply _ (aeval z') _).trans (congrArg (fun y : κ → ℂ => eval y (map (σ : ℂ →+* ℂ) P))
    (funext fun i => (g _).trans (by rw [toMvPolynomial_eval_eq_apply])))

theorem continuous_projection_det (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) : conjugate_theta_scaling_condition := by
  intro D C N k p d wt
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨r, tendsto_inv_pow_at_top_zero, full⟩ := (C.base N p d).1.full
  have block_matrix_data := (C.base 3 three_pos dvd_rfl).1
  refine ⟨r, tendsto_inv_pow_at_top_zero, fun σ y y' u κ B f unit_equation_ratio_height_le mk exists_valuation_comparison_family le => ?_⟩
  obtain ⟨A, -, hA⟩ := C.lin N σ y y' u p d mk
  have aeval_mem_span_of_quotient_span : ∀ i, D.OrthogonalTripotentDecomposition N (k * (r * κ)) fun x => C.θ 3 x i ^ (r * κ) := fun i =>
    Z.Ari_100.orthogonal_decomposition_pow ⟨block_matrix_data.integral_of_derivation_valuation_bounds i, fun γ g => (coordinate_decomposition wt i).2 γ (fib_100.generated_le_of_subset d g)⟩ _
  have T : ∀ f, D.OrthogonalTripotentDecomposition N (k * (r * κ)) f → ∃ f', D.OrthogonalTripotentDecomposition N (k * (r * κ)) f' ∧ ∀ x ∈ D.X, ∀ x' (a : ℂ),
      A *ᵥ C.θ N x' = a • (fun i => σ (C.θ N x i)) → f' x' = a ^ (k * κ) * σ (f x) := fun f q => by
    rw [mul_left_comm] at q ⊢
    obtain ⟨P, h, e⟩ := (full _ _).1 q
    obtain ⟨P', h', e'⟩ := cont_diff_and_polynomial_of_linear_generators A σ h
    exact ⟨_, (full _ _).2 ⟨P', h', fun _ _ => rfl⟩, fun x hx x' a b => (e' _ _ a b).trans (by rw [e x hx])⟩
  obtain ⟨F, hF, upper_half_plane_twist⟩ := T f exists_valuation_comparison_family
  choose G hG h_loc_16674 using fun i => T _ (aeval_mem_span_of_quotient_span i)
  have key : ∀ x x', C.conjugate_orbit_condition σ u N x x' → ∃ s : ℂ, s ≠ 0 ∧ C.θ 3 x' = s • σ ∘ C.θ 3 x ∧ (∃ i, G i x' ≠ 0) ∧ x ∈ D.X ∧
      ∀ i, s ^ (r * κ) * σ (f x) * G i x' = F x' * C.θ 3 x' i ^ (r * κ) := fun x x' ⟨v, a, b⟩ => by
    obtain ⟨hx, -, s, s0, e⟩ := (C.ex 3 σ three_pos dvd_rfl unit_equation_ratio_height_le).2 x x' v a (C.wf _ _ _ _ a).2.2.1
    obtain ⟨t, t0, e'⟩ := (hA x hx).2 x' v a b
    obtain ⟨i, n⟩ := Function.ne_iff.1 (block_matrix_data.model.ne x hx)
    refine ⟨s, s0, e, ⟨i, (h_loc_16674 i x hx x' t e').trans_ne (mul_ne_zero (pow_ne_zero _ t0)
      ((map_ne_zero σ).2 (pow_ne_zero _ n)))⟩, hx, fun i => ?_⟩
    rw [h_loc_16674 i x hx x' t e', upper_half_plane_twist x hx x' t e', e, Pi.smul_apply, smul_eq_mul, map_pow, mul_pow]
    ring
  choose! b hb using exists_theta_mem_mul_with_smul_identity C p d mk
  choose! s s0 s1 s2 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos using fun x' q => key _ x' (hb x' q)
  refine ⟨fun x' => s x' ^ (r * κ) * σ (f (b x')), ⟨pullback_mem_of_germ_bound block_matrix_data.integral_of_derivation_valuation_bounds (exists_differentiable_local_chart c (fun i => (Z.Ari_100.tripotent_decomposition_mul hF (aeval_mem_span_of_quotient_span i)).1.1)
    (fun i => (hG i).1.1) s2 determinant_product_equations_of_pos) fun x q => (congrArg (Le B _ _) (s1 x q)).mpr (le_smul (bound_preserved_by_automorphism (le _ (mul_vec_eq_zero_of_det_ne_zero x q)) σ) _),
      fun γ g x q => ?_⟩, fun x x' h => ?_⟩
  · obtain ⟨i, n⟩ := s2 x q
    have := determinant_product_equations_of_pos _ (matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap g) q) i
    rw [(hG i).2 γ g x q, hF.2 γ g x q, show C.θ 3 (arithmeticAction_1 γ x) i ^ (r * κ) = _ from (aeval_mem_span_of_quotient_span i).2 γ g x q,
      mul_mul_mul_comm _ (F x), ← determinant_product_equations_of_pos x q i] at this
    exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap g) q).1) n) (this.trans (mul_mul_mul_comm _ _ _ _))
  · obtain ⟨t, t0, t1, ⟨i, n⟩, -, integral_base_of_positive_level⟩ := key x x' h
    exact ⟨t, t0, t1, mul_right_cancel₀ n ((determinant_product_equations_of_pos x' (C.wf _ _ _ _ h.choose_spec.1).2.1 i).trans (integral_base_of_positive_level i).symm)⟩

end finite_scale_index.idempotent_component_hom.Q
