import P.PolynomialExpressionBoundMapOfMonomial_M36673
import P.GradedWittAction_M80413
import P.TrdegOfIndependentCoordinatePolynomial_M99357

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor.ControlledFiberMap
open Set finite_scale_index.RationalBoxApproximation MvPolynomial
open SiegelGeometry (HomogeneousEliminationData)
open finite_scale_index.analytic_on_complex_ball (local_parameter has_normalized_inverse_data sum_100)
section
variable {ι Q : Type} [Fintype ι] [Fintype Q] {w w' : Q → ι → ℂ}
def exists_extension_matrix_data (w : Q → ι → ℂ) (a : ι → Fin (Fintype.card Q + 1)) : ℂ := ∏ q, ∑ i, ((a i : ℕ) : ℂ) * w q i
theorem exists_denominator_dual_derivation_basis {M : Type} [CommMonoid M] (x : M) : x ^ Fintype.card Q = ∏ _ : Q, x := (Finset.prod_const x).symm
theorem eq_zero_of_grid_vanishing {s : ℂ} (h : exists_extension_matrix_data w' = s • exists_extension_matrix_data w) (a : ι → ℂ) : ∏ q, ∑ i, a i * w' q i = s * ∏ q, ∑ i, a i * w q i := by
  classical
  have H : ∀ w : Q → ι → ℂ, (∏ q, ∑ i, C (w q i) * X i : MvPolynomial ι ℂ).IsHomogeneous (Fintype.card Q) := fun w => by
    simpa using IsHomogeneous.prod Finset.univ (fun q => ∑ i, C (w q i) * X i) (fun _ => 1) fun q _ =>
      IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have := eq_zero_of_eval_zero_at_prod_finset ((∏ q, ∑ i, C (w' q i) * X i) - C s * ∏ q, ∑ i, C (w q i) * X i : MvPolynomial ι ℂ)
    (fun _ => Finset.univ.image (Nat.cast ∘ Fin.val (n := Fintype.card Q + 1))) (fun i => by
    rw [Finset.card_image_of_injective _ (Nat.cast_injective.comp Fin.val_injective), Finset.card_fin]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ i).trans ((H w').sub ((H w).C_mul s)).totalDegree_le)) fun x u => by
    choose a _ e using fun i => Finset.mem_image.1 (u i)
    simpa [exists_extension_matrix_data, ← e, mul_comm, sub_eq_zero] using congrFun h a
  simpa [mul_comm, sub_eq_zero] using congrArg (eval a) this
theorem measure_estimate_of_continuous_graph (H : Submodule ℂ (ι → ℂ)) (h : ∀ a ∈ H, ∏ q, ∑ i, a i * w q i = 0) : ∃ q, ∀ a ∈ H, ∑ i, a i * w q i = 0 := by
  obtain ⟨q, e⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := fun q => (Fintype.linearCombination ℂ (w q) ∘ₗ H.subtype).ker)
    (eq_univ_of_forall fun a => mem_iUnion.2 ((Finset.prod_eq_zero_iff.1 (h a a.2)).imp fun _ u => u.2))
  exact ⟨q, fun a u => e.ge (x := ⟨a, u⟩) trivial⟩
theorem extension_matrix_ne_zero (h : ∀ q, w q ≠ 0) : exists_extension_matrix_data w ≠ 0 := fun z => by
  classical
  obtain ⟨q, e⟩ := measure_estimate_of_continuous_graph (w := w) ⊤ fun a _ => (eq_zero_of_grid_vanishing (s := 0) (w := w) (by rw [z, smul_zero]) a).trans (zero_mul _)
  exact h q (funext fun i => by simpa [Pi.single_apply] using e (Pi.single i 1) trivial)
theorem exists_homogeneous_elimination_pair (h : ∀ q, w q ≠ 0) (q₀ : Q) (h' : w' q₀ ≠ 0) (p : HomogeneousEliminationData (exists_extension_matrix_data w) (exists_extension_matrix_data w')) : ∃ q, HomogeneousEliminationData (w q) (w' q₀) := by
  classical
  obtain ⟨s, s0, e⟩ := p
  obtain ⟨q, z⟩ := measure_estimate_of_continuous_graph (w := w) (Fintype.linearCombination ℂ (w' q₀)).ker fun a u => (mul_eq_zero.1 ((eq_zero_of_grid_vanishing e a).symm.trans
    (Finset.prod_eq_zero (Finset.mem_univ q₀) u))).resolve_left s0
  obtain ⟨k, (com_109 : w' q₀ k ≠ 0)⟩ := Function.ne_iff.1 h'
  have r : ∀ i, w' q₀ k * w q i = w' q₀ i * w q k := fun i => by
    have : (Pi.single i (w' q₀ k) - Pi.single k (w' q₀ i)) ⬝ᵥ w q = 0 := z _ (by simp [mul_comm])
    rwa [sub_dotProduct, single_dotProduct, single_dotProduct, sub_eq_zero] at this
  have shifted_commutator_sandwich_eq_zero : w q k ≠ 0 := fun t => h q (funext fun i => (mul_eq_zero.1 ((r i).trans (by rw [t, mul_zero]))).resolve_left com_109)
  exact ⟨q, w' q₀ k / w q k, div_ne_zero com_109 shifted_commutator_sandwich_eq_zero, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, r, mul_div_cancel_right₀ _ shifted_commutator_sandwich_eq_zero]⟩
def modular_divisibility (x : ι → ℂ) : Prop := ∃ s : ℂ, ∀ i, ∃ b ∈ algebraicClosure ℚ ℂ, x i = s * b
theorem modular_divisibility.exists_extension_matrix_data (h : ∀ q, modular_divisibility (w q)) : modular_divisibility (exists_extension_matrix_data w) := by
  choose s b m e using h
  exact ⟨∏ q, s q, fun a => ⟨ControlledFiberMap.exists_extension_matrix_data b a, prod_mem fun q _ => sum_mem fun i _ => mul_mem (natCast_mem _ (a i)) (m q i), by
    simp only [ControlledFiberMap.exists_extension_matrix_data, e, mul_left_comm _ (s _), ← Finset.mul_sum, Finset.prod_mul_distrib]⟩⟩
omit [Fintype ι] in
theorem modular_divisibility.hol_100 {x : ι → ℂ} (h : modular_divisibility x) (i j) : IsAlgebraic ℚ (x i / x j) := by
  obtain ⟨s, h⟩ := h
  obtain ⟨b, m, e⟩ := h i
  obtain ⟨b', m', e'⟩ := h j
  rw [e, e', mul_div_mul_comm]
  refine mem_algebraicClosure_iff.1 (mul_mem ?_ (div_mem m m'))
  by_cases z : s = 0
  · rw [z, zero_div]; exact zero_mem _
  · rw [div_self z]; exact one_mem _
end
theorem norm_exp_partial_sum_le {C : ℝ} (c : 0 < C) (n : ℕ) : ∃ B : ℝ, ∀ t, 0 ≤ t → Real.exp (-(t / C)) * (1 + t) ^ n ≤ B :=
  ⟨Real.exp (1 / C) * n.factorial * C ^ n, fun t u => by
    have := Real.pow_div_factorial_le_exp ((1 + t) / C) (by positivity) n
    rw [div_pow, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), add_div, Real.exp_add] at this
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact this.trans_eq (by ring)⟩
variable {D : IsHypersurfacePresentation} {Γ Λ : Subgroup (matrix_transformation_group D.n)} {k w : ℕ} {y : complex_coordinate_condition D.n ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
structure Num_100 (D : IsHypersurfacePresentation) (Λ Γ : Subgroup (matrix_transformation_group D.n)) (w : ℕ) (f : complex_coordinate_condition D.n ℝ → ι → ℂ) : Prop where
  exists_valuation_comparison_family : ∀ i, D.DifferentiablePointGerm (f · i) ∧ AdicLiftingConditions D Λ w (f · i) ∧ has_normalized_inverse_data D w (f · i)
  ne : ∀ y ∈ D.X, f y ≠ 0
  sep : ∀ x ∈ D.X, ∀ y ∈ D.X, HomogeneousEliminationData (f x) (f y) → y ∈ mem_of_iterate_smul_relation Γ {x}
  alg : ∀ y, D.complex_matrix_function_condition y → modular_divisibility (f y)
theorem Num_100.fin {f : complex_coordinate_condition D.n ℝ → ι → ℂ} (G : Num_100 D Λ Γ w f) : ∃ (r : ℕ) (u : complex_coordinate_condition D.n ℝ → Fin r → ℂ), Num_100 D Λ Γ w u :=
  have e := (Fintype.equivFin ι).symm
  ⟨_, fun y i => f y (e i), fun i => G.exists_valuation_comparison_family (e i), fun y v z => G.ne y v (funext (e.surjective.forall.2 (congrFun z))),
    fun x u y v ⟨s, s0, r⟩ => G.sep x u y v ⟨s, s0, funext (e.surjective.forall.2 (congrFun r))⟩, fun y h => (G.alg y h).imp fun _ u i => u (e i)⟩
theorem filtered_coefficients_arithmetic_action (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) {γ} (g : γ ∈ D.norm_kronecker_eq_mul 1) (h : D.complex_matrix_function_condition y) : D.complex_matrix_function_condition (arithmeticAction_1 γ y) := by
  obtain ⟨-, -, a, b, -⟩ := lie_compatible_arithmetic_action D D _ _ y ((lv D 1).2 γ (algebraic_adjoin_of_dimension_gap lv g)) (local_approximation_bound.lie_compatible_of_small_range (count_le_succ_height_mul_pi D ⊥ y (local_approximation_bound.bot_lie_subspace_properties h.1)).2.2.2.2.1)
  rw [local_approximation_bound.action_matrix_mul_vec] at a b
  rw [(polynomial_continuity_condition_holds_1 D).2.1 _ (matrix_action_mem_of_maps_le lv g h.1), IsHypersurfacePresentation.sd, b, a]
  exact ((polynomial_continuity_condition_holds_1 D).2.1 y h.1).1 h
theorem level_compatibility_of_galois_comparison (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : F.polynomial_elimination_condition_11) (C : D.LevelIndexedCoordinateFamily) {N : ℕ} (is_compatible_lie_extension : 0 < N) (integral_block_form : 3 ∣ N) (h : D.complex_matrix_function_condition y) : modular_divisibility (C.θ N y) := by
  obtain ⟨j, (z : C.θ N y j ≠ 0)⟩ := Function.ne_iff.1 ((C.base N is_compatible_lie_extension integral_block_form).1.model.ne y h.1)
  refine ⟨C.θ N y j, fun i => ⟨C.θ N y i / C.θ N y j, mem_algebraicClosure_iff.2 (IsAlgebraic.restrictScalars (S := algebraicClosure ℚ ℂ) ℚ
    ((a2 (algebraicClosure ℚ ℂ).toSubfield ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1).to_subtype).2.1 _
      (((polynomial_continuity_condition_holds_1 D).1.image fun y => C.θ N y i / C.θ N y j).mono ?_))), (mul_div_cancel₀ _ z).symm⟩⟩
  rintro _ ⟨σ, f, rfl⟩
  obtain ⟨a, b⟩ := C.ex N σ is_compatible_lie_extension integral_block_form (f _ (mem_algebraicClosure_iff.2 (C.base N is_compatible_lie_extension integral_block_form).2))
  obtain ⟨y', u, m, c⟩ := a y h.1
  obtain ⟨s, s0, e⟩ := (b y y' u m c).2.2
  exact ⟨y', (polynomial_elimination_of_local_criteria D C σ y y' u m h).1, by simp only [e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ s0, map_div₀]⟩
variable (lv : F.CanonicalHeights_1) (ho : analytic_differential_condition_7) (nu : finite_fiber_closure)
include lv ho nu
theorem Num_100.norm {f : complex_coordinate_condition D.n ℝ → ι → ℂ} (G : Num_100 D Λ Γ w f) (le : Γ ≤ D.norm_kronecker_eq_mul 1) [(Λ.subgroupOf Γ).FiniteIndex]
    (cm : ∀ γ ∈ Γ, ∀ y, D.complex_matrix_function_condition y → D.complex_matrix_function_condition (arithmeticAction_1 γ y)) : ∃ (N : ℕ) (u : complex_coordinate_condition D.n ℝ → (ι → Fin (N + 1)) → ℂ), Num_100 D Γ Γ (w * N) u := by
  have K := (nu D).2 Γ le
  have := Fintype.ofFinite (Γ ⧸ Λ.subgroupOf Γ)
  obtain ⟨sl, e⟩ : ∃ sl : Γ → complex_coordinate_condition D.n ℝ → ι → ℂ, ∀ γ y i, sl γ y i = f (arithmeticAction_1 γ.1 y) i / D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1) y ^ w := ⟨_, fun _ _ _ => rfl⟩
  have eventually_eq_of_equal_invariants := fun γ y (v : y ∈ D.X) => pow_ne_zero w (K.derivation_criterion_of_generators γ v)
  have s1 : ∀ i γ δ, ∀ y ∈ D.X, sl γ (arithmeticAction_1 δ.1 y) i = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D δ.1) y ^ w * sl (γ * δ) y i := fun i γ δ y v => by
    rw [e, e, (K.mul γ δ y v).1, (K.mul γ δ y v).2, mul_pow, ← mul_div_assoc, mul_comm (D.automorphy_factor_pow_ne_zero_and_continuous _ y ^ _), mul_div_mul_right _ _ (eventually_eq_of_equal_invariants δ y v)]
  have s0 : ∀ i (s : Γ), s.1 ∈ Λ → ∀ y ∈ D.X, sl s y i = f y i := fun i s t y v =>
    (e _ _ _).trans ((div_eq_iff (eventually_eq_of_equal_invariants s y v)).2 (((G.exists_valuation_comparison_family i).2.1 s.1 t y v).trans (mul_comm _ _)))
  have s2 : ∀ i (γ : Γ), ∀ y ∈ D.X, sl (γ : _ ⧸ Λ.subgroupOf Γ).out⁻¹ y i = sl γ⁻¹ y i := fun i γ y v => by
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf Γ) γ
    refine mul_left_cancel₀ (eventually_eq_of_equal_invariants γ⁻¹ y v) ?_
    rw [e, _root_.mul_inv_rev, ← s1 _ _ _ y v, s0 _ _ (Λ.inv_mem s.2) _ (K.mem _ y v), ← s0 _ 1 Λ.one_mem _ (K.mem _ y v),
      s1 _ _ _ y v, one_mul]
  have mul_vec_eq_zero_of_det_ne_zero : ∀ γ y, sl γ y = (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1) y ^ w)⁻¹ • f (arithmeticAction_1 γ.1 y) := fun γ y => funext fun i => (e _ _ _).trans (div_eq_inv_mul _ _)
  have determinant_product_equations_of_pos : ∀ γ, ∀ y ∈ D.X, sl γ y ≠ 0 := fun γ y v => mul_vec_eq_zero_of_det_ne_zero γ y ▸ smul_ne_zero (inv_ne_zero (eventually_eq_of_equal_invariants γ y v)) (G.ne _ (K.mem γ y v))
  choose B b using fun i => derivative_bounds_iff_list.1 (G.exists_valuation_comparison_family i).2.2
  refine ⟨_, fun y => exists_extension_matrix_data fun q : Γ ⧸ Λ.subgroupOf Γ => sl q.out⁻¹ y, fun a => ⟨mul_prod_mem_lie_word_functional (R := integral_of_derivation_valuation_bounds D) fun q _ => pointwise_sum_mem fun i _ =>
    mul_mem (constant_mem_dyadic_bound _).1 ?_, fun δ t y v => ?_, derivative_bounds_iff_list.2 ⟨∏ _ : Γ ⧸ Λ.subgroupOf Γ, ∑ i, a i * B i, fun y v => ?_⟩⟩,
    fun y v => extension_matrix_ne_zero fun q => determinant_product_equations_of_pos _ y v, fun x u y v p => ?_, fun y v => modular_divisibility.exists_extension_matrix_data fun q => ?_⟩
  · simp only [e, div_eq_mul_inv]
    exact mul_mem (((ho D).2.1 _ (G.exists_valuation_comparison_family i).1).2.2 _ (algebraic_adjoin_of_dimension_gap lv (le q.out⁻¹.2))) (differentiable_germ_inv ((integral_of_derivation_valuation_bounds D).pow_mem ((ho D).1 _) w) (eventually_eq_of_equal_invariants q.out⁻¹))
  · simp only [exists_extension_matrix_data]
    rw [pow_mul, exists_denominator_dual_derivation_basis, ← Finset.prod_mul_distrib]
    refine Fintype.prod_equiv (MulAction.toPerm (⟨δ, t⟩⁻¹ : Γ)) _ _ fun q => ?_
    rw [Finset.mul_sum, MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [s2 _ _ y v, smul_eq_mul, _root_.mul_inv_rev, inv_inv, s1 _ _ ⟨δ, t⟩ y v, mul_left_comm]
  · rw [exists_extension_matrix_data, norm_prod, pow_mul, exists_denominator_dual_derivation_basis, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q _ =>
      (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, Complex.norm_natCast, mul_assoc, e]
    exact mul_le_mul_of_nonneg_left ((K.norm (h := (f · i)) w _ v).trans_le (b i _ (K.mem _ y v))) (Nat.cast_nonneg _)
  · obtain ⟨q, s, s0, r⟩ := exists_homogeneous_elimination_pair (fun q => determinant_product_equations_of_pos _ x u) ((1 : Γ) : Γ ⧸ Λ.subgroupOf Γ) (determinant_product_equations_of_pos _ y v) p
    generalize q.out⁻¹ = γ at r
    generalize (((1 : Γ) : Γ ⧸ Λ.subgroupOf Γ)).out⁻¹ = δ at r
    rw [mul_vec_eq_zero_of_det_ne_zero, mul_vec_eq_zero_of_det_ne_zero, inv_smul_eq_iff₀ (eventually_eq_of_equal_invariants δ y v), smul_smul, smul_smul] at r
    obtain ⟨ε, c, _, rfl, d⟩ := G.sep _ (K.mem γ x u) _ (K.mem δ y v)
      ⟨_, mul_ne_zero (mul_ne_zero (eventually_eq_of_equal_invariants δ y v) s0) (inv_ne_zero (eventually_eq_of_equal_invariants γ x u)), r⟩
    exact ⟨_, mul_mem (inv_mem δ.2) (mul_mem c γ.2), x, rfl, by rw [matrix_mul_action_eq_comp_apply, matrix_mul_action_eq_comp_apply, ← d, inverse_action_action]⟩
  · obtain ⟨s, h⟩ := G.alg _ (cm _ q.out⁻¹.2 y v)
    exact ⟨s / _, fun i => (h i).imp fun b u => ⟨u.1, by rw [e, u.2, div_mul_eq_mul_div]⟩⟩
theorem padic_lift_of_norm_bound (cone : analytic_on_complex_ball.smooth_continuity_condition_2) (analytic_local_factorization : H.theta_exponential_bounds) {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (f : coordinate_expansion_condition D 3 Λ) {h φ : complex_coordinate_condition D.n ℝ → ℂ} {a : ℕ}
    (l : AdicLiftingConditions D (D.norm_kronecker_eq_mul 3) k h) (s : ∀ y ∈ D.X, ‖h y‖ ≤ H.theta_family_height D θ 𝒯 y * ‖θ y‖ ^ a) (m : φ ∈ dyadic_quadratic_valuation_bound D) (l' : AdicLiftingConditions D Λ w φ) :
    has_normalized_inverse_data D (k + w) (h * φ) := by
  have K := (nu D).2 (D.norm_kronecker_eq_mul 3) fun _ v => mem_unit_bound_of_transformation lv (algebraic_adjoin_of_dimension_gap lv v)
  have := f.2
  have := Fintype.ofFinite (D.norm_kronecker_eq_mul 3 ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul 3))
  have nm : ∀ (k : ℕ) (u u' : ℂ) (γ : D.norm_kronecker_eq_mul 3), ∀ y ∈ D.X, u' = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1) y ^ k * u →
      ‖u‖ * √(sum_100 D y) ^ k = ‖u'‖ * √(sum_100 D (arithmeticAction_1 γ.1 y)) ^ k := fun k u u' γ y v e => by
    rw [e, ← K.exists_universal_support_polynomial γ y v, norm_mul, norm_pow, mul_pow]; ring
  have g1 : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → ∀ y ∈ D.X, t * √(sum_100 D y) ^ k ≤ t := fun k t u y v => by
    obtain ⟨-, -, -, -, _, _, c, -⟩ := cone D
    exact mul_le_of_le_one_right u (pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (c y v).2.1))
  have exists_factorial_unit_bound : ∀ u ∈ dyadic_quadratic_valuation_bound D, (fun y => ‖u y‖) ∈ function_subring_on D.X ℝ := fun u v => v.2.imp fun _ v => v.imp fun _ v y t => (norm_norm _).trans_le (v y t)
  obtain ⟨Z, n, z⟩ := mul_mem (pow_mem (pointwise_sum_mem (s := Finset.univ) fun i _ => exists_factorial_unit_bound _ (B.integral_of_derivation_valuation_bounds i)) a) (pointwise_sum_mem (s := Finset.univ)
    fun (q : D.norm_kronecker_eq_mul 3 ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul 3)) _ => exists_factorial_unit_bound _ (dyadic_bound_arithmetic_pullback ho (algebraic_adjoin_of_dimension_gap lv q.out⁻¹.2) m))
  choose C C0 c using analytic_local_factorization D κ θ 𝒯 B
  choose E e using fun p => norm_exp_partial_sum_le (C0 p) n
  obtain ⟨𝒞, group_action_of_lie_data, commuting_span_involution_bound, -⟩ := B.low
  obtain ⟨R, r⟩ := (group_action_of_lie_data.image fun p => C p * |Z| * E p).bddAbove
  refine derivative_bounds_iff_list.2 ⟨R, fun y v => ?_⟩
  obtain ⟨γ, g, p, p1, p2⟩ := commuting_span_involution_bound y v
  obtain ⟨t, o⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.norm_kronecker_eq_mul 3)) ⟨γ, g⟩
  have v1 := matrix_action_mem_of_maps_le lv g v
  have a1 := (nm k _ _ ⟨γ, g⟩ y v (l γ g y v)).trans_le ((g1 _ _ (norm_nonneg _) _ v1).trans ((s _ v1).trans (mul_le_mul (c p _ p2).2
    (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => Finset.single_le_sum
      (f := fun i => ‖θ (arithmeticAction_1 γ y) i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) a) (by positivity) (mul_pos (C0 p) (Real.exp_pos _)).le)))
  have a2 := (nm w _ _ t.1⁻¹ y v (l' _ (Λ.inv_mem t.2) y v)).trans_le ((g1 _ _ (norm_nonneg _) _ (K.mem _ y v)).trans ((le_of_eq (by
    rw [o, _root_.mul_inv_rev, Subgroup.coe_mul, matrix_mul_action_eq_comp_apply]; exact congrArg (fun x => ‖φ (arithmeticAction_1 _ x)‖) (inverse_action_action γ y).symm)).trans (Finset.single_le_sum
      (f := fun q : D.norm_kronecker_eq_mul 3 ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul 3) => ‖φ (arithmeticAction_1 q.out⁻¹.1 (arithmeticAction_1 γ y))‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ ((⟨γ, g⟩ : D.norm_kronecker_eq_mul 3) : _ ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul 3))))))
  rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
  refine (mul_le_mul a1 a2 (by positivity) (le_trans (by positivity) a1)).trans (le_trans ?_ (r ⟨p, p1, rfl⟩))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((z _ v1).trans (mul_le_mul_of_nonneg_right (le_abs_self Z) (by positivity))))
    (mul_pos (C0 p) (Real.exp_pos _)).le).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (e p _ (norm_nonneg _)) (mul_nonneg (C0 p).le (abs_nonneg Z))
theorem lie_word_functional_of_index_bounds (cone : analytic_on_complex_ball.smooth_continuity_condition_2) (analytic_local_factorization : H.theta_exponential_bounds) {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {θ' : complex_coordinate_condition D.n ℝ → ι → ℂ} {𝒯 h_arg_14064 M} (B : D.Base 3 θ 𝒯) (B' : D.Base M θ' h_arg_14064)
    (f : coordinate_expansion_condition D 3 (D.norm_kronecker_eq_mul M)) (le : D.norm_kronecker_eq_mul M ≤ Γ) (al : ∀ y, D.complex_matrix_function_condition y → modular_divisibility (θ y) ∧ modular_divisibility (θ' y)) :
    ∃ (w : ℕ) (u : complex_coordinate_condition D.n ℝ → (𝒯 × κ) × ι → ℂ), Num_100 D (D.norm_kronecker_eq_mul M) Γ w u := by
  obtain ⟨k, -, transform_polynomial_pair⟩ := B.full
  obtain ⟨k', -, h_loc_5169⟩ := B'.full
  have cd : ∀ T : Finset κ, T.card + (Fintype.card κ - T.card) = Fintype.card κ := fun T => Nat.add_sub_cancel' T.card_le_univ
  obtain ⟨h, e⟩ : ∃ h : 𝒯 × κ → complex_coordinate_condition D.n ℝ → ℂ, ∀ t y, h t y = (∏ i ∈ t.1.1, θ y i) * θ y t.2 ^ (Fintype.card κ - t.1.1.card) := ⟨_, fun _ _ => rfl⟩
  have h0 : ∀ y ∈ D.X, ∃ t, h t y ≠ 0 := fun y v => by
    obtain ⟨T, t, p⟩ := B.model.exists_bounded_eliminant_of_invariant_family y v
    obtain ⟨j, q⟩ := Function.ne_iff.1 (B.model.ne y v)
    exact ⟨(⟨T, t⟩, j), e _ _ ▸ mul_ne_zero p (pow_ne_zero _ q)⟩
  refine ⟨k * Fintype.card κ + k' * 1, fun y t => h t.1 y * θ' y t.2, fun ⟨t, i⟩ => ?_, fun y v => ?_, fun x u y v ⟨s, _, r⟩ => ?_, fun y v => ?_⟩
  · obtain ⟨a1, a2⟩ := (transform_polynomial_pair (Fintype.card κ) (h t)).2 ⟨(∏ i ∈ t.1.1, X i) * X t.2 ^ (Fintype.card κ - t.1.1.card), by
      simpa [cd] using (IsHomogeneous.prod t.1.1 X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i).mul
        (isHomogeneous_X_pow t.2 (Fintype.card κ - t.1.1.card)), fun y _ => by simp [e]⟩
    obtain ⟨evr_100, blm_100⟩ := (h_loc_5169 1 (θ' · i)).2 ⟨X i, isHomogeneous_X ℂ i, fun y _ => (eval_X i).symm⟩
    refine ⟨(integral_of_derivation_valuation_bounds D).mul_mem a1.1 evr_100.1, fun γ g y v => ?_, padic_lift_of_norm_bound lv ho nu cone analytic_local_factorization B f (a := Fintype.card κ) a2 (fun y v => ?_) evr_100 blm_100⟩
    · exact (congrArg₂ (· * ·) (a2 γ (f.1 g) y v) (blm_100 γ g y v)).trans (by rw [pow_add, mul_mul_mul_comm]; rfl)
    · have p := norm_pos_iff.2 (B.model.ne y v)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun T => ∏ i ∈ T, ‖θ y i‖ / ‖θ y‖)
        (fun _ _ => by positivity) t.1.2) (by positivity))
      rw [e, norm_mul, norm_prod, norm_pow, Finset.prod_div_distrib, Finset.prod_const, show ‖θ y‖ ^ Fintype.card κ = _ by
        rw [← cd t.1.1, pow_add], ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ _) _) (by positivity)
  · obtain ⟨t, p⟩ := h0 y v
    obtain ⟨i, q⟩ := Function.ne_iff.1 (B'.model.ne y v)
    exact Function.ne_iff.2 ⟨(t, i), mul_ne_zero p q⟩
  · obtain ⟨t, p⟩ := h0 y v
    have q : θ' y = (s * h t x / h t y) • θ' x := funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff p, mul_comm, mul_assoc]; exact congrFun r (t, i)
    obtain ⟨γ, g, o⟩ := (B'.sep x u y v).1 ⟨_, fun z => B'.model.ne y v (by rw [q, z, zero_smul]), q⟩
    exact ⟨γ, le g, x, rfl, o⟩
  · obtain ⟨⟨s, p⟩, s', p'⟩ := al y v
    choose b m q using p
    refine ⟨s ^ Fintype.card κ * s', fun ⟨t, i⟩ => (p' i).elim fun b' u => ⟨_, mul_mem (mul_mem (prod_mem (t := t.1.1) fun i _ => m i)
      (pow_mem (m t.2) (Fintype.card κ - t.1.1.card))) u.1, ?_⟩⟩
    simp only [e, q, u.2, Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
    rw [show s ^ Fintype.card κ = _ by rw [← cd t.1.1, pow_add]]
    ring
end finite_scale_index.WeightedAutomorphyFactor.ControlledFiberMap
