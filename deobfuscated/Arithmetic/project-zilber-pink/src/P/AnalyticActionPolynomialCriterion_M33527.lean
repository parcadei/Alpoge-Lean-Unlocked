import P.ExistsExponentialCountingParameters_M82549
import P.LieExtensionCompatibility_M74168
set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.A
open Matrix Complex Filter Topology Metric finite_scale_index
open SiegelGeometry.holds_for_admissible_forms (matrix_analytic_on has_polynomial_relation_on is_analytic_matrix)
open finite_scale_index.holds_after_finite_extension hiding siegel_uniformization_1 LocalSiegelChart
open finite_scale_index.analytic_on_complex_ball (local_parameter)
variable {D : IsHypersurfacePresentation} {c : HomogeneousConePresentation D} {M : ℕ} {a : D.norm_kronecker_eq_mul M → (Fin c.N → ℂ) → Fin c.N → ℂ}

theorem analytic_action_polynomial_criterion (coefficient_power_mem_range : analytic_on_complex_ball.eventually_exists_automorphic_matrix) (dyadic_quadratic_valuation_bound : uniform_valuative_condition) (matrix_condition_of_graded_generators : analytic_regularity_3) {ρ LocalConjugateCompatibility IsTerm} (compatible_lift_of_unit_eval : cone_transform_condition c M a ρ LocalConjugateCompatibility IsTerm)
    (h₁ : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ AnalyticAt ℂ (a γ) v) {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯} (hM : 0 < M)
    (h3 : 3 ∣ M) (hB : D.Base M θ 𝒯) (c₀ : κ) (f : Fin c.N → κ) {v1} (hv1 : v1 ∈ c.Ω) :
    ∃ (G : (Fin c.N → ℂ) → transform_compatible D.n ℂ) (h : (Fin c.N → ℂ) → ℂ), matrix_analytic_on ℂ G {v ∈ c.Ω | θ (c.pt v) c₀ ≠ 0} ∧ AnalyticOnNhd ℂ h c.Ω ∧
      (∀ v ∈ c.Ω, (1 - D.exi_101 (c.pt v)) * G v * D.exi_101 D.y₀ = 0 ∧ ∀ γ, G (a γ v) = local_parameter D γ.1 * G v) ∧
      (θ (c.pt v1) c₀ ≠ 0 → IsUnit (exists_section_derivative_matrix (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v1).det → h v1 ≠ 0) ∧
      (∀ v ∈ c.Ω, h v ≠ 0 → IsUnit (exists_section_derivative_matrix (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
        IsUnit (G v).det) ∧ ∀ k i l, ∃ Q Q' : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, h v ≠ 0 →
        AnalyticAt ℂ (fun y => coordinate_transform (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) G k y i l) v ∧
        MvPolynomial.eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (c.pt v)) Q' ≠ 0 ∧
        coordinate_transform (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) G k v i l =
          MvPolynomial.eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (c.pt v)) Q * (MvPolynomial.eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (c.pt v)) Q')⁻¹ := by
  obtain ⟨𝓗, hH, aev_100, -, integral_of_derivation_valuation_bounds⟩ := dyadic_quadratic_valuation_bound D c
  have elimination_ideal := fun v wed_100 => (c.bij.1 v wed_100).1
  have ana_103 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((integral_of_derivation_valuation_bounds _).1 ((hH F).1 h).1).congr c.op.1 fun v wed_100 => congrArg F (c.bij.1 v wed_100).2
  have up : ∀ φ ∈ D.affine_pullback_mem, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (mem_of_eq_on_domain h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have f1 : ∀ {w φ}, D.OrthogonalTripotentDecomposition M w φ → analytic_weight_condition_1 a 𝓗 w fun v => φ (c.pt v) := fun {_ φ} h => ⟨up _ h.1, fun γ v wed_100 =>
    (congrArg φ (compatible_lift_of_unit_eval.field_range_le_of_ratios_generate γ wed_100)).trans (h.2 _ γ.2 _ (elimination_ideal v wed_100))⟩
  obtain ⟨k₀, com_109, full⟩ := hB.full
  have f2 : ∀ {w F}, analytic_weight_condition_1 a 𝓗 (k₀ * w) F → ∃ Q : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      F v = θ (c.pt v) c₀ ^ w * MvPolynomial.eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (c.pt v)) Q := fun {w F} x => by
    obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x.1, fun γ hγ y hy => by
      have := x.2 ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      rwa [(compatible_lift_of_unit_eval.1 _ _).1, (c.bij.2 y hy).2.1] at this⟩
    refine ⟨Q, fun v wed_100 n => ?_⟩
    rw [← is_admissible_matrix.holds_for_admissible_forms.homogeneous_ideal_vanishes_smul bracket_quadratic_form_le, ← congrArg F (c.bij.1 v wed_100).2, definable_formula_exists_arrays _ (elimination_ideal v wed_100)]
    exact congrArg (MvPolynomial.eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)
  have h_loc_2231 : ∀ k, D.OrthogonalTripotentDecomposition M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have h_mem_2287 : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => (f1 (h_loc_2231 k)).2
  have h_loc_22348 := fun k => (f1 (h_loc_2231 k)).1
  have eventually_eq_of_equal_invariants : ∀ γ : D.norm_kronecker_eq_mul M, ∀ v ∈ c.Ω, D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1) (c.pt v) ≠ 0 := fun γ v wed_100 z => hB.model.ne _ (elimination_ideal _ (h₁ γ v wed_100).1)
    (funext fun k => (h_mem_2287 k γ v wed_100).trans (by rw [z, zero_pow com_109.ne', zero_mul]; rfl))
  obtain ⟨j, extended_automorphy_subgroup, g1, g2, lift_compatibility_of_intertwining⟩ := ((tendsto_id.const_mul_atTop' com_109).eventually (coefficient_power_mem_range D M hM h3 _ (elimination_ideal _ hv1))).exists
  have level_subgroup_of_matrix_and_polynomial : ∀ γ, ∀ v ∈ c.Ω, extended_automorphy_subgroup (c.pt (a γ v)) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1) (c.pt v) ^ (k₀ * j) • (local_parameter D γ.1 * extended_automorphy_subgroup (c.pt v)) :=
    fun γ v wed_100 => (congrArg extended_automorphy_subgroup (compatible_lift_of_unit_eval.field_range_le_of_ratios_generate γ wed_100)).trans ((lift_compatibility_of_intertwining _ (elimination_ideal v wed_100)).2 _ γ.2)
  have mG : is_analytic_matrix 𝓗 fun v => extended_automorphy_subgroup (c.pt v) := fun i l => up _ (g1 i l)
  obtain ⟨directional_polynomial_function_condition, witt_linear_map, weighted_idempotent_presentation⟩ : ∃ directional_polynomial_function_condition, analytic_weight_condition_1 a 𝓗 ((c.N + 1) * k₀ + 1) directional_polynomial_function_condition ∧ ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      directional_polynomial_function_condition v = θ (c.pt v) c₀ ^ (c.N + 1) * (exists_section_derivative_matrix (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det :=
    ⟨_, f1 (matrix_condition_of_graded_generators D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => h_loc_2231 _), fun v wed_100 n => by
      rw [(c.bij.1 v wed_100).2]
      exact auxiliary_polynomial_cons (ana_103 _ (h_loc_22348 c₀) v wed_100) (fun k => ana_103 _ (h_loc_22348 (f k)) v wed_100) n rfl fun _ => rfl⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero com_109.ne'
  obtain ⟨h, w, exists_support_pairing, common_divisor_coordinates⟩ : ∃ h w, analytic_weight_condition_1 a 𝓗 ((k' + 1) * w) h ∧
      ∀ v, h v = (extended_automorphy_subgroup (c.pt v)).det ^ 2 * θ (c.pt v) c₀ * directional_polynomial_function_condition v ^ (k' + 1) :=
    ⟨_, j * (D.n * 2) + 1 + ((c.N + 1) * (k' + 1) + 1), _root_.cast (congrArg (analytic_weight_condition_1 a 𝓗 · _) (by ring))
      (((analytic_weight_condition_1.det mG level_subgroup_of_matrix_and_polynomial).mul (f1 (h_loc_2231 c₀))).mul (witt_linear_map.pow (k' + 1))), fun _ => rfl⟩
  clear f1 h_loc_2231 full hH integral_of_derivation_valuation_bounds up coefficient_power_mem_range dyadic_quadratic_valuation_bound matrix_condition_of_graded_generators
  obtain ⟨𝓠, le, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_valuation_extension_adjoin c.op.1 ana_103 aev_100 exists_support_pairing.1
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := analytic_derivative_subalgebra_criterion (j := j) (G := fun v => extended_automorphy_subgroup (c.pt v)) (fun φ x => (bracket_quadratic_form_le φ x).2.1) definable_formula_exists_arrays (le (h_loc_22348 c₀))
    (fun k => le (h_loc_22348 (f k))) (fun i l => le (mG i l)) (le witt_linear_map.1) common_divisor_coordinates weighted_idempotent_presentation
  have n1 : ∀ v, h v ≠ 0 → θ (c.pt v) c₀ ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (common_divisor_coordinates v ▸ n))
  have power_growth_estimate_of_le_pow : ∀ v ∈ c.Ω, h v ≠ 0 → (θ (c.pt v) c₀ ^ j ≠ 0 ∧ (extended_automorphy_subgroup (c.pt v)).det ≠ 0) ∧
      IsUnit (exists_section_derivative_matrix (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
      IsUnit ((θ (c.pt v) c₀ ^ j)⁻¹ • extended_automorphy_subgroup (c.pt v)).det := fun v wed_100 n => by
    have x := pow_ne_zero j (n1 v n)
    have y := n1 v n
    rw [common_divisor_coordinates, weighted_idempotent_presentation v wed_100 y] at n
    have z := (pow_ne_zero_iff two_ne_zero).1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
    exact ⟨⟨x, z⟩, (right_ne_zero_of_mul ((pow_ne_zero_iff k'.succ_ne_zero).1 (right_ne_zero_of_mul n))).isUnit,
      ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero x)) z)).isUnit⟩
  have polynomial_bound_of_joint_filtration : ∀ γ, ∀ y ∈ c.Ω, (θ (c.pt (a γ y)) c₀ ^ j)⁻¹ • extended_automorphy_subgroup (c.pt (a γ y)) = local_parameter D γ.1 * (θ (c.pt y) c₀ ^ j)⁻¹ • extended_automorphy_subgroup (c.pt y) :=
    fun γ y hy => by
      rw [level_subgroup_of_matrix_and_polynomial γ y hy, h_mem_2287 c₀ γ y hy, mul_pow, ← pow_mul, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ (pow_ne_zero ((k' + 1) * j) (eventually_eq_of_equal_invariants γ y hy))]
  refine ⟨fun v => (θ (c.pt v) c₀ ^ j)⁻¹ • extended_automorphy_subgroup (c.pt v), h, fun i l v wed_100 =>
    ((ana_103 _ (pow_mem (h_loc_22348 c₀) j) v wed_100.1).inv (pow_ne_zero j wed_100.2)).mul (ana_103 _ (mG i l) v wed_100.1), ana_103 _ exists_support_pairing.1,
    fun v wed_100 => ⟨by rw [mul_smul_comm, smul_mul_assoc, (lift_compatibility_of_intertwining _ (elimination_ideal v wed_100)).1, smul_zero], (polynomial_bound_of_joint_filtration · v wed_100)⟩, fun x y => ?_,
    fun v wed_100 n => (power_growth_estimate_of_le_pow v wed_100 n).2, fun k i l => ?_⟩
  · rw [common_divisor_coordinates, weighted_idempotent_presentation v1 hv1 x]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) x) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ x) y.ne_zero))
  obtain ⟨a1, -, e, F, mF, upper_half_plane_twist⟩ := bracket_quadratic_form_le _ (ad_cube_apply_eq_ad_apply k i l)
  obtain ⟨Q', p2⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ exists_support_pairing.pow (e + 1))
  obtain ⟨Q, p1⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ exists_support_pairing.exists_exponential_counting_parameters mF upper_half_plane_twist fun γ v wed_100 n => by
    have n' : h (a γ v) ≠ 0 := (exists_support_pairing.2 γ v wed_100).trans_ne (mul_ne_zero (pow_ne_zero _ (eventually_eq_of_equal_invariants γ v wed_100)) n)
    have k := fun u hu z => And.intro (power_growth_estimate_of_le_pow u hu z).2.1 (And.intro (power_growth_estimate_of_le_pow u hu z).2.2
      (And.intro (fun k => (bracket_quadratic_form_le _ (m1 k)).1 u hu z) fun i l => (bracket_quadratic_form_le _ (dot_product_singleton_words i l)).1 u hu z))
    refine ⟨(h₁ γ v wed_100).1, n', congrFun (congrFun (exists_analytic_coordinates_unit_det (z := local_parameter D γ.1) (h₁ γ v wed_100).2.differentiableAt
      (by rintro _ (rfl | rfl); exacts [k _ wed_100 n, k _ (h₁ γ v wed_100).1 n'])
      (mem_of_superset (c.op.1.mem_nhds wed_100) fun y hy => ⟨polynomial_bound_of_joint_filtration γ y hy, fun k => ?_⟩) _) i) l⟩
    beta_reduce
    rw [h_mem_2287 _ γ y hy, h_mem_2287 _ γ y hy, mul_div_mul_left _ _ (pow_ne_zero _ (eventually_eq_of_equal_invariants γ y hy))])
  refine ⟨Q, Q', fun v wed_100 n => ?_⟩
  have nz := right_ne_zero_of_mul ((p2 v wed_100 (n1 v n)).symm.trans_ne (pow_ne_zero (e + 1) n))
  refine ⟨a1 v wed_100 n, nz, (eq_mul_inv_iff_mul_eq₀ nz).2 (mul_left_cancel₀ (pow_ne_zero (w * (e + 1)) (n1 v n)) ?_)⟩
  rw [← p1 v wed_100 (n1 v n), mul_left_comm, ← p2 v wed_100 (n1 v n), Pi.mul_apply, Pi.pow_apply, ← upper_half_plane_twist v wed_100 n, pow_succ, mul_assoc]

theorem siegel_uniformization_height_bound (ch : N.analytic_matrix_condition_17) (aut : N.zilber_pink_height_bound_13) (coefficient_power_mem_range : analytic_on_complex_ball.eventually_exists_automorphic_matrix) (dyadic_quadratic_valuation_bound : uniform_valuative_condition) (matrix_condition_of_graded_generators : analytic_regularity_3) : bounded_product_principle fun D M g pt _ _ =>
    ∀ (κ : Type) [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) 𝒯 (U : holds_after_finite_extension.siegel_uniformization_1 g (Option κ)) P c₀ (f : holds_after_finite_extension.right_index_finset g → κ), 0 < M → 3 ∣ M → D.Base M θ 𝒯 →
    holds_after_finite_extension.uniformization_ideal_condition U P → (∀ v ∈ U.Ω, θ (pt v) c₀ ≠ 0 ∧ ∀ k, U.x v (some k) = SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (pt v) k) → ∀ v1 ∈ U.Ω,
      Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v1) → ∃ C : holds_after_finite_extension.LocalSiegelChart U v1, (C.f = fun p => some (f p)) ∧
        C.μ = 1 ∧ ∀ γ, ∀ v ∈ U.Ω, C.extended_automorphy_subgroup (holds_after_finite_extension.act_on_analytic_coordinates γ v) = holds_after_finite_extension.integral_matrix_over_ring ℂ γ * C.extended_automorphy_subgroup v := by
  intro D c M a ρ LocalConjugateCompatibility IsTerm h₁ h₂ compatible_lift_of_unit_eval κ _ θ 𝒯 U P c₀ f hM h3 hB hP hU v1 hv1 inj
  have sub : ∀ v ∈ U.Ω, v ∈ c.Ω := U.valuation_compatibility_holds_2 1 (one_mem _)
  obtain ⟨G, h, a1, a3, evr_100, blm_100, def_100, par_102⟩ := analytic_action_polynomial_criterion coefficient_power_mem_range dyadic_quadratic_valuation_bound matrix_condition_of_graded_generators compatible_lift_of_unit_eval
    (fun γ v wed_100 => ⟨((h₁ v wed_100).2 γ).1, ((h₁ v wed_100).2 γ).2.1⟩) hM h3 hB c₀ f (sub _ hv1)
  have mem_of_differential_valuation : ∀ v ∈ U.Ω, ∀ k w, fderiv ℂ (fun y => U.x y (some (f k))) v w =
      (exists_section_derivative_matrix (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v *ᵥ w) k := fun v wed_100 k w =>
    (DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (mem_of_superset (U.isOpen.mem_nhds wed_100)
      fun y hy => (hU y hy).2 (f k))) w).trans (fderiv_eq_jacobian_mul_vec (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v w k)
  have general_position_polynomial_transform : ∀ v ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v) ↔
      IsUnit (exists_section_derivative_matrix (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det := fun v wed_100 => by
    rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (U.ana_103 v wed_100) _).differentiableAt, ← isUnit_iff_isUnit_det,
      ← mulVec_injective_iff_isUnit]
    exact iff_of_eq (congrArg _ (funext fun w => funext fun k => mem_of_differential_valuation v wed_100 k w))
  have al : ∀ l, has_polynomial_relation_on {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => U.x v l := fun l =>
    (exists_polynomial_relation_of_etale analytic_comparison_property_holds_1 analytic_continuity_holds constraint_indicator_product_2 joint_observable_filtration_holds binary_cubic_value_holds _ _ U P (fun p => some (f p)) hP l).imp fun _ z => ⟨z.1, fun v wed_100 => z.2 v wed_100.1⟩
  have eq : ∀ γ, ∀ v ∈ U.Ω, G (holds_after_finite_extension.act_on_analytic_coordinates γ v) = holds_after_finite_extension.integral_matrix_over_ring ℂ γ * G v := fun γ v wed_100 => by
    rw [act_on_analytic_coordinates_eq γ (sub v wed_100)]
    exact ((evr_100 v (sub v wed_100)).2 γ).trans (congrArg (fun z : transform_compatible D.n ℤ => z.map (Int.cast : ℤ → ℂ) * G v) (compatible_lift_of_unit_eval.1 γ v).2.symm)
  refine ⟨⟨G, 1, fun p => some (f p), {v ∈ U.Ω | h v ≠ 0}, _, fun i l v wed_100 => a1 i l v ⟨sub v wed_100, (hU v wed_100).1⟩,
    fun γ _ v wed_100 => ⟨1, one_ne_zero, (eq γ v wed_100).trans (one_smul _ _).symm⟩,
    fun v wed_100 => ?_, isOpen_iff_mem_nhds.2 fun v wed_100 => Filter.Eventually.and (U.isOpen.mem_nhds wed_100.1)
      ((a3 v (sub v wed_100.1)).continuousAt.eventually_ne wed_100.2), ⟨hv1, blm_100 (hU _ hv1).1 ((general_position_polynomial_transform _ hv1).1 inj)⟩, fun _ wed_100 => wed_100.1,
    fun v wed_100 => (general_position_polynomial_transform v wed_100.1).2 (def_100 v (sub v wed_100.1) wed_100.2).1, analyticOnNhd_const,
    fun v wed_100 => ⟨one_ne_zero, (def_100 v (sub v wed_100.1) wed_100.2).2.ne_zero⟩, fun k i l v wed_100 => (par_102 k i l).elim fun _ x => x.elim fun _ y =>
      (y v (sub v wed_100.1) wed_100.2).1, fun v wed_100 z => ?_, al, fun k i l => ?_⟩, rfl, rfl, eq⟩
  · have e := (evr_100 v (sub v wed_100)).1
    have wed_100 := sub v wed_100
    change (1 - D.exi_101 D.y₀) * IsTerm.map (MvPolynomial.eval v) * G v * D.exi_101 D.y₀ = 0
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    rw [(compatible_lift_of_unit_eval.2 v).2, ← c.co wed_100, mul_assoc, e, ← mul_assoc, annihilator_sandwich_eq_zero ch aut (c.bij.1 v wed_100).1, zero_mul]
  · simp only [Pi.one_apply, _root_.inv_one, one_smul]
    exact (coordinate_transform_chain_rule (def_100 v (sub v wed_100.1) wed_100.2).1 (def_100 v (sub v wed_100.1) wed_100.2).2 z).trans
      (congrArg _ (Finset.sum_congr rfl fun k _ => congrArg (· • _) (mem_of_differential_valuation v wed_100.1 k z).symm))
  · obtain ⟨Q, Q', p⟩ := par_102 k i l
    obtain ⟨r1, -, r2, add_le_mul_add_div, -⟩ := lie_extension_compatibility _ _ {v ∈ U.Ω | h v ≠ 0} fun v p => U.x v (some (f p))
    have ar : ∀ k, has_polynomial_relation_on {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (c.pt v) k := fun k =>
      (al (some k)).imp fun _ z => ⟨z.1, fun v wed_100 => (congrArg _ ((hU v wed_100.1).2 k).symm).trans (z.2 v wed_100)⟩
    exact (r2 _ _ (r1 _ _ Q ar) (add_le_mul_add_div _ (r1 _ _ Q' ar) fun v wed_100 => (p v (sub v wed_100.1) wed_100.2).2.1)).2.imp fun R z =>
      ⟨z.1, fun v wed_100 => (congrArg _ (p v (sub v wed_100.1) wed_100.2).2.2).trans (z.2 v wed_100)⟩
end ArithmeticMatrix.A
