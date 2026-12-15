import P.MollifySupportAndFderiv_M91059

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector
open weighted_index_family

theorem measure_differential_continuity_1 : DifferentialHypotheses → smooth_function_condition := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ blo_104
  have cont_diff_at_smul_fderiv_apply : ∀ l, is_regular_section (c l) := fun l => ((H.D1 n Z).1 _ (hp.integral_of_derivation_valuation_bounds l)).1
  have t1 : ∀ l, supported_on (A l) (supported_monomial_degree_bound V (χ l)) := fun l => supported_on_monomial (hp.test l)
  have total_degree_aeval_le_sq : ∀ l, supported_on (A l) (mollify_support_and_fderiv G (χ l)) := fun l => supported_on_mollify (hp.test l)
  choose C0 p0 h0 using fun l => H.complex_block_matrix n V G Z K (c l) (A l) _ _ (cont_diff_at_smul_fderiv_apply l) (hp.sub l) (t1 l) (t1 l)
  intro b hb
  obtain ⟨a, uniform_bound_self_adjoint_integral_matrix, ac⟩ := (H.ContinuousDifferentiation n V G Z K).2.2.2.1 b hb
  have d3 := fun l y hy => (((H.number_field_extension_property n V G Z).2.1 (c l) (cont_diff_at_smul_fderiv_apply l) y hy).1 a)
  choose B β tβ eβ using fun l => (H.intermediate_field_property_2.2 n (V →L[ℂ] V) (A l) (c l).target (G.section_operator_1 a (c l)) (hp.test l).1 (c l).open_target (hp.sub l)
    fun y hy => ((d3 l y hy).1 uniform_bound_self_adjoint_integral_matrix).contDiffWithinAt).1
  choose C1 p1 h1 using fun l => H.complex_block_matrix n V G Z K (c l) (A l) _ _ (cont_diff_at_smul_fderiv_apply l) (hp.sub l) (supported_on_mul (total_degree_aeval_le_sq l) (tβ l).2.1).1 (t1 l)
  choose card_common_zeros_le_of_not_dvd p2 h2 using fun l => H.complex_block_matrix n V G Z K (c l) (A l) _ _ (cont_diff_at_smul_fderiv_apply l) (hp.sub l) (total_degree_aeval_le_sq l) (supported_on_mul (t1 l) (tβ l).2.1).2
  choose C abv_100 using fun l => (H.E6 n V G κ hκ).1 (B l) (β l) (tβ l)
  refine ⟨∑ l, (C0 l * |C l| + C1 l * 1 + card_common_zeros_le_of_not_dvd l * 1), fun k u => ?_⟩
  have tm := mollify_lipschitz_bound H G hκ (exi_112 k)
  have abv_100 := fun l => abv_100 l _ (exi_112 k)
  have blo_104 := @local_section_operator_identity _ _ _ _ _ _ K _ _ _ _ _ blo_104 k
  generalize (mollify_at κ (1 / ((k : ℝ) + 1)) : (E n → V) → E n → V) = M at tm abv_100 blo_104
  have lF : ∀ l, ParameterIdentities fun f y => β l y (M f y) - M (fun z => β l z (f z)) y := fun l A f hf => by
    obtain ⟨⟨D, hD⟩, -, lin⟩ := tm A f hf
    obtain ⟨⟨D', hD'⟩, -, analytic_of_eigenspace_span⟩ := tm _ _ (supported_on_apply (tβ l) hf.2.1)
    refine ⟨⟨_, supported_on_sub_union (supported_on_apply (tβ l) hD.2.1) hD'⟩, fun A' f' t hf' => ?_⟩
    have : (fun z => β l z ((t • f + f') z)) = t • (fun z => β l z (f z)) + fun z => β l z (f' z) := by
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    funext y
    change β l y (M (t • f + f') y) - M (fun z => β l z ((t • f + f') z)) y = _
    rw [this, lin A' f' t hf', analytic_of_eigenspace_span _ _ t (supported_on_apply (tβ l) hf'.2.1)]
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_sub]
    abel
  choose first_variable_not_mem_ideal n0 e0 using fun l => h0 l _ 1 zero_le_one tm
  choose exists_minor_with_bounded_coordinates_1 n1 e1 using fun l => h1 l _ 1 zero_le_one tm
  choose log_product_ratio_le_matrix_bound power_growth_estimate_of_le_pow e2 using fun l => h2 l _ 1 zero_le_one tm
  choose sum_finite_place_le_height polynomial_bound_by_sixth_power spe_100 using fun l => h0 l _ _ (abs_nonneg (C l)) (adjoint_composition_bound (G := G) H (lF l) (abv_100 l))
  have sp : ∀ l α, paired_representation_product_bound G (c l) α (fun f y => β l y (M f y)) (supported_monomial_degree_bound V (χ l)) (K.ι u) =
      paired_representation_product_bound G (c l) α (fun f y => β l y (M f y) - M (fun z => β l z (f z)) y) (supported_monomial_degree_bound V (χ l)) (K.ι u) +
        paired_representation_product_bound G (c l) α (fun f => M fun z => β l z (f z)) (supported_monomial_degree_bound V (χ l)) (K.ι u) := fun l α =>
    paired_representation_add (funext fun y => (sub_add_cancel _ _).symm)
  have bracket_quadratic_form_le : ∀ l, K.ι (b (first_variable_not_mem_ideal l u)) = paired_representation_product_bound G (c l) (supported_monomial_degree_bound V (χ l)) (fun f y => β l y (M f y)) (supported_monomial_degree_bound V (χ l)) (K.ι u) := fun l => by
    funext x
    rw [ac, e0]
    unfold paired_representation_product_bound ExteriorOperatorData.ext
    by_cases h : x ∈ (c l).source
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      by_cases hx : c l x ∈ A l
      · have g2 := H.G2 n V G
        have one : G.Γ (section_linearization (c l) (c l x)) * G.Γ (toP (c l) (c l x)) = 1 := by
          rw [← g2.2.1, ((H.D1 n Z).2.2.1 (c l) (cont_diff_at_smul_fderiv_apply l) _ (hp.sub l hx)).1, g2.1]
        have : G.Γ (section_linearization (c l) (c l x)) * β l (c l x) = a x * G.Γ (section_linearization (c l) (c l x)) := by
          rw [eβ l _ hx, ExteriorOperatorData.section_operator_1, (c l).left_inv h, ← mul_assoc, ← mul_assoc, one, one_mul]
        simp only [supported_monomial_degree_bound, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.map_smul_of_tower]
        rw [← ContinuousLinearMap.mul_apply (a x), ← this, ContinuousLinearMap.mul_apply]
      · simp only [(t1 l).2.2 _ hx, ContinuousLinearMap.zero_apply, map_zero]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, map_zero]
  have definable_formula_exists_arrays : ∀ l, K.ι (first_variable_not_mem_ideal l (b u)) = paired_representation_product_bound G (c l) (supported_monomial_degree_bound V (χ l)) (fun f => M fun z => β l z (f z)) (supported_monomial_degree_bound V (χ l)) (K.ι u) := fun l => by
    have : (fun z => supported_monomial_degree_bound V (χ l) z (G.rep (K.ι (b u)) (c l) z)) = fun z => β l z (supported_monomial_degree_bound V (χ l) z (G.rep (K.ι u) (c l) z)) := by
      funext z
      by_cases hz : z ∈ A l
      · rw [show K.ι (b u) = fun x => a x (K.ι u x) from funext (ac u), (d3 l z (hp.sub l hz)).2.1 (K.ι u), eβ l z hz]
        simp only [supported_monomial_degree_bound, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.map_smul_of_tower]
      · simp only [(t1 l).2.2 _ hz, ContinuousLinearMap.zero_apply, map_zero]
    rw [e0]
    unfold paired_representation_product_bound
    rw [this]
  have e : ∀ l, K.d (b (first_variable_not_mem_ideal l u) - first_variable_not_mem_ideal l (b u)) = (sum_finite_place_le_height l + exists_minor_with_bounded_coordinates_1 l - log_product_ratio_le_matrix_bound l) u := fun l => K.inj (by
    rw [paired_representation_monomial H K (cont_diff_at_smul_fderiv_apply l) (hp.sub l) (hp.test l) (t1 l) (lF l) (s := u) (by rw [map_sub, bracket_quadratic_form_le, definable_formula_exists_arrays, sp, add_sub_cancel_right]),
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, map_sub, map_add, e1, e2, spe_100, add_sub_assoc]
    exact congrArg _ (eq_sub_of_add_eq (sp l _).symm))
  change ‖K.d (b (J k u) - J k (b u))‖ ≤ _
  rw [blo_104 e0, blo_104 e0, map_sum, ← Finset.sum_sub_distrib, map_sum, Finset.sum_congr rfl fun l _ => e l, ← ContinuousLinearMap.sum_apply]
  exact ContinuousLinearMap.le_of_opNorm_le _
    (norm_sum_le_of_le _ fun l _ => norm_sub_le_of_le (norm_add_le_of_le (polynomial_bound_by_sixth_power l) (n1 l)) (power_growth_estimate_of_le_pow l)) u

end ProjectiveVarieties_1.centralizes_rational_vector
