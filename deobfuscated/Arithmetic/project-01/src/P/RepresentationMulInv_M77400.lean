import P.EvenThetaRootOfUnityWitnesses_M56085
import P.EventuallyReduceMulSpanPow_M90873

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.ValuedIntermediateField_1
open IntermediateField GT ValuedFieldExtensions_6 Submodule Set Filter
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (DifferentialGeneratingSystem CartierOperatorData InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility disjoint_average_norm_dist_bounds)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily exists_map_of_projective_relations valuation_lifting_condition_holds_1)
open ValuedFieldExtensions_3.valuation_tuple_relation.intermediate_field_analyticity_2 (residue_eq_zero_iff_lt_one residue_action_one derivation_residue_set_mul residue_pow_1 residue_prod derivation_residue_set_algebra_map)
open UniformBounds_1.ParametricPolynomialCharts (weierstrass_invariants_and_torsion_mem exists_fraction_of_adjoin_eq variable_condition_monotone residue_det combine_algebra_blocks average_norm_bound_mono dist_le_of_rare_residue_error nz blm_100 exi_122 evr_100)
open DynamicalSetting_1 (base_field)
section
variable {K : Type} [Field K] {W : ValuationSubring K}
theorem representation_mul_inv {a : K} (m : a ∈ W) (m' : a⁻¹ ∈ W) : derivation_residue_set W a⁻¹ = (derivation_residue_set W a)⁻¹ := by
  by_cases z : a = 0
  · rw [z, inv_zero, residue_eq_zero_iff_lt_one, inv_zero]
  · exact eq_inv_of_mul_eq_one_right (by rw [← derivation_residue_set_mul m m', mul_inv_cancel₀ z, residue_action_one])
theorem normalized_inverse_data_div {a b : K} (map_tensor_action_1 : a ∈ W) (m : b ∈ W) (m' : b⁻¹ ∈ W) : derivation_residue_set W (a / b) = derivation_residue_set W a / derivation_residue_set W b := by
  rw [div_eq_mul_inv, derivation_residue_set_mul map_tensor_action_1 m', representation_mul_inv m m', div_eq_mul_inv]
theorem determinant_pair_mem {a b : K} (map_tensor_action_1 : a ∈ W) (m' : b⁻¹ ∈ W) : a / b ∈ W := by
  rw [div_eq_mul_inv]; exact mul_mem map_tensor_action_1 m'
theorem derivation_residue_compatibility {κ : Type} [Fintype κ] [DecidableEq κ] {D : κ → K → K} {D' : κ → RationalSymplecticTransport W → RationalSymplecticTransport W}
    (hD : ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (derivation_residue_set W a) = derivation_residue_set W (D i a)) {l : ℕ} {e : Fin l → K} {h : κ → K} (mul_idempotent_both : ∀ j, e j ∈ W)
    (mul_height_le_exp_of_log_height : ∀ c, h c ∈ W) (m768693 : (∏ c, h c)⁻¹ ∈ W) (dyadic_quadratic_valuation_bound : (Matrix.of fun a c => D a (h c)).det ∈ W) (m : ℕ) :
    derivation_residue_set W ((∏ j, e j) * ((Matrix.of fun a c => D a (h c)).det / ∏ c, h c) ^ m) =
      (∏ j, derivation_residue_set W (e j)) * ((Matrix.of fun a c => D' a (derivation_residue_set W (h c))).det / ∏ c, derivation_residue_set W (h c)) ^ m := by
  have q := determinant_pair_mem dyadic_quadratic_valuation_bound m768693
  have e1 : (Matrix.of fun a c => D a (h c)).map (derivation_residue_set W) = Matrix.of fun a c => D' a (derivation_residue_set W (h c)) :=
    Matrix.ext fun a c => (hD a _ (mul_height_le_exp_of_log_height c)).2.symm
  rw [derivation_residue_set_mul (prod_mem fun j _ => mul_idempotent_both j) (pow_mem q m), residue_pow_1 q, normalized_inverse_data_div dyadic_quadratic_valuation_bound (prod_mem fun c _ => mul_height_le_exp_of_log_height c) m768693, residue_prod _ mul_idempotent_both, residue_prod _ mul_height_le_exp_of_log_height,
    residue_det (Matrix.of fun a c => D a (h c)) fun a c => (hD a _ (mul_height_le_exp_of_log_height c)).1, e1]
end
theorem compatible_valuation_scalar_tower {W : CompatibleLieCongruences base_field} (hW : CompatibleValuationFamily W) {K K' ι σ : Type} [Field K] [Algebra base_field K] [BoundedProductRing base_field K] [Field K'] [Algebra base_field K'] [BoundedProductRing base_field K']
    [Algebra K K'] [IsScalarTower base_field K K'] [Finite ι] [Fintype σ] (x : ι → K') (u : K') {l : ℕ} (e : Fin l → K') (h : σ → K') (d : K')
    {P : MvPolynomial σ K} {γ : σ →₀ ℕ} {A B n : ℕ} (hγ : γ ∈ P.support)
    (m : u ^ A * (∏ j, e j) ^ B * (MvPolynomial.aeval h P / (d / u ^ n * ∏ a, h a ^ γ a)) ∈ map_aeval_eq_zero_of_ker_le K x ^ A) :
    ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W K' p)], ∃ Q : MvPolynomial σ (RationalSymplecticTransport (W K p)), γ ∈ Q.support ∧ Q.totalDegree < p ∧
      derivation_residue_set (W K' p) u ^ A * (∏ j, derivation_residue_set (W K' p) (e j)) ^ B * (derivation_residue_set (W K' p) u ^ n * MvPolynomial.aeval (derivation_residue_set (W K' p) ∘ h) Q /
        (derivation_residue_set (W K' p) d * ∏ a, derivation_residue_set (W K' p) (h a) ^ γ a)) ∈ map_aeval_eq_zero_of_ker_le (RationalSymplecticTransport (W K p)) (derivation_residue_set (W K' p) ∘ x) ^ A := by
  have eq : MvPolynomial.aeval h P / (d / u ^ n * ∏ a, h a ^ γ a) = u ^ n * MvPolynomial.aeval h P / (d * ∏ a, h a ^ γ a) := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [eq] at m
  filter_upwards [(eventually_gt_atTop P.totalDegree).filter_mono (inf_le_left : InseparableResidueComparison ≤ atTop), exi_122 hW K x A,
    nz hW (MvPolynomial.mem_support_iff.1 hγ), (eventually_all_finset P.support).2 fun s _ => hW.mem K (P.coeff s),
    eventually_all.2 fun i => hW.mem K' (h i), eventually_all.2 fun i => hW.mem K' (e i), hW.mem K' d, hW.mem K' u,
    hW.mem K' (MvPolynomial.aeval h P), hW.mem K' (d * ∏ a, h a ^ γ a)⁻¹] with p a b c f g mul_idempotent_both dyadic_quadratic_valuation_bound mu ad_commutes_with_local_operators m768693 _
  have f' : ∀ s, P.coeff s ∈ W K p := fun s => by
    by_cases h : s ∈ P.support
    · exact f s h
    · rw [MvPolynomial.notMem_support_iff.1 h]; exact zero_mem _
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := dist_le_of_rare_residue_error (W' := W K' p) P f' (x := h) g
  have sub : Q.support ⊆ P.support := fun s hs => MvPolynomial.mem_support_iff.2 fun z =>
    MvPolynomial.mem_support_iff.1 hs (by rw [bracket_quadratic_form_le, z, residue_eq_zero_iff_lt_one])
  have dg : Q.totalDegree ≤ P.totalDegree := Finset.sup_mono (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) sub
  refine ⟨Q, MvPolynomial.mem_support_iff.2 fun z => c ((bracket_quadratic_form_le γ).symm.trans z), dg.trans_lt a, ?_⟩
  have analytic_condition_on_extension : ∏ j, e j ∈ W K' p := prod_mem fun j _ => mul_idempotent_both j
  have mem_iff_mul_vec_eq : ∏ a, h a ^ γ a ∈ W K' p := prod_mem fun a _ => pow_mem (g a) _
  have scaled_pairing_coeff_square_bound : derivation_residue_set (W K' p) (∏ a, h a ^ γ a) = ∏ a, derivation_residue_set (W K' p) (h a) ^ γ a := by
    rw [residue_prod _ fun a => pow_mem (g a) (γ a)]
    exact Finset.prod_congr rfl fun a _ => residue_pow_1 (g a) _
  have := combine_algebra_blocks (W := W K p) (W' := W K' p) m
  rw [b, derivation_residue_set_mul (mul_mem (pow_mem mu A) (pow_mem analytic_condition_on_extension B)) (determinant_pair_mem (mul_mem (pow_mem mu n) ad_commutes_with_local_operators) m768693), derivation_residue_set_mul (pow_mem mu A) (pow_mem analytic_condition_on_extension B),
    normalized_inverse_data_div (mul_mem (pow_mem mu n) ad_commutes_with_local_operators) (mul_mem dyadic_quadratic_valuation_bound mem_iff_mul_vec_eq) m768693, derivation_residue_set_mul (pow_mem mu n) ad_commutes_with_local_operators, derivation_residue_set_mul dyadic_quadratic_valuation_bound mem_iff_mul_vec_eq, scaled_pairing_coeff_square_bound, ← definable_formula_exists_arrays, residue_pow_1 analytic_condition_on_extension B, residue_prod _ mul_idempotent_both] at this
  simp only [residue_pow_1 mu] at this
  exact this
theorem submodule_bound_of_uniform_bounds (intermediate_field_poly_condition_holds : UniformBounds_1.intermediate_field_polynomial_condition_9) (polynomial_bound_of_valuation_bound : UniformBounds_1.embedding_product_combination_bound) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) : UniformBounds_1.intermediate_field_polynomial_condition_12 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ h_mem_2487 ht hD _ _ W hW m hm n s hs hk hg
  have hR : extension_valuation_condition base_field R := extension_valuation_condition.trans h_mem_2487 hD.fg
  haveI := weierstrass_invariants_and_torsion_mem h_mem_2487
  haveI := weierstrass_invariants_and_torsion_mem hR
  obtain ⟨M, b, l, N, c, x, X, e, h, θ, ⟨a1, a2, a3⟩, top, exists_theta_ne_zero, c0, hθ, hl⟩ := polynomial_bound_of_valuation_bound Ω R hD.fg κ y D hD m hm n s hs hk hg
  obtain ⟨a, ha⟩ : ∃ a, a = l + 2 + N := ⟨_, rfl⟩
  refine ⟨M, a, c, x, θ, a1, top, exists_theta_ne_zero, by omega, c0, hθ, fun q d d0 K hK => ?_⟩
  choose first_variable_not_mem_ideal h_loc_8093 h_loc_5076 o s0 variable_degree_and_coeff_le subgroup_image_eq_orbit using a2
  choose P γ A B hγ hP using fun i => hl i (d / X i ^ (m * (c * a + 1) * q)) (div_ne_zero d0 (pow_ne_zero _ (first_variable_not_mem_ideal i)))
  obtain ⟨D₀, h₀⟩ := (exists_homogeneous_of_bounded_polynomial base_field Ω h_mem_2487 τ t ht).1.exists
  obtain ⟨D', h'⟩ := (exists_homogeneous_of_bounded_polynomial base_field R hR (τ ⊕ κ) _ (is_transcendence_basis_tower ht hD.tb)).1.exists
  have lie_derivation_defects : ∀ i a, D' (.inr i) a = D i a := (rel base_field Ω R (τ ⊕ κ) κ _ D' D .inr h' hD fun i hi => by
    rcases i with i | i
    · exact ⟨t i, rfl⟩
    · exact absurd ⟨i, rfl⟩ hi).1
  have f1 : (map_aeval_eq_zero_of_ker_le Ω (X ^ (l + 2))).FG := coordinate_chart_fg _
  have f2 : (span Ω {θ ^ a} * map_aeval_eq_zero_of_ker_le Ω s).FG := (fg_span_singleton _).mul (coordinate_chart_fg _)
  have le : InseparableResidueComparison ≤ atTop := inf_le_left
  unfold LocalMatrixAlgebraData IntegralMatrixHypotheses
  filter_upwards [eventually_all.2 fun i => compatible_valuation_scalar_tower hW x (X i) (e i) (h i) d (hγ i) (hP i), (exists_map_of_projective_relations W hW base_field Ω).1, (exists_map_of_projective_relations W hW base_field R).1, ValuedFieldExtensions_3.valuation_tuple_relation.is_compatible_lie_extension.eventually_prime,
    (valuation_lifting_condition_holds_1 W hW Ω R).2 τ t D₀ (exists_fraction_of_adjoin_eq h₀), (valuation_lifting_condition_holds_1 W hW R R).2 _ _ D' (exists_fraction_of_adjoin_eq h'),
    (eventually_gt_atTop (m * (c * a + 1) * (m * q) + 1)).filter_mono le,
    eventually_all.2 fun i => (eventually_gt_atTop (m * (c * a + 1) * B i + 1)).filter_mono le,
    eventually_all.2 fun i => (eventually_ge_atTop (A i + m * (c * a + 1) * q)).filter_mono le,
    eventually_all.2 fun i => hW.mem R (x i), eventually_all.2 fun i => hW.mem R (s i), eventually_all.2 fun i => hW.mem R (s i)⁻¹,
    eventually_all.2 fun i => eventually_all.2 fun j => hW.mem R (e i j), eventually_all.2 fun i => eventually_all.2 fun j => hW.mem R (h i j),
    eventually_all.2 fun i => hW.mem R (∏ c, h i c)⁻¹, eventually_all.2 fun i => hW.mem R (Matrix.of fun a c => D a (h i c)).det,
    hW.mem R θ, hW.mem R d, nz hW d0, eventually_all.2 fun i => nz hW (first_variable_not_mem_ideal i), eventually_all.2 fun i => nz hW (s0 i),
    exi_122 hW Ω x (l + 2 + N), evr_100 hW f1 x N, exi_122 hW Ω (X ^ (l + 2)) 1, exi_122 hW Ω s c, evr_100 hW f2 x a,
    evr_100 hW (fg_span_singleton (R := Ω) (θ ^ a)) s 1, blm_100 hW Ω (θ ^ a)]
    with p hI def_101 ist_100 pp shifted_commutator_sandwich_eq_zero mul_106 exi_138 h_arg_5234 eventually_pow_le_two_pow homogeneous_relation_matrix ms h_arg_8157 mul_idempotent_both mul_height_le_exp_of_log_height h_arg_13004 map_matrix_det h_loc_22348 packing_count d1 exists_minor_with_bounded_coordinates_1 s1 c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation polynomial_reduction_of_finite_count _ C j J hC hp blo_104
  obtain ⟨⟨_⟩, _, _⟩ := def_101
  obtain ⟨⟨_⟩, -⟩ := ist_100
  obtain ⟨E₀, f₀, -⟩ := shifted_commutator_sandwich_eq_zero
  obtain ⟨E, f, hE⟩ := mul_106
  haveI : IsScalarTower (RationalSymplecticTransport (W base_field p)) (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := ValuedFieldExtensions_3.valuation_tuple_relation.is_compatible_lie_extension.exists_bounded_representative_2 _ c
    rw [← derivation_residue_set_algebra_map, ← derivation_residue_set_algebra_map, ← derivation_residue_set_algebra_map, ← IsScalarTower.algebraMap_apply]
  have specialize_integer_variables : derivation_residue_set (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)) ∘ derivation_residue_set (W Ω p) ∘ t) (derivation_residue_set (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact derivation_residue_set_algebra_map _
    · rfl
  rw [specialize_integer_variables] at f hC
  have hDE : ∀ i, ∀ g ∈ W R p, D i g ∈ W R p ∧ E (.inr i) (derivation_residue_set (W R p) g) = derivation_residue_set (W R p) (D i g) := fun i g m => by
    have := hE (.inr i) g m
    rw [lie_derivation_defects] at this
    exact this
  have mem_span_variables_of_constant_coeff_zero : ∀ i, X i ∈ W R p := fun i => by
    obtain ⟨k, hk⟩ := h_loc_8093 i
    rw [← hk]
    exact homogeneous_relation_matrix k
  have rr : ∀ g ∈ range x, derivation_residue_set (W R p) g ∈ range (derivation_residue_set (W R p) ∘ x) := fun g ⟨k, hk⟩ => ⟨k, congrArg (derivation_residue_set (W R p)) hk⟩
  have residue_coordinate_1 : derivation_residue_set (W R p) ∘ (X ^ (l + 2)) = (derivation_residue_set (W R p) ∘ X) ^ (l + 2) := funext fun i => residue_pow_1 (mem_span_variables_of_constant_coeff_zero i) _
  have h_loc_17425 : disjoint_average_norm_dist_bounds (W Ω p) (W R p) (map_aeval_eq_zero_of_ker_le Ω (X ^ (l + 2))) = map_aeval_eq_zero_of_ker_le (RationalSymplecticTransport (W Ω p)) ((derivation_residue_set (W R p) ∘ X) ^ (l + 2)) := by
    rw [← residue_coordinate_1, ← pow_one (map_aeval_eq_zero_of_ker_le Ω (X ^ (l + 2))), curve_point_vanishing_of_fiber_hypotheses, pow_one]
  have h_loc_2653 : disjoint_average_norm_dist_bounds (W Ω p) (W R p) (span Ω {θ ^ a} * map_aeval_eq_zero_of_ker_le Ω s) = span (RationalSymplecticTransport (W Ω p)) {derivation_residue_set (W R p) θ ^ a} * map_aeval_eq_zero_of_ker_le (RationalSymplecticTransport (W Ω p)) (derivation_residue_set (W R p) ∘ s) := by
    rw [← pow_one (map_aeval_eq_zero_of_ker_le Ω s), valuation_extension_of_approximation, pow_one, polynomial_reduction_of_finite_count, residue_pow_1 h_loc_22348]
  have prime_power_window_of_primrec : theta_coordinate_data_condition (k := RationalSymplecticTransport (W Ω p)) (derivation_residue_set (W R p) ∘ y) (E <| .inr ·) (derivation_residue_set (W R p) ∘ x) m (derivation_residue_set (W R p) ∘ s) (derivation_residue_set (W R p) ∘ X)
      (fun i => derivation_residue_set (W R p) ∘ e i) (fun i => derivation_residue_set (W R p) ∘ h i) N := by
    refine ⟨?_, fun i => ⟨exists_minor_with_bounded_coordinates_1 i, rr _ (h_loc_8093 i), fun j => ?_, o i, s1 i, fun j => ?_, ?_⟩, ?_⟩
    · have := image_mono (f := derivation_residue_set (W R p)) a1
      rwa [image_insert_eq, residue_action_one, ← range_comp, ← range_comp] at this
    · have := rr _ (h_loc_5076 i j)
      rw [derivation_residue_set_mul (mem_span_variables_of_constant_coeff_zero i) (mul_idempotent_both i j)] at this
      exact this
    · have := rr _ (variable_degree_and_coeff_le i j)
      rw [normalized_inverse_data_div (mul_mem (mem_span_variables_of_constant_coeff_zero i) (ms j)) (ms _) (h_arg_8157 _), derivation_residue_set_mul (mem_span_variables_of_constant_coeff_zero i) (ms j)] at this
      exact this
    · exact (congrArg (derivation_residue_set (W R p)) (subgroup_image_eq_orbit i)).trans (derivation_residue_compatibility (D := (D ·)) (D' := (E <| .inr ·)) hDE (mul_idempotent_both i) (mul_height_le_exp_of_log_height i) (h_arg_13004 i) (map_matrix_det i) m)
    · have := average_norm_bound_mono (W Ω p) (W R p) a3
      rwa [c1, c2, h_loc_17425] at this
  have h_loc_10794 : ∀ i, derivation_residue_set (W R p) θ * (derivation_residue_set (W R p) ∘ x) i ∈ map_aeval_eq_zero_of_ker_le (RationalSymplecticTransport (W Ω p)) (derivation_residue_set (W R p) ∘ s) ^ c := fun i => by
    have := combine_algebra_blocks (W := W Ω p) (W' := W R p) (hθ i)
    rw [integer_ring_criterion_of_saturation, derivation_residue_set_mul h_loc_22348 (homogeneous_relation_matrix i)] at this
    exact this
  have hj : m * q < j := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right (exi_138.trans_eq hp))
  have hq : m * q ≤ a * j := hj.le.trans (Nat.le_mul_of_pos_left j (by omega))
  have hB : ∀ i, B i ≤ j := fun i => (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right ((h_arg_5234 i).trans_eq hp))).le
  beta_reduce
  rw [curve_point_bound_of_auxiliary_bounds, h_loc_2653]
  refine variable_condition_monotone (intermediate_field_poly_condition_holds p (RationalSymplecticTransport (W base_field p)) (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)) τ κ _ _ E₀ E C pp f₀ f hC M n b l N _ _ _ _ _ (derivation_residue_set _ θ) (derivation_residue_set _ d) m c a q j J
    prime_power_window_of_primrec h_loc_10794 d1 hm ha hp blo_104 hq fun i => ?_) (mul_le_mul' le_rfl ((span_singleton_le_iff_mem _ _).2 ?_))
  · obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := hI i
    exact ⟨Q, γ i, A i, B i, bracket_quadratic_form_le, definable_formula_exists_arrays, hB i, eventually_pow_le_two_pow i, eva_104⟩
  · rw [← residue_pow_1 h_loc_22348, ← derivation_residue_set_mul (pow_mem h_loc_22348 _) packing_count]
    exact combine_algebra_blocks hK
end UniformBounds_1.ValuedIntermediateField_1
