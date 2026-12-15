import P.ExistsRingMapsWithNilpotentImages_M75136
import P.IntegralMatrixHypotheses_M72457
import P.ExistsAdjoinCoeffsOfValuationCover_M63792

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.analytic_index_list_1
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.IntegralValuations.P finite_scale_index.ValuationLinearAlgebra finite_scale_index.ValuationLinearAlgebra.Q
open finite_scale_index.fib_100.int_102 (coordinate_map_mul_vec)
open finite_scale_index.fib_100 (pairing_condition_of_abs_det_le conjugate_period_lattice_refl is_symm_congr conjugate_period_lattice_trans conjugate_period_lattice_mul conjugate_period_lattice_of_dvd_1 graded_matrix_ring)
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv ContainsSpecialLinear_1 trdeg_of_independent_coordinate_polynomials)
open matrix_coordinate_polynomial (period_comparison_family NondegenerateThetaFrame)
variable {D : IsHypersurfacePresentation} {p M : ℕ} {γ : matrix_transformation_group D.n} {δ β : transform_compatible D.n ℚ}

theorem inverse_factor_mul_eq_one (γ : matrix_transformation_group D.n) : pairing_condition_of_abs_det_le γ⁻¹.1 * pairing_condition_of_abs_det_le γ.1 = 1 ∧ pairing_condition_of_abs_det_le γ.1 * pairing_condition_of_abs_det_le γ⁻¹.1 = 1 :=
  ⟨by rw [← coordinate_map_mul_vec, Units.inv_mul, det_bound_one], by rw [← coordinate_map_mul_vec, Units.mul_inv, det_bound_one]⟩
theorem val_151 (h : γ ∈ D.norm_kronecker_eq_mul M) : WeightedPullbackData D D 1 (pairing_condition_of_abs_det_le γ.1) := ⟨one_pos, (exists_weighted_pullback_2 h).choose_spec.2.1, pairing_condition_of_abs_det_le γ⁻¹.1, (exists_weighted_pullback_2 (inv_mem h)).choose_spec.2.1,
  (inverse_factor_mul_eq_one γ).1, (inverse_factor_mul_eq_one γ).2, fun i j => by simp⟩
theorem period_comparison_mul_mem (b : β ∈ period_comparison_family D p M δ) (h : γ ∈ D.norm_kronecker_eq_mul M) : pairing_condition_of_abs_det_le γ.1 * β ∈ period_comparison_family D p M δ ∧ β * pairing_condition_of_abs_det_le γ.1 ∈ period_comparison_family D p M δ := by
  obtain ⟨a, b, d, η, η', c, k, k', e⟩ := b
  have q : Eqv p M (pairing_condition_of_abs_det_le γ.1) 1 := det_bound_one (n := D.n) ▸ equivalent_of_conjugate_lattices (exists_entry_sub_one_eq_mul h)
  exact ⟨⟨one_mul p ▸ MinimalPolynomialReduction.weighted_pullback_comp (val_151 h) a, MinimalPolynomialReduction.transfer_equiv_mul q b, d, η, _, c, k, one_mul d ▸ MinimalPolynomialReduction.weighted_pullback_comp (val_151 h) k', by rw [mul_assoc, e, mul_assoc]⟩,
    mul_one p ▸ MinimalPolynomialReduction.weighted_pullback_comp a (val_151 h), MinimalPolynomialReduction.transfer_equiv_mul b q, d, _, η', c, one_mul d ▸ MinimalPolynomialReduction.weighted_pullback_comp (val_151 (inv_mem h)) k, k', by
      rw [mul_assoc, ← mul_assoc (pairing_condition_of_abs_det_le _), (inverse_factor_mul_eq_one γ).2, one_mul, e]⟩
theorem pri_105 : prime_valuation_condition_1 := by
  classical
  intro _ cn D C M T o m M0 lie_word_functional_list is c 𝔱 exi_138
  refine holds_after_finite_extension_mono (cn D c 𝔱 M exi_138 M0 lie_word_functional_list) fun p v _ h δ ty => ?_
  obtain ⟨a, S, n, k⟩ := h _ ty
  refine ⟨a, fun β b g l => ?_, S.preimage o.mat o.inj.1.injOn, (Finset.card_le_card_of_injOn o.mat
    (fun _ h => Finset.mem_preimage.1 h) o.inj.1.injOn).trans_lt (o.can.2 ▸ n), fun β b => ?_⟩
  · obtain ⟨γ, q, e⟩ := (mem_level_group_iff is).1 l
    simp only [Set.mem_preimage, map_mul, e]; exact period_comparison_mul_mem b q
  obtain ⟨t, t1, t2, γ, q, e⟩ := k _ b
  obtain ⟨t, rfl⟩ := (o.inj.2 t).2 ⟨p, t2.1⟩
  exact ⟨t, Finset.mem_preimage.2 t1, (mem_level_group_iff is).2 ⟨γ, q, by rw [map_mul, e, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩⟩
theorem valuation_prod_sub_prod_lt_one_1 {ι : Type} [Fintype ι] {V : ValuationSubring ℂ} {a b : ι → ℂ} (h : ∀ i, a i ∈ V ∧ b i ∈ V ∧ V.valuation (a i - b i) < 1) :
    V.valuation (∏ i, a i - ∏ i, b i) < 1 := by
  have := Finset.prod_induction (s := Finset.univ) (fun i => (a i, b i)) (fun q => q.1 ∈ V ∧ q.2 ∈ V ∧ V.valuation (q.1 - q.2) < 1)
    (fun x y u v => ⟨mul_mem u.1 v.1, mul_mem u.2.1 v.2.1, by
      convert V.valuation.map_add_lt (homogeneous_system_change_of_basis u.1 v.2.2) (small u.2.2 v.2.1) using 2
      simp only [Prod.fst_mul, Prod.snd_mul]; ring⟩) ⟨one_mem _, one_mem _, by simp⟩ fun i _ => h i
  simpa only [Prod.fst_prod, Prod.snd_prod] using this.2.2
theorem prime_property : theta_frame_iff_coordinate_relation := by
  classical
  rintro D C _ T o m - - is rfl p v x x' hp pt
  obtain ⟨a, e, exists_veronese_factorization, -, χ⟩ := is.exists_veronese_factorization
  simp only [trace_one_ne_zero_of_finite_extension] at exists_veronese_factorization
  have k : ∀ y i, C.θ 3 (o.pr y) i ≠ 0 → ∀ l, T.ev y (m.z l) = T.ev y (m.z (e.symm fun _ => i)) *
      ∏ j, C.θ 3 (o.pr y) (e l j) / C.θ 3 (o.pr y) i := fun y i n l => by
    obtain ⟨s, h⟩ := exists_veronese_factorization y
    simp only [h, Equiv.apply_symm_apply, Finset.prod_div_distrib, mul_assoc]
    rw [mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n)]
  refine ⟨fun ⟨_, u, h⟩ => ?_, fun ⟨i, c, c', h⟩ => ⟨pt, T.ev x (m.z (e.symm fun _ => i)) ^ p / T.ev x' (m.z (e.symm fun _ => i)), fun l => ?_⟩⟩
  · obtain ⟨c, c1, c2⟩ := (PadicComplexRealization.witt_coordinate_lift_iff.1 pt).2
    obtain ⟨l, l1⟩ := PadicComplexRealization.ultrametric_theta_torsion_criterion c1
    obtain ⟨i, i0, ist_101⟩ := eval_weighted_homogeneous_scale v.V (C.θ 3 (o.pr x)) ⟨e l 0, fun z => (is_unit_at_iff_valuation_eq_one.1 (c2 l l1)).1 (by
      obtain ⟨s, h⟩ := exists_veronese_factorization x
      rw [h, Finset.prod_eq_zero (Finset.mem_univ 0) z, mul_zero])⟩
    have q := fun l r => valuation_eq_one_of_mul_eq_one (pt.1 _) (prod_mem fun j _ => ist_101 (e l j)) (k x i i0 l ▸ c2 l r)
    have u1 := mab_100 (by rw [map_pow, (q l l1).1, one_pow]) (h (e.symm fun _ => i))
    have ite_101 : C.θ 3 (o.pr x') i ≠ 0 := fun z => (is_unit_at_iff_valuation_eq_one.1 u1).1 (by obtain ⟨s, h⟩ := exists_veronese_factorization x'; simp [h, z])
    have f : ∀ j, v.V.valuation (C.θ 3 (o.pr x') j / C.θ 3 (o.pr x') i - (C.θ 3 (o.pr x) j / C.θ 3 (o.pr x) i) ^ p) < 1 := fun j => by
      have := h (e.symm (Fin.cons j fun _ => i))
      rw [k x i i0, k x' i ite_101] at this
      simp only [Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, div_self i0, div_self ite_101, Finset.prod_const_one,
        mul_one] at this
      rw [← valuation_mul_of_left_eq_one u1]
      convert v.V.valuation.map_sub_lt this (small (h (e.symm fun _ => i)) (pow_mem (ist_101 j) p)) using 2
      ring
    obtain ⟨A, A1, A2⟩ := ((χ c).1 c1).2
    have t : ∀ j ∈ A, v.V.valuation (C.θ 3 (o.pr x) j / C.θ 3 (o.pr x) i) = 1 := fun j r => by
      obtain ⟨l, r', n, rfl⟩ := A2 j r
      have := (q l r').2
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ n)] at this
      exact (valuation_eq_one_of_mul_eq_one (ist_101 _) (prod_mem fun j _ => ist_101 _) this).1
    exact ⟨i, ⟨projection_mem_domain x, i0, ist_101, A, A1, t⟩, ⟨projection_mem_domain x', ite_101, fun j => by simpa using add_mem (mem_image_iff_mul_vec_mem (f j)) (pow_mem (ist_101 j) p), A, A1,
      fun j r => mab_100 (by rw [map_pow, t j r, one_pow]) (f j)⟩, f⟩
  obtain ⟨n, n0⟩ := m.ne_zero_of_order_eq_one x'
  rw [k x i c.2.1 l, k x' i c'.2.1 l, ← mul_assoc, div_mul_cancel₀ _ (left_ne_zero_of_mul (k x' i c'.2.1 n ▸ n0)), mul_pow, ← mul_sub,
    ← Finset.prod_pow]
  exact homogeneous_system_change_of_basis (pow_mem (pt.1 _) p) (valuation_prod_sub_prod_lt_one_1 fun j => ⟨c'.2.2.1 _, pow_mem (c.2.2.1 _) p, h _⟩)
theorem finrank_adjoin_le_of_correspondence (f670928 : analytic_matrix_data.idempotent_component_hom) (e2 : analytic_matrix_data.analytic_continuity_condition_6) : prime_specialization_condition := by
  rintro _ _ tendsto_padic_of_pow_dvd_sub definable_vector_combination coordinate_bound_of_growth trace_mul_nilpotent_eq_zero partial_derivative_relations eta_100 mk rec exists_polynomial_split_frame S al D c 𝔱 _ T o m exi_138 M0 lie_word_functional_list is rfl
  obtain ⟨x₀, rfl, r⟩ := (definable_vector_combination D _ 3 T o m M0 lie_word_functional_list is).1 c (partial_derivative_relations D c 𝔱 exi_138).1
  obtain ⟨E, ev⟩ := exists_eventual_integral_matrix f670928 e2 tendsto_padic_of_pow_dvd_sub definable_vector_combination eta_100 mk is
  refine holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_and (rec D (S.C D) _ 𝔱 ⟨S⟩ exi_138).1.2 (exists_polynomial_split_frame S al D _ 𝔱 3 T o m exi_138 M0 lie_word_functional_list is))
    (analytic_parametrization_and (analytic_parametrization_of_finite_data ev) (eventual_integrality_after_extension coordinate_bound_of_growth trace_mul_nilpotent_eq_zero is r (partial_derivative_relations D _ 𝔱 exi_138).1).2)) ?_
  rintro p v hp ⟨⟨rc, exists_unique_adic_variable_lift⟩, ev, fx⟩ δ x y i ty base_bound_of_witness map_zeta_ratio_inv_action pt h σ y' u F n N j k
  obtain ⟨A, l, L, -⟩ := ev.eta_100 N j k
  have F' : section_coordinate_condition v.V p σ := fun a h _ => F a h
  have f := (fx σ F').2.2.2 x _ base_bound_of_witness map_zeta_ratio_inv_action
  obtain ⟨u₀, n₀⟩ := (fx σ F').2.1
  replace rc := (rc _ j ((coprime_of_mem_filtered_action hp ev.projection_eq_of_bracket_eq_zero).mul_left k)).2 _ ty σ u₀ F' n₀
  rw [← base_bound_of_witness] at n₀
  obtain ⟨Ψ, a⟩ := f.2 _ _ u₀ n₀
  obtain ⟨g, b, h⟩ := h σ Ψ A F' (induced_specialization_of_admissible_action ev.P ev.i hp ev.mk' f n₀ k l L.2.1 a) L (exists_unique_adic_variable_lift N j A k l)
  obtain ⟨γ, d, d'⟩ := (mem_level_group_iff is).1 b.1
  obtain ⟨γ', f, f'⟩ := (mem_level_group_iff is (g := δ * g * δ⁻¹)).1 b.2
  have z0 := Nat.mul_pos (Nat.mul_pos three_pos (pos_of_coprime_prime hp k)) (pow_pos hp.pos j)
  have map_zeta_ratio_inv_action := Nat.mul_pos three_pos z0
  obtain ⟨y₂, finite_index_system_data, n₂, c⟩ := (graded_matrix_ring (S.C D)).tot _ σ _ _ u₀ map_zeta_ratio_inv_action (Dvd.intro _ rfl) n₀ _ (projection_mem_domain (g • y))
  obtain ⟨β, q, rfl, c'⟩ := exists_action_and_conjugate_lattices n₂ (projection_smul_eq_arithmetic_action d' y ▸ galois_compatibility_action n d)
  obtain ⟨x₂, rfl⟩ := o.im.1.ge ((S.C D).wf _ _ _ _ n₂).2.1
  obtain ⟨s', mv⟩ := a.2.2 _ A z0 (mem_of_level_matrix_equality ev.P ev.i l) _ x₂ finite_index_system_data n₂ c
  obtain ⟨t, cg⟩ := h _ mv fun f h => F _ (PadicComplexRealization.eval_mem_of_generators_mem (pt.smul b.1).1 h)
  obtain ⟨b', r, r'⟩ := exists_group_matrix_lift is q
  have e : pairing_condition_of_abs_det_le β.1 * o.mat δ * pairing_condition_of_abs_det_le γ.1 = pairing_condition_of_abs_det_le (β * γ').1 * o.mat δ := by
    rw [Units.val_mul, coordinate_map_mul_vec, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group
  have sp := ((ev.definable_vector_combination N j A k l (exists_unique_adic_variable_lift N j A k l)).2 (b' • δ • g • y) (b' • x₂)).2 ⟨t, s', by simpa only [T.adjoint_commutator_estimate] using conjugate_lattice_smul L r cg⟩
  rw [projection_smul_eq_arithmetic_action r' x₂, o.eqv, o.eqv, o.eqv, r', d', ← action_iff_mul_action, ← action_iff_mul_action, e] at sp
  have integral_projection_criterion := character_agreement_mul_right ev.P ev.i γ d (characters_agree_trans ev.P ev.i (characters_agree_mul_left ev.P ev.i β.1 rc) (coordinate_map_mul_vec β.1 _ ▸ characters_agree_of_congruence ev.P ev.i (is_symm_congr
    (conjugate_period_lattice_trans (c' _ z0) (conjugate_period_lattice_mul conjugate_period_lattice_refl (conjugate_period_lattice_trans (cyclotomic_exponents_compatible n₂ _ _ map_zeta_ratio_inv_action (Dvd.intro_left _ rfl)) (conjugate_period_lattice_trans (conjugate_period_lattice_of_dvd_1 (Dvd.intro_left _ rfl) c)
      (is_symm_congr (cyclotomic_exponents_compatible n₀ _ _ map_zeta_ratio_inv_action (Dvd.intro_left _ rfl))))))))))
  rw [← coordinate_map_mul_vec, Units.inv_mul_cancel_right, e] at integral_projection_criterion
  exact ⟨_, mul_mem q f, by rwa [← matrix_action_eq_arithmetic_action, ← action_iff_mul_action], (uniform_polynomial_criteria ev.P ev.i hp (Nat.mul_pos three_pos (pos_of_coprime_prime hp k)) (cyclotomic_exponents_compatible n)).1 integral_projection_criterion⟩
theorem valuation_bound_of_fixed_residues {c : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n} (h : c ∈ derivation_residue_set 𝔱) (k : ∀ a ∈ 𝔱, δ *ᵥ a = a) : trdeg_of_independent_coordinate_polynomials (D' := D) δ c = c :=
  (Submodule.span_le.2 (by
    rintro _ ⟨a, r, rfl⟩
    exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ a i).symm.trans (congrArg (Rat.cast : ℚ → ℝ) (congrFun (k a r) i))) :
      derivation_residue_set 𝔱 ≤ LinearMap.eqLocus (δ.map (Rat.cast : ℚ → ℝ)).mulVecLin .id) h
theorem prime_minpoly_of_valuation (S : DerivationEmbeddingInvariance) (al : ∀ S, integral_matrix_polynomial_bound.even_theta_integrality S) : matrix_coordinate_polynomial.prime_minpoly_condition_2 := fun D C => by
  classical
  simpa only [Function.update_self] using admissible_action (al ⟨Function.update S.C D C⟩) D
theorem valuation_polynomial_of_extension (transfer_invariant_valuation_predicate : exists_adjoint_weight_projector) : valuation_chart_of_theta_level_hypotheses := by
  intro n1 hb permuted_coordinate_valuation_gap norm_sq_mul_pow_le_sum_of_squares definable_vector_combination eta_100 valuation_specialization_of_integral_generator D C M T o m M0 lie_word_functional_list is c 𝔱 r exi_138 rec exists_finite_level_representatives _ den
  obtain ⟨Δ, -, nat_degree_discriminant, -⟩ := (eta_100 D C M T o m M0 lie_word_functional_list is).1 r M ⊤
  refine holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_and den (analytic_parametrization_and (hb D C M T o m M0 lie_word_functional_list is c 𝔱 exi_138) (permuted_coordinate_valuation_gap D C M T o m M0 lie_word_functional_list is c 𝔱 exi_138 rec))) (analytic_parametrization_of_finite_data (valuation_condition_and
    (valuation_condition_and (norm_sq_mul_pow_le_sum_of_squares D C) (valuation_specialization_of_integral_generator D C M T o m M0 lie_word_functional_list is)) (valuation_condition_and (definable_vector_combination D C M T o m M0 lie_word_functional_list is).2 (eventually_ring_hom_of_prime_condition (eventually_mem_of_pos D.n exists_finite_level_representatives.pos)))))) ?_
  rintro p v hp ⟨⟨den, hb, permuted_coordinate_valuation_gap⟩, ⟨norm_sq_mul_pow_le_sum_of_squares, valuation_specialization_of_integral_generator⟩, definable_vector_combination, al⟩ δ x I τ ty base_bound_of_witness definable_coordinate_bounds matrix_reduction_of_auxiliary_bounds
  obtain ⟨s, e⟩ := (o.im.2 (δ • x) x).1 (by rw [o.eqv, base_bound_of_witness, valuation_bound_of_fixed_residues exi_138.1.2.2 ty.2.1])
  obtain ⟨i, n⟩ := m.ne_zero_of_order_eq_one (δ • x)
  obtain ⟨Φ, b⟩ := (transfer_invariant_valuation_predicate T).2.2 s δ (by
    rw [eq_div_of_mul_eq n (PadicComplexRealization.eval_chart_coordinate s _ i).symm, ← e]
    exact div_mem (definable_coordinate_bounds i) (mem_algebraicClosure_iff.2 (by simpa only [eval_action, inv_inv] using PadicComplexRealization.is_algebraic_eval_of_cartier_image definable_coordinate_bounds (T.ρ δ⁻¹ (m.z i)))))
  refine ⟨s, Φ, n1 T m v.V p definable_vector_combination.1 _ δ s Φ x I τ Δ (hb δ ty).2 (hb δ ty).1 b e.symm matrix_reduction_of_auxiliary_bounds definable_coordinate_bounds (den Δ x nat_degree_discriminant base_bound_of_witness matrix_reduction_of_auxiliary_bounds.1) fun η l => ?_⟩
  obtain ⟨j, h⟩ := ((nat_degree_discriminant η).1 l).1
  have q := coprime_of_mem_filtered_action hp (is_dependent_over_set_pow al j)
  have k := valuation_specialization_of_integral_generator norm_sq_mul_pow_le_sum_of_squares _ q (.inl (is_dependent_over_set_pow al j))
  obtain ⟨η', h', a⟩ := permuted_coordinate_valuation_gap δ η x _ ty base_bound_of_witness definable_coordinate_bounds q h (((k η h η (Subgroup.mem_zpowers η)).1.2 x).2 matrix_reduction_of_auxiliary_bounds.1)
  exact ⟨η', k η h, k η' h', a⟩
theorem paired_splitting_comparison : theta_transform_of_level_hypotheses := by
  rintro eventually_mem_span_over_subring weighted_polynomial_degree ub fg hb st exists_map_of_commuting_action coordinate_bound_of_growth norm_sq_mul_pow_le_sum_of_squares definable_vector_combination fx partial_derivative_relations eta_100 valuation_specialization_of_integral_generator rec exi_145 - S al D c 𝔱 _ T o m exi_138 M0 lie_word_functional_list is rfl
  obtain ⟨x, i, rfl, definable_coordinate_bounds, z⟩ : ∃ x i, o.pr x = c ∧ m.cartier_image_condition Alg_100 x ∧ T.ev x (m.z i) = 1 := by
    obtain ⟨x, a, b⟩ := (definable_vector_combination D _ 3 T o m M0 lie_word_functional_list is).1 c (partial_derivative_relations D c 𝔱 exi_138).1
    obtain ⟨i, n⟩ := m.ne_zero_of_order_eq_one x
    exact ⟨Units.mk0 _ (inv_ne_zero n) • x, i, (projection_smul_2 _ x).trans a, fun l => (PadicComplexRealization.eval_chart_coordinate _ x l).symm ▸ mul_mem (inv_mem (b i)) (b l),
      (PadicComplexRealization.eval_chart_coordinate _ x i).trans (inv_mul_cancel₀ n)⟩
  obtain ⟨r, -, exists_finite_level_representatives, add_le_mul_add_div, den⟩ := fx.2 _ (exi_145 S al D _ 𝔱 3 T o m exi_138 M0 lie_word_functional_list is) 3 M0
  obtain ⟨Δ, -, nat_degree_discriminant, -⟩ := (eta_100 D _ 3 T o m M0 lie_word_functional_list is).1 r 3 ⊤
  refine holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_and (analytic_parametrization_and den (norm_sq_mul_pow_le_sum_of_squares D _ 3 T o m M0 lie_word_functional_list is _ 𝔱 r exi_138 (rec D _ _ 𝔱 ⟨S⟩ exi_138) exists_finite_level_representatives add_le_mul_add_div den))
    (analytic_parametrization_and (hb D _ 3 T o m M0 lie_word_functional_list is _ 𝔱 exi_138) (analytic_parametrization_and (st D (S.C D) _ 𝔱 exi_138) (coordinate_bound_of_growth S al D _ 𝔱 3 T o m exi_138 M0 lie_word_functional_list is rfl)))) (analytic_parametrization_of_finite_data (valuation_condition_and
    (valuation_condition_and (admissible_action al D) (valuation_specialization_of_integral_generator D _ 3 T o m M0 lie_word_functional_list is)) (valuation_condition_and (definable_vector_combination D _ 3 T o m M0 lie_word_functional_list is).2 (valuation_condition_and (eventually_ring_hom_of_prime_condition (eventually_mem_of_pos D.n exists_finite_level_representatives.pos))
      (eventually_ring_hom_of_prime_condition ((eventually_mem_span_over_subring T m m).2 x definable_coordinate_bounds))))))) ?_
  rintro p v hp ⟨⟨⟨den, exists_integral_commutator_expansion⟩, hb, st, coordinate_bound_of_growth⟩, ⟨norm_sq_mul_pow_le_sum_of_squares, valuation_specialization_of_integral_generator⟩, definable_vector_combination, al, pt⟩ δ ty
  obtain ⟨I, τ, matrix_reduction_of_auxiliary_bounds⟩ := (weighted_polynomial_degree T m v.V p definable_vector_combination.1 x).1 pt
  obtain ⟨s, Φ, B, -⟩ := exists_integral_commutator_expansion δ x I τ ty rfl definable_coordinate_bounds matrix_reduction_of_auxiliary_bounds
  refine ⟨?_, st _ ty, fun s' Φ' y I' τ' b c h => coordinate_bound_of_growth δ x y i ty rfl z c.1
    (fg T m v.V p definable_vector_combination.1 _ δ s Φ x I τ s' Φ' y I' τ' (hb δ ty).2 (hb δ ty).1 B b c h)⟩
  obtain ⟨j, h, h1, h2, h3⟩ := ub T m v.V p definable_vector_combination.1 _ δ s Φ x I τ (hb δ ty).2 (hb δ ty).1 B
  obtain ⟨k, f, f1, f2⟩ := (definable_vector_combination.2.2.2.1 rfl).2 j h.1 h.2 h1
  refine ⟨k, f, f1, by_contra fun n => h2 (den Δ x nat_degree_discriminant rfl pt h fun η l t u => ?_), fun y un => ?_⟩
  · obtain ⟨j, q⟩ := ((nat_degree_discriminant η).1 l).1
    have := (((valuation_specialization_of_integral_generator norm_sq_mul_pow_le_sum_of_squares _ (coprime_of_mem_filtered_action hp (is_dependent_over_set_pow al j)) (.inl (is_dependent_over_set_pow al j)) η q η (Subgroup.mem_zpowers η)).1.2 x).2 pt).exists_adjoin_coeffs_of_valuation_cover u
    exact valuation_eval_var_lt_one (m.eval_mem_of_generators_mem_1 this.1 _ h.2) fun e => n ⟨_, (f2 _ this).2 e⟩
  obtain ⟨y, rfl⟩ := o.im.1.ge un.choose_spec.1.1
  obtain ⟨t, filtered_coefficient_height_estimate⟩ := (definable_vector_combination.2.1 y).1 ⟨_, un.choose_spec.1⟩
  rw [← projection_smul_2 t y] at un ⊢
  obtain ⟨g, a, b, d⟩ := h3 _ filtered_coefficient_height_estimate ((f2 _ filtered_coefficient_height_estimate).1 un)
  obtain ⟨γ, q, e⟩ := (mem_level_group_iff is).1 a
  replace exists_map_of_commuting_action := fun y' => exists_map_of_commuting_action D _ 3 T o m M0 lie_word_functional_list is rfl p v _ y' hp filtered_coefficient_height_estimate
  refine ⟨γ, q, by simpa only [o.eqv (δ * g), map_mul, e] using (exists_map_of_commuting_action _).1 b, fun β l u => ?_⟩
  obtain ⟨β, rfl⟩ := (o.inj.2 β).2 ⟨p, l.1⟩
  obtain ⟨γ', q', e'⟩ := (mem_level_group_iff is).1 (d β l ((exists_map_of_commuting_action _).2 (by rwa [o.eqv β])))
  exact ⟨γ', q', ((congrArg₂ (fun a b => a * (o.mat δ * b)) e'.symm e.symm).trans (by rw [← map_mul, ← map_mul, inv_mul_cancel_right])).symm⟩

end finite_scale_index.analytic_index_list_1
