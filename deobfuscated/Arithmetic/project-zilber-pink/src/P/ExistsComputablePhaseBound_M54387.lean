import P.ExistsValuationAdaptedCoordinates_M92156

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.MatrixPolynomial_1
open Matrix MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv root_coroot_compatibility ContainsSpecialLinear_1 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials filtered_action_condition admissible_real_coordinates ScaledLaurentMonomialData has_normalized_inverse_data PeriodIsogenyData point_set_condition bounded_root_coordinate_condition)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {p j j' : ℕ} {A Δ : Subgroup T.G} {x : T.X} {v : PadicComplexValuation p} {y : complex_coordinate_condition D.n ℝ}
  {f f' : T.R}

theorem period_isogeny_mul {h h' : MvPolynomial (Fin (C.r 3)) v.V} (d : h'.IsHomogeneous j) (a : PeriodIsogenyData v C h y) (b : PeriodIsogenyData v C h' y) : PeriodIsogenyData v C (h * h') y := by
  obtain ⟨i, a, u⟩ := a
  obtain ⟨i', b, u'⟩ := b
  have s : ∀ (ξ : _ → ℂ) (c : ℂ), MvPolynomial.aeval (fun i => ξ i * c) h' = MvPolynomial.aeval ξ h' * c ^ j := fun ξ c => by
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s k => ?_
    rw [← d (MvPolynomial.mem_support_iff.1 k)]
    simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, mul_assoc]
  have e : v.V.valuation (C.θ 3 y i' / C.θ 3 y i) = 1 := ((v.V.valuation_le_one_iff _).2 (a.2.2.1 i')).antisymm
    ((inv_le_one₀ (v.V.valuation.pos_iff.2 (div_ne_zero b.2.1 a.2.1))).1 (by
      rw [← map_inv₀, inv_div]; exact (v.V.valuation_le_one_iff _).2 (b.2.2.1 i)))
  refine ⟨i, a, ?_⟩
  rw [map_mul, map_mul, u, one_mul, funext fun j => (div_mul_div_cancel₀ (a := C.θ 3 y j) (c := C.θ 3 y i) b.2.1).symm, s, map_mul, u', map_pow, e,
    one_pow, one_mul]
theorem exists_finite_valuation_neighborhood (exists_integral_commutator_expansion : ∀ x, admissible_real_coordinates v C (o.pr x) ↔ ∃ t : ℂˣ, m.WittCoordinateLift v.V (t • x)) (K : preserves_product_and_polynomial m v.V Δ) (base_bound_of_witness : m.WittCoordinateLift v.V x) (reindex_sum_matrix : m.cartier_image_condition Alg_100 x) {O}
    (h : subgroup_domain_condition_1 v o m A O) (a : y ∈ O) (i : admissible_real_coordinates v C y) : ∃ z j, ∃ f ∈ m.B v.V A, m.WittCoordinateLift v.V z ∧ o.pr z = y ∧ T.ideal_tuple_condition j f ∧ v.V.valuation (T.ev z f) = 1 ∧
      ∀ η ∈ Δ, v.V.valuation (T.ev (η • x) f) = 1 → trdeg_of_independent_coordinate_polynomials (o.mat η) (o.pr x) ∈ O := by
  obtain ⟨z, rfl⟩ := o.im.1.ge i.choose_spec.1
  obtain ⟨t, P⟩ := (exists_integral_commutator_expansion z).1 i
  obtain ⟨j, f, b, d, u, k⟩ := h _ P ((projection_smul_2 t z).symm ▸ a)
  exact ⟨_, j, f, b, P, projection_smul_2 t z, d, u, fun η e w => o.eqv η x ▸ k _ (((K η e).1.2 x).2 base_bound_of_witness)
    (fun i => by rw [← inv_inv η, ← eval_action]; exact exists_intermediate_field_with_indep_generators reindex_sum_matrix _) w⟩
theorem exists_computable_phase_bound (K : preserves_product_and_polynomial m v.V Δ) (base_bound_of_witness : m.WittCoordinateLift v.V x) (b : f ∈ m.B v.V A) (b' : f' ∈ m.B v.V A) (d : T.ideal_tuple_condition j f) (d' : T.ideal_tuple_condition j' f')
    (h : ¬ padic_matrix_polynomial_condition v.V Δ x (f * f')) : ∃ η ∈ Δ, v.V.valuation (T.ev (η • x) f) = 1 ∧ v.V.valuation (T.ev (η • x) f') = 1 := by
  by_contra! k
  refine h fun η e t u => ?_
  have P := ((K η e).1.2 x).2 base_bound_of_witness
  have l := (v.V.valuation_le_one_iff _).2 (eval_mem_of_generators_mem P b)
  have l' := (v.V.valuation_le_one_iff _).2 (eval_mem_of_generators_mem P b')
  rw [valuation_eval_smul_unit (total_degree_mul_le_of_add_le d d') u, map_mul, map_mul]
  exact l.eq_or_lt.elim (fun a => mul_lt_one_of_nonneg_of_lt_one_right l zero_le (l'.lt_of_ne (k η e a)))
    fun a => mul_lt_one_of_nonneg_of_lt_one_left zero_le a l'

theorem matrix_condition_of_eq_one (lv : F.CanonicalHeights_1) : continuous_measure_condition_8 := by
  intro differential_system_pairing eventually_mem_span_over_subring ideal_condition_of_analytic_extension integral_finset_condition parabolic_continuation valuation_criterion_of_auxiliary_hypotheses partial_derivative_relations polynomial_valuation_of_period valuation_bound_of_integrality valuation_extension_of_ideal_condition h_arg_10409 exists_polynomial_split_frame S al D c 𝔱 definable_vector_combination n n0
  have M0 : 0 < 3 * n := by omega
  have lie_word_functional_list := dvd_mul_right 3 n
  obtain ⟨T, o, m, is⟩ := tower_1 differential_system_pairing (S.C D) M0 lie_word_functional_list
  obtain ⟨x, rfl, reindex_sum_matrix⟩ := (valuation_criterion_of_auxiliary_hypotheses _ _ _ _ o m M0 lie_word_functional_list is).1 _ (partial_derivative_relations D c 𝔱 definable_vector_combination).1
  obtain ⟨I, -⟩ := m.scalar_eq_zero_of_tangent_relation x
  have := (partial_derivative_relations D _ 𝔱 definable_vector_combination).2.1.to_subtype
  refine holds_after_finite_extension_mono (analytic_parametrization_and (valuation_extension_of_ideal_condition S al D _ 𝔱 _ T o m definable_vector_combination M0 lie_word_functional_list is) (h_arg_10409 S al D _ 𝔱 _ T o m definable_vector_combination M0 lie_word_functional_list is)) fun r _ hr ⟨affine_lie_morphism_of_torsion_fixed, den⟩ => ?_
  choose W _ _ _ affine_lie_morphism_of_torsion_fixed using fun U : {U | root_coroot_compatibility (o.pr x) 𝔱 U} => affine_lie_morphism_of_torsion_fixed U U.2 x rfl reindex_sum_matrix I
  refine holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_and (finite_extension_of_finite_family affine_lie_morphism_of_torsion_fixed) (analytic_parametrization_and den (preserves_product_of_weighted_pullback valuation_bound_of_integrality al M0 lie_word_functional_list is hr))) (analytic_parametrization_and (analytic_parametrization_and (analytic_parametrization_of_fin_condition (valuation_criterion_of_auxiliary_hypotheses _ _ _ _ o m M0 lie_word_functional_list is).2)
    (analytic_parametrization_of_fin_condition (polynomial_valuation_of_period _ _ _ _ o m M0 lie_word_functional_list is).2.1)) (analytic_parametrization_and (exists_polynomial_split_frame S al D _ 𝔱 _ T o m definable_vector_combination M0 lie_word_functional_list is) (eventually_after_finite_extension ((eventually_mem_span_over_subring T m m).2 x reindex_sum_matrix)))))
    fun p v hp ⟨⟨affine_lie_morphism_of_torsion_fixed, den, K⟩, ⟨⟨G, exists_integral_commutator_expansion, op, _, op'⟩, eta_100⟩, exists_unique_adic_variable_lift, base_bound_of_witness⟩ => ?_
  obtain ⟨Δ, -, g, -⟩ := (polynomial_valuation_of_period _ _ _ _ o m M0 lie_word_functional_list is).1 r (3 * n) ⊤
  have K₀ := K Δ fun η k => ((g η).1 k).1
  replace den := den Δ x g rfl base_bound_of_witness
  have top : ∀ η ∈ Δ, bounded_root_transform r (3 * n) ⊤ (o.mat η) := fun η k => ⟨(g η).1 k, fun _ _ => trivial, fun a h => by
    rw [show a = 0 from L.eq_zero_of_ad_eq_zero D.mem (ext_iff_mulVec.2 fun z => by rw [L.ad_mul_vec_eq_neg_swap, L.mem_matrix_centralizer_iff.1 h z trivial, neg_zero, zero_mulVec]), mulVec_zero]⟩
  have out : ∀ {U} {Q : transform_compatible D.n ℚ → Prop}, (∃ α, bounded_root_transform r (3 * n) U α ∧ Q α) → ∃ j α, WeightedPullbackData D D (r ^ j) α ∧ Eqv r (3 * n) α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
      (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ Q α := fun ⟨α, ⟨⟨⟨j, a⟩, b⟩, c, d⟩, e⟩ =>
    ⟨j, α, a, b, c, fun z h => d z (L.mem_matrix_centralizer_iff.2 fun x k => by rw [L.ad_mul_vec_eq_neg_swap, h x k, neg_zero]), e⟩
  have two : ∀ U, root_coroot_compatibility (o.pr x) 𝔱 U → ∀ A, Ari_100 m A → m.SplitInvariantFrame v.V A → ∀ O O', subgroup_domain_condition_1 v o m A O → subgroup_domain_condition_1 v o m A O' → (∃ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U (o.pr x), y ∈ O) →
      (∃ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U (o.pr x), y ∈ O') → ∃ α, bounded_root_transform r (3 * n) U α ∧ trdeg_of_independent_coordinate_polynomials α (o.pr x) ∈ O ∧ trdeg_of_independent_coordinate_polynomials α (o.pr x) ∈ O' := by
    rintro U rk A l e O O' h h' ⟨y, w, a⟩ ⟨y', w', a'⟩
    obtain ⟨-, Δ, -, g⟩ := (polynomial_valuation_of_period _ _ _ _ o m M0 lie_word_functional_list is).1 r (3 * n) U
    have K := K Δ fun η k => ((g η).1 k).1.1
    obtain ⟨z, j, f, b, P, rfl, d, u, k⟩ := exists_finite_valuation_neighborhood exists_integral_commutator_expansion K base_bound_of_witness reindex_sum_matrix h a ((affine_lie_morphism_of_torsion_fixed ⟨U, rk⟩).1 _ w)
    obtain ⟨z', j', f', b', P', rfl, d', u', k'⟩ := exists_finite_valuation_neighborhood exists_integral_commutator_expansion K base_bound_of_witness reindex_sum_matrix h' a' ((affine_lie_morphism_of_torsion_fixed ⟨U, rk⟩).1 _ w')
    obtain ⟨η, s, t, t'⟩ := exists_computable_phase_bound K base_bound_of_witness b b' d d' fun t => by
      have i := (ideal_condition_of_analytic_extension T m _ p G A l.1 l.2.1 e).1
      obtain ⟨_, rfl | rfl, q, -⟩ := (affine_lie_morphism_of_torsion_fixed ⟨U, rk⟩).2 Δ j j' g f (weighted_log_prime_bound bot_le b) f' (weighted_log_prime_bound bot_le b') d d' (fun y I τ c => ⟨i y I τ c f b, i y I τ c f' b'⟩) t
      exacts [u.not_lt (q z P w), u'.not_lt (q z' P' w')]
    exact ⟨_, (g η).1 s, k η s t, k' η s t'⟩
  refine ⟨⟨fun k h h' d d' ⟨y, _, a⟩ ⟨y', _, a'⟩ => out ?_, fun U rk => ⟨fun k h h' d d' a a' => out ?_, (affine_lie_morphism_of_torsion_fixed ⟨U, rk⟩).1⟩⟩,
    fun M cp U u i f f' b b' e a a' => out ?_⟩
  · obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := exists_finite_valuation_neighborhood exists_integral_commutator_expansion K₀ base_bound_of_witness reindex_sum_matrix (op k h d) a (a.imp fun _ => And.left)
    obtain ⟨z', j', f', b', P', rfl, c', u', k'⟩ := exists_finite_valuation_neighborhood exists_integral_commutator_expansion K₀ base_bound_of_witness reindex_sum_matrix (op _ h' d') a' (a'.imp fun _ => And.left)
    obtain ⟨η, s, t, t'⟩ := exists_computable_phase_bound K₀ base_bound_of_witness b b' c c' fun t => by
      have n : ∀ f (b : f ∈ m.B v.V m.Γ) z, m.WittCoordinateLift v.V z → ⟨f, (integral_finset_condition T m _ p G).1.le b⟩ ∈ m.map_aeval_eq_zero_of_ker_le v.V ⊤ → v.V.valuation (T.ev z f) < 1 := fun f b z P s =>
        (parabolic_continuation T m _ p G).1 f (weighted_log_prime_bound bot_le b) (fun w W => (W _).2.2 s) z P
      obtain ⟨_, _, _, _, g_of_lefschetz_and_symmetric_operators⟩ := G.2
      exact (g_of_lefschetz_and_symmetric_operators.linear_dependence_of_minpoly_degree_bound.mem_or_mem (den (⟨f, _⟩ * ⟨f', _⟩) t)).elim (fun s => u.not_lt (n f b z P s)) fun s => u'.not_lt (n f' b' z' P' s)
    exact ⟨_, top η s, period_isogeny_mul d' (k η s t) (k' η s t')⟩
  · obtain ⟨A, i, l, -⟩ := eta_100 1 0 (Nat.coprime_one_left p)
    have w : ∀ O, subgroup_domain_condition_1 v o m m.Γ O → subgroup_domain_condition_1 v o m A O := fun O h x P a => (h x P a).imp fun _ => .imp fun _ => .imp_left (weighted_log_prime_bound l.2.1)
    exact (two U rk A l (exists_unique_adic_variable_lift 1 0 A (Nat.coprime_one_left p) i) _ _ (w _ (op k h d)) (w _ (op k h' d')) a a').imp fun _ t => ⟨t.1, period_isogeny_mul d' t.2.1 t.2.2⟩
  obtain ⟨A, s, l, -⟩ := eta_100 M 0 cp
  have E := exists_unique_adic_variable_lift M 0 A cp s
  have op := (op' M 0 A cp s E).2.2 i
  obtain rfl | rk := u
  · obtain rfl := e rfl
    obtain ⟨y, -, a⟩ := a
    obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := exists_finite_valuation_neighborhood exists_integral_commutator_expansion K₀ base_bound_of_witness reindex_sum_matrix (op _ b) a ⟨i, a.1⟩
    obtain ⟨η, s, t, -⟩ := exists_computable_phase_bound K₀ base_bound_of_witness b b c c fun t => by
      have b := weighted_log_prime_bound bot_le (mul_mem b b)
      have := (parabolic_continuation T m _ p G).1 _ b (((parabolic_continuation T m _ p G).2 Δ x K₀ (weight_le_of_valuation_le lv is g) base_bound_of_witness den).1 _ b t) z P
      simp [u] at this
    exact ⟨_, top η s, (k η s t).1, by rw [map_mul, (k η s t).2, one_mul]⟩
  · exact (two U rk A l E _ _ (op f b) (op f' b') a a').imp fun _ t => ⟨t.1, t.2.1.1, by rw [map_mul, t.2.1.2, t.2.2.2, one_mul]⟩

end finite_scale_index.ValuationLinearAlgebra.MatrixPolynomial_1
