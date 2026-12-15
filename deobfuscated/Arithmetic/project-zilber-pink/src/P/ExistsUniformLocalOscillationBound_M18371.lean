import P.ExistsQuarticDuplicationMatrix_M54376
import P.DenominatorDvdSupportGap_M85627
import P.ScalarEqZeroOfTangentRelation_M58352
import P.ValuationPowMulLe_M74584
import P.ExistsCombinedThetaData_M85176

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
open finite_scale_index PolynomialMethods.K Matrix MvPolynomial Filter Topology polynomial_differential_condition_15.K
open W (differential_anticommutes_with_action aeval_eq_zero_iff_of_prime_relation)
open ArithmeticCoordinates_1 (hom)
variable {D : IsHypersurfacePresentation} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ} {y₀ : complex_coordinate_condition D.n ℝ}
  {η : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {𝒞 : complex_coordinate_condition D.n ℝ → Prop}
open ArithmeticCoordinates_1 (torsion_vanishing_of_degree_bound reindex_sigma_of_admissible differential_height_decomposition hb tensor_action_mul_1)
open polynomial_differentiation_condition_1.J (filtered_section_inf field_tower_polynomial_criterion)
structure IrreducibleChartCriterion : Prop where
  (lv : finite_scale_index.F.CanonicalHeights_1) (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : finite_scale_index.F.continuous_polynomial_condition_36) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) (bounded_aeval_int : absolute_value_hypothesis) (it : RationalBoxApproximation.intermediate_field_valuation_bound_6) (ho : RationalBoxApproximation.analytic_differential_condition_7) (exists_integral_commutator_expansion : polynomial_differential_condition_15.unit_valuation_locus_realization) (ja : polynomial_differential_condition_15.polynomial_boundedness)
  (pr : polynomial_differentiation_condition_1.minor_vanishing_differential_condition) (id : analytic_matrix_data.analytic_differentiability_condition_5) (dg : section_norm_le_const_mul_minor_pow) (li : eventually_constant_of_local_scaling)
variable {F : ℕ → ℕ}
theorem auxiliary_minor_of_differential_height (lie_word_functional_list : 3 ∣ M) (h : RationalBoxApproximation.DifferentialHeightData D M η w) : auxiliary_matrix_minor D w η := ⟨h.1, fun j f a =>
  let ⟨_, p1, p2⟩ := (h.2 j f).1 (orthogonal_decomposition_of_dvd a lie_word_functional_list); (hb p1).imp fun _ c y m => (congrArg norm (p2 y m)).trans_le (c _)⟩
theorem exi_103 (g : GradedFractionGenerators F) {R : ℕ} (z : ContainsSpecialLinear_1 R) : ∃ L : ℕ → ℕ, Monotone L ∧ L 0 = R ∧ (∀ i, L (i + 1) = F (L i)) ∧ (∀ i, ContainsSpecialLinear_1 (L i)) ∧
    (∀ i k, k ≤ 9 → A k (L i) ≤ L (i + 1)) ∧ ∀ i, L i = F^[i] R :=
  ⟨fun i => F^[i] R, fun _ _ h => map_mul_eq_trace_mul g h R, rfl, fun i => Function.iterate_succ_apply' F i R, fun i => le_trans z (map_mul_eq_trace_mul g i.zero_le R),
    fun i _ h => ((stage_bound_mono_1 h _).trans (g.le _)).trans_eq (Function.iterate_succ_apply' F i R).symm, fun _ => rfl⟩
theorem hom_100 {e N K : ℕ} (z : ContainsSpecialLinear_1 Z) (a : e ≤ Z) (b : w ≤ Z) (c : r ≤ Z) (d : N ≤ Z) (k : K ≤ Z) : w * (N.factorial ^ 2 * K) ≤ A 1 Z ∧
    e + 1 + 1 ≤ A 1 Z ∧ (e + 1) * (N * (w * (e + 1) + 1) ^ e + 1) ≤ A 1 Z ∧ w * (e + 1) + 1 ≤ A 1 Z ∧ r ^ (e + 1) ≤ A 1 Z ∧
      (r + r) * (w * N) + (w * K + w * K) ≤ A 1 Z ∧ w * K + (N + r ^ K) ≤ A 1 Z :=
  have : ScaleDominates (det_102 z) e 0 := ⟨a⟩
  have : ScaleDominates (det_102 z) w 0 := ⟨b⟩
  have : ScaleDominates (det_102 z) r 0 := ⟨c⟩
  have : ScaleDominates (det_102 z) N 0 := ⟨d⟩
  have : ScaleDominates (det_102 z) K 0 := ⟨k⟩
  ⟨bound_of_contains_special_linear z _, bound_of_contains_special_linear z _, bound_of_contains_special_linear z _, bound_of_contains_special_linear z _, bound_of_contains_special_linear z _, bound_of_contains_special_linear z _, bound_of_contains_special_linear z _⟩
theorem matrix_condition_of_graded_generators (H : IrreducibleChartCriterion) (nonarchimedean_sum_le_one_mul : iterated_ideal_inverse_bounds_condition (A 20)) (g : GradedFractionGenerators F) : analytic_regularity_3 F := fun D R q hs B b M w r η β m l u v hβ => by
  obtain ⟨L, local_congruence_of_intertwining, analytic_at_of_local_condition, separating_coordinates_smul, definable_vector_combination, la, li⟩ := exi_103 g (le_trans q.sd.1 b)
  have lb : ∀ i, B ≤ L i := fun i => analytic_at_of_local_condition.ge.trans (local_congruence_of_intertwining i.zero_le)
  have sd := fun i => height_growth_bounds_mono q.sd (b.trans (lb i))
  have tez_100 := fun i => (le_of_add_le_left l).trans (lb i)
  have r1 := fun i => (le_of_add_le_right l).trans (lb i)
  have e1 : ∀ i, differential_anticommutes_with_action D ≤ L i := fun i => ((Nat.div_le_self _ _).trans (rank_le_width _)).trans (sd i).2.1.1
  obtain ⟨cd, c⟩ := ex H.exists_integral_commutator_expansion hβ
  obtain ⟨y₀, c₀⟩ : ∃ y, FilteredCoefficientConditions D (L 2) y := by_contra fun n => one_ne_zero (torsion_vanishing_of_degree_bound H.lv g q b m (Nat.zero_le _) (algebraic_const_mem 1)
    (fun y c => absurd ⟨y, by rwa [separating_coordinates_smul, separating_coordinates_smul, analytic_at_of_local_condition]⟩ n) _ (mem_connectedComponentIn D.mem))
  obtain ⟨α, a1, -, galois_valuation_estimate⟩ := nonarchimedean_sum_le_one_mul D _ y₀ (sd 2) c₀
  replace a1 : IteratedIdealBounds (L 5) α := iterated_ideal_bounds_mono a1 (by rw [li 5, li 2]; exact (generated_subring_le g (n := 3) (by omega) _).trans_eq (Function.iterate_add_apply F 3 2 B).symm)
  obtain ⟨δ, h⟩ := exists_congruent_factor c H.ja galois_valuation_estimate.1.1 (fun i k => denominator_dvd_support_gap (a1 i k)) (Nat.factorial_pos _)
  have q0 := mul_pos (Nat.pow_pos (n := 2) (L 5).factorial_pos) (pairing_eq_zero_of_weight_sum_ne_zero (D := D))
  have m1 : Ari_100 (M * _) (L 6) := ⟨mul_pos m.1 q0, m.2.1.mul_right _, (hom_100 (definable_vector_combination 5) (e1 5) (m.2.2.trans (lb 5)) (r1 5) le_rfl
    ((abs_lie_matrix_entry_le (sd 4)).trans (la 4 1 (by omega)))).1.trans (la 5 1 (by omega))⟩
  generalize (L 5).factorial ^ 2 * _ = q₀ at h q0 m1
  obtain ⟨_, r', η', ⟨a, rfl⟩, l', u', v'⟩ := hs _ (b.trans (lb 6)) _ w m1 u.2.1 (tez_100 6)
  rw [← separating_coordinates_smul] at l'
  have a0 : 0 < a := Nat.pos_of_mul_pos_left u'.2.1
  have a7 : a ≤ L 7 := (Nat.le_mul_of_pos_left a u.2.1).trans (le_of_add_le_left l')
  obtain ⟨-, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, -⟩ := hom_100 (definable_vector_combination 8) (e1 8) (tez_100 8) (r1 8) le_rfl le_rfl
  have polynomial_continuity_2 := la 8 1 (by omega)
  have matrix_transform_bound_mono_1 : ∀ k ≤ A 1 (L 9), ∀ f, D.OrthogonalTripotentDecomposition (M * q₀) k f → (∀ y, FilteredCoefficientConditions D (L 11) y → f y = 0) → ∀ y ∈ D.X, f y = 0 := fun k p f a => by
    rw [separating_coordinates_smul, separating_coordinates_smul]
    exact torsion_vanishing_of_degree_bound H.lv g q (b.trans (lb 9)) (arithmetic_family_mono_3 m1 (local_congruence_of_intertwining (by omega))) (p.trans ((la 9 1 (by omega)).trans_eq (separating_coordinates_smul 9))) a
  have im := fun y => scalar_eq_zero_of_tangent_relation (y := y) c H.bounded_aeval_int m.1 m.2.1 u.2
  have d1 := auxiliary_minor_of_differential_height m.2.1 u.2
  have t : ∀ f : complex_coordinate_condition D.n ℝ → Fin r → ℂ, (∀ i, D.OrthogonalTripotentDecomposition (M * q₀) w (f · i)) → auxiliary_matrix_minor D w f → (∀ y, FilteredCoefficientConditions D (L 11) y → EventuallyRingHom (L 13) (f y)) →
      complex_coordinate_families_condition D (is_dependent_over_set (L 15)) 1 η' fun y i => f y i ^ a := fun f x y z => (differential_height_decomposition H.lv H.bounded_aeval_int H.it H.ho (𝒞 := FilteredCoefficientConditions D (L 11)) m1.1 (definable_vector_combination 14)
    ⟨(le_of_add_le_right l').trans (local_congruence_of_intertwining (by omega)), le_trans (by decide) (definable_vector_combination 14), (Fintype.card_fin r).trans_le (r1 14)⟩ u'.2
    (fun i => by rw [mul_one, mul_comm w]; exact orthogonal_decomposition_pow (x i) a) (by rw [mul_one]; exact auxiliary_minor_pow y a0)
    (fun k p => matrix_transform_bound_mono_1 k ((p.trans (by rw [mul_one]; exact Nat.le_add_left _ _)).trans
      (hom_100 (definable_vector_combination 9) (e1 9) (tez_100 9) (r1 9) le_rfl (a7.trans (local_congruence_of_intertwining (by omega)))).2.2.2.2.2.1))
    fun x p => ⟨p.1.1, (v' _ (local_congruence_of_intertwining (by omega)) x p).mono ((separating_coordinates_smul 11).ge.trans (local_congruence_of_intertwining (by omega))),
      (log_power_error_bound (definable_vector_combination 13) (a7.trans (local_congruence_of_intertwining (by omega))) (z x p)).mono (la 13 1 (by omega))⟩).mono fun _ p => is_dependent_over_set_mono p (la 14 4 (by omega))
  obtain ⟨k, com_109, tendsto_diagonal_of_uniform⟩ := mem_and_valuation_lt_one_of_specialization (definable_vector_combination 15) a0 ⟨a7.trans (local_congruence_of_intertwining (by omega)), (le_of_add_le_right l').trans (local_congruence_of_intertwining (by omega))⟩
    (t η (fun i => orthogonal_decomposition_of_dvd (differential_height_coordinate u.2 i) (dvd_mul_right _ _)) d1 fun y p => (v _ (lb 11) y p).mono ((separating_coordinates_smul 11).ge.trans (local_congruence_of_intertwining (by omega))))
    (t (fun y i => δ y ^ w * η (aeval_eq_zero_iff_of_prime_relation α y) i) (fun i => h.exists_valuation_comparison_family M w _ (differential_height_coordinate u.2 i)) (uniform_bound_of_orthogonal_decomposition c H.ja galois_valuation_estimate.1.1 h u.2.1 (fun i => (differential_height_coordinate u.2 i).1.1) im
      fun M j f p a => (H.dg D w _ η d1).2 _ _ j f (field_tower_polynomial_criterion H.lv p) (filtered_section_inf a)) fun y p => tensor_action_mul_1 ((v _ (lb 12) _ ((filtered_coefficients_of_evaluation H.count_le_succ_height_mul_pi H.lie_compatible_arithmetic_action H.polynomial_continuity_condition_holds_1 (sd 11)
        galois_valuation_estimate.1.1 (iterated_ideal_bounds_mono a1 (local_congruence_of_intertwining (by omega))) p).mono (la 11 1 (by omega)))).mono (separating_coordinates_smul 12).ge) (pow_ne_zero w (h.ne.1 y p.1.1).1))
  obtain ⟨I₀, n₀⟩ := im y₀ c₀.1.1
  have h_le_2047 := polynomial_continuity_2.trans (local_congruence_of_intertwining (show 9 ≤ 16 by omega))
  refine (exists_quartic_duplication_matrix (𝒞 := FilteredCoefficientConditions D (L 11)) (Δ := L 8) c H.id H.pr (definable_vector_combination 16) m.1 m.2.1 u.2 h q0 com_109 (c₀.mono (local_congruence_of_intertwining (by omega))) galois_valuation_estimate.2.2.1
    (fun f a => H.li D α f a y₀ c₀.1.1 galois_valuation_estimate) I₀ n₀ rfl rfl ⟨s1.trans h_le_2047, s2.trans h_le_2047, tez_100 16⟩ ⟨r1 16, mul_vec_eq_zero_of_det_ne_zero.trans h_le_2047, determinant_product_equations_of_pos.trans h_le_2047⟩
    (fun k n f x y => separating_coordinates_smul 7 ▸ q.dim _ (b.trans (lb 7)) _ k n f (signed_level_realization_mono (field_tower_polynomial_criterion H.lv m1.1) ((reindex_sigma_of_admissible g (sd 6) m1).trans (separating_coordinates_smul 6).ge)) (fun i => filtered_section_inf (x i)) y)
    (fun k p => matrix_transform_bound_mono_1 k (p.trans (hom_100 (definable_vector_combination 9) (e1 9) (tez_100 9) (r1 9) (s2.trans polynomial_continuity_2) (mul_vec_eq_zero_of_det_ne_zero.trans polynomial_continuity_2)).2.2.2.2.2.1)) fun y p => ⟨p.1.1,
      (tendsto_diagonal_of_uniform y p.1.1 ((v' _ (local_congruence_of_intertwining (by omega)) y p).mono ((separating_coordinates_smul 11).ge.trans (local_congruence_of_intertwining (by omega))))).imp fun _ x =>
        ⟨x.1, fun i => is_dependent_over_set_mono (x.2.1 i) (la 15 3 (by omega)), fun i => is_dependent_over_set_mono (x.2.2 i) (la 15 3 (by omega))⟩⟩).mono fun _ p => is_dependent_over_set_mono p ?_
  exact ((scale_add 2 9 _).ge.trans ((monotone_bound 2 (la 16 9 le_rfl)).trans (la 17 2 (by omega)))).trans ((local_congruence_of_intertwining (show 18 ≤ 99 by omega)).trans_eq (li 99))
theorem polynomial_bound_of_analytic_regularity (bounded_aeval_int : absolute_value_hypothesis) (exists_integral_commutator_expansion : polynomial_differential_condition_15.unit_valuation_locus_realization) (pr : polynomial_differentiation_condition_1.minor_vanishing_differential_condition) (norm_leading_coeff_mul_le : intermediate_valuation_bound_3) (g : GradedFractionGenerators F) (wr : analytic_regularity_3 F) : base_change_compatibility_transfer F := fun D R q hs B b M m lv m0 mul_pair_indexed_matrix_apply => by
  obtain ⟨w, r, η, monodromy_sup, l, u, v⟩ := hs B b M m lv m0 mul_pair_indexed_matrix_apply
  obtain ⟨β, hβ⟩ := (exists_integral_commutator_expansion D).1
  obtain ⟨cd, c⟩ := ex exists_integral_commutator_expansion hβ
  have bind_map_algebra_map := indicator_transform_le_smul g B
  obtain ⟨t, Q, t0, e⟩ := wr D R q hs _ (b.trans bind_map_algebra_map) M w r η β (arithmetic_family_mono_3 lv bind_map_algebra_map) l u (v.mono le_rfl bind_map_algebra_map) hβ
  obtain ⟨n, n1, ι, s, θ, s0, bs, hθ⟩ := exists_normalized_inverse_family norm_leading_coeff_mul_le lv.1 lv.2.1 u.2 (Nat.succ_pos _) (Q := Q) (fun I => ⟨(e I).1, fun s =>
    valuation_pow_mul_le (pr D M w r η β I lv.1 lv.2.1 (differential_height_coordinate u.2) hβ).2.1 (s * t⁻¹) fun y p => by
      rw [show W.exists_auxiliary_polynomial_degree_bound D β _ y ^ w = _ from (e I).2.2 y p, mul_assoc, inv_mul_cancel_left₀ t0]⟩) fun y p =>
    (scalar_eq_zero_of_tangent_relation c bounded_aeval_int lv.1 lv.2.1 u.2 p).imp fun I x => right_ne_zero_of_mul (((e I).2.2 y p).symm.trans_ne (pow_ne_zero w x))
  have z : ContainsSpecialLinear_1 (F B) := le_trans (le_trans q.sd.1 b) bind_map_algebra_map
  have e1 : differential_anticommutes_with_action D ≤ F B := ((Nat.div_le_self _ _).trans (rank_le_width _)).trans (height_growth_bounds_mono q.sd (b.trans bind_map_algebra_map)).2.1.1
  obtain ⟨-, -, -, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, -⟩ := hom_100 z e1 (le_of_add_le_left l) (le_of_add_le_right l) le_rfl le_rfl
  have a1 := AdjointGeneratingTriple.le_expanded_bound_of_level_le 1 (F B)
  have nn : ∀ x, F^[102] x ≤ mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F) x := fun x => (map_mul_eq_trace_mul g (by norm_num) x).trans_eq (congrFun (iterate_shift_le_ack F 2) x).symm
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at n1
  refine ⟨_, n, θ, monodromy_sup.mul_right _, ((Nat.add_le_add_left n1 _).trans (hom_100 (le_trans z a1) (e1.trans a1) ((le_of_add_le_left l).trans a1)
    ((le_of_add_le_right l).trans a1) determinant_product_equations_of_pos mul_vec_eq_zero_of_det_ne_zero).2.2.2.2.2.2).trans (((scale_add 1 1 _).trans_le ((stage_bound_mono_1 (by omega) _).trans (g.le _))).trans
      ((map_mul_eq_trace_mul g (j := 2) (by omega) B).trans (nn B))), bs, fun B' b' y p => ⟨bs.1.1.elim fun _ x => x.1.model.ne y p.1.1, ?_⟩⟩
  obtain ⟨L, local_congruence_of_intertwining, -, separating_coordinates_smul, definable_vector_combination, la, li⟩ := exi_103 g (le_trans (le_trans q.sd.1 b) b')
  obtain ⟨-, σ, h_loc_2974, σ1⟩ := v B' b' y p
  have shifted_commutator_sandwich_eq_zero : F B ≤ L 1 := (g.mono b').trans_eq (li 1).symm
  have derivation_coordinate_eq_sum := (mul_vec_eq_zero_of_det_ne_zero.trans ((monotone_bound 1 shifted_commutator_sandwich_eq_zero).trans (la 1 1 (by omega)))).trans (local_congruence_of_intertwining (show 2 ≤ 100 by omega))
  have r1 := fun i (x : 1 ≤ i) => (Fintype.card_fin r).trans_le (((le_of_add_le_right l).trans shifted_commutator_sandwich_eq_zero).trans (local_congruence_of_intertwining x))
  have : ∀ a : _ ⊕ (Fin (w * (differential_anticommutes_with_action D + 1) + 1) → Fin r), (a.elim Q fun I => ∏ l, X (I l)).IsHomogeneous (w * (differential_anticommutes_with_action D + 1) + 1) ∧
      ZeroFreePolydisc (L 101) (a.elim Q fun I => ∏ l, X (I l)) := Sum.rec (fun I => ⟨(e I).1, (e I).1.totalDegree_le.trans (derivation_coordinate_eq_sum.trans (local_congruence_of_intertwining (by omega))),
    fun μ => is_dependent_over_set_mono ((e I).2.1 μ) (((monotone_iterate_of_graded_generators g 100 b').trans_eq (li 100).symm).trans (local_congruence_of_intertwining (by omega)))⟩) fun I => ⟨homogeneous_prod_vars I, AckermannBounds_1.closed_projective_embedding_mono
        (AckermannBounds_1.polynomial_bounds_prod (r1 100 (by omega)) (by simpa using derivation_coordinate_eq_sum) fun l _ => AckermannBounds_1.zero_free_polydisc_variable (le_trans (by decide) (definable_vector_combination 100)) _)
          ((((det_102 (definable_vector_combination 100)).optional_place_transition 0 8).trans (special_linear_bound_aux _ 1)).trans (la 100 1 (by omega)))⟩
  refine ⟨σ ^ (w * (differential_anticommutes_with_action D + 1) + 1) * s⁻¹, mul_ne_zero (pow_ne_zero _ h_loc_2974) (inv_ne_zero s0), fun i => ?_⟩
  rw [hθ, mul_assoc, inv_mul_cancel_left₀ s0, ← hom (this _).1]
  exact is_dependent_over_set_mono (dependent_eval (definable_vector_combination 101) (r1 101 (by omega)) (this _).2 fun i => is_dependent_over_set_mono (σ1 i) ((li 1).ge.trans (local_congruence_of_intertwining (by omega))))
    (((la 101 1 (by omega)).trans_eq (li 102)).trans (nn B'))
end PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
