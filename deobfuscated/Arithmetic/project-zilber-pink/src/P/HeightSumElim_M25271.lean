import P.NormKroneckerEqMul_M29369
import P.ArithmeticFamilyOfBase_M12598
import P.ReindexSigmaOfAdmissible_M07028
import P.FieldHeightConstantLeSum_M42450

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.PolynomialMatrixSubspaces
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation ArithmeticMatrix.ConjugateIntegralOrder
open SiegelGeometry (HomogeneousEliminationData WittCoordinateLift)
open SiegelGeometry.F (FilteredMatrixExpansion exists_valuation_comparison_family theta_locus_at)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 definable_coordinate_bounds ht field_height_constant matrix_subspace_map_condition DifferentialHeightData TorusCoordinateRealization bounded_lift_relation bounded_period_condition Gal_100 RationalAndLocalMatrixData preserves_tagged_data dou_100 coordinate_estimate_eq homogeneous_of_coordinate_eq coordinate_estimates_map ht_nonneg_of_number_field height_eq_of_complex_coordinates_eq adjugate_entry_mem number_field_sup_adjoin_range)
open differentiable_function_integral_estimate (ConjugateIntegralOrder FiniteMatrixPresentation EquivariantFiltrationFamily)
open differentiable_function_integral_estimate.P (transfer_derivation_bounds conjugate_integral_order_spec conjugate_order_of_bounded_features finite_feature_double block_entry_formulas)
open PolynomialMatrix_4 (E Le valuation_comparison_of_relations)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MvPolynomial hiding funext
open PolynomialMethods (is_dependent_over_set GradedFractionGenerators mem_succ_of_bounded_iteration)

theorem exists_reindexed_finite_matrix_presentation {μ κ κ' : Type} [Fintype μ] [Fintype κ] [Fintype κ'] {m R : ℕ} {𝒢 : Set (MvPolynomial (μ ⊕ κ × κ') ℤ)} (h : FiniteMatrixPresentation R 𝒢)
    (c : κ') (e : μ ⊕ κ' × κ' ≃ Fin m) : ∃ 𝒢' : Set (MvPolynomial (Fin m ⊕ κ) ℤ), FiniteMatrixPresentation (2 * R) 𝒢' ∧
      ∀ (a : μ → ℂ) (x : κ → ℂ) (y : κ' → ℂ), y c ≠ 0 → ((∀ G ∈ 𝒢', aeval (Sum.elim (Sum.elim a (definable_coordinate_bounds y) ∘ e.symm) x) G = 0) ↔
        ∀ G ∈ 𝒢, aeval (Sum.elim a fun i => x i.1 * y i.2) G = 0) := by
  let s : μ ⊕ κ × κ' → MvPolynomial (Fin m ⊕ κ) ℤ :=
    Sum.elim (fun i => .X (.inl (e (.inl i)))) fun i => .X (.inr i.1) * .X (.inl (e (.inr (i.2, c))))
  refine ⟨bind₁ s '' 𝒢, ?_, fun a x y n => Set.forall_mem_image.trans (forall₂_congr fun G m => ?_)⟩
  · rintro _ ⟨G, m, rfl⟩
    obtain ⟨p, k, q⟩ := h G m
    refine ⟨fun t ρ u v => ?_, k, ?_⟩
    · rw [aeval_bind₁, pow_mul ρ]
      refine (p _ (ρ ^ 2) (one_le_pow₀ u) ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by positivity))
      rintro (i | i)
      · exact (congrArg _ (aeval_X _ _)).trans_le ((v _).trans (le_self_pow₀ u two_ne_zero))
      · rw [show s (.inr i) = .X _ * .X _ from rfl, map_mul, aeval_X, aeval_X, norm_mul, sq]
        exact mul_le_mul (v _) (v _) (norm_nonneg _) (zero_le_one.trans u)
    · rw [← aeval_eq_bind₁, aeval_def, eval₂_eq']
      refine IsWeightedHomogeneous.sum _ _ _ fun d w => ?_
      rw [← q (mem_support_iff.1 w), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← zero_add (∑ _, _)]
      refine (isWeightedHomogeneous_C _ _).mul (IsWeightedHomogeneous.prod _ _ _ fun i _ => IsWeightedHomogeneous.pow ?_ (d i))
      rcases i with i | i
      exacts [isWeightedHomogeneous_X ℤ _ _, (isWeightedHomogeneous_X ℤ _ (Sum.inr i.1)).mul (isWeightedHomogeneous_X ℤ _ (Sum.inl _))]
  · obtain ⟨-, k, q⟩ := h G m
    rw [aeval_bind₁, ← differentiable_function_integral_estimate.P.weighted_homogeneous_eval_proportional a q ⟨(y c)⁻¹, inv_ne_zero n, rfl⟩]
    refine iff_of_eq (congrArg (fun z => aeval z G = 0) (funext ?_))
    rintro (i | i) <;> simp [s, definable_coordinate_bounds, div_eq_inv_mul, mul_left_comm]

theorem height_sum_elim {μ κ : Type} [Fintype μ] [Fintype κ] {m : ℕ} (e : μ ⊕ κ ≃ Fin m) {k : Equ_100} [NumberField k] (a : μ → k) (b : κ → k) :
    ht (Sum.elim a b ∘ e.symm) = ht a + ht b := by
  rw [ht, ht, ht, ← add_div, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [Function.comp_apply, e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

theorem simultaneous_growth_bounds {c R r : ℕ} (b : PolynomialMatrix_4.ContainsSpecialLinear_1 c) (h1 : R ≤ c) (h2 : r ≤ c) : 8 * R ^ 2 ≤ E 1 c ∧ 2 * (c + 1) ≤ E 1 c ∧ 2 * R ≤ E 1 c ∧
    R + r * r ≤ E 1 c ∧ R + R * r * (R * r) ≤ E 1 c ∧ c.factorial ≤ E 1 c := by
  have h5 := le_refl c
  refine ⟨valuation_comparison_of_relations b ?_, valuation_comparison_of_relations b ?_, valuation_comparison_of_relations b ?_, valuation_comparison_of_relations b ?_, valuation_comparison_of_relations b ?_, (Nat.factorial_le_pow c).trans (valuation_comparison_of_relations b ?_)⟩ <;>
  repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (apply Le.bounded_projection_nat_cast; decide) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow

attribute [local irreducible] PolynomialMatrix_4.E in
theorem galois_growth_of_fiber_hypotheses (a : EmbeddingWeightHypotheses) (y : FiberAnalyticHypotheses) (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) (l1 : analytic_regularity_hypothesis_3) (fl : PolynomialMethods.K.power_series_valuation_hypothesis) (exists_prime_support_log_norm_le : polynomial_orbit_condition_1) (go : is_admissible_matrix.arithmetic_level_condition 8) (al : AlgebraicPolynomials.arithmetic_polynomial_degree_condition_2 8)
    (h_arg_13969 : AlgebraicPolynomials.indexed_regular_condition 8) (li : is_admissible_matrix.galois_equivariant_correspondence_growth.algebraic_coordinate_data_card_bound) (hb : differentiable_function_integral_estimate.differential_data_point_height_bound) (inv_product_pos_and_le_inv_mul_pow : differentiable_function_integral_estimate.square_corner_number_field_condition) {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (transfer_invariant_valuation_predicate : GradedFractionGenerators F) (nm : PolynomialMethods.ExplicitInequalities_1 F S)
    (mk : field_automorphism_action_lift F S) (exists_period_growth_index : number_field_valuation_comparison_1 F S) (finite_set_condition_of_polynomial : number_field_degree_condition F S) (level_product_equiv : square_corner_number_field_condition F S) (valuation_condition_of_embedding_weights : number_field_matrix_condition_6 F S) (embedding_weight_criterion : scale_dominates_or_differential_height_bound F S) : number_field_height_condition_12 (mem_succ_of_bounded_iteration F) S := by
  intro g M lv i f R exists_common_period_mod_ideal μ hμ 𝒢 pr α d H t p hp A1 A2 off_diagonal_entry_eq_zero
  have lie_word_functional_list := coordinate_algebra_analytic_independence.arithmetic_family_of_base lv
  have base_le_threshold : differentiable_function_integral_estimate.Ari_100 7 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨c₀, 𝒯, hg⟩ := go g M lv
  obtain ⟨f', z'⟩ := coordinate_algebra_analytic_independence.exists_quasiperiodic_lift transfer_invariant_valuation_predicate nm a y exists_alg_equiv_of_fixed_values l1 fl go al lv f
  replace z' := z' R exists_common_period_mod_ideal
  have h_loc_15100 := exists_common_period_mod_ideal.2.1.1
  have conjugate_orbit_condition : M ≤ R := (PolynomialMatrix_4.le_expansion 95 M).trans exists_common_period_mod_ideal.1.1.1
  have theta_matrix_compatibility : PolynomialMethods.Ari_100 M R := ⟨lv.1, lie_word_functional_list, conjugate_orbit_condition⟩
  have period_coordinate_list : PolynomialMethods.Ari_100 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) h_loc_15100⟩
  have up := fun (m n : ℕ) (h : m ≤ n) => iterate_le_iterate_of_le_1 transfer_invariant_valuation_predicate h R
  have definable_vector_combination : ∀ n, PolynomialMethods.ContainsSpecialLinear_1 (F^[n] R) := fun n => h_loc_15100.trans (up 0 n n.zero_le)
  have rc := (nm.nm _ M R exists_common_period_mod_ideal.2.1 theta_matrix_compatibility).r
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le⟩ := simultaneous_growth_bounds (definable_vector_combination 1) (up 0 1 zero_le_one) rc
  have E2 : E 1 (F^[1] R) ≤ F^[2] R := special_linear_of_iterate transfer_invariant_valuation_predicate (definable_vector_combination 1) le_rfl
  replace shifted_commutator_sandwich_eq_zero := shifted_commutator_sandwich_eq_zero.trans E2
  replace mul_106 := mul_106.trans E2
  replace ad_mul_vec_eq_inclusion_mul_ad_mul_projection := ad_mul_vec_eq_inclusion_mul_ad_mul_projection.trans E2
  replace scaled_product_le_scaled_sq := scaled_product_le_scaled_sq.trans E2
  replace connected_invariant_open_comparison := (connected_invariant_open_comparison.trans E2).trans (up 2 5 (by norm_num))
  replace card_orthogonal_set_le := (card_orthogonal_set_le.trans E2).trans (up 2 5 (by norm_num))
  obtain ⟨ρ, h_arg_14268, h_arg_14754, -⟩ := exists_prime_support_log_norm_le _ (definable_vector_combination 2)
  have h_le_285 : PolynomialMethods.A 20 (F^[2] R) ≤ F^[5] R := (stage_bound_mono_1 (show 20 ≤ 9 * 3 by norm_num) _).trans (iterate_mono_3 transfer_invariant_valuation_predicate 3 _)
  obtain ⟨c1, block_matrix_complexity_bound, inv_product_pos_and_le_inv_mul_pow⟩ := inv_product_pos_and_le_inv_mul_pow g M lv i.r R exists_common_period_mod_ideal.1.1
  have h_loc_12748 := representation_bound_mono_1 exists_common_period_mod_ideal (up 0 2 zero_le_two)
  have cut := differentiable_function_integral_estimate.P.filtration_family_bound f.map_aeval_eq_zero_of_ker_le.X f.map_aeval_eq_zero_of_ker_le.θ pr (up 0 2 zero_le_two) (a := α) (K := ⊤) fun _ => trivial
  have bs := ((S.C i.B.D).base M lv.1 lie_word_functional_list).1
  have nb : NumberField (⊥ : Equ_100) := NumberField.of_module_finite ℚ _
  have J : PolynomialMatrixComplexityBounds i.𝒟 (S.C i.B.D) (S.C i.B.E) (F^[5] R) (F R) c1 (F R).factorial α ρ (EquivariantFiltrationFamily f.map_aeval_eq_zero_of_ker_le.X f.map_aeval_eq_zero_of_ker_le.θ 𝒢 α) := by
    refine ⟨definable_vector_combination 5, ⟨block_matrix_complexity_bound.trans (special_linear_of_iterate (m := 0) transfer_invariant_valuation_predicate h_loc_15100 le_rfl), up 1 5 (by norm_num), (Real.log_le_self (Nat.cast_nonneg _)).trans
      (Nat.cast_le.2 card_orthogonal_set_le), Nat.factorial_pos _, fun j => (exists_common_period_mod_ideal.1.2.2.1 j).trans (up 0 5 (by norm_num)), le_trans ?_ connected_invariant_open_comparison⟩, ?_, ?_,
      fun q u => ⟨u.1, f.model.ne q u.1⟩, fun σ s s' q q' c m n => ?_, fun q u => ?_,
      fun A u R' v w T T' k _ z z' => inv_product_pos_and_le_inv_mul_pow A u R' ((up 0 5 (by norm_num)).trans v) w _ T T' k z z' i.𝒟.symm,
      level_product_equiv _ R exists_common_period_mod_ideal.2.1, embedding_weight_criterion _ R exists_common_period_mod_ideal.2.2.2.1, valuation_condition_of_embedding_weights _ R exists_common_period_mod_ideal.2.1, exists_period_growth_index _ M R exists_common_period_mod_ideal.2.1 theta_matrix_compatibility, fun s u k N T exists_symplectic_action_with_shift v w o => ?_,
      fun x u n k k₁ _ _ α' ω e1 e2 z t t0 v1 v2 v3 le_mul_pow_succ_of_div_le integer_height_one_prime => ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_right ((S.C i.B.D).r M) exists_common_period_mod_ideal.1.2.1
      exact add_le_add hμ (Nat.mul_le_mul this this)
    · obtain ⟨k₀, _, _, m0⟩ := (conjugate_integral_order_spec a.h0 h_arg_14268).1
      have := number_field_sup_adjoin_range ⊥ fun j => SiegelGeometry.ArithmeticMatrixTheory.is_algebraic_of_mem_1 k₀ (m0 j)
      have m := adjugate_entry_mem ⊥ (fun _ : Unit => ρ) ()
      have le : ∀ k : Equ_100, ρ ∈ k → ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range fun _ : Unit => ρ) ≤ k := fun k u =>
        sup_le bot_le (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun _ => u))
      have w := fun x (u : is_dependent_over_set (F^[2] R) x) => mem_adjoin_of_fixed a.G _ fun σ s => h_arg_14754 σ (s _ m) x u
      have tez_100 := fun x (u : is_dependent_over_set (F R) x) => dependent_mono_1 u (up 1 2 one_le_two)
      refine ⟨_, le, fun σ s => le (((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField
        fun q => SubfieldClass.ratCast_mem _ q) s, lv.1, lie_word_functional_list, hg.exists_independent_descent, w _ ?_, w _ (tez_100 _ (nm.nm _ 3 R exists_common_period_mod_ideal.2.1 period_coordinate_list).ζ),
        w _ (tez_100 _ (nm.nm _ M R exists_common_period_mod_ideal.2.1 theta_matrix_compatibility).ζ), w _ (tez_100 _ (nm.nm _ 3 R exists_common_period_mod_ideal.2.2.2.1 period_coordinate_list).ζ),
        fun σ s => mk g M lv i f R exists_common_period_mod_ideal σ fun x u => h_arg_14754 σ (s _ m) x (tez_100 x u)⟩
      have := dependent_exp_reciprocal (n := 8 * M ^ 2) (by have := lv.1; positivity)
      rw [show SiegelGeometry.ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = dou_100 M by rw [dou_100]; push_cast; rfl] at this
      exact dependent_mono_1 this ((Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left conjugate_orbit_condition 2)).trans shifted_commutator_sandwich_eq_zero)
    · obtain ⟨k, n, x, evr_100, blm_100, def_100⟩ := h_arg_14268
      exact ⟨k, n, x, evr_100.trans h_le_285, blm_100, def_100.trans (Nat.cast_le.2 h_le_285)⟩
    · obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := ((a.G.f.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ f'.model f'.spec).2.2 σ (h_arg_14754 σ s _ z')).2 q q' c
      obtain ⟨tensor_valuation_bound, coordinate_ratio_bound⟩ := (deriv_eq_sub_base_value ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
        ((differentiable_function_integral_estimate.P.filtration_family_bound _ _ pr le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s').ofl_100 subset_rfl)
      exact ⟨tensor_valuation_bound.1 m, derivation_coordinate_eq_sum, fun k => n (coordinate_ratio_bound k)⟩
    · obtain ⟨T, t1, t2, matrix_submodule_bound_combined⟩ := li g M (lv.mono (by norm_num) le_rfl) _ _ _ R exists_common_period_mod_ideal.1 q u
      exact ⟨T, t1, t2, fun k _ v w => (matrix_submodule_bound_combined k v w).imp_right fun o => o.trans ((special_linear_of_iterate (m := 0) transfer_invariant_valuation_predicate h_loc_15100 le_rfl).trans (up 1 5 (by norm_num)))⟩
    · refine (finite_set_condition_of_polynomial g M base_le_threshold i f _ h_loc_12748).2 _ _ (by omega) mul_106 cut s u k N T exists_symplectic_action_with_shift v w (lt_of_le_of_lt ?_ o)
      rw [one_div]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (up 3 5 (by norm_num))) (by positivity)
    · obtain ⟨c, hc⟩ := Function.ne_iff.1 (bs.model.ne _ u.1.2)
      let e := Fintype.equivFin (Fin μ ⊕ Fin ((S.C i.B.D).r M) × Fin ((S.C i.B.D).r M))
      obtain ⟨𝒢', g1, g2⟩ := exists_reindexed_finite_matrix_presentation pr c e
      have spe_100 : (EquivariantFiltrationFamily (is_admissible_matrix.theta_coordinate_value_pow_four_transform g i.r) i.𝒟.θ 𝒢' fun j => ((Sum.elim α' ω ∘ e.symm) j : ℂ)) = {T | (T, x.2) ∈ EquivariantFiltrationFamily f.map_aeval_eq_zero_of_ker_le.X f.map_aeval_eq_zero_of_ker_le.θ 𝒢 α} := by
        rw [show (fun j => ((Sum.elim α' ω ∘ e.symm) j : ℂ)) = Sum.elim α (definable_coordinate_bounds ((S.C i.B.D).θ M x.2)) ∘ e.symm from funext fun j => by
          rw [Function.comp_apply, Function.comp_apply]
          rcases e.symm j with o | o
          exacts [e1 o, e2 o]]
        exact Set.ext fun T => and_congr (and_iff_left u.1.2).symm (g2 _ _ _ hc)
      have := hb g M base_le_threshold _ _ _ _ h_loc_12748.1 _ (by
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact (add_le_add hμ le_rfl).trans scaled_product_le_scaled_sq) 𝒢'
        (fun G o => ⟨differentiable_function_integral_estimate.P.closed_embedding_of_bounds_le (g1 G o).1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection ad_mul_vec_eq_inclusion_mul_ad_mul_projection, (g1 G o).2⟩) k k₁ _ x.1 (spe_100.ge u) z t v1 v2 v3 le_mul_pow_succ_of_div_le
        (spe_100 ▸ h_arg_13969 g M lv _ _ _ lie_word_functional_list _ _ _ _ bs _ (cut.ofl_100 (Set.subset_univ _)) x u n) integer_height_one_prime
      rw [height_sum_elim] at this
      have := field_height_constant_nonneg k
      have := ht_nonneg_of_number_field α'
      have := ht_nonneg_of_number_field ω
      exact le_trans ‹ht z ≤ _› (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((special_linear_of_iterate transfer_invariant_valuation_predicate (definable_vector_combination 2) le_rfl).trans (up 3 5 (by norm_num))))
        (by positivity))
  have has_maximal_galois_displacement : E 1 (F^[5] R) ≤ F^[6] R := special_linear_of_iterate transfer_invariant_valuation_predicate (definable_vector_combination 5) le_rfl
  have weighted_value_condition : ∀ k ≤ 999, E k (E 1 (F^[5] R)) ≤ mem_succ_of_bounded_iteration F R := fun k o => (special_linear_of_iterate transfer_invariant_valuation_predicate (PolynomialMatrix_4.ContainsSpecialLinear_1.E (definable_vector_combination 5) 1) has_maximal_galois_displacement o).trans (up 7 99 (by norm_num))
  refine (exists_quartic_duplication_matrix a J hp A1 A2 off_diagonal_entry_eq_zero).imp (fun ⟨k, n, x, evr_100, blm_100, def_100⟩ => ⟨k, n, x, evr_100, blm_100, def_100.trans (pow_le_pow_right₀ ?_ (weighted_value_condition 1 (by norm_num)))⟩)
    fun ⟨σ, p', s, c, u⟩ => ⟨σ, p', s, c, u.imp (fun ⟨𝔫, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ => ⟨𝔫, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, is_admissible_matrix.homogeneous_bound_prod_pow eight_mul_sq_le_add_three_cube (weighted_value_condition 170 (by norm_num))⟩)
      fun ⟨U, Y, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ => ⟨U, Y, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube.trans (Nat.cast_le.2 (has_maximal_galois_displacement.trans (up 6 99 (by norm_num))))⟩⟩
  linarith [(conjugate_integral_order_spec a.h0 A1).2.2, Nat.cast_nonneg (α := ℝ) d]
end ArithmeticAlgebra.PolynomialMatrixSubspaces
