module
public import P.ExistsChartForParameterFiber_M29482

@[expose] public section

open Corollaries_1 UpperHalfPlane Matrix Real Filter Topology Polynomial Asymptotics
open scoped MatrixGroups Classical

namespace PrimeValuations.A
noncomputable section

theorem adjoint_compatibility_of_pos_def {p : ℕ} [Fact p.Prime] (M : residue_ring_mod_nat p) (h : ∀ a, a ≠ 0 → M *ᵥ a = a ∨ M *ᵥ a = -a) : M = 1 ∨ M = -1 := by
  have a := h ![1, 0] (by simp)
  have b := h ![0, 1] (by simp)
  have c := h ![1, 1] (by simp)
  simp only [← Matrix.ext_iff, funext_iff, Fin.forall_fin_two, mulVec, dotProduct, Fin.sum_univ_two] at a b c ⊢
  simp at a b c ⊢
  grind

theorem exists_column_choice_for_det_product : Loc := by
  intro O p A _ f _ abv_100 hf P s m δ μ ρ height_condition_finitely_generated_subfield Ps cm inj hs lim
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  obtain ⟨ite_101, ite_102, -⟩ := inverses_mem_of_product_inverse abv_100
  have galois_valuation_estimate : ∀ Q ∈ insert P s, SquareCornerBounds O p Q P := Finset.forall_mem_insert .. |>.2
    ⟨⟨by simp, by simp, by simp⟩, fun Q q => (hs Q q).1⟩
  have le_mul_pow_succ_of_div_le : ∀ Q ∈ insert P s, Q.c₄ ∈ O := fun Q q => com_124 height_condition_finitely_generated_subfield (galois_valuation_estimate Q q).1
  have v6 : ∀ Q ∈ insert P s, Q.c₆ ∈ O := fun Q q => eval_mem_valuation_ring (θ := 0) c_six_mem_bounded_product_ring (le_mul_pow_succ_of_div_le Q q) (zero_mem _)
  have PT := Finset.mem_insert_self P s
  obtain ⟨u, u0, hu⟩ := tangent_finrank_eq_trdeg_of_adjoin_eq_top (O := O) (κ := {a : Fin 2 → ZMod p // a ≠ 0})
    (ι := {e : (Fin 2 → ZMod p) → Fin 2 → ZMod p // (∀ a, a ≠ 0 → e a ≠ 0) ∧ ∃ a, a ≠ 0 ∧ e a ≠ a ∧ e a ≠ -a})
    (fun e a => P.x p (e.1 a) - P.x p a) (fun e a => sub_mem (torsion_x_mem_valuation_subring abv_100 height_condition_finitely_generated_subfield (e.2.1 a a.2)) (torsion_x_mem_valuation_subring abv_100 height_condition_finitely_generated_subfield a.2))
    fun e => let ⟨a, h, k⟩ := e.2.2; ⟨⟨a, h⟩, coordinate_difference_not_nonunit abv_100 height_condition_finitely_generated_subfield (e.2.1 a h) h k.1 k.2⟩
  let Φ : SL(2, ℤ) → (DifferentialGeneratingSystem → ℂ) × (DifferentialGeneratingSystem → ℂ) := fun g => (fun R => ∑ a, u a * R.x p (modular_vector_action g a.1), fun R => f (g • R.τ))
  have hΦ : ∀ g g', modular_vector_action (N := p) g = modular_vector_action g' → Φ g = Φ g' := fun g g' e => by
    refine Prod.ext (by simp only [Φ, e]) (funext fun R => ?_)
    have := (hf (g' * g⁻¹)⁻¹).1 (Matrix.ext_iff_mulVec.2 fun a => by
      rw [one_mulVec]
      exact (modular_vector_action_mul g' g⁻¹ a).trans (by rw [← e, ← modular_vector_action_mul, mul_inv_cancel, modular_vector_action_one])) (g' • R.τ)
    simpa [smul_smul, Φ] using this
  have ac : ∀ g k, (Φ g).map (· ∘ arithmeticAction_1 k) (· ∘ arithmeticAction_1 k) = Φ (g * k) := fun g k =>
    Prod.ext (funext fun R => by simp only [Φ, Prod.map, Function.comp, arithmetic_action_torsion_coordinate, modular_vector_action_mul])
      (funext fun R => congrArg f (smul_smul g k R.τ))
  obtain ⟨S, s1, s2⟩ := theta_bound_of_reduced_periods Φ hΦ (fun k x => x.map (· ∘ arithmeticAction_1 k) (· ∘ arithmeticAction_1 k)) ac
  have neg : Φ (-1) = Φ 1 := by
    have : arithmeticAction_1 (-1) = id := funext fun R => by
      cases R
      simp only [arithmeticAction_1, ModularGroup.SL_neg_smul, one_smul]
      simp [IterateUpperBound.automorphy_factor]
    simpa [this] using (ac 1 (-1)).symm
  have hom : ∀ g, Hom O p 1 (Φ g).1 := fun g => by
    convert Hom.pol_100 (s := Finset.univ) fun a _ =>
      Hom.mul (k := 0) ⟨_, constant_mem_graded_action (u0 a), (mul_one _).symm⟩ (torsion_coordinate_hom abv_100 (modular_vector_action_ne_zero g a.2)) using 1
    funext R; simp [Φ]
  obtain ⟨⟨n, R, r1, r2⟩, pr⟩ := arithmetic_action_orbit_bound (O := O) (N := p) s2 Prod.fst
    (fun x h => let ⟨g, e⟩ := (s1 x).1 h; e ▸ hom g) (fun _ _ _ => rfl) ((s1 _).2 ⟨1, rfl⟩)
  obtain ⟨F, f1, f2⟩ := pr Prod.snd (fun x h => by
    obtain ⟨g, rfl⟩ := (s1 x).1 h
    obtain ⟨β, a, b⟩ := (hf g).2
    exact fourier_series_mem_graded_action b a) fun _ _ _ => rfl
  obtain ⟨D, d1, d2⟩ := pr (fun _ => 1) (fun _ _ => one_mem _) fun _ _ _ => rfl
  have level_coordinate_comparison : ∀ Q ∈ insert P s, ∀ g, (Φ g).1 Q ∈ O := fun Q q g =>
    sum_mem fun a _ => mul_mem (u0 a) (torsion_x_mem_valuation_subring abv_100 (le_mul_pow_succ_of_div_le Q q) (modular_vector_action_ne_zero g a.2))
  have un : ∀ Q ∈ insert P s, ∏ x ∈ S.erase (Φ 1), (-(Φ 1).1 P + x.1 Q) ∉ O.nonunits := fun Q q => by
    refine Finset.prod_induction _ (· ∉ O.nonunits) (fun _ _ => lattice_span_locus_mono) le_of_index_le fun x h => ?_
    obtain ⟨ne, h⟩ := Finset.mem_erase.1 h
    obtain ⟨g, rfl⟩ := (s1 x).1 h
    refine unit_of_sub_mem_nonunits (hu ⟨modular_vector_action g, fun a => modular_vector_action_ne_zero g, not_not.1 fun k => ne ?_⟩) ?_
    · rcases adjoint_compatibility_of_pos_def (dist_le_of_rare_residue_error p (g⁻¹).1) fun a h => not_not.1 fun e => k ⟨a, h, not_or.1 e⟩ with e | e
      · exact hΦ _ _ (funext fun a => by rw [modular_vector_action_one, modular_vector_action, e, one_mulVec])
      · refine (hΦ _ _ (funext fun a => ?_)).trans neg
        rw [modular_vector_action, modular_vector_action, e]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [dist_le_of_rare_residue_error]
    · convert sum_mem fun a (_ : a ∈ Finset.univ) => sum_sq_norm_inner_matrix_mul_vec_eq (u0 a) ((galois_valuation_estimate Q q).2.2 _ (modular_vector_action_ne_zero g a.2)) using 1
      simp only [Φ, modular_vector_action_one, mul_sub, Finset.sum_sub_distrib]; ring
  have matrix_reduction_of_auxiliary_bounds := fun F h Q => tendsto_bounded_product_chart (F := F) (hom 1) h Q
  have filtered_prime_power_condition := fun Q q => level_coordinate_comparison Q q 1
  have specialize_bivariate_coeffs_2 : ∀ R, PairedRepresentationBounds R → F R = f R.τ * D R := fun R r => by rw [f2 R r, d2 R r]; simp [Φ]
  have g_of_lefschetz_and_symmetric_operators := fun Q q => product_unit_factor_mem (cm Q q)
  have IsTraceDualFrame : D P ∉ O.nonunits := by rw [d2 P (g_of_lefschetz_and_symmetric_operators P PT), Pi.one_apply, one_mul]; exact un P PT
  set θ := (Φ 1).1
  let scaled_product_le_scaled_sq : DifferentialGeneratingSystem → DifferentialGeneratingSystem → ℂ := fun Q => DifferentialGeneratingSystem.c₄ ^ 2 + DifferentialGeneratingSystem.c₄ * (fun _ => Q.c₄) + fun _ => Q.c₄ ^ 2
  let card_orthogonal_set_le : DifferentialGeneratingSystem → DifferentialGeneratingSystem → ℂ := fun Q => DifferentialGeneratingSystem.c₆ + fun _ => Q.c₆
  have number_field_polynomial_data_2 : ∀ Q ∈ insert P s, scaled_product_le_scaled_sq Q ∈ BoundedProductRing O θ := fun Q q =>
    add_mem (add_mem (pow_mem c_four_mem_bounded_product_ring 2) (mul_mem c_four_mem_bounded_product_ring (const_mem_bounded_product_ring (le_mul_pow_succ_of_div_le Q q)))) (const_mem_bounded_product_ring (pow_mem (le_mul_pow_succ_of_div_le Q q) 2))
  have linear_independence_eq : ∀ Q ∈ insert P s, card_orthogonal_set_le Q ∈ BoundedProductRing O θ := fun Q q => add_mem c_six_mem_bounded_product_ring (const_mem_bounded_product_ring (v6 Q q))
  have finite_prime_condition_of_max_valuation_diff : ∀ Q R : DifferentialGeneratingSystem, modular_discriminant R.τ - modular_discriminant Q.τ = (R.c₄ - Q.c₄) * scaled_product_le_scaled_sq Q R := fun Q R => by simp [combine_residue_coordinates_with_add_hom, scaled_product_le_scaled_sq]; ring
  have eval_zero_combination_eq_sq : ∀ Q R : DifferentialGeneratingSystem, modular_discriminant R.τ - modular_discriminant Q.τ = (R.c₆ - Q.c₆) * card_orthogonal_set_le Q R := fun Q R => by
    simp only [card_orthogonal_set_le, Pi.add_apply]; linear_combination discriminant_sub_eq_square R - discriminant_sub_eq_square Q
  have mem_subfield_of_algebraic_sequence : (2 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff_or, ite_101]
  have triple_sub_one_mul_eq_zero : (3 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff_or, ite_102]
  obtain ⟨c, κ, ν, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation, polynomial_reduction_of_finite_count, polynomial_criterion_of_valuation_bounds⟩ : ∃ (c : DifferentialGeneratingSystem → ℂ) (κ : DifferentialGeneratingSystem → DifferentialGeneratingSystem → ℂ) (ν : ℂ), c ∈ BoundedProductRing O θ ∧
      (∀ Q ∈ insert P s, κ Q ∈ BoundedProductRing O θ) ∧ (∀ Q R : DifferentialGeneratingSystem, modular_discriminant R.τ - modular_discriminant Q.τ = (c R - c Q) * κ Q R) ∧
      (∀ Q ∈ insert P s, (Isr_100 O θ c P Q fun R => R.c₄ - Q.c₄) ∧ Isr_100 O θ c P Q fun R => R.c₆ - Q.c₆) ∧
      Set.InjOn c (insert P s : Finset DifferentialGeneratingSystem) ∧ ν ∈ O ∧ modular_discriminant P.τ * (modular_discriminant P.τ - 1728) = κ P P * ν ∧
      ∀ Q ∈ s, (c Q - c P) / δ Q ∈ O := by
    by_cases h : P.c₄ ∈ O.nonunits
    · have b : P.c₆ ∉ O.nonunits := fun b => lattice_span_locus_mono (lattice_span_locus_mono (lattice_span_locus_mono mem_subfield_of_algebraic_sequence mem_subfield_of_algebraic_sequence) triple_sub_one_mul_eq_zero) (lattice_span_locus_mono (lattice_span_locus_mono (lattice_span_locus_mono mem_subfield_of_algebraic_sequence mem_subfield_of_algebraic_sequence) triple_sub_one_mul_eq_zero) (lattice_span_locus_mono (lattice_span_locus_mono mem_subfield_of_algebraic_sequence mem_subfield_of_algebraic_sequence) triple_sub_one_mul_eq_zero)) (by
        convert sub_mem (sum_sq_norm_inner_matrix_mul_vec_eq (pow_mem height_condition_finitely_generated_subfield 2) h) (sum_sq_norm_inner_matrix_mul_vec_eq (v6 P PT) b) using 1
        linear_combination combine_residue_coordinates_with_add_hom P - discriminant_sub_eq_square P)
      have k : ∀ Q ∈ insert P s, ∀ R ∈ insert P s, card_orthogonal_set_le Q R ∉ O.nonunits := fun Q q R r => unit_of_sub_mem_nonunits (lattice_span_locus_mono mem_subfield_of_algebraic_sequence b) (by
        convert add_mem (galois_valuation_estimate Q q).2.1 (galois_valuation_estimate R r).2.1 using 1; simp only [card_orthogonal_set_le, Pi.add_apply]; ring)
      refine ⟨_, scaled_product_le_scaled_sq, P.c₄ * P.c₆ ^ 2 * 3⁻¹, c_four_mem_bounded_product_ring, number_field_polynomial_data_2, finite_prime_condition_of_max_valuation_diff, fun Q q => ⟨⟨1, one_mem _, 1, one_mem _, le_of_index_le, by simp⟩,
        _, linear_independence_eq Q q, _, number_field_polynomial_data_2 Q q, k Q q P PT, fun R _ => by rw [← finite_prime_condition_of_max_valuation_diff, eval_zero_combination_eq_sq, mul_comm]⟩, fun Q q R r e => inj q r (Prod.ext e ?_),
        mul_mem (mul_mem height_condition_finitely_generated_subfield (pow_mem (v6 P PT) 2)) ite_102, by rw [discriminant_sub_eq_square, combine_residue_coordinates_with_add_hom]; simp [scaled_product_le_scaled_sq]; ring, fun Q q => (hs Q q).2.2.2.1⟩
      have := (eval_zero_combination_eq_sq R Q).symm.trans (finite_prime_condition_of_max_valuation_diff R Q)
      rw [e, sub_self, zero_mul] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (small_range_measure_transfer (k R r Q q)).1)
    · have k : ∀ Q ∈ insert P s, ∀ R ∈ insert P s, scaled_product_le_scaled_sq Q R ∉ O.nonunits := fun Q q R r => unit_of_sub_mem_nonunits (lattice_span_locus_mono triple_sub_one_mul_eq_zero (lattice_span_locus_mono h h)) (by
        convert add_mem (sum_sq_norm_inner_matrix_mul_vec_eq (add_mem (add_mem (le_mul_pow_succ_of_div_le Q q) (le_mul_pow_succ_of_div_le R r)) height_condition_finitely_generated_subfield) (galois_valuation_estimate Q q).1)
          (sum_sq_norm_inner_matrix_mul_vec_eq (add_mem (add_mem (le_mul_pow_succ_of_div_le R r) height_condition_finitely_generated_subfield) height_condition_finitely_generated_subfield) (galois_valuation_estimate R r).1) using 1
        simp only [scaled_product_le_scaled_sq, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring)
      refine ⟨_, card_orthogonal_set_le, P.c₄ ^ 3 * P.c₆ * 2⁻¹, c_six_mem_bounded_product_ring, linear_independence_eq, eval_zero_combination_eq_sq, fun Q q => ⟨⟨_, number_field_polynomial_data_2 Q q, _, linear_independence_eq Q q, k Q q P PT,
        fun R _ => by rw [← eval_zero_combination_eq_sq, finite_prime_condition_of_max_valuation_diff, mul_comm]⟩, 1, one_mem _, 1, one_mem _, le_of_index_le, by simp⟩,
        fun Q q R r e => inj q r (Prod.ext ?_ e), mul_mem (mul_mem (pow_mem height_condition_finitely_generated_subfield 3) (v6 P PT)) ite_101,
        by rw [discriminant_sub_eq_square, combine_residue_coordinates_with_add_hom]; simp [card_orthogonal_set_le]; ring, fun Q q => (hs Q q).2.2.2.2⟩
      have := (finite_prime_condition_of_max_valuation_diff R Q).symm.trans (eval_zero_combination_eq_sq R Q)
      rw [e, sub_self, zero_mul] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (small_range_measure_transfer (k R r Q q)).1)
  have exists_valuation_comparison_family := (hf 1).2.choose_spec.2.1
  simp only [one_smul] at exists_valuation_comparison_family
  have ev : ∀ Q ∈ insert P s, ∀ᶠ R in map (exists_chart_for_parameter_fiber Q) (𝓝[≠] Q.τ), PairedRepresentationBounds R ∧ modular_discriminant R.τ ≠ modular_discriminant Q.τ := fun Q q =>
    (((matrix_reduction_of_auxiliary_bounds _ c_four_mem_bounded_product_ring Q).eventually_ne (g_of_lefschetz_and_symmetric_operators Q q).1).and ((matrix_reduction_of_auxiliary_bounds _ c_six_mem_bounded_product_ring Q).eventually_ne (g_of_lefschetz_and_symmetric_operators Q q).2)).and (is_big_o_discriminant_sub_pow exists_valuation_comparison_family (g_of_lefschetz_and_symmetric_operators Q q)).1
  have nb : ∀ Q : DifferentialGeneratingSystem, (map (exists_chart_for_parameter_fiber Q) (𝓝[≠] Q.τ)).NeBot := fun Q => inferInstance
  replace lim : Tendsto (fun R : DifferentialGeneratingSystem => f R.τ / (modular_discriminant R.τ - modular_discriminant P.τ) ^ μ) (map (exists_chart_for_parameter_fiber P) (𝓝[≠] P.τ)) (𝓝 ρ) := lim
  obtain ⟨G, g1, H, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := exists_polynomial_quotients_and_remainder (P := P) (insert P s) _ nb c1 matrix_reduction_of_auxiliary_bounds
    (fun Q q => (ev Q q).mono fun R r => ⟨r.1, fun e => r.2 (sub_eq_zero.1 (by rw [curve_point_vanishing_of_fiber_hypotheses, e, sub_self, zero_mul]))⟩) curve_point_bound_of_auxiliary_bounds
    (fun Q q F => relative_derivation_criterion le_rfl (le_mul_pow_succ_of_div_le Q q) (filtered_prime_power_condition Q q) (integer_ring_criterion_of_saturation Q q).1 (integer_ring_criterion_of_saturation Q q).2 (by
      have a : ∀ n, Isr_100 O θ c P Q fun Z => ∑ i ∈ Finset.range n, (R i Z - R i Q) * (-θ Z) ^ i := fun n => by
        induction n with
        | zero => exact relation_weight_eq_inv_prime (by simp)
        | succ n ih =>
          exact ih.exists_simultaneous_valuation_witness (relative_derivation_criterion bounded_product_ring_le (le_mul_pow_succ_of_div_le Q q) (filtered_prime_power_condition Q q) (integer_ring_criterion_of_saturation Q q).1 (integer_ring_criterion_of_saturation Q q).2 (relation_weight_eq_inv_prime (by simp)) (r1 n))
            (one_mem _) (pow_mem (neg_mem parameter_mem_bounded_product_ring) n) (one_mem _) le_of_index_le fun Z _ => by simp [Finset.sum_range_succ, mul_comm]
      refine (a n).exists_simultaneous_valuation_witness (a n) (one_mem _) (zero_mem _) (G := ∏ x ∈ S.erase (Φ 1), (-θ + fun _ => x.1 Q))
        (prod_mem fun x h => add_mem (neg_mem parameter_mem_bounded_product_ring) (const_mem_bounded_product_ring (by
          obtain ⟨g, rfl⟩ := (s1 x).1 (Finset.mem_of_mem_erase h); exact level_coordinate_comparison Q q g)))
        (by simpa using un Q q) fun Z z => ?_
      have evr_100 := r2 Z z (-θ Z)
      have blm_100 := r2 Q (g_of_lefschetz_and_symmetric_operators Q q) (-θ Z)
      rw [← Finset.mul_prod_erase _ _ ((s1 _).2 ⟨1, rfl⟩)] at evr_100 blm_100
      simp only [sub_mul, Finset.sum_sub_distrib, ← evr_100, ← blm_100, Finset.prod_apply, Pi.add_apply, Pi.neg_apply,
        Pi.one_apply, Pi.zero_apply]
      ring)) _ (fun Q => if Q = P then μ else m Q) rfl F f1 fun Q q => by
      have a : (fun R : DifferentialGeneratingSystem => f R.τ) =O[map (exists_chart_for_parameter_fiber Q) (𝓝[≠] Q.τ)]
          fun R => (modular_discriminant R.τ - modular_discriminant Q.τ) ^ (if Q = P then μ else m Q) := by
        split_ifs with e
        · subst e
          refine ((lim.isBigO_one ℂ).mul (isBigO_refl (fun R : DifferentialGeneratingSystem => (modular_discriminant R.τ - modular_discriminant Q.τ) ^ μ) _)).congr'
            ((ev Q q).mono fun R r => div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 r.2))) (by simp)
        · exact isBigO_map.2 ((is_big_o_discriminant_sub_pow exists_valuation_comparison_family (g_of_lefschetz_and_symmetric_operators Q q)).2 _ (hs Q ((Finset.mem_insert.1 q).resolve_left e)).2.1)
      simp only [curve_point_vanishing_of_fiber_hypotheses Q] at a
      refine ((a.trans (((isBigO_refl _ _).mul ((matrix_reduction_of_auxiliary_bounds _ (c2 Q q) Q).isBigO_one ℂ)).pow _)).mul
        ((matrix_reduction_of_auxiliary_bounds _ d1 Q).isBigO_one ℂ)).congr' ((ev Q q).mono fun R r => (specialize_bivariate_coeffs_2 R r.1).symm) (by simp)
  have cont_diff_at_smul_fderiv_apply : ∀ Q ∈ s, (if Q = P then μ else m Q) = m Q := fun Q q => if_neg fun e : Q = P => Ps (e ▸ q)
  have fin : G P * D P * κ P P ^ μ * ρ = (∏ Q ∈ s, (c P - c Q) ^ m Q) * H P := by
    refine tendsto_nhds_unique ((((matrix_reduction_of_auxiliary_bounds _ g1 P).mul (matrix_reduction_of_auxiliary_bounds _ d1 P)).mul ((matrix_reduction_of_auxiliary_bounds _ (c2 P PT) P).pow μ)).mul lim)
      (((tendsto_finsetProd s fun Q _ => ((matrix_reduction_of_auxiliary_bounds _ c1 P).sub_const (c Q)).pow (m Q)).mul (matrix_reduction_of_auxiliary_bounds _ g2 P)).congr' ?_)
    filter_upwards [ev P PT] with R r
    have a := level_subgroup_of_matrix_and_polynomial R r.1
    rw [Finset.prod_insert Ps, if_pos rfl, Finset.prod_congr rfl fun Q q => by rw [cont_diff_at_smul_fderiv_apply Q q], specialize_bivariate_coeffs_2 R r.1] at a
    rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ (sub_ne_zero.2 r.2)), curve_point_vanishing_of_fiber_hypotheses, mul_pow]
    linear_combination -κ P R ^ μ * a
  obtain ⟨n0, i0⟩ := small_range_measure_transfer (lattice_span_locus_mono lift_compatibility_of_intertwining IsTraceDualFrame)
  convert mul_mem (mul_mem (mul_mem (pow_mem valuation_extension_of_approximation μ) (eval_mem_valuation_ring g2 height_condition_finitely_generated_subfield (filtered_prime_power_condition P PT))) i0)
    (prod_mem fun Q q => pow_mem (neg_mem (polynomial_criterion_of_valuation_bounds Q q)) (m Q)) using 1
  simp only [← neg_div, neg_sub, div_pow, Finset.prod_div_distrib, polynomial_reduction_of_finite_count, mul_pow, ← mul_div_assoc]
  congr 1
  refine mul_left_cancel₀ n0 ?_
  linear_combination ν ^ μ * fin - ν ^ μ * H P * (∏ Q ∈ s, (c P - c Q) ^ m Q) * mul_inv_cancel₀ n0
end
end PrimeValuations.A
