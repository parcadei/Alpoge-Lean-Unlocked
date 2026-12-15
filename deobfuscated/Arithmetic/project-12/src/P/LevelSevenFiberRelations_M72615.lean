import P.DerivationFrameBaseChange_M23639
import P.MultiplierOne_M02490

noncomputable section
namespace w_arith.distance_configuration_condition.DiscreteValuation
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1 Equiv

section
variable {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [CharZero F] [Algebra K F]
  {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {L Θ : Γ} {d : S.Dir} {q : F → F} {T : Set F}
  {v : Valuation F Γ}
local notation "ι" => algebraMap K F

theorem level_seven_fiber_relations (hY : directional_valuation_identity) (s : LevelSeven_1.Com_101 D u) (hC : IsCurveFunctionField K F) (hA : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e)
    (hn : valuation_pair_condition_1 u S L Θ) (E : directional_valuation_condition_1 S q T d v) (hx : valuation_set D (S.δ d) u ⊆ T) (monomial_parameter_count_condition : ∀ i j, u i / u j ∈ T) :
    (∀ m c, (S.w d (exi_103 u m 0) = S.w d (exi_103 u m 1) → v ((def_101 D (exi_103 u m) + ι c) ^ 7) ≤ 1) ∧
      (PeriodGrowthBounds (S.w d) (exi_103 u m) → v (homogeneous_triple_comparison D (exi_103 u m) (ι c)) ≤ 1) ∧ (S.w d (exi_103 u m 0) < S.w d (exi_103 u m 1) →
        v (ZeroFreePolydisc D (exi_103 u m) (ι c)) ≤ 1 ∧ (v (ZeroFreePolydisc D (exi_103 u m) (ι c)) = 1 → ∀ i, valuation_pow_degree_le_of_total_degree_le v u i = 0 ∨ valuation_pow_degree_le_of_total_degree_le v u i = 8) ∧
        (sum_109 (S.w d (exi_103 u m 0 / exi_103 u m 1)) = 8 → lam D (exi_103 u m) ∈ T →
          v (hypersurface_coefficient_family D (exi_103 u m) 1 - eval_append_rename_right D (exi_103 u m) (ι c) - first_variable_not_mem_ideal D (exi_103 u m)) < v (first_variable_not_mem_ideal D (exi_103 u m))))) ∧
    ((¬ ∃ m, S.w d (exi_103 u m 0) < S.w d (exi_103 u m 1)) → v (bilinear_indexed_matrix D u) ≤ 1 ∧ ∀ i, valuation_pow_degree_le_of_total_degree_le v u i = 0) := by
  obtain ⟨wed_100, ⟨t, ht⟩, h3, h4, torsion_vanishing_of_degree_bound⟩ := E
  have hE : ∀ g ∈ v.valuationSubring, D g ∈ v.valuationSubring := fun g hg => by simpa using smul_derivation_mem_valuation_subring wed_100 h3 1 g hg
  have specialize_coefficients := hY K F D u s S L Θ hn hA d q ⟨v, wed_100, ⟨t, ht⟩, h3, h4, fun g hg => torsion_vanishing_of_degree_bound g (hx hg)⟩
  have O := hn.2.2.2.2.2.2 d
  have z := exists_bounded_polynomial_lift_2 s O.2.1
  have un : ∀ i j, sum_109 (S.w d (u i / u j)) = 0 → v (u i / u j) = 1 := fun i j h =>
    valuation_linear_fraction_eq_one wed_100 (div_ne_zero (s.ne i) (s.ne j)) ((torsion_vanishing_of_degree_bound _ (monomial_parameter_count_condition i j)).1.symm.trans h)
  have exists_period_isogeny_data : ∀ i j, S.w d (u i) = S.w d (u j) → v (u i / u j) = 1 := fun i j h =>
    un i j (by rw [period_jacobian_relation (s.ne j) h, order_one_of_is_big_o])
  have exists_invariant_of_bounded_degree : ∀ p, (∀ i, v (u i / u p) ≤ 1) → ∀ i, valuation_pow_degree_le_of_total_degree_le v u i = sum_109 (v (u i / u p)) := fun p h i => by
    rw [LevelSeven_1.valuation_pow_degree_le_of_total_degree_le, ← valuation_max_four_eq.2 fun j => (div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 (s.ne p)))).1 (map_div₀ v _ _ ▸ h j),
      sum_compl_coordinates_map_div (s.ne i) (s.ne p)]
  have signed_perm : ∀ p, S.w d (u p) = n746359 (S.w d) u → ∀ i, valuation_pow_degree_le_of_total_degree_le v u i = sum_109 (v (u i / u p)) := fun p h =>
    exists_invariant_of_bounded_degree p fun i => (torsion_vanishing_of_degree_bound _ (monomial_parameter_count_condition i p)).2 (le_one_of_coordinate_signs (h ▸ z.le i))
  refine ⟨fun m c => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · exact (pow_mem (add_mem (log_derivative_integral_of_unit hE (exists_period_isogeny_data _ _ h)) (algebra_map_mem_valuation_subring wed_100 c)) 7 : _ ∈ v.valuationSubring)
  · obtain ⟨-, e2, spe_100⟩ := (z.exi_103 m).small (h.1.trans_le ((z.exi_103 m).le 3))
    exact valuation_triple_comparison_le_one wed_100 ht hE (bilinear_matrix_invariant s m).1 (algebra_map_mem_valuation_subring wed_100 c) (exists_period_isogeny_data _ _ (e2.trans spe_100.symm)) fun i => by
      have := hA v wed_100 ⟨t, ht⟩ (reindex_sigma_of_admissible m i)
      rwa [signed_perm _ spe_100] at this
  · obtain ⟨-, e2, spe_100⟩ := (z.exi_103 m).exists_basis_with_residue_control h
    obtain ⟨m1, -, dot_product_singleton_words, -⟩ := local_coordinate_estimates s O h
    have n := (bilinear_matrix_invariant s m).1
    have h1 : v (exi_103 u m 1 / exi_103 u m 3) = 1 := un _ _ (specialize_coefficients _ m1).1
    have h2 : v (exi_103 u m 2 / exi_103 u m 3) = 1 := exists_period_isogeny_data _ _ (e2.trans spe_100.symm)
    have o : ∀ j, valuation_pow_degree_le_of_total_degree_le v u (reindex_sigma_of_admissible m j) = sum_109 (v (exi_103 u m j / exi_103 u m 3)) := fun j => signed_perm _ spe_100 _
    have zero_dependent_over_transport : valuation_pow_degree_le_of_total_degree_le v u (reindex_sigma_of_admissible m 0) = sum_109 (v (exi_103 u m 0 / exi_103 u m 1)) := by
      rw [o, ← div_mul_div_cancel₀ (n 1), map_mul, h1, mul_one]
    obtain ⟨a1, a2, a3⟩ := ratio_order_dichotomy wed_100 ht hE n (algebra_map_mem_valuation_subring wed_100 c) h1 h2 (zero_dependent_over_transport ▸ hA v wed_100 ⟨t, ht⟩ (reindex_sigma_of_admissible m 0))
    refine ⟨a1, fun y i => ?_, fun y hl => a3 ((torsion_vanishing_of_degree_bound _ (monomial_parameter_count_condition _ _)).1.symm.trans y) ?_ ?_⟩
    · obtain ⟨j, rfl⟩ := reindex_surjective m i
      fin_cases j
      · exact zero_dependent_over_transport.symm ▸ a2 y
      · exact .inl ((o 1).trans (by rw [h1, order_one_of_is_big_o]))
      · exact .inl ((o 2).trans (by rw [h2, order_one_of_is_big_o]))
      · exact .inl ((o 3).trans (by rw [div_self (n 3), map_one, order_one_of_is_big_o]))
    · exact valuation_linear_fraction_eq_one wed_100 (fun e => hn.1 (by rw [← dot_product_singleton_words, e, map_zero])) (by rw [← (torsion_vanishing_of_degree_bound _ hl).1, dot_product_singleton_words, hn.2.1])
    · exact ValueGroupArithmetic.ValuationRestriction_3.exists_specialization_algebra hC wed_100 (fun e => by simp [e, sum_compl_eq_zero_of_nonneg] at ht)
        (coordinate_pow_mem_of_homogeneous_system (E := D) (m := 1) wed_100 ht hE (fun e => by simp [e, sum_compl_eq_zero_of_nonneg] at ht) ht).1 h1.le
  · obtain ⟨a, e0, e2⟩ := ordered_quad_eq_of_balanced_pairs h
    have h1 : v (u 1 / u 3) = 1 := un _ _ (specialize_coefficients u (by simp [a])).1
    have h0 := exists_period_isogeny_data _ _ e0
    have h2 := exists_period_isogeny_data _ _ e2
    have al : ∀ i, v (u i / u 3) = 1 := fun i => by
      fin_cases i
      exacts [(by rw [← div_mul_div_cancel₀ (s.ne 1), map_mul, h0, h1, mul_one] : v (u 0 / u 3) = 1), h1, h2,
        exists_period_isogeny_data 3 3 rfl]
    refine ⟨(derivation_frame_base_change hE (log_derivative_integral_of_unit hE h1) (log_derivative_integral_of_unit hE h0) (zero_mem _) (by simpa using inv_nat_cast_mem_valuation_subring wed_100 7) ?_).1,
      fun i => by rw [exists_invariant_of_bounded_degree 3 fun j => (al j).le, al, order_one_of_is_big_o]⟩
    show v _ ≤ 1
    rw [wt, map_mul, map_div₀ v (_ ^ 2), map_pow, map_pow, h0, h1, h2]; simp
end

theorem _root_.w_arith.distance_configuration_condition.nonpos_of_binary_coordinates_1 : auxiliary_condition_27 := by
  intro hY K F _ _ _ _ _ D u s hC hA k
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let κ := fun m => algebraMap K F (exists_combined_theta_data k m)
  refine ⟨{2, bilinear_indexed_matrix D u} ∪ Set.range (fun p : Fin 4 × Fin 4 => u p.1 / u p.2) ∪ ⋃ m, {g | g ∈ tendsto_coeff_sum_smul D (exi_103 u m) (κ m)},
    ((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_iUnion fun m => List.finite_toSet _), ?_⟩
  rintro B T C L Θ hB hT hN ⟨x0, d0, v0, inverse_matrix_relations, z0, com_109⟩
  have descends_to_subfield : ∀ e, bilinear_indexed_matrix D u ∈ IsTerm C e := fun e => (hT _ _).2 (.inl (.inl (.inr rfl)))
  have monomial_parameter_count_condition : ∀ e i j, u i / u j ∈ IsTerm C e := fun e i j => (hT _ _).2 (.inl (.inr ⟨(i, j), rfl⟩))
  have iterated_bound_of_le : ∀ e m (j : Fin 6), (tendsto_coeff_sum_smul D (exi_103 u m) (κ m)).get j ∈ IsTerm C e := fun e m j =>
    (hT _ _).2 (.inr (Set.mem_iUnion.2 ⟨m, List.get_mem _ _⟩))
  have h_loc_23199 : ∀ i, u i ∈ B := fun i => hB (.inl (.inl ⟨i, rfl⟩))
  have dir := C.differentiable_on_fderiv_apply s fun g hg => hB (.inl hg)
  obtain ⟨h_loc_19327, h_loc_18633, h_ne_zero_998, h_arg_220, h_arg_3040, -⟩ := (hN x0).1
  have CommutingAdjointFamily_1 := fun x => (hN x).1.2.2.2.2.2.1
  have finite_witnesses_for_derivation_defect_drop := fun e : DualDerivationBasis C => (hN e.1).1.2.2.2.2.2.2 e.2
  have map_zeta_ratio_inv_action := fun x => exists_bounded_polynomial_lift_2 s (CommutingAdjointFamily_1 x).2.1
  have determinant_product_equations_of_fintype := fun e => exists_bounded_polynomial_lift_2 s (finite_witnesses_for_derivation_defect_drop e).2.1
  have n := fun m => (bilinear_matrix_invariant s m).1
  obtain ⟨τ, c0, c1⟩ : ∃ τ, (∀ x, (C.S x).wei_121 2 = τ) ∧ ∀ e, W C e 2 = τ := by
    have a := eq_of_valuation_sub_lt_one C 2 (fun e => by rw [map_ofNat]; exact (hT _ _).2 (.inl (.inl (.inl rfl)))) x0
    have b := fun e : DualDerivationBasis C => weight_algebra_map (C.S e.1) e.2 2
    simp only [map_ofNat] at a b
    exact ⟨_, a, fun e => (b e).trans (a _)⟩
  have h_le_5033 : τ < 1 := c0 x0 ▸ (directional_valuation_two_lt_one (C.S x0)).1
  have h_lt_532 : τ ≠ 0 := c0 x0 ▸ (Valuation.ne_zero_iff _).2 two_ne_zero
  have h_loc_18393 : sum_109 τ = 0 := c0 x0 ▸ (C.S x0).sum_compl_eq_zero_1 2
  have pol_105 : ∀ a b c : ℕ, τ ^ a * Θ ^ b * L ^ c ≠ 0 := fun a b c => by simp [h_lt_532, h_ne_zero_998, h_loc_19327]
  have ist_100 : ∀ a b : ℕ, sum_109 (τ ^ a * Θ ^ b) = 0 := fun a b => by
    rw [mul_103 (pow_ne_zero _ h_lt_532) (pow_ne_zero _ h_ne_zero_998), sum_compl_coordinates_pow h_lt_532, sum_compl_coordinates_pow h_ne_zero_998, h_loc_18393, h_arg_220]; simp
  have h_loc_11384 : ∀ a b c : ℕ, sum_109 (τ ^ a * Θ ^ b * L ^ c) = 0 := fun a b c => by
    rw [mul_103 (by simp [h_lt_532, h_ne_zero_998]) (pow_ne_zero _ h_loc_19327), sum_compl_coordinates_pow h_loc_19327, ist_100, h_loc_18633]; simp
  have cross : ∀ e e', C.Edge e e' → ∀ i j, W C e' (u i) < W C e' (u j) ↔ W C e (u i) < W C e (u j) :=
    fun e e' he i j => by rw [← not_le, ← not_le, directional_le_iff_of_ratio_mem C he (s.ne i) (monomial_parameter_count_condition e j i)]
  have h_iff_15 : ∀ e e', C.Edge e e' → ∀ m, PeriodGrowthBounds (W C e') (exi_103 u m) ↔ PeriodGrowthBounds (W C e) (exi_103 u m) :=
    fun e e' he m => and_congr (cross e e' he _ _) (cross e e' he _ _)
  have en := fun (e : DualDerivationBasis C) v (E : directional_valuation_condition_1 (C.S e.1) (C.q e.1 e.2) (IsTerm C e) e.2 v) =>
    level_seven_fiber_relations hY s hC hA (hN e.1).1 E (hT _ _).1 (monomial_parameter_count_condition e)
  have coordinate_linear_map_2 : ∀ (e : DualDerivationBasis C) m g, g ∈ IsTerm C e → (∀ R : Subalgebra K F, (def_101 D (exi_103 u m) + κ m) ^ 7 ∈ R ∧
      homogeneous_triple_comparison D (exi_103 u m) (κ m) ∈ R ∧ bilinear_indexed_matrix D (exi_103 u m) ∈ R ∧ ZeroFreePolydisc D (exi_103 u m) (κ m) ∈ R → g ∈ R) →
      (∀ v, directional_valuation_condition_1 (C.S e.1) (C.q e.1 e.2) (IsTerm C e) e.2 v → v g ≤ 1) → (∃ e', C.Edge e e') ∨ 0 ≤ sum_109 (W C e g) := by
    intro e m g hg hf he
    rcases C.kinds e.1 e.2 with h | ⟨R, r1, r2⟩ | ⟨v, E⟩
    · exact .inl h
    · exact .inr (r2 g (hf R (exists_embedding_transcendental_image (fun g h => (r2 g h).1) (fun i => r1 _ (h_loc_23199 _)) (R.algebraMap_mem _)))).2.2.2
    · exact .inr (((valuation_le_one_iff_nonneg E.1).1 (he v E)).trans_eq (E.2.2.2.2 g hg).1.symm)
  have exists_maximal_ideal_of_valuation : ∀ x d m, PeriodGrowthBounds ((C.S x).w d) (exi_103 u m) → (∀ d', PeriodGrowthBounds ((C.S x).w d') (exi_103 u m)) ∨
      ∀ i, (C.S x).wei_121 (u i) = n746359 (C.S x).wei_121 u := fun x d m h => by
    refine (Classical.em (PeriodGrowthBounds (C.S x).wei_121 (exi_103 u m))).imp (fun a d' => ⟨DirectionalValuationData.dir_102 _ d' a.1, DirectionalValuationData.dir_102 _ d' a.2⟩) fun a i => ?_
    obtain ⟨j, rfl⟩ := reindex_surjective m i
    refine ((map_zeta_ratio_inv_action x).exi_103 m).all a (((map_zeta_ratio_inv_action x).exi_103 m).ex.elim (fun e => le_antisymm (((map_zeta_ratio_inv_action x).exi_103 m).le 3) ?_) id) j
    exact e ▸ DirectionalValuationData.weight_gap_mono _ d h.2.le
  have g1 : def_101 D (exi_103 u 2) + κ 2 - (def_101 D (exi_103 u 1) + κ 1) = recursive_weight_bound D u := by
    show exists_integral_adjoint_separator D (u 2 / u 3) + κ 1 - (exists_integral_adjoint_separator D (u 1 / u 0) + κ 1) = _
    rw [recursive_weight_bound, integral_adjoint_separator_div_2 (s.ne 1) (s.ne 0), integral_adjoint_separator_div_2 (s.ne 0) (s.ne 1)]; ring
  have h_loc_18253 : ∀ x, (∀ i, (C.S x).wei_121 (u i) = n746359 (C.S x).wei_121 u) →
      (C.S x).wei_121 (1 * recursive_weight_bound D u ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 ∧ (C.S x).wei_121 (1 * (-recursive_weight_bound D u) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 :=
    fun x h => by
      rw [one_mul, one_mul, map_pow, map_pow, Valuation.map_neg, and_self, ← c0 x]
      refine (hN x).2 ?_
      rw [scaled_from_cols_weight_le, h, h, h, h, max_self, min_self, div_self (h 0 ▸ (Valuation.ne_zero_iff _).2 (s.ne 0))]
  have exists_preimage_of_mem_degree_zero : W C ⟨x0, d0⟩ (u 0) < n746359 (W C ⟨x0, d0⟩) u := ((determinant_product_equations_of_fintype ⟨x0, d0⟩).le 0).lt_of_ne fun e => z0.ne (valuation_max_four_eq.2 fun j =>
    (div_le_one₀ (zero_lt_iff.2 (v0.ne_zero_iff.2 (s.ne 0)))).1 (map_div₀ v0 _ _ ▸
      (inverse_matrix_relations.2.2.2.2 _ (monomial_parameter_count_condition ⟨x0, d0⟩ j 0)).2 (le_one_of_coordinate_signs (((determinant_product_equations_of_fintype ⟨x0, d0⟩).le j).trans e.ge))))
  obtain ⟨A1, A2, root_pairing_trichotomy_2⟩ := (determinant_product_equations_of_fintype ⟨x0, d0⟩).small exists_preimage_of_mem_degree_zero
  have derivative_independence : ¬ PeriodGrowthBounds (W C ⟨x0, d0⟩) (exi_103 u 2) := fun h => h.1.not_ge (A1.le.trans A2.ge)
  have I : ∀ e, W C e (if PeriodGrowthBounds (W C e) (exi_103 u 2) then (def_101 D (exi_103 u 1) + κ 1) ^ 7 else (def_101 D (exi_103 u 2) + κ 2) ^ 7) ≤
      τ ^ 7 * Θ ^ 4 * L ^ 7 := by
    refine (dual_basis_valuation_bound C _ (pol_105 _ _ _) (h_loc_11384 _ _ _) (fun e => .inr ?_) (fun e e' he => if_congr (h_iff_15 e e' he 2) rfl rfl)
      (fun x d d' h => ?_) fun e => ?_).resolve_right fun h => ?_
    · split_ifs
      exacts [iterated_bound_of_le e 1 2, iterated_bound_of_le e 2 2]
    · by_cases a : PeriodGrowthBounds (W C ⟨x, d⟩) (exi_103 u 2) <;> by_cases b : PeriodGrowthBounds (W C ⟨x, d'⟩) (exi_103 u 2) <;>
        simp only [a, b, if_true, if_false] at h ⊢
      · rw [sub_self, map_zero]; exact zero_le'.trans_lt h
      · have := (h_loc_18253 x ((exists_maximal_ideal_of_valuation x d 2 a).resolve_left fun y => b (y d'))).1
        rw [← g1] at this
        have := valuation_pow_sub_lt (C.S x).wei_121 (this.trans_lt (by rwa [one_mul]))
        rwa [one_mul, one_mul] at this
      · have := (h_loc_18253 x ((exists_maximal_ideal_of_valuation x d' 2 b).resolve_left fun y => a (y d))).2
        rw [← g1, neg_sub] at this
        have := valuation_pow_sub_lt (C.S x).wei_121 (this.trans_lt (by rwa [one_mul]))
        rwa [one_mul, one_mul] at this
      · rw [sub_self, map_zero]; exact zero_le'.trans_lt h
    · split_ifs with a
      · have := ((determinant_product_equations_of_fintype e).exi_103 2).small (a.1.trans_le ((determinant_product_equations_of_fintype e).le 1))
        exact coordinate_linear_map_2 e 1 _ (iterated_bound_of_le e 1 2) (fun _ h => h.1) fun v E => ((en e v E).1 1 _).1 (this.2.2.trans this.2.1.symm)
      · refine coordinate_linear_map_2 e 2 _ (iterated_bound_of_le e 2 2) (fun _ h => h.1) fun v E => ((en e v E).1 2 _).1 ?_
        have := (determinant_product_equations_of_fintype e).ex.elim (fun y => ((determinant_product_equations_of_fintype e).exi_103 2).all a y 1) id
        exact ((determinant_product_equations_of_fintype e).t2.2 this).trans this.symm
    · obtain ⟨h1, h2⟩ := h ⟨x0, d0⟩
      simp only [if_neg derivative_independence] at h1 h2
      have frame_residual : (def_101 D (exi_103 u 2) + κ 2) ^ 7 ≠ 0 := fun e => by rw [e, map_zero] at h1; exact not_lt_zero' h1
      have mixed_anticommutator_eq_scaled_delta := valuation_linear_fraction_eq_one inverse_matrix_relations.1 frame_residual ((inverse_matrix_relations.2.2.2.2 _ (iterated_bound_of_le ⟨x0, d0⟩ 2 2)).1.symm.trans h2)
      have y2 := valuation_linear_fraction_eq_one inverse_matrix_relations.1 (div_ne_zero (s.ne 2) (s.ne 3)) ((inverse_matrix_relations.2.2.2.2 _ (monomial_parameter_count_condition ⟨x0, d0⟩ 2 3)).1.symm.trans
        (by rw [period_jacobian_relation (s.ne 3) (A2.trans root_pairing_trichotomy_2.symm), order_one_of_is_big_o]))
      rw [map_div₀, div_eq_one_iff_eq (v0.ne_zero_iff.2 (s.ne 3))] at y2
      have h_le_4472 := com_109 y2
      rw [sub_eq_add_neg, ← map_neg] at h_le_4472
      rw [map_pow] at mixed_anticommutator_eq_scaled_delta
      exact (pow_lt_one₀ zero_le' h_le_4472 (by norm_num)).ne mixed_anticommutator_eq_scaled_delta
  have U : ∀ x, (∀ i, (C.S x).wei_121 (u i) = n746359 (C.S x).wei_121 u) → ∀ m,
      (C.S x).wei_121 (def_101 D (exi_103 u m) + κ m) ^ 7 ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := fun x h => by
    obtain ⟨d⟩ := dir x
    have a := mem_102 (C.S x) d (h_loc_11384 _ _ _) (I ⟨x, d⟩)
    have b : (C.S x).wei_121 (1 * (def_101 D (exi_103 u 1) + κ 1) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 ∧
        (C.S x).wei_121 (1 * (def_101 D (exi_103 u 2) + κ 2) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := by
      split_ifs at a <;> rw [← one_mul (_ ^ 7 : F)] at a
      · exact ⟨a, by rw [sub_eq_iff_eq_add.1 g1]; exact (valuation_scaled_add_pow_le _ _ _ _ 7).trans (max_le (h_loc_18253 x h).1 a)⟩
      · refine ⟨?_, a⟩
        rw [show def_101 D (exi_103 u 1) + κ 1 = -recursive_weight_bound D u + (def_101 D (exi_103 u 2) + κ 2) by rw [← g1]; ring]
        exact (valuation_scaled_add_pow_le _ _ _ _ 7).trans (max_le (h_loc_18253 x h).2 a)
    rw [one_mul, one_mul, map_pow, map_pow] at b
    have r : ∀ i j, exists_integral_adjoint_separator D (u i / u j) + algebraMap K F k = -(exists_integral_adjoint_separator D (u j / u i) + algebraMap K F (-k)) := fun i j => by
      rw [integral_adjoint_separator_div_2 (s.ne i) (s.ne j), integral_adjoint_separator_div_2 (s.ne j) (s.ne i), map_neg]; ring
    intro m
    fin_cases m
    exacts [(congrArg (· ^ 7) ((congrArg _ (r 0 1)).trans (Valuation.map_neg _ _))).trans_le b.1, b.1, b.2,
      (congrArg (· ^ 7) ((congrArg _ (r 3 2)).trans (Valuation.map_neg _ _))).trans_le b.2]
  have II : ∀ m e, PeriodGrowthBounds (W C e) (exi_103 u m) → W C e (homogeneous_triple_comparison D (exi_103 u m) (κ m)) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := fun m => by
    rcases dual_basis_valuation_bound C (fun e => if PeriodGrowthBounds (W C e) (exi_103 u m) then homogeneous_triple_comparison D (exi_103 u m) (κ m) else 0) (pol_105 7 4 7) (h_loc_11384 _ _ _)
      (fun e => by split_ifs; exacts [.inr (iterated_bound_of_le e m 3), .inl rfl]) (fun e e' he => if_congr (h_iff_15 e e' he m) rfl rfl)
      (fun x d d' h => by
        have a : PeriodGrowthBounds ((C.S x).w d) (exi_103 u m) := by_contra fun a => by
          rw [if_neg a, map_zero] at h; exact not_lt_zero' h
        rw [if_pos a] at h ⊢
        rcases exists_maximal_ideal_of_valuation x d m a with y | y
        · rw [if_pos (y d'), sub_self, map_zero]; exact zero_le'.trans_lt h
        · have e : ∀ i, (C.S x).wei_121 (exi_103 u m i / exi_103 u m 3) = 1 := fun i => period_jacobian_relation (n m 3) ((y _).trans (y _).symm)
          rw [homogeneous_triple_comparison, map_mul, map_div₀ _ (_ * _), map_mul, map_pow, e, e, e, mul_one, div_one, one_mul] at h
          exact absurd h (U x y m).not_gt)
      (fun e => by
        split_ifs with a
        · exact coordinate_linear_map_2 e m _ (iterated_bound_of_le e m 3) (fun _ h => h.2.1) fun v E => ((en e v E).1 m _).2.1 a
        · exact .inr (by rw [map_zero, sum_compl_eq_zero_of_nonneg])) with h | h
    · exact fun e a => by simpa only [if_pos a] using h e
    have a : ∀ x d, (C.S x).w d (exi_103 u m 2) = n746359 ((C.S x).w d) u ∧ (C.S x).w d (exi_103 u m 3) = n746359 ((C.S x).w d) u :=
      fun x d => (((determinant_product_equations_of_fintype ⟨x, d⟩).exi_103 m).small (LT.lt.trans_le (by_contra fun a => by
        have := (h ⟨x, d⟩).1
        rw [if_neg fun y : PeriodGrowthBounds _ _ => a y.1, map_zero] at this
        exact not_lt_zero' this) (((determinant_product_equations_of_fintype ⟨x, d⟩).exi_103 m).le 3))).2
    obtain ⟨i, j, hm⟩ := s.mat_109
    obtain ⟨i, rfl⟩ := reindex_surjective m i
    obtain ⟨j, rfl⟩ := reindex_surjective m j
    rcases aeval_preserves_congruence (n m) ⟨i, j, hm⟩ with y | y | y <;> obtain ⟨x, d, y⟩ := C.full _ (h_loc_23199 _) _ (h_loc_23199 _) y
    exacts [absurd y (((determinant_product_equations_of_fintype ⟨x, d⟩).le _).trans (a x d).1.ge).not_gt,
      absurd y (((determinant_product_equations_of_fintype ⟨x, d⟩).le _).trans (a x d).2.ge).not_gt, absurd y (((determinant_product_equations_of_fintype ⟨x, d⟩).le _).trans (a x d).2.ge).not_gt]
  have h_loc_10895 : ∀ m e, W C e (κ m) ≤ L := by
    have analytic_at_of_local_condition : ∀ {g}, W C ⟨x0, d0⟩ g = L → g ≠ 0 := fun h e => h_loc_19327 (by rw [← h, e, map_zero])
    have t1 := (c1 ⟨x0, d0⟩).trans_lt h_le_5033
    have a : W C ⟨x0, d0⟩ (exists_integral_adjoint_separator D (u 2 / u 3)) ≤ L := by
      by_cases y : W C ⟨x0, d0⟩ (u 1) < W C ⟨x0, d0⟩ (u 0)
      · obtain ⟨-, -, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := local_coordinate_estimates s (finite_witnesses_for_derivation_defect_drop ⟨x0, d0⟩) (m := 1) y
        exact (valuation_bound_of_four_term_relation (n 1) (bilinear_matrix_invariant s 1).2.1 t1 ((determinant_product_equations_of_fintype ⟨x0, d0⟩).exi_103 1) y.le root_pairing_trichotomy_2 (analytic_at_of_local_condition dot_product_singleton_words) h_arg_3040.le ad_cube_apply_eq_ad_apply).trans_eq dot_product_singleton_words
      · obtain ⟨dot_product_singleton_words, -, ad_cube_apply_eq_ad_apply, -⟩ := finite_witnesses_for_derivation_defect_drop ⟨x0, d0⟩
        rw [show ordered_tuple_of_valuation_lt ((C.S x0).w d0) u = u by
          unfold ordered_tuple_of_valuation_lt; rw [if_neg y, if_neg (A2.trans root_pairing_trichotomy_2.symm).not_gt]; rfl] at dot_product_singleton_words ad_cube_apply_eq_ad_apply
        exact (valuation_bound_of_four_term_relation s.ne (bilinear_matrix_invariant s 0).2.1 t1 (determinant_product_equations_of_fintype ⟨x0, d0⟩) (not_lt.1 y) root_pairing_trichotomy_2 (analytic_at_of_local_condition dot_product_singleton_words) h_arg_3040.le ad_cube_apply_eq_ad_apply).trans_eq dot_product_singleton_words
    have b := I ⟨x0, d0⟩
    rw [if_neg derivative_independence, map_pow] at b
    have c := (W C ⟨x0, d0⟩).map_sub_le (le_of_seventh_pow_le_1 (b.trans (drop (mul_comm _ _) (mul_le_one'
      (pow_le_one₀ zero_le' h_le_5033.le) (pow_le_one₀ zero_le' h_arg_3040.le))))) a
    rw [show def_101 D (exi_103 u 2) + κ 2 - exists_integral_adjoint_separator D (u 2 / u 3) = κ 2 from add_sub_cancel_left _ _] at c
    intro m e
    have f : W C e (κ 2) ≤ L := ((weight_algebra_map _ e.2 _).trans ((eq_of_valuation_sub_lt_one C _ (fun e => iterated_bound_of_le e 2 0) x0 e.1).trans
      (weight_algebra_map _ d0 _).symm)).trans_le c
    have f' : W C e (algebraMap K F k) ≤ L := by rw [← Valuation.map_neg, ← map_neg]; exact f
    fin_cases m
    exacts [f', f, f, f']
  obtain ⟨f, f1, f2⟩ : ∃ f : DualDerivationBasis C → F, (∀ e m, W C e (exi_103 u m 0) < W C e (exi_103 u m 1) → f e = ZeroFreePolydisc D (exi_103 u m) (κ m)) ∧
      ∀ e, (¬ ∃ m, W C e (exi_103 u m 0) < W C e (exi_103 u m 1)) → f e = bilinear_indexed_matrix D u :=
    ⟨fun e => if h : ∃ m, W C e (exi_103 u m 0) < W C e (exi_103 u m 1) then ZeroFreePolydisc D (exi_103 u h.choose) (κ h.choose) else bilinear_indexed_matrix D u,
      fun e m h => by
        have y : ∃ m, W C e (exi_103 u m 0) < W C e (exi_103 u m 1) := ⟨m, h⟩
        simp only [dif_pos y, (determinant_product_equations_of_fintype e).lift_unique_of_jacobian y.choose_spec h], fun e h => dif_neg h⟩
  have mid : ∀ x d, (¬ ∃ m, (C.S x).wei_121 (exi_103 u m 0) < (C.S x).wei_121 (exi_103 u m 1)) → ∃ a y r, f ⟨x, d⟩ = a * y ^ 4 ∧
      bilinear_indexed_matrix D u = a * (y + r) ^ 4 ∧ (C.S x).wei_121 (a * r ^ 4) ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 := fun x d h => by
    by_cases y : ∃ m, (C.S x).w d (exi_103 u m 0) < (C.S x).w d (exi_103 u m 1)
    swap
    · exact ⟨_, _, 0, f2 ⟨x, d⟩ y, by rw [add_zero]; rfl, by simp⟩
    obtain ⟨m, y⟩ := y
    obtain ⟨e1, e2, spe_100⟩ := ((determinant_product_equations_of_fintype ⟨x, d⟩).exi_103 m).exists_basis_with_residue_control y
    obtain ⟨-, -, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := local_coordinate_estimates s (finite_witnesses_for_derivation_defect_drop ⟨x, d⟩) y
    refine ⟨_, _, eval_append_rename_right D (exi_103 u m) (κ m), f1 ⟨x, d⟩ m y, by rw [sub_add_cancel]; exact (bilinear_matrix_invariant s m).2.2.symm, ?_⟩
    rw [← c0 x]
    exact weighted_valuation_bound (n m) (directional_valuation_two_lt_one _).1 ((DirectionalValuationData.weight_gap_mono _ d y.le).eq_of_not_lt fun a => h ⟨m, a⟩)
      (le_antisymm (DirectionalValuationData.weight_gap_mono _ d (e2.trans spe_100.symm).le) (DirectionalValuationData.weight_gap_mono _ d (e2.trans spe_100.symm).ge)) h_ne_zero_998 h_arg_3040.le
      (domain_iff_le_exponent _ d h_arg_220 (ad_cube_apply_eq_ad_apply (spe_100.trans ((determinant_product_equations_of_fintype ⟨x, d⟩).exi_103 m).nonarchimedean_sum_le_one_mul.symm)).1) (mem_102 _ d h_loc_18633 dot_product_singleton_words.le)
      (by rw [c0 x]; exact mem_102 _ d (h_loc_11384 _ _ _) (II m ⟨x, d⟩ ⟨(y.trans e1).trans_eq spe_100.symm, e1.trans_eq spe_100.symm⟩))
  have rational_box_approximation_of_coordinates : ∀ e, f e ∈ IsTerm C e := fun e => (Classical.em _).elim (fun ⟨m, y⟩ => f1 e m y ▸ iterated_bound_of_le e m 4) fun y => f2 e y ▸ descends_to_subfield e
  refine (dual_basis_valuation_bound C f (pol_105 12 2 12) (h_loc_11384 _ _ _) (fun e => .inr (rational_box_approximation_of_coordinates e)) (fun e e' he => ?_) (fun x d d' h => ?_)
    fun e => ?_).symm.imp (fun h x d v E => ?_) fun h x => ?_
  · exact (Classical.em _).elim (fun ⟨m, y⟩ => (f1 e' m ((cross e e' he _ _).2 y)).trans (f1 e m y).symm) fun y =>
      (f2 e' fun ⟨m, a⟩ => y ⟨m, (cross e e' he _ _).1 a⟩).trans (f2 e y).symm
  · by_cases y : ∃ m, (C.S x).wei_121 (exi_103 u m 0) < (C.S x).wei_121 (exi_103 u m 1)
    · obtain ⟨m, y⟩ := y
      rw [f1 ⟨x, d'⟩ m (DirectionalValuationData.dir_102 _ d' y), ← f1 ⟨x, d⟩ m (DirectionalValuationData.dir_102 _ d y), sub_self, map_zero]
      exact zero_le'.trans_lt h
    obtain ⟨a, z, r, e1, e2, spe_100⟩ := mid x d y
    obtain ⟨a', z', r', finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq⟩ := mid x d' y
    have evr_100 := valuation_pow_sub_lt (C.S x).wei_121 (a := a) (x := z) (y := z + r) (n := 4)
      (by rw [add_sub_cancel_left, ← e1]; exact spe_100.trans_lt h)
    rw [← e1, ← e2] at evr_100
    have blm_100 := Valuation.map_eq_of_sub_lt _ evr_100
    have def_100 := valuation_pow_sub_lt (C.S x).wei_121 (a := a') (x := z' + r') (y := z') (n := 4)
      (by rw [sub_add_cancel_left, Even.neg_pow (by decide), ← integral_polynomial_hypothesis_of_aux_conditions, blm_100]; exact eval_zero_combination_eq_sq.trans_lt h)
    rw [← finite_prime_condition_of_max_valuation_diff, ← integral_polynomial_hypothesis_of_aux_conditions, blm_100] at def_100
    rw [← sub_add_sub_cancel _ (bilinear_indexed_matrix D u)]
    exact Valuation.map_add_lt _ def_100 evr_100
  · by_cases y : ∃ m, W C e (exi_103 u m 0) < W C e (exi_103 u m 1)
    · obtain ⟨m, y⟩ := y
      rw [f1 e m y]
      exact coordinate_linear_map_2 e m _ (iterated_bound_of_le e m 4) (fun _ h => h.2.2.2) fun v E => (((en e v E).1 m _).2.2 y).1
    · rw [f2 e y]
      exact coordinate_linear_map_2 e 0 _ (descends_to_subfield e) (fun _ h => (bilinear_matrix_invariant s 0).2.2 ▸ h.2.2.1) fun v E => ((en e v E).2 y).1
  · by_cases y : ∃ m, (C.S x).w d (exi_103 u m 0) < (C.S x).w d (exi_103 u m 1)
    · obtain ⟨m, y⟩ := y
      refine (((en ⟨x, d⟩ v E).1 m _).2.2 y).2.1 (f1 ⟨x, d⟩ m y ▸ valuation_linear_fraction_eq_one E.1 (fun e => ?_)
        ((E.2.2.2.2 _ (rational_box_approximation_of_coordinates ⟨x, d⟩)).1.symm.trans (h ⟨x, d⟩).2))
      have := (h ⟨x, d⟩).1
      rw [e, map_zero] at this
      exact not_lt_zero' this
    · exact fun i => .inl (((en ⟨x, d⟩ v E).2 y).2 i)
  have st : ∀ d m, (C.S x).w d (exi_103 u m 0) < (C.S x).w d (exi_103 u m 1) → four_tuple_coordinates D ((C.S x).w d) (exi_103 u m) ≤ τ ^ 4 * Θ ^ 2 :=
    fun d m y => by
      obtain ⟨-, -, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := local_coordinate_estimates s (finite_witnesses_for_derivation_defect_drop ⟨x, d⟩) y
      rw [← c1 ⟨x, d⟩]
      exact local_expansion_estimate (n m) ((directional_valuation_two_lt_one _).2 d) ((determinant_product_equations_of_fintype ⟨x, d⟩).exi_103 m) y h_loc_19327 dot_product_singleton_words h_arg_3040.le ad_cube_apply_eq_ad_apply (h_loc_10895 m ⟨x, d⟩)
        (by rw [c1 ⟨x, d⟩, ← f1 ⟨x, d⟩ m y]; exact h ⟨x, d⟩)
  have inu_100 : ∀ w δ, One D w δ u L Θ → (¬ ∃ m, w (exi_103 u m 0) < w (exi_103 u m 1)) → w (bilinear_indexed_matrix D u) ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 →
      adjoint_conjugate_bracket_coordinates D w u ≤ τ ^ 4 * Θ ^ 2 := fun w δ o y b => by
    obtain ⟨a, e0, e2⟩ := ordered_quad_eq_of_balanced_pairs y
    have l := o.1
    rw [a] at l
    have e := valuation_lam_weight_identity (w := w) s.ne fun e => h_loc_19327 (by rw [← l, e, map_zero])
    rw [if_neg e0.not_lt, l] at e
    rw [adjoint_conjugate_bracket_coordinates, if_pos e2, a]
    exact (presentation_support_restriction (pow_ne_zero 12 h_loc_19327) (e.trans_le b)).trans
      (mul_le_mul' (pow_le_pow_of_le_one zero_le' h_le_5033.le (by norm_num)) le_rfl)
  refine ⟨⟨?_, fun d => ?_⟩, fun d => (C.kinds x d).imp_right fun mul_ad_eq_zero_of_weights b hb parameter_product_le_degree => ?_⟩
  · obtain ⟨d⟩ := dir x
    rw [c0 x]
    by_cases y : ∃ m, (C.S x).wei_121 (exi_103 u m 0) < (C.S x).wei_121 (exi_103 u m 1)
    · obtain ⟨m, y⟩ := y
      have a := st d m (DirectionalValuationData.dir_102 _ d y)
      rw [four_tuple_coordinates, if_pos (DirectionalValuationData.dir_102 _ d y)] at a
      rw [(local_coordinate_estimates s (CommutingAdjointFamily_1 x) y).2.1, four_tuple_coordinates, if_pos y]
      exact mem_102 _ d (ist_100 _ _) a
    · obtain ⟨a, z, r, e1, e2, spe_100⟩ := mid x d y
      exact inu_100 _ _ (CommutingAdjointFamily_1 x) y (e2 ▸ (valuation_scaled_add_pow_le _ _ _ _ 4).trans (max_le (e1 ▸ mem_102 _ d (h_loc_11384 _ _ _) (h ⟨x, d⟩)) spe_100))
  · rw [c0 x]
    by_cases y : ∃ m, (C.S x).w d (exi_103 u m 0) < (C.S x).w d (exi_103 u m 1)
    · obtain ⟨m, y⟩ := y
      rw [(local_coordinate_estimates s (finite_witnesses_for_derivation_defect_drop ⟨x, d⟩) y).2.1]
      exact st d m y
    · exact inu_100 _ _ (finite_witnesses_for_derivation_defect_drop ⟨x, d⟩) y (f2 ⟨x, d⟩ y ▸ h ⟨x, d⟩)
  obtain ⟨m, y, rfl⟩ := (determinant_product_equations_of_fintype ⟨x, d⟩).adjoin_generator_comparison hb fun e => by
    by_cases exi_122 : b 1 = 0
    · simp [exi_122, sum_compl_eq_zero_of_nonneg] at parameter_product_le_degree
    · rw [period_jacobian_relation exi_122 e, order_one_of_is_big_o] at parameter_product_le_degree; omega
  rcases mul_ad_eq_zero_of_weights with mul_ad_eq_zero_of_weights | ⟨v, E⟩
  · rw [sum_compl_coordinates_map_div (n m 0) (n m 1), secondary_value_eq_zero_on_set mul_ad_eq_zero_of_weights (a := exi_103 u m 0) (h_loc_23199 _), secondary_value_eq_zero_on_set mul_ad_eq_zero_of_weights (a := exi_103 u m 1) (h_loc_23199 _)] at parameter_product_le_degree
    omega
  have a := (((en ⟨x, d⟩ v E).1 m (exists_combined_theta_data k m)).2.2 y).2.2 parameter_product_le_degree (iterated_bound_of_le ⟨x, d⟩ m 1)
  have b : (C.S x).w d (hypersurface_coefficient_family D (exi_103 u m) 1 - eval_append_rename_right D (exi_103 u m) (κ m)) = (C.S x).w d (first_variable_not_mem_ideal D (exi_103 u m)) := by
    by_cases e : hypersurface_coefficient_family D (exi_103 u m) 1 - eval_append_rename_right D (exi_103 u m) (κ m) - first_variable_not_mem_ideal D (exi_103 u m) = 0
    · rw [sub_eq_zero.1 e]
    refine Valuation.map_eq_of_sub_lt _ (not_le.1 fun c => a.not_ge ?_)
    have : v (_ / _) ≤ 1 := (E.2.2.2.2 _ (iterated_bound_of_le ⟨x, d⟩ m 5)).2 (le_one_of_coordinate_signs c)
    rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 e))] at this
  obtain ⟨-, e2, spe_100⟩ := ((determinant_product_equations_of_fintype ⟨x, d⟩).exi_103 m).exists_basis_with_residue_control y
  have dot_product_singleton_words := (local_coordinate_estimates s (finite_witnesses_for_derivation_defect_drop ⟨x, d⟩) y).2.2.1
  have analytic_at_of_local_condition : lam D (exi_103 u m) ≠ 0 := fun e => h_loc_19327 (by rw [← dot_product_singleton_words, e, map_zero])
  have c := h ⟨x, d⟩
  have n1 := n m 1
  have power_growth_estimate_of_le_pow := n m 2
  have polynomial_bound_by_sixth_power := n m 3
  rw [f1 ⟨x, d⟩ m y, ZeroFreePolydisc, map_mul, map_pow, b, ← map_pow, ← map_mul, show wt (exi_103 u m) * first_variable_not_mem_ideal D (exi_103 u m) ^ 4 =
    exi_103 u m 0 * exi_103 u m 1 * (is_term_binary_apply D (exi_103 u m) ^ 2 / 8) ^ 4 / exi_103 u m 3 ^ 2 * lam D (exi_103 u m) ^ 12 /
      (7 ^ 4 * (exi_103 u m 2 / exi_103 u m 3) ^ 3) by rw [wt, first_variable_not_mem_ideal, is_term_binary_apply, def_101]; field_simp; ring, map_div₀ _ (_ * _ ^ 12),
    map_mul, map_mul, map_pow, map_pow, map_pow, dot_product_singleton_words, (valuation_seven_and_six_sevenths ((directional_valuation_two_lt_one _).2 d)).1, period_jacobian_relation polynomial_bound_by_sixth_power (e2.trans spe_100.symm),
    one_pow, one_pow, mul_one, div_one] at c
  rw [show (8 : F) = 2 ^ 3 by norm_num] at c ⊢
  rw [map_pow (C.S x).wei_121, c0 x, ← pow_mul]
  exact presentation_support_restriction (pow_ne_zero 12 h_loc_19327) c

end w_arith.distance_configuration_condition.DiscreteValuation
