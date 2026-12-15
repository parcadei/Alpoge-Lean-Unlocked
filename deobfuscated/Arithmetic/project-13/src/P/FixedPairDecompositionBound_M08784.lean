import P.PeriodSeriesRelation_M41164
import P.RankLevelSizeBounds_M38946

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100
open w_arith.AllDegreesForm_1.NumberFieldPrimeSets.local_factor_prime_norm_bound NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply FilteredValuationUnit)

namespace local_factor_prime_condition
theorem total_order_le_sum_1 {σ B : Type} [Fintype σ] [Fintype B] {top : B → σ}
    (inj : Function.Injective top) (o : σ → ℕ) :
    total_order top o ≤ ∑ α, o α := by
  classical
  rw [total_order, Finset.card_filter]
  refine (Finset.sum_le_sum (g := fun β => o (top β)) fun β _ => by split_ifs <;> omega).trans ?_
  rw [← Finset.sum_image (s := Finset.univ) (g := top) (f := o) fun _ _ _ _ h => inj h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem fixed_pair_decomposition_bound (field_condition_of_adjoint_spectrum : subobject_interval_small_exception_laws) (house : log_residue_norm_and_arithmetic_bounds) {A : MaskedCoefficientBounds} {n : ℕ} {L : ArithmeticScaleData A n}
    (hN : L.ScaleSeparationBounds) {K k : ℕ}
    (un : RankLevelSizeBounds L K k) {N : Fin (K + 2) → ℤ} {u : Fin (K + 2) → A.M.F}
    (C : A.FixedPairDecomposition (K + 2) L.ρ (K + 2) N u) {s : A.Pol_101}
    {q m : ℕ} (hq : 0 < q) (h_loc_6467 : Real.log q ≤ L.x) (hu : ∑ v, A.D (u v) ≤ k * L.top)
    (hs : lie_hom_of_commutator s ≤ 2 * L.J)
    (ne : ∀ v, s ≠ N v * (q ^ m : ℕ)) (le : ∀ v, |((N v * (q ^ m : ℕ) : ℤ) : ℝ)| ≤
        Real.exp (2 * L.J)) :
    L.S.hol_101 L.μ₁ fun P => ∃ t : witt_vector_ring P.1, IsUnit ((q ^ m : ℕ) : witt_vector_ring P.1) ∧
        (q ^ m : ℕ) * t = P.2 s ∧
      (∀ v, IsUnit (t - (N v : witt_vector_ring P.1))) ∧ dist (A.map_105 P (projective_interpolant C s (q ^ m)))
        (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) (fun v => A.map_105 P (u v))
                 (witt_to_projective_point t)) ≤ 1 := by
  have M := field_condition_of_adjoint_spectrum L.S
  have complex_sequence_estimate := un.range.2.2.2.1.trans un.range.2.2.2.2
  obtain ⟨f, g, below, sum, red⟩ := hN.height_bound_of_log_estimate.1.red C
  have int := (house (0 : A.Pol_101) 0).2.2.2.2.2.2.1
  have units := M.all Finset.univ _ (fun (v : Fin (K + 2)) P =>
      IsUnit (P.2 (s - N v * (q ^ m : ℕ)))) fun v _ =>
    M.unit _ (5 * L.J) (sub_ne_zero.2 (ne v)) ((house _ 0).2.1.trans (by
      have a := (house s (-((N v : A.Pol_101) * (q ^ m : ℕ)))).2.2.2.1
      have b := int _ _ (by linarith) (le v)
      rw [Int.cast_mul, Int.cast_natCast] at b
      rw [(house _ 0).2.2.2.2.1, ← sub_eq_add_neg] at a
      linarith))
  have prime := M.unit (q : A.Pol_101) L.J (by exact_mod_cast hq.ne') ((house _ 0).2.1.trans (by
    have := int q L.J (by linarith) (by
      simpa using (Real.log_le_iff_le_exp (by exact_mod_cast hq)).1 (h_loc_6467.trans un.range.2.2.2.2))
    rwa [Int.cast_natCast] at this))
  refine M.mono (M.and (M.small_outside_exception below ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (mul_le_mul_of_nonneg_left
    ((add_le_add hu le_rfl).trans un.height.2.2.2.2.2.1) (by positivity))⟩ L.S.inv_sq_pos)
        (M.and units prime))
    (by rw [Finset.card_fin]; exact un.prime_density_constant.1) fun P hP ⟨small, nodes, hq'⟩ => ?_
  rw [map_natCast] at hq'
  have unit : IsUnit ((q ^ m : ℕ) : witt_vector_ring P.1) := by rw [Nat.cast_pow]; exact hq'.pow m
  obtain ⟨t, ht⟩ := unit.dvd (a := P.2 s)
  have off : ∀ v, IsUnit (t - (N v : witt_vector_ring P.1)) := fun v => by
    have := nodes v (Finset.mem_univ v)
    rw [map_sub, map_mul, map_intCast, map_natCast, ht, mul_comm (N v : witt_vector_ring P.1),
        ← mul_sub] at this
    exact isUnit_of_mul_isUnit_right this
  refine ⟨t, unit, ht.symm, off, (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1
      ((red P s _ t ?_ unit ht.symm off).trans
    ((mul_le_mul_of_nonneg_left small (by positivity)).trans un.polynomial_and_ideal_conditions.2.1))⟩
  exact ((Nat.mul_le_mul_left 2 un.weight.2.2.1).trans_lt hN.low.2.2.2).trans_le (L.S.hP P hP).1
end local_factor_prime_condition
open local_factor_prime_condition

set_option maxHeartbeats 600000 in
theorem modular_arithmetic_result : extension_compatibility := by
  intro field_condition_of_adjoint_spectrum house point move homogeneous_elimination_bound metric gram mat_110 finish order energy_gap_le_perturbed_norm_sq full aux finite_family_condition_1 A n L hN 𝒜
      σ _ _ _ _ B _ z w o top
    bot s Y D c log_terms_le_fractional_powers polynomial_bound_of_height_one mat_109 hs hY off lift Z finite_index_condition_3
  obtain ⟨y, ⟨fin, scaled_pair_sum, hD⟩, rep⟩ := lift Z finite_index_condition_3
  obtain ⟨K, k, un⟩ : ∃ K k, RankLevelSizeBounds L K k := ⟨_, _, deg_101 hN⟩
  have M := field_condition_of_adjoint_spectrum L.S
  obtain ⟨sq, weights, levels, -⟩ := order L.S o log_terms_le_fractional_powers.order
  obtain ⟨h0, h_arg_4763, hT, below, errs, -, auxiliary_matrix_minor, multivariate_polynomial_condition_29⟩ := un.height
  obtain ⟨-, h_loc_22736, h_loc_15608, space⟩ := un.prime_density_constant
  obtain ⟨weierstrass_invariants_and_torsion_mem, matrix_abs_value_exists_1, derivation_conditions_exists, x1, h_le_8477⟩ := un.range
  have sep : FilteredValuationUnit top bot := ⟨fun β β' h =>
      Sum.inl_injective (polynomial_bound_of_height_one.1 (a₁ := .inl β) (a₂ := .inl β') h),
    fun β β' h => Sum.inl_ne_inr (polynomial_bound_of_height_one.1 (a₁ := .inl β) (a₂ := .inr β') h)⟩
  have h_loc_11205 : (c : ℝ) + 10 ≤ L.U := by exact_mod_cast log_terms_le_fractional_powers.lie_102
  have logarithmic_error_bound : ∑ α, o α ≤ L.U := le_of_add_le_left log_terms_le_fractional_powers.sum
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left log_terms_le_fractional_powers.card
  have h_loc_21154 := hN.analytic_component_size.1
  have h_loc_22067 := un.polynomial_and_ideal_conditions.1
  have mu_ne_zero : 0 ≤ L.μ₁ := by linarith
  have h_le_8372 : c * L.ε + 10 * L.ε ≤ L.U * L.ε :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h_loc_11205 (by linarith))
  have period_growth : c * L.μ₁ + 10 * L.μ₁ ≤ L.U * L.μ₁ :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h_loc_11205 mu_ne_zero)
  have pro_100 : ∀ p, L.π ≤ p → L.S.Inv_100 Z p :=
      fun p hp P hP => ((homogeneous_elimination_bound Z _ L.x finite_index_condition_3).1 L.S log_terms_le_fractional_powers.exi_138 P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.analytic_component_size).trans hp)⟩
  have frames : ∀ P ∈ L.S.W, projective_direction_relation P w → ∀ t, projective_direction_relation P (weighted_incidence_operator top bot (fun _ => t) w) :=
      fun P hP f t =>
    let ⟨E, hE⟩ := pro_100 _ le_rfl P hP
    ((point L.S P w E hP f hE.1).finite_polynomial_system_estimate top bot _ sep).1
  rcases Nat.eq_zero_or_pos (∑ α, o α) with zero | pos
  · have none : ∀ α, o α = 0 := fun α => Finset.sum_eq_zero_iff.1 zero α (Finset.mem_univ α)
    refine ⟨y, ⟨fin, scaled_pair_sum, hD.trans (by push_cast; linarith)⟩,
        M.mono rep (by push_cast; linarith) fun P hP h =>
      ⟨frames P hP h.1 s, fun E hE => ?_⟩⟩
    rw [((point L.S P w E hP h.1 hE.1).finite_polynomial_system_estimate top bot _ sep).2 _ fun β =>
        .inr fun l => by rw [levels, levels, none, none]]
    exact (h.2 E hE).trans (by push_cast; linarith)
  have com_109 := L.S.parameter_nonneg_4
  have h_loc_13072 : ((∑ α, o α : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 logarithmic_error_bound
  have h_le_4057 : total_order top o * L.S.κ ≤ g_of_lefschetz_and_symmetric_operators L.S (relation_of_nonmembership o) 0 ^ 2 :=
    sq ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.2 (total_order_le_sum_1 sep.1 o)) com_109
  have derivation_submodule : g_of_lefschetz_and_symmetric_operators L.S (relation_of_nonmembership o) 0 ^ 2 ≤ L.U * L.S.κ := sq ▸ mul_le_mul_of_nonneg_right h_loc_13072 com_109
  obtain ⟨small, h_arg_14340, comparison_value, ideal_multiplicity_le⟩ := un.norm (g_of_lefschetz_and_symmetric_operators L.S (relation_of_nonmembership o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left com_109 (by exact_mod_cast pos)) derivation_submodule
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have tendsto_inv_pow_at_top_zero : 0 < g_of_lefschetz_and_symmetric_operators L.S (relation_of_nonmembership o) 0 := by linarith
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have prime_bound_of_valuation_reduction := un.weight.1
  have h_loc_20738 : ∑ v : Fin (K + 2), equivariant_prime_family_bound v = (k : ℝ≥0) :=
      NNReal.eq (by rw [NNReal.coe_sum, sum_min_shift_div_pow, NNReal.coe_natCast, prime_bound_of_valuation_reduction])
  have obj : A.ProbabilityAction L.ρ L.top y := ⟨fin, scaled_pair_sum, hD.trans (below D c log_terms_le_fractional_powers.ht (by linarith))⟩
  have adjoint_relation_of_local_coordinates := h0.trans hT
  have trace_ad_mul_ad_eq_dot_product : (L.U : ℝ) ^ 32 * L.top ≤ k * ((L.U : ℝ) ^ 32 * L.top) :=
      le_mul_of_one_le_left (by linarith) (by linarith)
  have low : ∀ {R : ℕ} {X : ℝ} {x : A.M.F}, A.ProbabilityAction (R * L.ρ) X x → R ≤ K + 2 → X ≤
      k * ((L.U : ℝ) ^ 32 * L.top) → L.S.wit_100 x :=
    fun h hR hX => ⟨h.1, h.2.1.mono ((Nat.mul_le_mul_right _ hR).trans weierstrass_invariants_and_torsion_mem),
        h.2.2.trans (hX.trans auxiliary_matrix_minor)⟩
  have sta_101 : uniform_polynomial_criterion (permute_configuration 1 (cont_diff_at_complex_linear_apply id Z)) Z L.π :=
    le_trans (show thi_100 (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [PrimeLocalAnalysis.thi_100]) h_loc_21154.le
  have gram_form_eq_sum : weight_map_compatible id (weighted_incidence_operator top bot (fun _ => s) w) (weighted_incidence_operator top bot (fun _ => s) w) :=
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, bound_of_prescribed_local_factors⟩ := mat_109 Z finite_index_condition_3
  have label : ∀ P ∈ L.S.W, L.S.weighted_realization_estimate P Z w (relation_of_nonmembership o) y (c * L.ε) (100 * L.π) → ∀ N :
      ℤ, |(N : ℝ)| ≤ Real.exp Y →
      L.S.weighted_realization_estimate P Z (weighted_incidence_operator top bot (fun _ => N) w) (relation_of_nonmembership o) (g N • y) (c * L.ε) (95 * L.π) :=
          fun P hP h N hN' => by
    obtain ⟨φ, o₁, o₂⟩ := bound_of_prescribed_local_factors N hN'
    have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g N) _ finite_index_condition_3.1 o₁ o₂
    exact ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
  have s0 : 0 ≤ lie_hom_of_commutator s := (house s 0).1.trans (house s 0).2.1
  have node : ∀ {v j : ℕ}, v < j → |((-((v : ℤ) + 1) : ℤ) : ℝ)| ≤ j := fun {v j} h => by
    rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
    exact_mod_cast h
  have ideal_norm_property : ((L.U ^ 13 : ℕ) : ℝ) ≤ Real.exp L.x := by exact_mod_cast derivation_conditions_exists
  obtain ⟨C₀, hC₀⟩ := full L hN Z w o top bot y
      (fun v => g (-((v : ℕ) + 1))) c _ log_terms_le_fractional_powers.order logarithmic_error_bound polynomial_bound_of_height_one obj
    (M.mono rep le_rfl fun P hP h => ⟨h.1, fun v => label P hP h _
      ((node v.2).trans (ideal_norm_property.trans (Real.exp_le_exp.2 (by linarith))))⟩)
  obtain ⟨h_arg_6765, left_representation⟩ := hC₀ s (by linarith) fun v wed_100 => off _ (by exact_mod_cast node wed_100)
  obtain ⟨y', obj', sum_coeff_smul_monomial_eq_aeval⟩ := finish L hN Z Z id _ _ (relation_of_nonmembership o) (C₀.exi_113 s) 1 ((L.U ^ 13 : ℕ) : ℝ≥0)
      ((L.U : ℝ) ^ 32 * L.top)
    (c * L.ε + L.ε / 2) _ (Nat.cast_pos.2 (lt_of_lt_of_le (by omega) un.weight.2.2.1)) h_arg_6765.1
    (h_arg_6765.2.2.trans_eq (by push_cast; ring)) (M.mono left_representation le_rfl fun P hP h =>
      ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; ring)⟩)
          (pro_100 _ le_rfl) finite_index_condition_3.1 sta_101
    gram_form_eq_sum card (weights.trans h_loc_13072)
  have h_loc_11668 : L.S.wit_100 y := low (R := 1) (by rwa [one_mul]) (by omega) (by linarith)
  have h_loc_18687 : L.S.wit_100 y' := low (R := 1) (by rwa [one_mul]) (by omega) trace_ad_mul_ad_eq_dot_product
  have ny := abs_le.1 (metric L.S Z _ _ _ y y _ _ _ _ _ (pro_100 _ (by linarith)) h_loc_11668 h_loc_11668 rep rep
      (by linarith)).2.2.1
  have h_loc_12123 := abs_le.1 (metric L.S Z _ _ _ y' y' _ _ _ _ _ (pro_100 _ (by linarith)) h_loc_18687 h_loc_18687 sum_coeff_smul_monomial_eq_aeval sum_coeff_smul_monomial_eq_aeval
      (by linarith)).2.2.1
  have sne : s ≠ 0 := by simpa using off 0 (by positivity)
  obtain ⟨q, h_arg_12942, qx, eventually_distance_bound_of_rationality, twist⟩ := aux L hN Z z w o top bot y y' g
      (fun v : Fin (K + 2) => -((v : ℕ) + 1)) s Y c finite_index_condition_3
    ⟨log_terms_le_fractional_powers.card, log_terms_le_fractional_powers.exi_138, log_terms_le_fractional_powers.order, log_terms_le_fractional_powers.sum, le_trans (by simp) log_terms_le_fractional_powers.ht,
        le_of_add_le_right log_terms_le_fractional_powers.lie_102⟩
    (le_of_add_le_left log_terms_le_fractional_powers.lie_102) polynomial_bound_of_height_one obj rep bound_of_prescribed_local_factors hY (by simpa using un.weight.2.2.1)
        (fun v =>
      ⟨neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v)
                       (le_trans v.2 un.weight.2.2.1)), by
        refine (mul_le_mul ((node (v.2.trans_le un.weight.2.2.1)).trans ideal_norm_property) derivation_conditions_exists (by positivity)
            (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith⟩) obj' (by linarith [h_loc_12123.2]) sne (by linarith)
  have bracket_quadratic_form_le : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  obtain ⟨m, m0, lo, hi⟩ := exists_power_between_bounds (a := NumberField.house (s : A.F)) bracket_quadratic_form_le
      ((le_max_right 1 _).trans_eq
    (Real.exp_log (one_pos.trans_le (le_max_left _ _))).symm) (Real.one_le_exp s0)
  have val_111 : ((K + 2 : ℕ) : ℝ) * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y := by
    have a := mul_le_mul matrix_abs_value_exists_1 (mul_le_mul_of_nonneg_right
        ((Real.log_le_iff_le_exp (by linarith)).1 qx)
      (Real.exp_pos (lie_hom_of_commutator s)).le) (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add, ← Real.exp_add] at a
    refine le_trans ((mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq ?_)
        (a.trans (Real.exp_le_exp.2 (by linarith)))
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
  have lie_representation_subquotient : ∀ v : Fin (K + 2), |((-(((v : ℕ) : ℤ) + 1) : ℤ) : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤
      Real.exp Y := fun v =>
    (mul_le_mul_of_nonneg_right (node v.2) (by positivity)).trans val_111
  have minpoly_eq_of_monic_irreducible : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by push_cast; linarith)).trans val_111).trans
        (Real.exp_le_exp.2 hY)
  have h_le_2086 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨coordinate_sum_and_unit_bound, mab_100⟩ := twist m m0
  obtain ⟨N, h_loc_15339⟩ : ∃ N : Fin (K + 2) → ℤ, N = fun v : Fin (K + 2) => -(((v : ℕ) : ℤ) + 1) :=
      ⟨_, rfl⟩
  have is_compatible_lie_extension : ∀ v, N v ≠ 0 := fun v => by rw [h_loc_15339]; simp only; omega
  have global_valuation_condition_19 : ∀ v, |((N v * ((q : ℕ) ^ m : ℕ) : ℤ) : ℝ)| ≤ Real.exp Y := fun v => by
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast, Nat.cast_pow, h_loc_15339]
    exact lie_representation_subquotient v
  choose p local_sq_error_cutoff_estimate close using exists_irreducible_decomposition fin scaled_pair_sum un.weight.2.2.2 (K := K)
  obtain ⟨G, hG⟩ : ∃ G : Fin (K + 2) → configuration_permutation_subgroup, G = fun v => g (N v * ((q : ℕ) ^ m : ℕ)) := ⟨_, rfl⟩
  obtain ⟨C⟩ := L.S.exists_bihomogeneous_coordinates.has_100.exists_of_small_exception (K + 2) L.ρ (K + 2) N (fun v => G v • p v)
    (fun v v' h => Fin.ext (by rw [h_loc_15339] at h; simp only at h; omega))
        (fun v => by rw [h_loc_15339]; exact_mod_cast node v.2) (by omega)
    fun v => ⟨(local_sq_error_cutoff_estimate v).1.aeval_preserves_congruence _, RealScaleEstimates.bounded_filtration_permute (local_sq_error_cutoff_estimate v).2.1 _⟩
  have h_le_7400 : ∑ v, A.D (G v • p v) ≤ k * A.D y := by
    refine (Finset.sum_le_sum fun v _ =>
        (A.degree_invariant_of_weight_parity (G v) (local_sq_error_cutoff_estimate v).1).trans_le (local_sq_error_cutoff_estimate v).2.2).trans_eq ?_
    rw [← Finset.sum_mul, sum_min_shift_div_pow, prime_bound_of_valuation_reduction]
  have ne : ∀ v, s ≠ N v * ((q : ℕ) ^ m : ℕ) :=
      fun v => ne_integer_multiple_of_house_bound (pow_pos q.2.pos m) (is_compatible_lie_extension v) (by exact_mod_cast lo)
  have self_pairing_eq_one_of_not_isomorphic := mul_le_mul_of_nonneg_left obj.2.2 (Nat.cast_nonneg (α := ℝ) k)
  have good := M.and rep (fixed_pair_decomposition_bound field_condition_of_adjoint_spectrum house hN un C q.2.pos qx (h_le_7400.trans self_pairing_eq_one_of_not_isomorphic)
      (by linarith) ne fun v =>
    (global_valuation_condition_19 v).trans (Real.exp_le_exp.2 hY))
  obtain ⟨h_arg_6078, h_arg_8621⟩ := hN.height_bound_of_log_estimate.1.fin C s _ ne (pow_pos q.2.pos m)
  have close' : ∀ v, dist (G v • p v) (equivariant_prime_family_bound v • G v • y) ≤ 2 := fun v => by
    rw [show (equivariant_prime_family_bound v • G v • y : A.M.F) =
        G v • equivariant_prime_family_bound v • y from (A.toNormalizedMeasureAction.permutation_smul _ _ _).symm, _root_.dist_smul]
    exact close v
  have filtration_pair_component : ∀ P ∈ L.S.W, L.S.weighted_realization_estimate P Z w (relation_of_nonmembership o) y (c * L.ε) (100 * L.π) → ∀ E,
      modular_observable_condition ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (Function.Injective fun v => (N v : ZMod P.1)) ∧ (∀ v, dist (A.map_105 P (G v • y))
        (L.S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N v : A.Pol_101) * ((q : ℕ) ^ m : ℕ)) w) (relation_of_nonmembership o) P E) ≤
            c * L.ε) ∧
      ∀ v, dist (A.map_105 P (G v • p v)) (equivariant_prime_family_bound v • A.map_105 P (G v • y)) ≤ 2 := fun P hP h E hE => by
    refine ⟨h_loc_15339 ▸ eventually_injective_mod_prime ?_, fun v => ?_, fun v => ?_⟩
    · have := hN.low.2.2.2.trans_le (L.S.hP P hP).1
      have := un.weight.2.2.1
      omega
    · have := (label P hP h _ (global_valuation_condition_19 v)).2 E ⟨hE.1, hE.2.trans (by linarith)⟩
      rw [Int.cast_mul, Int.cast_natCast] at this
      rw [hG]
      exact this
    · rw [← MaskedCoefficientBounds.map_to_residue_field_smul_2]
      exact ((MaskedCoefficientBounds.dist_map_to_residue_field_le P).dist_le_mul _ _).trans
          (by rw [NNReal.coe_one, one_mul]; exact close' v)
  have h_loc_1761 : L.S.PeriodicSubmodule Z (weighted_incidence_operator top bot (fun _ => s) w) ((k : ℝ≥0) • relation_of_nonmembership o)
      (projective_interpolant C s ((q : ℕ) ^ m))
      ((k : ℝ≥0) * (c * L.ε + L.ε / 2)) (90 * L.π) (c * L.μ₁ + L.μ₁) :=
    M.mono good le_rfl fun P hP ⟨h, t, unit, ht, nodes, hx⟩ => ⟨frames P hP h.1 s, fun E hE => by
      obtain ⟨inj, l₁, l₂⟩ := filtration_pair_component P hP h E hE
      have := dist_weighted_sum_le_of_interpolation l₁ l₂ hx inj
          (((energy_gap_le_perturbed_norm_sq L.S P w E top bot o hP h.1 hE.1 polynomial_bound_of_height_one log_terms_le_fractional_powers.order).fibre K _ N equivariant_prime_family_bound s t
        unit ht inj nodes (if_pos (by simp)) (if_pos (by simp)) fun v => by
          unfold equivariant_prime_family_bound; split_ifs <;> norm_num).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h_le_4057.trans derivation_submodule) zero_le_two)))
      rw [h_loc_20738, ← prime_bound_of_valuation_reduction] at this
      rw [SubobjectIntervalQuotient.field_range_le_of_ratios_generate, (L.S.cont P hP).exists_nonsingular_derivative_matrix.smul E _ k _ hE.1 (frames P hP h.1 s), NNReal.coe_natCast]
      exact this.trans (by linarith [un.polynomial_and_ideal_conditions.2.2])⟩
  obtain ⟨P, hP, ⟨⟨h, t, unit, ht, nodes, hx⟩, h'⟩, us⟩ := M.exists_of_small_exception (M.and (M.and good sum_coeff_smul_monomial_eq_aeval)
    (M.unit s (2 * L.J) sne ((house s 0).2.1.trans (by linarith)))) (by linarith)
  obtain ⟨E, hE⟩ := pro_100 (90 * L.π) (by linarith) P hP
  have hle_121 : modular_observable_condition ((P.1 : ℕ) ^ n) Z E (100 * L.π) := ⟨hE.1, hE.2.trans (by linarith)⟩
  obtain ⟨inj, l₁, l₂⟩ := filtration_pair_component P hP h E hE
  have exists_bihomogeneous_coordinates := energy_gap_le_perturbed_norm_sq L.S P w E top bot o hP h.1 hE.1 polynomial_bound_of_height_one log_terms_le_fractional_powers.order
  have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (relation_of_nonmembership o) (relation_of_nonmembership o)).2
  have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
  have exists_full_root_presentation : ∀ (a : configuration_permutation_subgroup) (x : A.M.F), isi_100 (a • x) = isi_100 x := fun a x =>
    (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1
        (by rw [← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq]; exact A.toNormalizedMeasureAction.pairing_permutation_invariant a x x)
  have lower := sum_distance_defect_estimate (fun v => (l₁ v).trans (show _ ≤ L.U * L.ε by linarith)) l₂ hx
      mat_110 tendsto_inv_pow_at_top_zero small
    (fun v => (MaskedCoefficientBounds.integrality_test_map_residue P _).trans (exists_full_root_presentation _ y)) (fun v => (hr _).1) (hr s).1 (hr s).2.1
    (exists_bihomogeneous_coordinates.has_100 _ _ N _ s t unit ht inj nodes)
  rw [← map_residue_centered, MaskedCoefficientBounds.integrality_test_map_residue] at lower
  have upper : isi_100 (projective_interpolant C s ((q : ℕ) ^ m)).exists_maximal_ideal_of_valuation ≤ k * (g_of_lefschetz_and_symmetric_operators L.S (relation_of_nonmembership o) 0 + L.U * L.ε) := by
    have d := dist_weighted_sum_le_of_interpolation l₁ l₂ hx inj
        ((exists_bihomogeneous_coordinates.fibre K _ N equivariant_prime_family_bound s t unit ht inj nodes (if_pos (by simp))
      (if_pos (by simp)) fun v => by unfold equivariant_prime_family_bound; split_ifs <;> norm_num).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h_le_4057.trans derivation_submodule) zero_le_two)))
    have exi_200 : isi_100 (A.map_105 P (projective_interpolant C s ((q : ℕ) ^ m))) ≤ _ + MetricCone.isi_100
        ((∑ v : Fin (K + 2), equivariant_prime_family_bound v) •
      L.S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => s) w) (relation_of_nonmembership o) P E) := dist_triangle _ _ 0
    rw [MaskedCoefficientBounds.integrality_test_map_residue, gauss_valuation_smul, (hr s).1] at exi_200
    rw [h_loc_20738, ← prime_bound_of_valuation_reduction] at d
    rw [h_loc_20738, NNReal.coe_natCast] at exi_200
    linarith [Mri_100.size_le_of_bounded_filtration hm (projective_interpolant C s ((q : ℕ) ^ m)), un.polynomial_and_ideal_conditions.2.2,
      mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 ≤ L.U * L.ε by linarith)
          (Nat.cast_nonneg (α := ℝ) k)]
  have norm_weighted_power_sum_le : ∑ v, isi_100 (G v • p v).exists_maximal_ideal_of_valuation ≤ (2 + K / 2) * isi_100 y + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (equivariant_prime_family_bound v : ℝ) * isi_100 y + 2) fun v _ =>
        ?_).trans_eq ?_
    · have exi_200 : isi_100 (p v) ≤ _ + MetricCone.isi_100 (equivariant_prime_family_bound v • y) := dist_triangle (p v) (equivariant_prime_family_bound v • y) 0
      rw [gauss_valuation_smul] at exi_200
      linarith [Mri_100.size_le_of_bounded_filtration hm (G v • p v), exists_full_root_presentation (G v) (p v), close v]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_min_shift_div_pow]
      simp
      ring
  have prod := residue_specialization_pairing_bound P (e := L.U * L.ε) ((h.2 E hle_121).trans (by linarith))
      ((h'.2 E hle_121).trans (by linarith))
    ((point L.S P _ E hP h.1 hE.1).metric (relation_of_nonmembership o) (relation_of_nonmembership o)).2.2.1
  have h_loc_17368 := exists_bihomogeneous_coordinates.gram s us
  simp only [show weighted_incidence_operator top bot (fun _ => (0 : A.Pol_101)) w = w by funext α l; simp [weighted_incidence_operator]] at h_loc_17368
  rw [h_loc_17368, (hr s).1] at prod
  obtain ⟨h_arg_13945, h_arg_10231⟩ := un.small
  have μ₀ : 0 ≤ total_order top o * L.S.κ := mul_nonneg (Nat.cast_nonneg _) com_109
  generalize total_order top o * L.S.κ = μ at *
  generalize g_of_lefschetz_and_symmetric_operators L.S (relation_of_nonmembership o) 0 = r at h_le_4057 small h_arg_14340 comparison_value ideal_multiplicity_le tendsto_inv_pow_at_top_zero ny lower upper prod
  have e1 : 0 ≤ L.U * L.ε := by linarith
  have re := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith) e1
  have h_loc_18530 := mul_le_mul_of_nonneg_right (show isi_100 y.exists_maximal_ideal_of_valuation ≤ L.U * L.S.lam by linarith [ny.2]) e1
  have p₁ : 0 ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 := by positivity
  have p₂ : 0 ≤ K * (L.U * L.ε) ^ 2 := by positivity
  have p₃ := mul_nonneg tendsto_inv_pow_at_top_zero.le e1
  have local_exponent_sum_sub_correction := quadratic_estimate_of_gap (S := ∑ v, isi_100 (G v • p v).exists_maximal_ideal_of_valuation)
      (G := μ + K * (L.U * L.ε) ^ 2 + r * (5 * (L.U * L.ε)))
    (lam := 2 * r) (κ₁ := μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) (matrix_norm_nonneg _) (Nat.cast_nonneg k) e1
        (by linarith) (by linarith)
    upper (by linarith [mul_le_mul_of_nonneg_right norm_weighted_power_sum_le tendsto_inv_pow_at_top_zero.le, mul_le_mul_of_nonneg_left h_arg_10231 tendsto_inv_pow_at_top_zero.le])
        (by linarith)
    (by linarith) (by linarith)
  have law := fun (x : A.M.F) R f l => (hN.height_bound_of_log_estimate.1.local_exponent_sum_sub_correction C q m R s x f l
      (by have := un.weight.2.2.1; omega) is_compatible_lie_extension
    eventually_distance_bound_of_rationality.pow_right lo).trans (show _ ≤ _ +
        (m * Real.log (q : ℕ) * (k * (μ + (L.S.lam : ℝ) ^ 2 / L.U / 10)) + L.h) by
      rw [add_assoc, add_assoc]
      exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left local_exponent_sum_sub_correction h_le_2086) errs))
  have shifted_commutator_sandwich_eq_zero : (1 : ℝ) ≤ k := by linarith
  have linear_approximation_filter := mul_le_mul_of_nonneg_right shifted_commutator_sandwich_eq_zero h0
  have h_loc_22540 : L.S.wit_100 (projective_interpolant C s ((q : ℕ) ^ m)) := by
    have flat := law (((0 : ℕ) : ℝ≥0) • y) _ (fin.smul _) (scaled_pair_sum.smul 0)
    simp only [MaskedCoefficientBounds.prime_local_weight_1, Nat.cast_zero, MetricCone.nnreal_zero_smul, Place_1.valuation_transform_zero, Place_1.base_value_eq_zero, mul_zero,
        sub_zero] at flat
    refine low ⟨h_arg_6078, h_arg_8621, flat⟩ le_rfl ?_
    have a := mul_le_mul_of_nonneg_left ((mul_le_mul minpoly_eq_of_monic_irreducible
        (show μ + (L.S.lam : ℝ) ^ 2 / L.U / 10 ≤ 2 * r ^ 2 by linarith)
      (by linarith) (by linarith)).trans ideal_multiplicity_le) (Nat.cast_nonneg (α := ℝ) k)
    linarith [mul_le_mul_of_nonneg_left multivariate_polynomial_condition_29 (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) k)]
  have h_loc_20240 : L.S.wit_100 ((k : ℝ≥0) • y') :=
      low ⟨obj'.1.smul _, obj'.2.1.smul k, le_rfl⟩ un.weight.2.1 (by
    rw [← A.height_scalar_action _ 0, A.density_shift_smul, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _))
  have exists_uniform_weight_relation := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (pro_100 _ (by linarith)) h_loc_22540 h_loc_20240 h_loc_1761
      (M.mono sum_coeff_smul_monomial_eq_aeval le_rfl
    fun P hP h => (move L.S P Z _ _ y' _ _ hP
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul k)
    (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at exists_uniform_weight_relation
  have total := finite_family_condition_1 q y y' _ _ G equivariant_prime_family_bound m _ _ (5 * (L.U * L.ε)) 2 _
      (law ((m : ℝ≥0) • y) _ (fin.smul _) (scaled_pair_sum.smul m)) rfl
    close' (fun v => by rw [hG, h_loc_15339, Nat.cast_pow]; exact mab_100 v (lie_representation_subquotient v)) (by
      rw [h_loc_20738, NNReal.coe_natCast]
      have a := mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (Nat.cast_nonneg (α := ℝ) k)
      linarith [hN.low.2.2.1]) coordinate_sum_and_unit_bound
  rw [h_loc_20738, NNReal.coe_natCast, Fintype.card_fin] at total
  have bracket : k * (matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - isi_100 y.exists_maximal_ideal_of_valuation ^ 2 + 2 *
      (5 * (L.U * L.ε)) * isi_100 y.exists_maximal_ideal_of_valuation) +
      (K + 2 : ℕ) * 2 * isi_100 y.exists_maximal_ideal_of_valuation ≤ k * (-μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) := by
    have sq' := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith)
        (show _ ≤ isi_100 y.exists_maximal_ideal_of_valuation by linarith [ny.1]) 2
    have a : ((K + 2 : ℕ) : ℝ) * 2 * isi_100 y.exists_maximal_ideal_of_valuation ≤ k * (isi_100 y.exists_maximal_ideal_of_valuation * (L.U * L.ε)) := by
      refine (mul_le_mul_of_nonneg_right (show _ ≤ L.U * L.ε by push_cast; linarith)
          (matrix_norm_nonneg _)).trans ?_
      exact (mul_comm _ _).trans_le (le_mul_of_one_le_left (mul_nonneg (matrix_norm_nonneg _) e1) shifted_commutator_sandwich_eq_zero)
    refine (add_le_add le_rfl a).trans ((mul_add _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    linarith [sq_nonneg (L.U * L.ε)]
  have height : A.D (projective_interpolant C s ((q : ℕ) ^ m)) ≤
      (k : ℝ≥0) * (L.S.κ * D + (c + 1 : ℕ) * L.local_log_height + (c + 1 : ℕ) * L.h) := by
    have a := mul_le_mul_of_nonneg_left bracket h_le_2086
    have b := mul_le_mul_of_nonneg_right minpoly_eq_of_monic_irreducible (show 0 ≤ k * ((L.S.lam : ℝ) ^ 2 / L.U) by positivity)
    have e : k * L.local_log_height = L.J * (k * ((L.S.lam : ℝ) ^ 2 / L.U)) := by rw [ArithmeticScaleData.local_log_height]; ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) k),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h_arg_4763]
  obtain ⟨x, h_arg_2382, h_arg_7668⟩ := finish L hN Z Z id _ _ (relation_of_nonmembership o) _ 1 k _ _ _
      (by exact_mod_cast one_pos.trans_le shifted_commutator_sandwich_eq_zero) h_arg_6078 height
    h_loc_1761 (pro_100 _ le_rfl) finite_index_condition_3.1 sta_101 gram_form_eq_sum card (weights.trans h_loc_13072)
  refine ⟨x, h_arg_2382, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at h_arg_7668

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
